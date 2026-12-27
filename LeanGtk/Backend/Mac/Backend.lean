import LeanGtk.Backend.Interface
import LeanGtk.Backend.Mac.Ime
import LeanGtk.Backend.Mac.Service
import LeanGtk.Backend.Mac.Surfaces

/-! # Single-window AppKit runtime bridge (Plan.md §3.3–4, §4.10 B-9)

Open the shim window and pass its initial geometry record to `start`.
Submit each following 128-byte event or LAA1 request as one `HostInput.display`, and give the text of an
input method, which `Mac.Ime` checks, to `State.write`. Sample
the monotone clock before external input and on wake. Drain `more` with
`pump` first. Each turn returns one runtime budget, including receipts and
cancellations. Each `present` operation holds the whole frame, and `damage`
says which part of it is new. Show it through Mac.Surfaces.present, or pass
its width, height and premultiplied RGBA bytes to lgtk_mac_present, before
advancing.
The backend has no wire output. Complete each service request after the
upload and before advancing, aborting on failure. On terminal exit close
the native window and clear its services.
-/

namespace LeanGtk.Mac.Backend
open LeanGtk.Backend

variable {σ μ ε ρ : Type} {lim : Limits}

/-- The host chooses style and scheduling. Window dimensions and density
come from the checked AppKit geometry record. -/
structure Config (μ : Type) (lim : Limits) where
  fonts : LayoutFonts lim
  env : Env := {}
  background : Rgba := .ofRgb 255 255 255
  host : Host.Config μ lim := {}
  controlMotion : Bool := true
  applicationName : String := "LeanGtk"

/-- A live native window and its program. Store the next runtime continuation
separately so lifecycle work precedes any remaining key text. -/
structure State (σ μ ε ρ : Type) (lim : Limits) where
  private mk ::
  runtime : Runtime.State σ μ lim
  private advance : Runtime.State σ μ lim → HostInput μ ρ → List (Cmd μ ε) →
    Runtime.State σ μ lim × HostOutput μ ε
  services : Service.Config σ μ
  private ax : Ax.Snapshot lim := .empty lim
  /-- Pending replacement for this budget only, installed after the frame. -/
  accessibility : Option Ax.Publication := none
  /-- Covers what this budget's frame changed since the one presented last. -/
  damage : IRect := .empty
  private menu : Menu.Snapshot μ lim := .empty μ lim
  /-- Only the current budget's service operations, at most two. -/
  requests : List Service.Request := []
  /-- Why records of this budget were refused, for `Loop.Stats.refused`. -/
  refused : List Error := []
  private epoch : Instant
  private commands : List (Cmd μ ε) := []
  private next : Option (HostInput μ ρ) := none
  private pending : List RawEvent := []
  private previous : Option (Snapshot.Context lim × Presentation.Target) := none
  private finished : Bool := false

-- The C shim has its own fixed upper bound. Check it even when a caller
-- constructs limits above the project defaults.
private def target (scale : Scale) (size : Size) (bg : Rgba) : Result Presentation.Target := do
  let w := (scale.edge size.w).toNat
  let h := (scale.edge size.h).toNat
  Limits.default.check .side (max w h)
  return {w,h,background := bg}

private def commit (s : State σ μ ε ρ lim) (rt : Runtime.State σ μ lim)
    (out : HostOutput μ ε) : Result (State σ μ ε ρ lim × Output μ ε) := do
  let mut present := #[]
  let mut damage : IRect := .empty
  if out.published then
    let some front := rt.front | throw (.protocol "AppKit" "publication without a front")
    let image := front.surface
    if image.w != 0 && image.h != 0 then
      present := #[PresentOp.mk image.bounds .rgba image.bytes]
      damage := Surfaces.damage (s.runtime.front.map (·.surface)) image out.present
  let next := Runtime.continuation (ρ := ρ) rt out
  let pending := if rt.closed || rt.closing then [] else s.pending
  let finished := out.exit.isSome
  let more := !finished && (next.isSome || !pending.isEmpty)
  let previous := if out.published || rt.closed then none else s.previous
  -- A failed geometry publication retains the installed front. Restore
  -- both target and logical context after the last input budget drains.
  let (rt,previous) := match previous with
    | some (context,t) =>
      if next.isNone then ({rt with cfg.context := context,cfg.target := t,beforeScale := none},none)
      else (rt,previous)
    | none => (rt,none)
  -- Never compile against the intermediate model of a draining batch.
  -- Even when a row's title is unchanged, its target may have changed.
  let (rt,menu,requests) ← match s.services.menu with
    | some build => do
      if !out.published then pure (rt,s.menu,[]) else
        let table := build rt.model
        let (menu,bytes) ← s.menu.publish table s.services.title
        let routing := table.install rt.cfg.host.routing
        pure ({rt with cfg.host.routing := routing},menu,[Service.Request.menu ⟨bytes,menu.revision,menu.groups⟩])
    | none => pure (rt,s.menu,[])
  let (ax,accessibility) ← if !s.services.accessibility then pure (s.ax,none)
    else if rt.closed || rt.closing then do
      if s.runtime.closed || s.runtime.closing then pure (s.ax,none) else
        let (ax,bytes) ← s.ax.clear
        pure (ax,some (Ax.Publication.mk ax.revision #[] bytes))
    else if out.published then do
      let (ax,publication) ← s.ax.prepare rt
      pure (ax,some publication)
    else pure (s.ax,none)
  let state := {s with
    runtime := rt,commands := out.retryCommands,next,pending,finished,previous,
    menu,requests,ax,accessibility,damage}
  let idle := !more && !finished
  let external := {out with present,retryCommands := [],retry := [],wakeAt := none,exit := none}
  return (state,{
    outputs := #[external],uploaded := present.size,more,exit := out.exit
    readLimit := if idle then Service.inputLimit lim s.services.accessibility else 0
    wakeAt := if idle then out.wakeAt.map (s.epoch + ·) else none})

/-- Launch from the first native geometry event. The initial logical viewport
and the full device surface use the same backing scale. Runtime time starts
at zero relative to the host's nanosecond sample. -/
def start (p : Program σ μ ε ρ) (cfg : Config μ lim) (geometry : ByteArray)
    (mode : Runtime.Mode μ := .ordinary) (now : Instant := 0)
    (services : Service.Config σ μ := {}) :
    Result (State σ μ ε ρ lim × Output μ ε) := do
  if lim.eventQueue == 0 || lim.msgsPerFrame == 0 then
    throw (.invalidArgument "AppKit requires positive input and message budgets")
  let ⟨.window (.resized size),some scale,_,_⟩ ← Event.decode lim geometry
    | throw (.protocol "AppKit" "initial geometry required")
  let config : Runtime.Config μ lim := {
    context := {fonts := cfg.fonts,env := cfg.env,scale,constraints := .tight size}
    target := ← target scale size cfg.background
    host := cfg.host,controlMotion := cfg.controlMotion,applicationName := cfg.applicationName}
  let (rt,out) := Runtime.startWith mode p config
  let (s,out) ← commit {
    runtime := rt,epoch := now,services,
    advance := fun s e cmds => Runtime.stepWith mode p s e cmds} rt out
  if services.appearance && !s.runtime.closed then
    return ({s with requests := .watchAppearance :: s.requests},out)
  return (s,out)

-- An ordinary message, never a synthetic key.
private def choose (s : State σ μ ε ρ lim) (msg : μ) : Result (State σ μ ε ρ lim × HostInput μ ρ) := do
  let offered := Host.enqueue s.runtime.host [msg]
  if !offered.retry.isEmpty then throw (.protocol "AppKit" "undrained menu queue")
  return ({s with runtime.host := offered.state},.pump)

private def accept (s : State σ μ ε ρ lim) (input : HostInput μ ρ) :
    Result (State σ μ ε ρ lim × HostInput μ ρ) := do
  if s.finished then throw (.invalidArgument "AppKit window has exited")
  if s.next.isSome || !s.pending.isEmpty then
    let .pump := input | throw (.invalidArgument "AppKit continuation must be pumped")
    if let some e := s.next then return (s,e)
    if let e :: rest := s.pending then return ({s with pending := rest},.native e)
  match input with
  | .display b =>
    if Service.isAction b then
      unless s.services.accessibility do throw (.protocol "AppKit" "unsolicited AX action")
      match ← s.ax.current s.runtime b with
      | none => return (s,.pump)
      | some (.message pending) => return (s,.retry [pending])
      | some (.focus id) => return ({s with runtime.focus := some id,runtime.dirty := true},.pump)
    let input ← match Service.decode lim b with
      | .ok input => pure input
      | .error e => if Service.optional b then return ({s with refused := [e]},.pump) else throw e
    let decoded ← match input with
      | .event e => pure e
      | .about =>
        let some msg := s.services.about
          | return ({s with refused := [.protocol "AppKit" "unsolicited About"]},.pump)
        return ← choose s msg
      | .fullScreen on => return (s,s.runtime.fullScreenInput on)
      | .appearance a =>
        if !s.services.appearance then throw (.protocol "AppKit" "unsolicited appearance")
        else return (s,.appearance a)
      | .menu revision tag (cause := cause) =>
        if s.services.menu.isNone then
          return ({s with refused := [.protocol "AppKit" "unsolicited selection"]},.pump)
        -- The ledger and the time are those that a key would get at this place.
        let host := s.runtime.host
        let ledger := host.route.activation.tick lim host.clock.now
        let some (activation,msg) := s.menu.choose ledger revision tag cause | return (s,.pump)
        return ← choose {s with runtime.host.route.activation := activation} msg
    if let ⟨.window (.resized size),some scale,_,_⟩ := decoded then
      let rt := s.runtime
      let _ ← target scale size rt.cfg.target.background
      -- AppKit pointer coordinates remain logical points. Stage a single
      -- resize using the incoming scale. On density change cancel grabs at
      -- publication with a unit pointer ratio. Keep the actual old context
      -- separately for rollback, including across continuation budgets.
      let context := {rt.cfg.context with scale}
      let beforeScale := if scale == rt.cfg.context.scale then none else some context
      let staged := {rt with cfg.context := context,beforeScale}
      return ({s with runtime := staged,previous := some (rt.cfg.context,rt.cfg.target)},.native decoded.raw)
    let events := Ime.keyEvents decoded.editor decoded
    lim.check .eventQueue events.length
    let e :: rest := events | throw (.protocol "AppKit" "empty event")
    return ({s with pending := rest},.native e)
  | .native (.window .closed) | .native (.window .disconnected) => return (s,input)
  | .native _ | .scale _ | .retry _ =>
    throw (.invalidArgument "AppKit requires validated native records")
  | .clock time => return (s,.clock (time - s.epoch))
  | _ => return (s,input)

/-- One bounded input turn. All native input except explicit teardown goes
through the event decoder. A retained command suffix is retried on every
runtime step without busy polling a blocked job queue. -/
def step (state : State σ μ ε ρ lim) (input : HostInput μ ρ) :
    Result (State σ μ ε ρ lim × Output μ ε) := do
  let (s,e) ← accept {state with refused := []} input
  let (rt,out) := s.advance s.runtime e s.commands
  commit s rt out

/-- Whether everything of the input before is done, so that a new one may come. -/
def State.drained (s : State σ μ ε ρ lim) : Bool := !s.finished && s.next.isNone && s.pending.isEmpty

/-- Tell the program that its window is in full screen, or that it is not, as the next input. -/
def State.tell (s : State σ μ ε ρ lim) (on : Bool) : Result (State σ μ ε ρ lim × Output μ ε) :=
  let (rt,out) := s.advance s.runtime (s.runtime.fullScreenInput on) s.commands
  commit {s with refused := []} rt out

set_option maxRecDepth 4000 in
/-- That is what a record of tag 19 does. -/
theorem step_fullScreen (s : State σ μ ε ρ lim) (on : Bool) (ready : s.drained = true)
    (room : 128 ≤ lim.displayReply) :
    step s (.display (Service.fullScreenRecord on)) = s.tell on := by
  have read := Service.decode_fullScreenRecord lim on room
  have other : Service.isAction (Service.fullScreenRecord on) = false := by cases on <;> decide
  generalize Service.fullScreenRecord on = b at *
  simp only [State.drained,Bool.and_eq_true,Bool.not_eq_true',Option.isNone_iff_eq_none,
    List.isEmpty_iff] at ready
  simp [step,accept,ready.1.1,ready.1.2,ready.2,read,other,State.tell,bind,Except.bind,pure,Except.pure]

/-- When such a record is taken, everything before it was done, and the program is told. -/
theorem step_fullScreen_ok (s : State σ μ ε ρ lim) (on : Bool) (room : 128 ≤ lim.displayReply)
    (out : State σ μ ε ρ lim × Output μ ε)
    (ok : step s (.display (Service.fullScreenRecord on)) = .ok out) : s.tell on = .ok out := by
  suffices s.drained = true from step_fullScreen s on this room ▸ ok
  generalize Service.fullScreenRecord on = b at ok
  cases f : s.finished with
  | true => simp [step,accept,f,bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at ok
  | false =>
    by_cases k : (s.next.isSome || !s.pending.isEmpty) = true
    · simp [step,accept,f,k,bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at ok
    · simp_all [State.drained]

/-- Sample the live window ledger immediately before a native submission. -/
def State.transferClock (s : State σ μ ε ρ lim) (now : Instant) : Result (Transfer.Clock lim) :=
  Transfer.clock s.runtime s.epoch now

/-- Give the program this event as its next input, and nothing else. -/
def State.give (s : State σ μ ε ρ lim) (e : RawEvent) : Result (State σ μ ε ρ lim × Output μ ε) :=
  let (rt,out) := s.advance s.runtime (.native e) s.commands
  commit {s with refused := []} rt out

/-- Give the editor with the focus a text of an input method, when no other work of the runtime waits.
`Ime.State.release` checks before that the text belongs to this editor. -/
def State.write (s : State σ μ ε ρ lim) (text : TextEvent) : Result (State σ μ ε ρ lim × Output μ ε) :=
  if s.drained then s.give (.text text)
  else .error (.protocol "AppKit" "unexpected text of an input method")

/-- When everything before it is done, a key that the shim got while it had a number is given to the program as
a key and as nothing else. -/
theorem step_key (s : State σ μ ε ρ lim) (b : ByteArray) (e : Event) (k : KeyEvent)
    (ready : s.drained = true) (room : 1 ≤ lim.eventQueue) (read : Service.decode lim b = .ok (.event e))
    (action : Service.isAction b = false) (key : e.raw = .key k) (numbered : e.editor ≠ 0) :
    step s (.display b) = s.give e.raw := by
  simp only [State.drained,Bool.and_eq_true,Bool.not_eq_true',Option.isNone_iff_eq_none,
    List.isEmpty_iff] at ready
  have alone : Ime.keyEvents e.editor e = [e.raw] := by simp [Ime.keyEvents,Ime.typesText,numbered]
  have fits : lim.check .eventQueue 1 = .ok () := (Limits.check_eq_ok_iff ..).2 room
  obtain ⟨raw,scale,label,editor⟩ := e
  cases key
  simp only at alone
  simp [step,accept,ready.1.1,ready.1.2,ready.2,read,action,State.give,alone,fits,bind,Except.bind,pure,
    Except.pure]

/-- Deliver one validated completion after continuations have drained.
A reply is an ordinary message, never an activation or raw event. -/
def State.deliver (s : State σ μ ε ρ lim) (msg : μ) :
    Result (State σ μ ε ρ lim × Output μ ε) := do
  if s.next.isSome || !s.pending.isEmpty || s.runtime.closed || s.runtime.closing then
    throw (.protocol "AppKit" "unexpected transfer delivery")
  let offered := Host.enqueue s.runtime.host [msg]
  unless offered.retry.isEmpty do throw (.protocol "AppKit" "undrained transfer queue")
  step {s with runtime.host := offered.state} .pump

/-- The same transition for scripts and the native driver. -/
def interface : Interface (State σ μ ε ρ lim) μ ε ρ := ⟨step⟩

end LeanGtk.Mac.Backend
