import LeanGtk.App.Arrivals
import LeanGtk.App.Fast.Latency
import LeanGtk.App.NativeHistory
import LeanGtk.Backend.Interface
import LeanGtk.Backend.Mac.Ime
import LeanGtk.Backend.Mac.Pointer
import LeanGtk.Backend.Mac.Service
import LeanGtk.Backend.Mac.Surfaces

/-! # Single-window AppKit runtime bridge (Plan.md §3.3–4, §4.10 B-9)

Open the shim window and pass its initial geometry record to `start`.
Submit each following 128-byte event or LAA1 request as one `HostInput.display`, and give the text of an
input method, which `Mac.Ime` checks, to `State.write`. A record of a pinch (`Mac.Magnify`)
can stand for two events or for none. Sample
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
  -- The number and the text bytes of `commands`. A turn counts what it adds and decides, not what waits.
  private weight : Runtime.Weight commands := .count _
  private balanced : ∀ rt e cmds, Runtime.Balanced cmds (advance rt e cmds).2
  -- The host has said that the native window is gone. Nothing new comes in then.
  private gone : Bool := false
  private next : Option (HostInput μ ρ) := none
  private pending : List RawEvent := []
  private previous : Option (Snapshot.Context lim × Presentation.Target) := none
  private finished : Bool := false
  -- What the stamps of the records have said about the clock of AppKit, and the last press of each button (H-8).
  private arrivals : Runtime.Native.Memory := (none,[])

-- The C shim has its own fixed upper bound. Check it even when a caller
-- constructs limits above the project defaults.
private def target (scale : Scale) (size : Size) (bg : Rgba) : Result Presentation.Target := do
  let w := (scale.edge size.w).toNat
  let h := (scale.edge size.h).toNat
  Limits.default.check .side (max w h)
  return {w,h,background := bg}

/-- A failed geometry publication retains the installed front. Restore both target and logical context after
the last input budget drains. -/
private def restore (rt : Runtime.State σ μ lim)
    (previous : Option (Snapshot.Context lim × Presentation.Target)) (drained : Bool) :
    Runtime.State σ μ lim × Option (Snapshot.Context lim × Presentation.Target) :=
  match previous with
  | some (context,t) =>
    if drained then ({rt with cfg.context := context,cfg.target := t,beforeScale := none},none)
    else (rt,previous)
  | none => (rt,none)

private theorem restore_same (rt : Runtime.State σ μ lim)
    (previous : Option (Snapshot.Context lim × Presentation.Target)) (drained : Bool) :
    (restore rt previous drained).1.closed = rt.closed ∧ (restore rt previous drained).1.pointed = rt.pointed ∧
      (restore rt previous drained).1.host = rt.host ∧
      (restore rt previous drained).1.subscriptions = rt.subscriptions := by
  unfold restore
  repeat' split
  all_goals exact ⟨rfl,rfl,rfl,rfl⟩

-- What a turn does with its result, when the limits allow it.
private def settle (s : State σ μ ε ρ lim) (rt : Runtime.State σ μ lim)
    (out : HostOutput μ ε) (weight : Runtime.Weight out.retryCommands) :
    Result (State σ μ ε ρ lim × Output μ ε) := do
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
  let (rt,previous) := restore rt previous next.isNone
  -- Never compile against the intermediate model of a draining batch.
  -- Even when the rows are unchanged, their messages may have changed. Then only
  -- the snapshot and the keyboard route get them, and the shim is asked for nothing.
  let (rt,menu,requests) ← match s.services.menu with
    | some build => do
      if !out.published then pure (rt,s.menu,[]) else
        let table := build rt.model
        let (menu,packet) ← s.menu.update table s.services.title
        let routing := table.install rt.cfg.host.routing
        pure ({rt with cfg.host.routing := routing},menu,
          (packet.map fun bytes => Service.Request.menu ⟨bytes,menu.revision,menu.groups⟩).toList)
    | none => pure (rt,s.menu,[])
  let (ax,accessibility) ← if !s.services.accessibility then pure (s.ax,none)
    else if rt.closed || rt.closing || out.withdrawn then do
      if s.runtime.closed || s.runtime.closing then pure (s.ax,none) else
        let (ax,bytes) ← s.ax.clear
        pure (ax,some (Ax.Publication.mk ax.revision #[] bytes))
    else if out.published then do
      let (ax,publication) ← s.ax.prepare rt
      pure (ax,some publication)
    else pure (s.ax,none)
  let state := {s with
    runtime := rt,commands := out.retryCommands,weight,next,pending,finished,previous,
    menu,requests,ax,accessibility,damage}
  let idle := !more && !finished
  let external := {out with present,retryCommands := [],retry := [],wakeAt := none,exit := none}
  return (state,{
    outputs := #[external],uploaded := present.size,more,exit := out.exit
    readLimit := if idle then Service.inputLimit lim s.services.accessibility else 0
    wakeAt := if idle then out.wakeAt.map (s.epoch + ·) else none})

-- Every turn of the program comes through here. One that asks for more than the limits allow is an error
-- before anything of it is kept or carried out. The last output is not refused, because the end must not fail for a
-- limit. The turns after the connection or the window is gone are checked like all others: answers to effects can
-- still come then, and a program could answer each with more commands.
private def commit (s : State σ μ ε ρ lim) (rt : Runtime.State σ μ lim)
    (out : HostOutput μ ε) (weight : Runtime.Weight out.retryCommands := .count _) :
    Result (State σ μ ε ρ lim × Output μ ε) := do
  if out.exit.isNone then Runtime.allow rt out weight
  settle s rt out weight

private theorem commit_split {s : State σ μ ε ρ lim} {rt : Runtime.State σ μ lim} {out : HostOutput μ ε}
    {w : Runtime.Weight out.retryCommands} {r : State σ μ ε ρ lim × Output μ ε}
    (h : commit s rt out w = .ok r) :
    (out.exit = none → Runtime.allow rt out w = .ok ()) ∧ settle s rt out w = .ok r := by
  simp only [commit,bind,Except.bind] at h
  split at h
  · split at h
    · contradiction
    · exact ⟨fun _ => by assumption,h⟩
  · rename_i free
    exact ⟨fun last => absurd (by rw [last]; rfl) free,h⟩

-- One turn of the program with this input. Here the load of what waits is counted anew.
private def turn (s : State σ μ ε ρ lim) (e : HostInput μ ρ) : Result (State σ μ ε ρ lim × Output μ ε) :=
  let r := s.advance s.runtime e s.commands
  commit s r.1 r.2

-- What runs: the load is carried on.
private def turnFast (s : State σ μ ε ρ lim) (e : HostInput μ ρ) : Result (State σ μ ε ρ lim × Output μ ε) :=
  let r := s.advance s.runtime e s.commands
  commit s r.1 r.2 (s.weight.next (s.balanced s.runtime e s.commands))

@[csimp] private theorem turn_fast : @turn = @turnFast := by
  funext _ _ _ _ _ s e
  exact congrArg (fun w => commit s _ _ w) (Subsingleton.elim _ _)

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
    advance := fun s e cmds => Runtime.stepWith mode p s e cmds
    balanced := fun s e cmds => Runtime.step_balanced mode p s e cmds} rt out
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
      let q ← Ax.Request.decode lim b
      -- Frames may have been drawn since the action, so its tree may be an older one.
      match s.ax.late s.runtime b with
      | .ok (some (.message pending)) => return (s,.retry [pending])
      | .ok (some (.focus id)) => return ({s with runtime.focus := some id,runtime.dirty := true},.pump)
      | .ok none => return ({s with refused := [.notFound "view of an accessibility action"]},.pump)
      | .error e =>
        if q.revision < s.ax.revision then return ({s with refused := [e]},.pump) else throw e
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
      -- At most two events, one for each budget, as for a key and its text.
      | .magnify report => match report.events lim with
        | [] => return (s,.pump)
        | e :: rest => return ({s with pending := rest},.native e)
      | .appearance a =>
        if !s.services.appearance then throw (.protocol "AppKit" "unsolicited appearance")
        else return (s,.appearance a)
      | .menu revision tag (cause := cause) =>
        if s.services.menu.isNone then
          return ({s with refused := [.protocol "AppKit" "unsolicited selection"]},.pump)
        -- The ledger and the time are those that a key would get at this place.
        let host := s.runtime.host
        let ledger := host.route.activation.tick lim host.clock.now
        -- Frames may have been drawn since the choice, so its menu may be an older one.
        let some (activation,msg) := s.menu.late ledger revision tag cause
          | return ({s with refused := [.notFound "row of a menu choice"]},.pump)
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
    let stamp := Event.stamp? b
    -- A release that comes too long after its press ends the hold of a protected view with a cancellation.
    let long := Runtime.Native.outlasts s.runtime s.arrivals.2 stamp e
    return ({s with
      pending := rest
      runtime := Runtime.Native.spend long s.runtime
      arrivals := Runtime.Native.hear s.runtime stamp [e] s.arrivals},
      .native e)
  | .native (.window .closed) | .native (.window .disconnected) => return ({s with gone := true},input)
  | .native _ | .scale _ | .retry _ =>
    throw (.invalidArgument "AppKit requires validated native records")
  | .clock time => return (s,.clock (time - s.epoch))
  | _ => return (s,input)

/-- The same window, in which the rest on a secure action starts anew. For an input that stands for several, whose
places nobody looked at (H-8). -/
def State.interrupted (s : State σ μ ε ρ lim) : State σ μ ε ρ lim :=
  {s with runtime := Runtime.Latency.interrupt s.runtime}

/-- One bounded input turn. All native input except explicit teardown goes
through the event decoder. A retained command suffix is retried on every
runtime step without busy polling a blocked job queue. -/
def step (state : State σ μ ε ρ lim) (input : HostInput μ ρ) :
    Result (State σ μ ε ρ lim × Output μ ε) := do
  let (s,e) ← accept {state with refused := []} input
  turn s e

/-- Whether everything of the input before is done, so that a new one may come. -/
def State.drained (s : State σ μ ε ρ lim) : Bool := !s.finished && s.next.isNone && s.pending.isEmpty

/-- Tell the program that its window is in full screen, or that it is not, as the next input. -/
def State.tell (s : State σ μ ε ρ lim) (on : Bool) : Result (State σ μ ε ρ lim × Output μ ε) :=
  turn {s with refused := []} (s.runtime.fullScreenInput on)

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
  turn {s with refused := []} (.native e)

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
  have silent : ∀ a, Runtime.Native.hear s.runtime (Event.stamp? b) [.key k] a = a := by
    intro a
    cases Event.stamp? b <;> rfl
  have same : Runtime.Native.spend (Runtime.Native.outlasts s.runtime s.arrivals.2 (Event.stamp? b) (.key k)) s.runtime =
    s.runtime := rfl
  obtain ⟨raw,scale,label,editor⟩ := e
  cases key
  simp only at alone
  simp [step,accept,ready.1.1,ready.1.2,ready.2,read,action,State.give,alone,fits,silent,same,bind,Except.bind,pure,
    Except.pure]

/-- Events of a record that wait for a budget each, after the first one was given: the text of a key, or the
end of a pinch. -/
def State.left (s : State σ μ ε ρ lim) : List RawEvent := s.pending

/-- The same window with these events waiting. -/
def State.leave (s : State σ μ ε ρ lim) (events : List RawEvent) : State σ μ ε ρ lim :=
  {s with pending := events}

/-- Whether the next turn is for the events that wait: the runtime has nothing to go on with. -/
def State.free (s : State σ μ ε ρ lim) : Bool := !s.finished && s.next.isNone

/-- When everything before it is done, the first event of a pinch record is the next input of the program, and
the rest waits. A record that stands for no event gives the program a turn and nothing else. -/
theorem step_magnify (s : State σ μ ε ρ lim) (b : ByteArray) (r : Magnify.Report) (ready : s.drained = true)
    (read : Service.decode lim b = .ok (.magnify r)) (action : Service.isAction b = false) :
    step s (.display b) = match r.events lim with
      | [] => step s .pump
      | e :: rest => (s.leave rest).give e := by
  simp only [State.drained,Bool.and_eq_true,Bool.not_eq_true',Option.isNone_iff_eq_none,
    List.isEmpty_iff] at ready
  cases events : r.events lim <;>
    simp [step,accept,ready.1.1,ready.1.2,ready.2,read,action,State.give,State.leave,events,bind,Except.bind,
      pure,Except.pure]

/-- Each event that waits is the input of one more turn, in order. -/
theorem step_left (s : State σ μ ε ρ lim) (e : RawEvent) (rest : List RawEvent) (free : s.free = true)
    (left : s.left = e :: rest) : step s .pump = (s.leave rest).give e := by
  simp only [State.left] at left
  simp only [State.free,Bool.and_eq_true,Bool.not_eq_true',Option.isNone_iff_eq_none] at free
  simp [step,accept,free.1,free.2,left,State.give,State.leave,bind,Except.bind,pure,Except.pure]

/-- Deliver one validated completion after continuations have drained.
A reply is an ordinary message, never an activation or raw event. -/
def State.deliver (s : State σ μ ε ρ lim) (msg : μ) :
    Result (State σ μ ε ρ lim × Output μ ε) := do
  if s.next.isSome || !s.pending.isEmpty || s.runtime.closed || s.runtime.closing then
    throw (.protocol "AppKit" "unexpected transfer delivery")
  let offered := Host.enqueue s.runtime.host [msg]
  unless offered.retry.isEmpty do throw (.protocol "AppKit" "undrained transfer queue")
  step {s with runtime.host := offered.state} .pump

/-- Give the text of the clipboard to the router, for the text field that asked with this ticket, when no
other work of the runtime waits. It is the next input of this window, and no message is queued. -/
def State.paste (s : State σ μ ε ρ lim) (ticket : Nat) (text : String) :
    Result (State σ μ ε ρ lim × Output μ ε) :=
  if s.drained then
    turn {s with refused := []} (.pasted ticket text)
  else .error (.protocol "AppKit" "unexpected paste into a text field")

/-! ## What a turn says about the shape of the pointer -/

/-- Every turn of the program reports a changed shape. This holds from the start on. -/
def State.Tells (s : State σ μ ε ρ lim) : Prop :=
  ∀ rt e cmds, Pointer.Follows rt (s.advance rt e cmds).1 (s.advance rt e cmds).2.pointer

/-- The result of a turn that began with this runtime: one output, with the report. -/
def Told (old : Runtime.State σ μ lim) (r : State σ μ ε ρ lim × Output μ ε) : Prop :=
  r.1.Tells ∧ ∀ out, r.2.outputs = #[out] → Pointer.Follows old r.1.runtime out.pointer

private theorem follows_as {old old' new new' : Runtime.State σ μ lim} {report : Option PointerShape}
    (f : Pointer.Follows old new report) (closed : old'.closed = old.closed)
    (pointed : old'.pointed = old.pointed) (held : old'.host.route.Anchored → old.host.route.Anchored)
    (closed' : new'.closed = new.closed) (pointed' : new'.pointed = new.pointed)
    (host' : new'.host = new.host) : Pointer.Follows old' new' report where
  over h := closed' ▸ f.over (closed ▸ h)
  kept := by rw [closed',pointed',pointed]; exact f.kept
  anchored h := host' ▸ f.anchored (held h)
  plain h k := by
    rw [host'] at h
    unfold Pointer.Plain at k
    rw [host'] at k
    exact f.plain h k

/-- The last output has not been made. A program whose window is gone still runs, until its last effects are out.
After the last output every step is an error. -/
def State.running (s : State σ μ ε ρ lim) : Bool := !s.finished

/-- After the last output a step is an error. -/
theorem step_ended {s : State σ μ ε ρ lim} {i : HostInput μ ρ} (ended : s.running = false) :
    ∃ e, step s i = .error e := by
  have over : s.finished = true := by simpa [State.running] using ended
  exact ⟨_,by simp only [step,accept,over,↓reduceIte,bind,Except.bind,throw,throwThe,MonadExceptOf.throw]; rfl⟩

/-- The actual end of a turn with this result of the runtime, also when it fails. -/
def Turned (s : State σ μ ε ρ lim) (rt : Runtime.State σ μ lim) (out : HostOutput μ ε)
    (result : Result (State σ μ ε ρ lim × Output μ ε)) : Prop := commit s rt out = result

/-- What a turn does with its result when no limit is in the way. -/
def Settled (s : State σ μ ε ρ lim) (rt : Runtime.State σ μ lim) (out : HostOutput μ ε)
    (result : Result (State σ μ ε ρ lim × Output μ ε)) : Prop := settle s rt out (.count _) = result

/-- The check of the limits comes first in every turn. It is left out for the last output and after the window
is gone. A turn over a limit is an error with nothing kept. Any other turn is what it would be without the
check. -/
theorem turn_checked (s : State σ μ ε ρ lim) (rt : Runtime.State σ μ lim) (out : HostOutput μ ε)
    (result : Result (State σ μ ε ρ lim × Output μ ε)) :
    Turned s rt out result ↔
      if out.exit = none then
        (∃ why, Runtime.allow rt out = .error why ∧ result = .error why) ∨
          Runtime.allow rt out = .ok () ∧ Settled s rt out result
      else Settled s rt out result := by
  unfold Turned Settled
  simp only [commit,bind,Except.bind]
  cases last : out.exit <;> simp
  cases Runtime.allow rt out <;> simp [eq_comm]

set_option maxHeartbeats 1000000 in
private theorem commit_told (s : State σ μ ε ρ lim) (old rt : Runtime.State σ μ lim)
    (out : HostOutput μ ε) (r : State σ μ ε ρ lim × Output μ ε) (h : commit s rt out = .ok r)
    (tells : s.Tells) (f : Pointer.Follows old rt out.pointer) : Told old r := by
  replace h := (commit_split h).2
  cases shown : out.published <;> cases menu : s.services.menu <;> cases reader : s.services.accessibility <;>
    simp only [settle,shown,menu,reader,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw,
      Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte] at h
  all_goals repeat' split at h
  all_goals first
    | contradiction
    | (cases h
       refine ⟨tells,fun o one => ?_⟩
       cases one
       obtain ⟨closed,pointed,host,_⟩ := restore_same rt _ _
       exact follows_as f rfl rfl id closed pointed host)

private theorem choose_told (s s' : State σ μ ε ρ lim) (msg : μ) (e : HostInput μ ρ)
    (h : choose s msg = .ok (s',e)) :
    s'.advance = s.advance ∧ s'.runtime.closed = s.runtime.closed ∧ s'.runtime.pointed = s.runtime.pointed ∧
      (s.runtime.host.route.Anchored → s'.runtime.host.route.Anchored) := by
  simp only [choose,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h; exact ⟨rfl,rfl,rfl,id⟩)

set_option maxHeartbeats 2000000 in
private theorem accept_told (s s' : State σ μ ε ρ lim) (input e : HostInput μ ρ)
    (h : accept s input = .ok (s',e)) :
    s'.advance = s.advance ∧ s'.runtime.closed = s.runtime.closed ∧ s'.runtime.pointed = s.runtime.pointed ∧
      (s.runtime.host.route.Anchored → s'.runtime.host.route.Anchored) := by
  simp only [accept,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h; exact ⟨rfl,rfl,rfl,id⟩)
    | (have c := choose_told _ _ _ _ h; exact c)
    | (cases h
       exact ⟨rfl,rfl,rfl,fun held x is =>
         have ⟨⟨_,here,_,same⟩,_⟩ := Grab.spend_held is
         have ⟨root,shown,path⟩ := held _ here
         ⟨root,shown,same ▸ path⟩⟩)

/-- One turn reports the shape. -/
theorem step_told (s : State σ μ ε ρ lim) (input : HostInput μ ρ) (r : State σ μ ε ρ lim × Output μ ε)
    (h : step s input = .ok r) (tells : s.Tells) : Told s.runtime r := by
  simp only [step,bind,Except.bind] at h
  split at h
  · contradiction
  · rename_i x a
    obtain ⟨s',e⟩ := x
    obtain ⟨same,closed,pointed,held⟩ := accept_told _ s' input e a
    have t : s'.Tells := by unfold State.Tells; rw [same]; exact tells
    exact commit_told s' s.runtime _ _ r h t
      (follows_as (t s'.runtime e s'.commands) closed.symm pointed.symm held rfl rfl rfl)

/-- So does a turn after the rest on a secure action was interrupted, also as seen from before. -/
theorem State.interrupted_told (s : State σ μ ε ρ lim) (input : HostInput μ ρ)
    (r : State σ μ ε ρ lim × Output μ ε) (h : step s.interrupted input = .ok r) (tells : s.Tells) :
    Told s.runtime r :=
  have t := step_told s.interrupted input r h tells
  ⟨t.1,fun o one => follows_as (t.2 o one) rfl rfl id rfl rfl rfl⟩

/-- So does the turn for a report about full screen. -/
theorem State.tell_told (s : State σ μ ε ρ lim) (on : Bool) (r : State σ μ ε ρ lim × Output μ ε)
    (h : s.tell on = .ok r) (tells : s.Tells) : Told s.runtime r :=
  commit_told _ s.runtime _ _ r h tells (tells ..)

/-- So does the turn for one event. -/
theorem State.give_told (s : State σ μ ε ρ lim) (e : RawEvent) (r : State σ μ ε ρ lim × Output μ ε)
    (h : s.give e = .ok r) (tells : s.Tells) : Told s.runtime r :=
  commit_told _ s.runtime _ _ r h tells (tells ..)

/-- So does the turn for a text of an input method. -/
theorem State.write_told (s : State σ μ ε ρ lim) (text : TextEvent) (r : State σ μ ε ρ lim × Output μ ε)
    (h : s.write text = .ok r) (tells : s.Tells) : Told s.runtime r := by
  unfold State.write at h
  split at h
  · exact s.give_told _ r h tells
  · contradiction

/-- So does the turn for a paste into a text field. -/
theorem State.paste_told (s : State σ μ ε ρ lim) (ticket : Nat) (text : String)
    (r : State σ μ ε ρ lim × Output μ ε) (h : s.paste ticket text = .ok r) (tells : s.Tells) :
    Told s.runtime r := by
  unfold State.paste at h
  split at h
  · exact commit_told _ s.runtime _ _ r h tells (tells ..)
  · contradiction

/-- So does the turn for a message, such as the answer of a panel. -/
theorem State.deliver_told (s : State σ μ ε ρ lim) (msg : μ) (r : State σ μ ε ρ lim × Output μ ε)
    (h : s.deliver msg = .ok r) (tells : s.Tells) : Told s.runtime r := by
  simp only [State.deliver,bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (have t := step_told _ _ r h tells
       exact ⟨t.1,fun o one => follows_as (t.2 o one) rfl rfl id rfl rfl rfl⟩)

/-- And so does the start, for a host that shows the arrow. -/
theorem start_told (p : Program σ μ ε ρ) (cfg : Config μ lim) (geometry : ByteArray)
    (mode : Runtime.Mode μ) (now : Instant) (services : Service.Config σ μ)
    (r : State σ μ ε ρ lim × Output μ ε) (h : start p cfg geometry mode now services = .ok r) :
    r.1.Tells ∧ ∀ out, r.2.outputs = #[out] → r.1.runtime.host.route.Anchored ∧
      (r.1.runtime.closed = true ∨ r.1.runtime.pointed = out.pointer.getD .arrow) ∧
      (Pointer.Plain r.1.runtime → out.pointer.getD .arrow = .arrow) := by
  simp only [start,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (rename_i x done _
       have t := commit_told _ _ _ _ x done (fun rt e cmds => Pointer.stepWith_follows mode p rt e cmds)
         (Pointer.stepWith_follows mode p _ .pump _)
       cases h
       refine ⟨t.1,fun out one => ?_⟩
       have f := t.2 out one
       have held := f.anchored fun _ held => by cases held
       exact ⟨held,f.kept,f.plain held⟩)

/-! ## Choices in the system menu -/

/-- The menu that the shim shows, with the messages of the model of now and the older menus that are
remembered. -/
def State.installed (s : State σ μ ε ρ lim) : Menu.Snapshot μ lim := s.menu

/-- The same window with this state of the message queue and the ledger. -/
def State.hosted (s : State σ μ ε ρ lim) (host : Host.State μ lim) : State σ μ ε ρ lim :=
  {s with runtime.host := host}

/-- The same window with these reasons in `refused`. -/
def State.refusing (s : State σ μ ε ρ lim) (reasons : List Error) : State σ μ ε ρ lim :=
  {s with refused := reasons}

set_option maxHeartbeats 2000000 in
private theorem settle_refused (s : State σ μ ε ρ lim) (rt : Runtime.State σ μ lim) (out : HostOutput μ ε)
    (w : Runtime.Weight out.retryCommands) (reasons : List Error) : settle (s.refusing reasons) rt out w =
      (settle (s.refusing []) rt out w).map fun r => (r.1.refusing reasons,r.2) := by
  cases shown : out.published <;> cases menu : s.services.menu <;> cases reader : s.services.accessibility <;>
    simp only [settle,State.refusing,shown,menu,reader,bind,Except.bind,pure,Except.pure,throw,throwThe,
      MonadExceptOf.throw,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte]
  all_goals repeat' split
  all_goals rfl

private theorem commit_refused (s : State σ μ ε ρ lim) (rt : Runtime.State σ μ lim) (out : HostOutput μ ε)
    (reasons : List Error) : commit (s.refusing reasons) rt out =
      (commit (s.refusing []) rt out).map fun r => (r.1.refusing reasons,r.2) := by
  simp only [commit,bind,Except.bind]
  repeat' split
  all_goals first | contradiction | rfl | exact settle_refused .. | simp_all [State.refusing]

private theorem step_pump (s : State σ μ ε ρ lim) (ready : s.drained = true) :
    step s .pump =
      let r := s.advance s.runtime .pump s.commands
      commit (s.refusing []) r.1 r.2 := by
  have run : step s .pump = (accept (s.refusing []) .pump).bind fun r =>
      let t := r.1.advance r.1.runtime r.2 r.1.commands
      commit r.1 t.1 t.2 := rfl
  have taken : accept (s.refusing []) .pump = .ok (s.refusing [],.pump) := by
    have ready : (s.refusing []).drained = true := ready
    generalize s.refusing [] = s at ready
    simp only [State.drained,Bool.and_eq_true,Bool.not_eq_true',Option.isNone_iff_eq_none,
      List.isEmpty_iff] at ready
    simp [accept,ready.1.1,ready.1.2,ready.2,pure,Except.pure]
  rw [run,taken]
  rfl

/-- A turn without a new input refuses nothing. -/
theorem step_pump_refused (s : State σ μ ε ρ lim) (ready : s.drained = true)
    (r : State σ μ ε ρ lim × Output μ ε) (h : step s .pump = .ok r) : r.1.refused = [] := by
  rw [step_pump s ready] at h
  dsimp only at h
  rw [commit_refused] at h
  generalize commit (s.refusing []) _ _ = x at h
  cases x with
  | error _ => exact nomatch h
  | ok x => cases h; rfl

/-- The accessibility tree that was published last, with its revision and its handles. -/
def State.tree (s : State σ μ ε ρ lim) : Ax.Snapshot lim := s.ax

/-- Carry out an action of the accessibility tree, and nothing else. A message is given to the program with
the lifetime of its view and its animation, as `HostInput.retry`. A request for the focus is a turn of the
window in which this view shall have it. -/
def State.act (s : State σ μ ε ρ lim) : Ax.Delivery μ → Result (State σ μ ε ρ lim × Output μ ε)
  | .message pending =>
    turn (s.refusing []) (.retry [pending])
  | .focus id => step {s with runtime.focus := some id,runtime.dirty := true} .pump

/-- Carrying out an action refuses nothing. -/
theorem State.act_refused (s : State σ μ ε ρ lim) (d : Ax.Delivery μ) (ready : s.drained = true)
    (r : State σ μ ε ρ lim × Output μ ε) (h : s.act d = .ok r) : r.1.refused = [] := by
  cases d with
  | focus id => exact step_pump_refused _ (by exact ready) r h
  | message pending =>
    simp only [State.act,turn] at h
    rw [commit_refused] at h
    generalize commit (s.refusing []) _ _ = x at h
    cases x with
    | error _ => exact nomatch h
    | ok x => cases h; rfl

/-- A record of an action, when everything before it is done, by what `Ax.Snapshot.late` says to it. What it
finds is carried out. Otherwise an action of an older tree is refused with its reason and the program gets a
turn as it is, and an action of the tree of now is an error. -/
theorem step_action (s : State σ μ ε ρ lim) (b : ByteArray) (q : Ax.Request) (ready : s.drained = true)
    (reader : s.services.accessibility = true) (action : Service.isAction b = true)
    (read : Ax.Request.decode lim b = .ok q) :
    step s (.display b) = match s.tree.late s.runtime b with
      | .ok (some d) => s.act d
      | .ok none =>
        (step s .pump).map fun r => (r.1.refusing [.notFound "view of an accessibility action"],r.2)
      | .error e =>
        if q.revision < s.tree.revision then (step s .pump).map fun r => (r.1.refusing [e],r.2)
        else .error e := by
  have run : step s (.display b) = (accept (ρ := ρ) (s.refusing []) (.display b)).bind fun r =>
      let t := r.1.advance r.1.runtime r.2 r.1.commands
      commit r.1 t.1 t.2 := rfl
  have taken : accept (ρ := ρ) (s.refusing []) (.display b) = match s.tree.late s.runtime b with
      | .ok (some (.message pending)) => .ok (s.refusing [],.retry [pending])
      | .ok (some (.focus id)) =>
        .ok (({s with runtime.focus := some id,runtime.dirty := true} : State σ μ ε ρ lim).refusing [],.pump)
      | .ok none => .ok (s.refusing [.notFound "view of an accessibility action"],.pump)
      | .error e =>
        if q.revision < s.tree.revision then .ok (s.refusing [e],.pump) else .error e := by
    cases s
    simp only [State.drained,Bool.and_eq_true,Bool.not_eq_true',Option.isNone_iff_eq_none,
      List.isEmpty_iff] at ready
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := ready
    dsimp only at reader
    simp only [accept,State.refusing,State.tree,read,action,reader,bind,Except.bind,pure,Except.pure,
      Option.isSome_none,List.isEmpty_nil,Bool.not_true,Bool.or_self,Bool.false_eq_true,↓reduceIte]
    repeat' split
    all_goals first | rfl | simp_all [throw,throwThe,MonadExceptOf.throw]
  rw [run,taken,step_pump s ready]
  cases s.tree.late s.runtime b with
  | error e =>
    dsimp only
    split
    · exact commit_refused s _ _ _
    · rfl
  | ok found =>
    cases found with
    | none => exact commit_refused s _ _ _
    | some d =>
      cases d with
      | message pending => rfl
      | focus id => exact (step_pump _ (by exact ready)).symm

/-- A record of an action that cannot be read is an error, whatever tree it names. -/
theorem step_action_malformed (s : State σ μ ε ρ lim) (b : ByteArray) (e : Error) (ready : s.drained = true)
    (reader : s.services.accessibility = true) (action : Service.isAction b = true)
    (read : Ax.Request.decode lim b = .error e) : step s (.display b) = .error e := by
  simp only [State.drained,Bool.and_eq_true,Bool.not_eq_true',Option.isNone_iff_eq_none,
    List.isEmpty_iff] at ready
  simp [step,accept,ready.1.1,ready.1.2,ready.2,reader,read,action,bind,Except.bind]

private theorem accept_menu (s : State σ μ ε ρ lim) (b : ByteArray) (revision : UInt64) (tag : UInt32)
    (cause : Activation.Cause) (ready : s.drained = true) (has : s.services.menu.isSome = true)
    (read : Service.decode lim b = .ok (.menu revision tag (cause := cause)))
    (action : Service.isAction b = false) {found : Option (Activation.State × μ)}
    (late : s.menu.late (s.runtime.host.route.activation.tick lim s.runtime.host.clock.now) revision tag cause =
      found) :
    accept (ρ := ρ) s (.display b) = match (generalizing := false) found with
      | some (ledger,msg) => choose {s with runtime.host.route.activation := ledger} msg
      | none => .ok (s.refusing [.notFound "row of a menu choice"],.pump) := by
  have has : s.services.menu.isNone = false := by cases h : s.services.menu <;> simp_all
  cases s
  simp only [State.drained,Bool.and_eq_true,Bool.not_eq_true',Option.isNone_iff_eq_none,
    List.isEmpty_iff] at ready
  obtain ⟨⟨rfl,rfl⟩,rfl⟩ := ready
  dsimp only at has late
  simp only [accept,read,action,has,late,bind,Except.bind,pure,Except.pure,Option.isSome_none,
    List.isEmpty_nil,Bool.not_true,Bool.or_self,Bool.false_eq_true,↓reduceIte]
  cases found with
  | none => rfl
  | some out => rfl

/-- A choice, when everything before it is done: the message that `Menu.Snapshot.late` finds is queued with its
ledger and the program gets a turn, or the choice is refused and the program gets a turn as it is. -/
theorem step_menu (s : State σ μ ε ρ lim) (b : ByteArray) (revision : UInt64) (tag : UInt32)
    (cause : Activation.Cause) (ready : s.drained = true) (has : s.services.menu.isSome = true)
    (room : s.runtime.host.queue.items.size < lim.eventQueue)
    (read : Service.decode lim b = .ok (.menu revision tag (cause := cause)))
    (action : Service.isAction b = false) :
    let host := s.runtime.host
    step s (.display b) =
      match s.installed.late (host.route.activation.tick lim host.clock.now) revision tag cause with
      | some (ledger,msg) =>
        step (s.hosted (Host.enqueue {host with route.activation := ledger} [msg]).state) .pump
      | none => (step s .pump).map fun r => (r.1.refusing [.notFound "row of a menu choice"],r.2) := by
  have run : step s (.display b) = (accept (ρ := ρ) (s.refusing []) (.display b)).bind fun r =>
      let t := r.1.advance r.1.runtime r.2 r.1.commands
      commit r.1 t.1 t.2 := rfl
  dsimp only
  cases late : s.installed.late (s.runtime.host.route.activation.tick lim s.runtime.host.clock.now)
      revision tag cause with
  | none =>
    rw [run,accept_menu (s.refusing []) b revision tag cause ready has read action late]
    dsimp only
    rw [step_pump s ready]
    exact commit_refused s _ _ _
  | some out =>
    obtain ⟨ledger,msg⟩ := out
    rw [run,accept_menu (s.refusing []) b revision tag cause ready has read action late]
    dsimp only
    rw [step_pump (s.hosted (Host.enqueue {s.runtime.host with route.activation := ledger} [msg]).state) ready]
    have kept : (Host.enqueue {s.runtime.host with route.activation := ledger} [msg]).retry = [] := by
      simp only [Host.enqueue,Host.offer,List.map_cons,List.map_nil,List.drop_eq_nil_iff,List.length_singleton]
      omega
    have sent : choose (ρ := ρ) {s.refusing [] with runtime.host.route.activation := ledger} msg =
        .ok ((s.hosted (Host.enqueue {s.runtime.host with route.activation := ledger} [msg]).state).refusing [],
          .pump) := by
      simp only [choose,State.refusing,kept,List.isEmpty_nil,Bool.not_true,Bool.false_eq_true,↓reduceIte]
      rfl
    exact congrArg (Except.bind · _) sent

/-! ## Records that are not read, or were not asked for -/

/-- An action of assistive technology for a window without that service is an error, whatever it says. -/
theorem step_action_unsolicited (s : State σ μ ε ρ lim) (b : ByteArray) (ready : s.drained = true)
    (reader : s.services.accessibility = false) (action : Service.isAction b = true) :
    step s (.display b) = .error (.protocol "AppKit" "unsolicited AX action") := by
  simp only [State.drained,Bool.and_eq_true,Bool.not_eq_true',Option.isNone_iff_eq_none,
    List.isEmpty_iff] at ready
  simp [step,accept,ready.1.1,ready.1.2,ready.2,reader,action,bind,Except.bind,throw,throwThe,MonadExceptOf.throw]

private theorem step_accepts (s : State σ μ ε ρ lim) (b : ByteArray)
    {r : Result (State σ μ ε ρ lim × HostInput μ ρ)} (taken : accept (s.refusing []) (.display b) = r) :
    step s (.display b) = r.bind fun r =>
      let t := r.1.advance r.1.runtime r.2 r.1.commands
      commit r.1 t.1 t.2 := by
  subst taken
  rfl

private theorem step_refuses (s : State σ μ ε ρ lim) (b : ByteArray) (e : Error) (ready : s.drained = true)
    (taken : accept (ρ := ρ) (s.refusing []) (.display b) = .ok (s.refusing [e],.pump)) :
    step s (.display b) = (step s .pump).map fun r => (r.1.refusing [e],r.2) := by
  rw [step_accepts s b taken,step_pump s ready]
  exact commit_refused s _ _ _

/-- A record that cannot be read: one that the window can do without is one refusal in an ordinary turn, and any
other is the error of the turn. -/
theorem step_malformed (s : State σ μ ε ρ lim) (b : ByteArray) (e : Error) (ready : s.drained = true)
    (other : Service.isAction b = false) (read : Service.decode lim b = .error e) :
    step s (.display b) = if Service.optional b then
      (step s .pump).map fun r => (r.1.refusing [e],r.2) else .error e := by
  have free := ready
  simp only [State.drained,Bool.and_eq_true,Bool.not_eq_true',Option.isNone_iff_eq_none,
    List.isEmpty_iff] at free
  cases kind : Service.optional b with
  | true =>
    refine step_refuses s b e ready ?_
    simp [accept,State.refusing,free.1.1,free.1.2,free.2,other,read,kind,pure,Except.pure]
  | false =>
    simp [step,accept,free.1.1,free.1.2,free.2,other,read,kind,bind,Except.bind,throw,throwThe,
      MonadExceptOf.throw]

/-- The settings of the system: for a window that asked for them they are its next input, and for any other they
are an error. -/
theorem step_appearance (s : State σ μ ε ρ lim) (b : ByteArray) (a : Appearance) (ready : s.drained = true)
    (other : Service.isAction b = false) (read : Service.decode lim b = .ok (.appearance a)) :
    step s (.display b) = if s.services.appearance then step s (.appearance a)
      else .error (.protocol "AppKit" "unsolicited appearance") := by
  simp only [State.drained,Bool.and_eq_true,Bool.not_eq_true',Option.isNone_iff_eq_none,
    List.isEmpty_iff] at ready
  cases asked : s.services.appearance <;>
    simp [step,accept,ready.1.1,ready.1.2,ready.2,other,read,asked,bind,Except.bind,pure,Except.pure,throw,throwThe,
      MonadExceptOf.throw]

/-- About: its message is queued and the program gets a turn, or, without one, the record is refused. -/
theorem step_about (s : State σ μ ε ρ lim) (b : ByteArray) (ready : s.drained = true)
    (room : s.runtime.host.queue.items.size < lim.eventQueue)
    (other : Service.isAction b = false) (read : Service.decode lim b = .ok .about) :
    step s (.display b) = match s.services.about with
      | some msg => step (s.hosted (Host.enqueue s.runtime.host [msg]).state) .pump
      | none => (step s .pump).map fun r => (r.1.refusing [.protocol "AppKit" "unsolicited About"],r.2) := by
  have free := ready
  simp only [State.drained,Bool.and_eq_true,Bool.not_eq_true',Option.isNone_iff_eq_none,
    List.isEmpty_iff] at free
  cases has : s.services.about with
  | none =>
    refine step_refuses s b _ ready ?_
    simp [accept,State.refusing,free.1.1,free.1.2,free.2,other,read,has,bind,Except.bind,pure,Except.pure]
  | some msg =>
    have kept : (Host.enqueue s.runtime.host [msg]).retry = [] := by
      simp only [Host.enqueue,Host.offer,List.map_cons,List.map_nil,List.drop_eq_nil_iff,List.length_singleton]
      omega
    have taken : accept (ρ := ρ) (s.refusing []) (.display b) =
        .ok ((s.hosted (Host.enqueue s.runtime.host [msg]).state).refusing [],.pump) := by
      simp [accept,choose,State.refusing,State.hosted,free.1.1,free.1.2,free.2,other,read,has,kept,bind,Except.bind,
        pure,Except.pure]
    rw [step_accepts s b taken]
    exact (step_pump (s.hosted (Host.enqueue s.runtime.host [msg]).state) ready).symm

/-- A choice for a window without a menu is refused in an ordinary turn. -/
theorem step_menu_unsolicited (s : State σ μ ε ρ lim) (b : ByteArray) (revision : UInt64) (tag : UInt32)
    (cause : Activation.Cause) (ready : s.drained = true) (none_ : s.services.menu = none)
    (other : Service.isAction b = false) (read : Service.decode lim b = .ok (.menu revision tag (cause := cause))) :
    step s (.display b) =
      (step s .pump).map fun r => (r.1.refusing [.protocol "AppKit" "unsolicited selection"],r.2) := by
  have free := ready
  simp only [State.drained,Bool.and_eq_true,Bool.not_eq_true',Option.isNone_iff_eq_none,
    List.isEmpty_iff] at free
  refine step_refuses s b _ ready ?_
  simp [accept,State.refusing,free.1.1,free.1.2,free.2,other,read,none_,bind,Except.bind,pure,Except.pure]

/-- What a turn did with the menu: a published frame gave its table to `Menu.Snapshot.update`, and the shim is
asked for a menu exactly if that gave a packet. The table is that of the new model. -/
private def Updated (s : State σ μ ε ρ lim) (r : State σ μ ε ρ lim × Output μ ε) : Prop :=
  ∀ build out, s.services.menu = some build → r.2.outputs = #[out] → out.published = true →
    ∃ sent, s.menu.update (build r.1.runtime.model) s.services.title = .ok (r.1.menu,sent) ∧
      (sent = none → r.1.requests = [])

private theorem commit_updated (s : State σ μ ε ρ lim) (rt : Runtime.State σ μ lim) (out : HostOutput μ ε)
    (r : State σ μ ε ρ lim × Output μ ε) (h : commit s rt out = .ok r) : Updated s r := by
  replace h := (commit_split h).2
  intro build o has one shown
  cases published : out.published <;> cases reader : s.services.accessibility <;>
    simp only [settle,published,has,reader,bind,Except.bind,pure,Except.pure,throw,throwThe,
      MonadExceptOf.throw,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte] at h
  all_goals repeat' split at h
  all_goals first
    | contradiction
    | (cases h; cases one; exact absurd shown Bool.false_ne_true)
    | (cases h
       exact ⟨_,‹s.menu.update _ _ = .ok _›,fun quiet => by simp [quiet]⟩)

set_option maxHeartbeats 2000000 in
private theorem accept_menus (s s' : State σ μ ε ρ lim) (input e : HostInput μ ρ)
    (h : accept s input = .ok (s',e)) : s'.menu = s.menu ∧ s'.services = s.services := by
  have chosen : ∀ (t : State σ μ ε ρ lim) (msg : μ), choose t msg = .ok (s',e) →
      s'.menu = t.menu ∧ s'.services = t.services := by
    intro t msg h
    simp only [choose,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at h
    repeat' split at h
    all_goals first
      | contradiction
      | (cases h; exact ⟨rfl,rfl⟩)
  simp only [accept,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h; exact ⟨rfl,rfl⟩)
    | (have c := chosen _ _ h; exact c)

private theorem step_updated (s : State σ μ ε ρ lim) (input : HostInput μ ρ)
    (r : State σ μ ε ρ lim × Output μ ε) (h : step s input = .ok r) : Updated s r := by
  simp only [step,bind,Except.bind] at h
  split at h
  · contradiction
  · rename_i x a
    obtain ⟨s',e⟩ := x
    obtain ⟨menu,services⟩ := accept_menus _ s' input e a
    have u := commit_updated s' _ _ r h
    unfold Updated at u ⊢
    rw [menu,services] at u
    exact u

/-- A turn of the window: `step`, or one of the turns that the loop asks for itself. -/
inductive State.Turn (s : State σ μ ε ρ lim) (r : State σ μ ε ρ lim × Output μ ε) : Prop where
  /-- An input. -/
  | step (input : HostInput μ ρ) (h : Backend.step s input = .ok r)
  /-- An answer, which is a message. -/
  | deliver (msg : μ) (h : s.deliver msg = .ok r)
  /-- A report about full screen. -/
  | tell (on : Bool) (h : s.tell on = .ok r)
  /-- One event. -/
  | give (e : RawEvent) (h : s.give e = .ok r)
  /-- A text of an input method. -/
  | write (text : TextEvent) (h : s.write text = .ok r)
  /-- A paste into a text field. -/
  | paste (ticket : Nat) (text : String) (h : s.paste ticket text = .ok r)

/-- What a turn with a published frame does with the menu: the table of the new model goes to
`Menu.Snapshot.update`, and without a packet from there the shim is not asked for a menu. -/
theorem State.Turn.menu {s : State σ μ ε ρ lim} {r : State σ μ ε ρ lim × Output μ ε} (t : s.Turn r)
    {build : σ → MenuCommands.Table μ} (has : s.services.menu = some build) {out : HostOutput μ ε}
    (one : r.2.outputs = #[out]) (shown : out.published = true) :
    ∃ sent, s.installed.update (build r.1.runtime.model) s.services.title = .ok (r.1.installed,sent) ∧
      (sent = none → r.1.requests = []) := by
  suffices Updated s r from this build out has one shown
  cases t with
  | step input h => exact step_updated s input r h
  | deliver msg h =>
    simp only [State.deliver,bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at h
    repeat' split at h
    all_goals first
      | contradiction
      | (have u := step_updated _ _ r h; exact u)
  | tell on h => exact commit_updated (s.refusing []) _ _ r h
  | give e h => exact commit_updated (s.refusing []) _ _ r h
  | write text h =>
    unfold State.write at h
    split at h
    · exact commit_updated (s.refusing []) _ _ r h
    · contradiction
  | paste ticket text h =>
    unfold State.paste at h
    split at h
    · exact commit_updated (s.refusing []) _ _ r h
    · contradiction

private theorem commit_empty (s : State σ μ ε ρ lim) (rt : Runtime.State σ μ lim) (out : HostOutput μ ε)
    (r : State σ μ ε ρ lim × Output μ ε) (h : commit s rt out = .ok r) (ready : r.1.drained = true) :
    r.1.runtime.host.queue.items = #[] := by
  replace h := (commit_split h).2
  have facts : r.1.next = Runtime.continuation rt out ∧ r.1.runtime.host.queue = rt.host.queue := by
    cases shown : out.published <;> cases menu : s.services.menu <;> cases reader : s.services.accessibility <;>
      simp only [settle,shown,menu,reader,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw,
        Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte] at h
    all_goals repeat' split at h
    all_goals first
      | contradiction
      | (cases h; exact ⟨rfl,congrArg Host.State.queue (restore_same rt _ _).2.2.1⟩)
  simp only [State.drained,Bool.and_eq_true,Option.isNone_iff_eq_none] at ready
  have none_ := facts.1.symm.trans ready.1.2
  rw [facts.2]
  unfold Runtime.continuation at none_
  split at none_
  · exact nomatch none_
  · split at none_
    · exact nomatch none_
    · simp_all

/-- When everything before the next input is done, no message waits in the queue. -/
theorem State.Turn.empty {s : State σ μ ε ρ lim} {r : State σ μ ε ρ lim × Output μ ε} (t : s.Turn r)
    (ready : r.1.drained = true) : r.1.runtime.host.queue.items = #[] := by
  have stepped : ∀ (s : State σ μ ε ρ lim) input, Backend.step s input = .ok r →
      r.1.runtime.host.queue.items = #[] := by
    intro s input h
    simp only [Backend.step,bind,Except.bind] at h
    split at h
    · contradiction
    · exact commit_empty _ _ _ r h ready
  cases t with
  | step input h => exact stepped s input h
  | deliver msg h =>
    simp only [State.deliver,bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at h
    repeat' split at h
    all_goals first
      | contradiction
      | exact stepped _ _ h
  | tell on h => exact commit_empty (s.refusing []) _ _ r h ready
  | give e h => exact commit_empty (s.refusing []) _ _ r h ready
  | write text h =>
    unfold State.write at h
    split at h
    · exact commit_empty (s.refusing []) _ _ r h ready
    · contradiction
  | paste ticket text h =>
    unfold State.paste at h
    split at h
    · exact commit_empty (s.refusing []) _ _ r h ready
    · contradiction

/-- So it is after the start, which needs a place in the queue. -/
theorem start_empty (p : Program σ μ ε ρ) (cfg : Config μ lim) (geometry : ByteArray)
    (mode : Runtime.Mode μ) (now : Instant) (services : Service.Config σ μ)
    (r : State σ μ ε ρ lim × Output μ ε) (h : start p cfg geometry mode now services = .ok r) :
    0 < lim.eventQueue ∧ (r.1.drained = true → r.1.runtime.host.queue.items = #[]) := by
  constructor
  · refine Nat.pos_of_ne_zero fun z => ?_
    simp [start,z,bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at h
  simp only [start,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (rename_i x done _
       cases h
       exact fun ready => commit_empty _ _ _ x done ready)

/-- The same transition for scripts and the native driver. -/
def interface : Interface (State σ μ ε ρ lim) μ ε ρ := ⟨step⟩

/-! ## Single-window admission history

Admission can enqueue a message, stage a geometry transaction or change
focus before the next budget. Only a delivered menu row can affect the
activation ledger here. Ordinary input runs through the validator later.
-/

variable {s t : State σ μ ε ρ lim} {input e : HostInput μ ρ}

/-- The actual first operation of step, with old refusals cleared. -/
def admission (s : State σ μ ε ρ lim) (input : HostInput μ ρ) :
    Result (State σ μ ε ρ lim × HostInput μ ρ) :=
  accept (s.refusing []) input

abbrev Admitted (s : State σ μ ε ρ lim) (input : HostInput μ ρ)
    (t : State σ μ ε ρ lim) (e : HostInput μ ρ) : Prop := admission s input = .ok (t,e)

/-- The time that an input has beside its event. -/
def stamp : HostInput μ ρ → Option UInt32
  | .display b => Event.stamp? b
  | _ => none

/-- What the display says with an input, of which `e` comes to the runtime. -/
def said (input e : HostInput μ ρ) : List RawEvent :=
  SecureAction.dated (stamp input) (Runtime.Native.Feed.input e).raw

/-- The input is a press that its stamp shows to be made before the rest on a secure action was over. The loop
asks this before it gives the input to the window, and then starts the rest anew (H-8). -/
def State.late (s : State σ μ ε ρ lim) (input : HostInput μ ρ) : Bool :=
  (stamp input).isSome && match admission s input with
    | .ok (_,e) => Runtime.Native.late s.runtime s.arrivals.1 (said input e)
    | .error _ => false

theorem admission_error {err : Error} (failure : admission s input = .error err) :
    step s input = .error err := by
  unfold admission State.refusing at failure
  simp only [step,failure,bind,Except.bind]

/-- Callback and producer state carried through every accepted record. -/
def State.bound (s : State σ μ ε ρ lim) (p : Program σ μ ε ρ) (mode : Runtime.Mode μ) : Prop :=
  s.advance = fun rt i cmds => Runtime.stepWith mode p rt i cmds

def State.deferred (s : State σ μ ε ρ lim) := s.commands

def State.continuation (s : State σ μ ε ρ lim) := s.next

/-- The messages that found no room in the queue. The next turn brings them back. -/
def State.leftover (s : State σ μ ε ρ lim) : List (Host.Pending μ) := HostInput.leftover s.next

private def State.producer (s : State σ μ ε ρ lim) :=
  (s.advance,s.commands,s.next,s.runtime.host.clock,s.runtime.host.route.stream,s.runtime.model,s.epoch)

private theorem choose_producer {msg : μ} (h : choose s msg = .ok (t,e)) :
    t.producer = s.producer ∧ t.runtime.host.route.activation = s.runtime.host.route.activation := by
  simp only [choose,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first | contradiction | (cases h; exact ⟨rfl,rfl⟩)

set_option maxHeartbeats 2000000 in
private theorem accept_producer (h : accept s input = .ok (t,e)) : t.producer = s.producer := by
  simp only [accept,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h; rfl)
    | exact (choose_producer h).1

theorem Admitted.keeps (h : Admitted s input t e) :
    (∀ p mode, s.bound p mode → t.bound p mode) ∧ t.deferred = s.deferred ∧
    t.continuation = s.continuation ∧ t.runtime.host.clock = s.runtime.host.clock ∧
    t.runtime.host.route.stream = s.runtime.host.route.stream ∧ t.runtime.model = s.runtime.model := by
  have eq : t.producer = s.producer := accept_producer (s := s.refusing []) h
  simp only [State.producer,Prod.mk.injEq] at eq
  exact ⟨fun _ _ b => eq.1.trans b,eq.2.1,eq.2.2.1,eq.2.2.2.1,eq.2.2.2.2.1,eq.2.2.2.2.2.1⟩

/-- An already scheduled continuation takes precedence over leftover
decoded events. Neither permits selection of fresh bytes. -/
theorem Admitted.resume {next : HostInput μ ρ} (h : Admitted s input t e)
    (waiting : s.continuation = some next) :
    input = .pump ∧ t = s.refusing [] ∧ e = next := by
  change s.next = some next at waiting
  simp only [Admitted,admission,State.refusing,accept,waiting,Option.isSome_some,
    Bool.true_or,↓reduceIte,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first | contradiction | (cases h; exact ⟨rfl,by simp only [State.refusing,waiting],rfl⟩)

theorem Admitted.queued {event : RawEvent} {rest : List RawEvent} (h : Admitted s input t e)
    (idle : s.continuation = none) (left : s.left = event :: rest) :
    input = .pump ∧ t = (s.refusing []).leave rest ∧ e = .native event := by
  change s.next = none at idle
  change s.pending = event :: rest at left
  simp only [Admitted,admission,State.refusing,accept,idle,left,Option.isSome_none,List.isEmpty_cons,
    Bool.not_false,Bool.false_or,↓reduceIte,bind,Except.bind,pure,Except.pure,throw,throwThe,
    MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first | contradiction | (cases h; exact ⟨rfl,by simp only [State.refusing,State.leave,idle],rfl⟩)


set_option maxHeartbeats 2000000 in
private theorem accept_change (h : accept s input = .ok (t,e))
    (changed : t.runtime.host.route.activation ≠ s.runtime.host.route.activation) :
    ∃ b revision tag cause msg, input = .display b ∧ Service.isAction b = false ∧
      s.services.menu.isSome = true ∧ Service.decode lim b = .ok (.menu revision tag (cause := cause)) ∧
      s.menu.late (s.runtime.host.route.activation.tick lim s.runtime.host.clock.now)
        revision tag cause = some (t.runtime.host.route.activation,msg) := by
  simp only [accept,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h; exact False.elim (changed rfl))
    | exact False.elim (changed (choose_producer h).2)

    | skip
  rename_i b action _ _ rev tag cause read on _ ledger msg late
  refine ⟨b,rev,tag,cause,msg,rfl,by simpa using action,?_,read,?_⟩
  · cases m : s.services.menu <;> simp [m] at on ⊢
  · have eq : t.runtime.host.route.activation = ledger := (choose_producer h).2
    rw [eq]
    exact late

theorem Admitted.changed (h : Admitted s input t e)
    (changed : t.runtime.host.route.activation ≠ s.runtime.host.route.activation) :
    ∃ b revision tag cause msg, input = .display b ∧ Service.isAction b = false ∧
      s.services.menu.isSome = true ∧ Service.decode lim b = .ok (.menu revision tag (cause := cause)) ∧
      s.installed.late (s.runtime.host.route.activation.tick lim s.runtime.host.clock.now)
        revision tag cause = some (t.runtime.host.route.activation,msg) :=
  accept_change (s := s.refusing []) h changed

theorem Admitted.display {b : ByteArray} (h : Admitted s (.display b) t e) : s.drained = true := by
  cases finished : s.finished with
  | true =>
    simp only [Admitted,admission,State.refusing,accept,finished,↓reduceIte,throw,throwThe,
      MonadExceptOf.throw] at h
    contradiction
  | false =>
    cases wait : s.continuation with
    | some next => exact nomatch (h.resume wait).1
    | none =>
      cases left : s.left with
      | cons event rest => exact nomatch (h.queued wait left).1
      | nil =>
        change s.next = none at wait
        change s.pending = [] at left
        simp [State.drained,finished,wait,left]

/-- The actual chosen message is enqueued with its new ledger, or a
missing row records refusal. There is no queue-capacity assumption. -/
theorem Admitted.menu {b : ByteArray} {revision : UInt64} {tag : UInt32}
    {cause : Activation.Cause} (h : Admitted s (.display b) t e)
    (action : Service.isAction b = false) (has : s.services.menu.isSome = true)
    (read : Service.decode lim b = .ok (.menu revision tag (cause := cause))) :
    match s.installed.late (s.runtime.host.route.activation.tick lim s.runtime.host.clock.now)
        revision tag cause with
    | none => t = s.refusing [.notFound "row of a menu choice"] ∧ e = .pump
    | some (ledger,msg) =>
      let offered := Host.enqueue {s.runtime.host with route.activation := ledger} [msg]
      offered.retry = [] ∧ t = (s.refusing []).hosted offered.state ∧ e = .pump := by
  have ready := h.display
  unfold Admitted admission at h
  cases late : s.installed.late (s.runtime.host.route.activation.tick lim s.runtime.host.clock.now)
      revision tag cause with
  | none =>
    rw [accept_menu (s.refusing []) b revision tag cause ready has read action late] at h
    cases h
    exact ⟨rfl,rfl⟩
  | some result =>
    obtain ⟨ledger,msg⟩ := result
    rw [accept_menu (s.refusing []) b revision tag cause ready has read action late] at h
    simp only [choose,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at h
    split at h
    · contradiction
    rename_i yes
    cases h
    exact ⟨by simpa [State.refusing] using yes,rfl,rfl⟩


/-- Absolute nanoseconds at startup. Native clock inputs are translated
relative to this origin before scheduler admission. -/
def State.origin (s : State σ μ ε ρ lim) := s.epoch

theorem Admitted.origin (h : Admitted s input t e) : t.origin = s.origin := by
  have eq : t.producer = s.producer := accept_producer (s := s.refusing []) h
  simp only [State.producer,Prod.mk.injEq] at eq
  exact eq.2.2.2.2.2.2

theorem Admitted.clock {now : Instant} (h : Admitted s (.clock now) t e) :
    e = .clock (now - s.origin) := by
  cases f : s.finished <;> cases n : s.next <;> cases l : s.pending <;>
    simp [Admitted,admission,State.refusing,accept,f,n,l,throw,throwThe,MonadExceptOf.throw,
      bind,Except.bind,pure,Except.pure,State.origin] at h ⊢
  exact h.2.symm

variable {p : Program σ μ ε ρ} {mode : Runtime.Mode μ}
  {rt : Runtime.State σ μ lim} {out : HostOutput μ ε}
  {r : State σ μ ε ρ lim × Output μ ε}

/-- The driver sees one report, with only its native presentation,
scheduler and retry channels adjusted by the bridge. -/
def Reported (out : HostOutput μ ε) (visible : Output μ ε) : Prop :=
  ∃ present, visible.outputs = #[{out with present,retryCommands := [],retry := [],wakeAt := none,exit := none}]

/-- The post-budget state after rollback, service updates and native
presentation. The exact runtime state remains available in the proof. -/
structure Committed (p : Program σ μ ε ρ) (mode : Runtime.Mode μ) (origin : Instant)
    (rt : Runtime.State σ μ lim) (out : HostOutput μ ε)
    (r : State σ μ ε ρ lim × Output μ ε) : Prop where
  bound : r.1.bound p mode
  time : r.1.origin = origin
  host : r.1.runtime.host = rt.host
  closed : r.1.runtime.closed = rt.closed
  subscriptions : r.1.runtime.subscriptions = rt.subscriptions
  suffix : r.1.deferred = out.retryCommands
  continuation : r.1.continuation = Runtime.continuation rt out
  reported : Reported out r.2
  allowed : r.1.running = true → Runtime.allow rt out = .ok ()

set_option maxHeartbeats 2000000 in
private theorem committed (bound : s.bound p mode) (h : commit s rt out = .ok r) :
    Committed p mode s.origin rt out r := by
  have first := (commit_split h).1
  replace h := (commit_split h).2
  cases shown : out.published <;> cases menu : s.services.menu <;> cases reader : s.services.accessibility <;>
    simp only [settle,shown,menu,reader,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw,
      Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte] at h
  all_goals repeat' split at h
  all_goals first
    | contradiction
    | (cases h
       refine ⟨bound,rfl,(restore_same rt _ _).2.2.1,(restore_same rt _ _).1,(restore_same rt _ _).2.2.2,rfl,rfl,?_,
         fun use => ?_⟩
       rotate_left
       · simp only [State.running,Bool.not_eq_true'] at use
         exact first (by simpa using use)
       unfold Reported
       rw [shown]
       exact ⟨_,rfl⟩)

/-- What a turn keeps in a window in use fits. -/
theorem Committed.fits {now : Instant} (h : Committed p mode now rt out r) (use : r.1.running = true) :
    Runtime.Fits r.1.runtime r.1.deferred r.1.leftover := by
  have f := Runtime.allow_fits (h.allowed use)
  have left : r.1.leftover = out.retry := by
    show HostInput.leftover r.1.continuation = _
    rw [h.continuation]; exact Runtime.continuation_unread ..
  exact ⟨h.suffix ▸ f.count,h.suffix ▸ f.bytes,by rw [h.host]; exact f.activations,left ▸ f.messages,
    by rw [h.subscriptions]; exact f.subscriptions⟩

theorem Committed.next {now : Instant} (h : Committed p mode now rt out r) :
    r.1.continuation = Runtime.continuation r.1.runtime out := by
  rw [h.continuation]
  simp only [Runtime.continuation,h.host,h.closed]

private theorem Committed.watch {origin : Instant} (h : Committed p mode origin rt out r) :
    Committed p mode origin rt out ({r.1 with requests := .watchAppearance :: r.1.requests},r.2) :=
  ⟨h.bound,h.time,h.host,h.closed,h.subscriptions,h.suffix,h.continuation,h.reported,h.allowed⟩

theorem start_committed {cfg : Config μ lim} {geometry : ByteArray} {now : Instant}
    {services : Service.Config σ μ} (h : start p cfg geometry mode now services = .ok r) :
    ∃ config : Runtime.Config μ lim, ∃ initial report,
      Runtime.startWith mode p config = (initial,report) ∧
      Committed p mode now initial report r := by
  simp only [start,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (rename_i size scale _ _ _ _ target _ _ x done _
       have commit := committed (p := p) (mode := mode) (s := _) (by rfl) done
       cases h
       refine ⟨{context := {fonts := cfg.fonts,env := cfg.env,scale,constraints := .tight size},
                 target,host := cfg.host,controlMotion := cfg.controlMotion,applicationName := cfg.applicationName},
          _,_,rfl,?_⟩
       first | exact commit | exact commit.watch)


/-- The runtime input of a real turn. Delivery enqueues the reply before
admission. Direct callbacks have no admission actions, and some have no
idle check in this API. No global idle assumption is needed. -/
inductive Source (s : State σ μ ε ρ lim) :
    Option (HostInput μ ρ) → Runtime.State σ μ lim → HostInput μ ρ → Prop where
  | admitted {i a j} (ok : Admitted s i a j) : Source s (some i) a.runtime j
  | deliver (msg : μ) {a j} (ok : Admitted
      (s.hosted (Host.enqueue s.runtime.host [msg]).state) .pump a j)
      (idle : s.continuation = none) (empty : s.left = [])
      (kept : (Host.enqueue s.runtime.host [msg]).retry = []) : Source s none a.runtime j
  | give (raw : RawEvent) : Source s none s.runtime (.native raw)
  | tell (on : Bool) : Source s none s.runtime (s.runtime.fullScreenInput on)
  | paste (ticket : Nat) (text : String) (idle : s.drained = true) :
      Source s none s.runtime (.pasted ticket text)

/-- Full budget and actual input behind one outward report. -/
def Budget (p : Program σ μ ε ρ) (mode : Runtime.Mode μ) (s : State σ μ ε ρ lim)
    (r : State σ μ ε ρ lim × Output μ ε) : Prop :=
  ∃ origin prior i next report, Source s origin prior i ∧
    Runtime.stepWith mode p prior i s.deferred = (next,report) ∧
    Committed p mode s.origin next report r

theorem step_commit (bound : s.bound p mode) (ok : step s input = .ok r) :
    ∃ a j next report, Admitted s input a j ∧
      Runtime.stepWith mode p a.runtime j s.deferred = (next,report) ∧
      Committed p mode s.origin next report r := by
  cases admitted : admission s input with
  | error err => rw [admission_error admitted] at ok; contradiction
  | ok pair =>
    obtain ⟨a,j⟩ := pair
    have h : Admitted s input a j := admitted
    have bind := h.keeps.1 p mode bound
    unfold admission State.refusing at admitted
    simp only [step,admitted,Bind.bind,Except.bind] at ok
    have c := committed bind ok
    rw [h.origin] at c
    refine ⟨a,j,_,_,h,?_,c⟩
    unfold State.bound at bind
    rw [← h.keeps.2.1]
    unfold State.deferred
    exact (congrFun (congrFun (congrFun bind a.runtime) j) a.commands).symm

/-- Between budgets the driver can restart secure observation, adjust
the remaining raw events or replace diagnostics. These updates cannot
replace activation, advance the clock or drop the command suffix. -/
inductive Adjustment (s : State σ μ ε ρ lim) : State σ μ ε ρ lim → Prop where
  | interrupted : Adjustment s s.interrupted
  | leave (events : List RawEvent) : Adjustment s (s.leave events)
  | refusing (reasons : List Error) : Adjustment s (s.refusing reasons)

theorem Adjustment.keeps (h : Adjustment s t) :
    (∀ p mode, s.bound p mode → t.bound p mode) ∧ t.origin = s.origin ∧
    t.runtime.host.route.activation = s.runtime.host.route.activation ∧
    t.runtime.host.clock = s.runtime.host.clock ∧
    t.runtime.host.route.stream = s.runtime.host.route.stream ∧
    t.continuation = s.continuation ∧ t.deferred = s.deferred := by
  cases h <;> exact ⟨fun _ _ b => b,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Nor do they replace the subscriptions. -/
theorem Adjustment.subscriptions (h : Adjustment s t) : t.runtime.subscriptions = s.runtime.subscriptions := by
  cases h <;> rfl

/-- An adjustment is no turn: the window is in use as before. -/
theorem Adjustment.running (h : Adjustment s t) : t.running = s.running := by cases h <;> rfl

/-- A drained queue and no continuation mean the ordinary pump enters
the runtime unchanged. This also covers delivery after enqueue. -/
theorem Admitted.pump_idle (h : Admitted s .pump t e) (idle : s.continuation = none)
    (empty : s.left = []) : e = .pump := by
  change s.next = none at idle
  change s.pending = [] at empty
  cases f : s.finished <;>
    simp [Admitted,admission,State.refusing,accept,f,idle,empty,bind,Except.bind,
      pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at h
  exact h.2.symm

/-- Keep the actual call argument in the trace, even when two callbacks
could have produced equal native results. -/
inductive Call (μ ρ : Type) where
  | step (i : HostInput μ ρ)
  | deliver (message : μ)
  | tell (on : Bool)
  | give (raw : RawEvent)
  | write (text : TextEvent)
  | paste (ticket : Nat) (text : String)

def Call.perform (s : State σ μ ε ρ lim) : Call μ ρ → Result (State σ μ ε ρ lim × Output μ ε)
  | .step i => Backend.step s i
  | .deliver msg => s.deliver msg
  | .tell on => s.tell on
  | .give raw => s.give raw
  | .write text => s.write text
  | .paste ticket text => s.paste ticket text

def Call.origin : Call μ ρ → Option (HostInput μ ρ)
  | .step i => some i
  | _ => none

/-- Exact correspondence of direct callbacks and admitted raw input. -/
def Call.enters (s : State σ μ ε ρ lim) (prior : Runtime.State σ μ lim)
    (j : HostInput μ ρ) : Call μ ρ → Prop
  | .step i => ∃ a, Admitted s i a j ∧ prior = a.runtime
  | .deliver msg => j = .pump ∧ prior = (s.hosted (Host.enqueue s.runtime.host [msg]).state).runtime
  | .tell on => j = s.runtime.fullScreenInput on
  | .give raw => j = .native raw
  | .write text => j = .native (.text text)
  | .paste ticket text => j = .pasted ticket text

theorem State.Turn.called (turn : s.Turn r) : ∃ call : Call μ ρ, call.perform s = .ok r := by
  cases turn with
  | step i h => exact ⟨.step i,h⟩
  | deliver msg h => exact ⟨.deliver msg,h⟩
  | tell on h => exact ⟨.tell on,h⟩
  | give raw h => exact ⟨.give raw,h⟩
  | write text h => exact ⟨.write text,h⟩
  | paste ticket text h => exact ⟨.paste ticket text,h⟩

theorem Call.turn {call : Call μ ρ} (ok : call.perform s = .ok r) : s.Turn r := by
  cases call with
  | step i => exact .step i ok
  | deliver msg => exact .deliver msg ok
  | tell on => exact .tell on ok
  | give raw => exact .give raw ok
  | write text => exact .write text ok
  | paste ticket text => exact .paste ticket text ok

private theorem direct_actual (bound : s.bound p mode)
    (ok : commit (s.refusing []) (s.advance s.runtime e s.commands).1
      (s.advance s.runtime e s.commands).2 = .ok r) :
    ∃ next report, Runtime.stepWith mode p s.runtime e s.deferred = (next,report) ∧
      Committed p mode s.origin next report r := by
  have c := committed (s := s.refusing []) (p := p) (mode := mode) bound ok
  refine ⟨_,_,?_,c⟩
  unfold State.bound at bound
  rw [bound]
  rfl

theorem Call.budget {call : Call μ ρ} (ok : call.perform s = .ok r) (bound : s.bound p mode) :
    ∃ prior i next report, Source s call.origin prior i ∧ call.enters s prior i ∧
      Runtime.stepWith mode p prior i s.deferred = (next,report) ∧
      Committed p mode s.origin next report r := by
  cases call with
  | step input =>
    obtain ⟨a,j,next,report,taken,real,c⟩ := step_commit (input := input) bound ok
    exact ⟨_,_,next,report,.admitted taken,⟨a,taken,rfl⟩,real,c⟩
  | tell on =>
    obtain ⟨_,_,real,c⟩ := direct_actual (e := s.runtime.fullScreenInput on) bound ok
    exact ⟨_,_,_,_,.tell on,rfl,real,c⟩
  | give raw =>
    obtain ⟨_,_,real,c⟩ := direct_actual (e := .native raw) bound ok
    exact ⟨_,_,_,_,.give raw,rfl,real,c⟩
  | paste ticket text =>
    simp only [perform,State.paste] at ok
    split at ok
    · rename_i ready
      obtain ⟨_,_,real,c⟩ := direct_actual (e := .pasted ticket text) bound ok
      exact ⟨_,_,_,_,.paste ticket text ready,rfl,real,c⟩
    · contradiction
  | write text =>
    simp only [perform,State.write] at ok
    split at ok
    · obtain ⟨_,_,real,c⟩ := direct_actual (e := .native (.text text)) bound ok
      exact ⟨_,_,_,_,.give (.text text),rfl,real,c⟩
    · contradiction
  | deliver msg =>
    simp only [perform,State.deliver,bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at ok
    repeat' split at ok
    all_goals first | contradiction | skip
    rename_i ready kept
    simp at ready kept
    obtain ⟨a,j,next,report,taken,real,c⟩ :=
      step_commit (s := s.hosted (Host.enqueue s.runtime.host [msg]).state) bound ok
    have idle := ready.1.1
    have pump := taken.pump_idle idle.1 idle.2
    have same : a.runtime = (s.hosted (Host.enqueue s.runtime.host [msg]).state).runtime := by
      unfold Admitted admission State.refusing State.hosted accept at taken
      simp only [idle.1,idle.2,Option.isSome_none,List.isEmpty_nil,Bool.not_true,Bool.or_self,
        Bool.false_eq_true,↓reduceIte,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at taken
      split at taken
      · contradiction
      cases taken
      rfl
    exact ⟨_,_,next,report,.deliver msg taken idle.1 idle.2 kept,⟨pump,same⟩,real,c⟩

theorem State.Turn.budget (turn : s.Turn r) (bound : s.bound p mode) : Budget p mode s r := by
  obtain ⟨call,ok⟩ := turn.called
  obtain ⟨prior,i,next,report,src,_,actual,c⟩ := Call.budget ok bound
  exact ⟨_,prior,i,next,report,src,actual,c⟩

/-! ## The saved geometry (Plan.md §4.7 V-5) -/

/-- The context and the target of the front that is shown, while a new geometry waits for its view. -/
def kept (s : State σ μ ε ρ lim) : Option (Snapshot.Context lim × LeanGtk.Presentation.Target) := s.previous

private theorem restore_shared (rt : Runtime.State σ μ lim) (out : HostOutput μ ε)
    (saved : Option (Snapshot.Context lim × LeanGtk.Presentation.Target)) :
    restore rt (if out.published || rt.closed then none else saved)
      (Runtime.continuation (ρ := ρ) rt out).isNone = Runtime.Native.restore saved rt out := by
  unfold restore Runtime.Native.restore
  rw [← Runtime.Native.continuation_any (ρ := ρ)]
  repeat' split
  all_goals simp_all

set_option maxHeartbeats 2000000 in
/-- The rollback of a commit is the one that all native drivers share. After it a new menu may come. It changes
which shortcuts there are, and neither which views take input nor which are protected. -/
private theorem commit_restored (h : commit s rt out = .ok r) :
    let back := Runtime.Native.restore (kept s) rt out
    kept r.1 = back.2 ∧ Runtime.Native.Between false back.1 r.1.runtime ∧
      Runtime.Native.Unscaled back.1 r.1.runtime ∧ r.1.runtime.host.queue = back.1.host.queue := by
  replace h := (commit_split h).2
  dsimp only
  rw [← restore_shared (ρ := ρ)]
  unfold kept
  cases shown : out.published <;> cases menu : s.services.menu <;> cases reader : s.services.accessibility <;>
    simp only [settle,shown,menu,reader,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw,
      Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte] at h
  all_goals repeat' split at h
  all_goals first
    | contradiction
    | (cases h
       try first | rw [ite_eq_left (by assumption)] | rw [ite_eq_right (by assumption)]
       exact ⟨rfl,⟨.refl _,rfl,rfl,⟨false,rfl⟩,rfl,rfl,rfl,id,rfl,rfl,rfl,rfl,fun h => {h with}⟩,⟨rfl,rfl⟩,rfl⟩)

/-- What a budget and its commit do to the geometry. Something stays saved only while the input has more
budgets. -/
structure Restored (saved : Option (Snapshot.Context lim × LeanGtk.Presentation.Target))
    (rt : Runtime.State σ μ lim) (out : HostOutput μ ε) (t : State σ μ ε ρ lim) : Prop where
  /-- The router and the clock stay. -/
  between : Runtime.Native.Between false rt t.runtime
  /-- The scale is kept, or the old one comes back. -/
  stores : Runtime.Native.Stores rt out t.runtime (saved.map (·.1.scale)) ((kept t).map (·.1.scale))
  /-- A saved geometry waits for the next budget of the same input. -/
  waits : (kept t).isSome = true → Runtime.continuation (ρ := Unit) t.runtime out ≠ none

private theorem Restored.of (h : commit s rt out = .ok r) : Restored (kept s) rt out r.1 := by
  obtain ⟨saved,between,⟨scale,before⟩,queue⟩ := commit_restored h
  obtain ⟨after,stores,more⟩ := Runtime.Native.restore_stores (kept s) rt out
  rw [← saved] at stores more
  have unscaled {t : Runtime.State σ μ lim} (same : Runtime.Native.Unscaled rt t)
      (scale : r.1.runtime.cfg.context.scale = t.cfg.context.scale)
      (before : r.1.runtime.beforeScale = t.beforeScale) : Runtime.Native.Unscaled rt r.1.runtime :=
    ⟨scale.trans same.1,before.trans same.2⟩
  refine ⟨after.trans between,?_,fun some_ no => more some_ ?_⟩
  · generalize (kept s).map (·.1.scale) = a at stores ⊢
    generalize (kept r.1).map (·.1.scale) = b at stores ⊢
    cases stores with
    | settled done same => exact .settled done (unscaled same scale before)
    | plain same => exact .plain (unscaled same scale before)
    | back open_ idle old none_ => exact .back open_ idle (scale.trans old) (before.trans none_)
    | waits open_ more same => exact .waits open_ more (unscaled same scale before)
  · unfold Runtime.continuation at no ⊢
    rw [← queue,← between.closed]
    exact no

/-- What the driver does to the runtime before a budget, besides the time of its ledger. `mid` is the geometry
that is saved then. A new one is staged only when nothing is left of the input before it. -/
structure Prepared (s : State σ μ ε ρ lim) (prior : Runtime.State σ μ lim) (i : HostInput μ ρ)
    (mid : Option (Snapshot.Context lim × LeanGtk.Presentation.Target)) : Prop where
  /-- No record gives the runtime a scale. -/
  plain : ∀ value, i = .scale value → s.continuation = some i
  /-- Only the ledger of the router may change, and a press that is too long may be marked. -/
  route : ∃ ledger long, prior.host.route = {s.runtime.host.route with
    activation := ledger,grab := Grab.spend long s.runtime.host.route.grab}
  /-- No time passes. -/
  clock : prior.host.clock = s.runtime.host.clock
  /-- The policy stays. -/
  host : prior.cfg.host = s.runtime.cfg.host
  /-- The window stays open. -/
  closed : prior.closed = s.runtime.closed
  /-- The same field paste waits. -/
  paste : prior.paste = s.runtime.paste
  /-- What the window keeps for its next frame stays within the limits. -/
  stored : s.runtime.Stored → prior.Stored
  /-- The geometry stays, or a new one is staged. -/
  geometry : (Runtime.Native.Unscaled s.runtime prior ∧ mid = kept s) ∨
    (s.continuation = none ∧ mid = some (s.runtime.cfg.context,s.runtime.cfg.target) ∧
      prior.beforeScale = if s.runtime.cfg.context.scale == prior.cfg.context.scale then none
        else some prior.cfg.context)

private theorem choose_prepared {msg : μ} (h : choose s msg = .ok (t,e)) : Prepared s t.runtime e t.previous := by
  simp only [choose,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h; exact ⟨fun _ no => (by cases no),⟨_,false,rfl⟩,rfl,rfl,rfl,rfl,(fun h => {h with}),.inl ⟨⟨rfl,rfl⟩,rfl⟩⟩)

set_option maxHeartbeats 2000000 in
private theorem accept_prepared (h : accept s input = .ok (t,e)) : Prepared s t.runtime e t.previous := by
  simp only [accept,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (have c := choose_prepared h
       exact ⟨c.1,c.2,c.3,c.4,c.5,c.6,fun h => c.7 {h with},c.8⟩)
    | cases h
  all_goals first
    | refine ⟨fun value no => ?_,⟨_,false,rfl⟩,rfl,rfl,rfl,rfl,(fun h => {h with}),?_⟩
    | refine ⟨fun value no => ?_,⟨_,_,rfl⟩,rfl,rfl,rfl,rfl,(fun h => {h with}),?_⟩
  all_goals first
    | exact .inl ⟨⟨rfl,rfl⟩,rfl⟩
    | (cases no; done)
    | (unfold State.continuation; assumption)
    | (subst no; exact (‹∀ a, HostInput.scale value = HostInput.scale a → False› value rfl).elim)
    | (refine .inr ⟨?_,rfl,?_⟩
       · unfold State.continuation
         simp_all
       · dsimp only
         rw [BEq.comm]
         simp only [*]
         try rfl)

private theorem step_restored (ok : step s input = .ok r) (bound : s.bound p mode) :
    ∃ a j, Admitted s input a j ∧ Prepared s a.runtime j (kept a) ∧ ∀ next report,
      Runtime.stepWith mode p a.runtime j s.deferred = (next,report) → Restored (kept a) next report r.1 := by
  cases admitted : admission s input with
  | error err => rw [admission_error admitted] at ok; contradiction
  | ok pair =>
    obtain ⟨a,j⟩ := pair
    have h : Admitted s input a j := admitted
    have bind := h.keeps.1 p mode bound
    have same := h.keeps.2.1
    unfold admission at admitted
    have before := accept_prepared admitted
    unfold State.refusing at admitted
    simp only [step,admitted,Bind.bind,Except.bind] at ok
    refine ⟨a,j,h,⟨before.1,before.2,before.3,before.4,before.5,before.6,before.7,before.8⟩,fun next report real => ?_⟩
    unfold State.bound at bind
    unfold State.deferred at same real
    have eq : a.advance a.runtime j a.commands = (next,report) := by rw [bind,same]; exact real
    have ok : commit a (a.advance a.runtime j a.commands).1 (a.advance a.runtime j a.commands).2 = .ok r := ok
    rw [eq] at ok
    exact Restored.of ok

private theorem Prepared.same {j : HostInput μ ρ} (plain : ∀ value, j ≠ .scale value) :
    Prepared s s.runtime j (kept s) :=
  ⟨fun value eq => (plain value eq).elim,⟨_,false,rfl⟩,rfl,rfl,rfl,rfl,(fun h => {h with}),.inl ⟨⟨rfl,rfl⟩,rfl⟩⟩

/-- What the driver does to the runtime around the budget of a call. -/
theorem Call.changes {call : Call μ ρ} (ok : call.perform s = .ok r) (bound : s.bound p mode)
    {prior : Runtime.State σ μ lim} {i : HostInput μ ρ} (src : Source s call.origin prior i)
    (enters : call.enters s prior i) (real : Runtime.stepWith mode p prior i s.deferred = (rt,out)) :
    ∃ mid, Prepared s prior i mid ∧ Restored mid rt out r.1 := by
  have direct {j : HostInput μ ρ} (same : i = j) (here : prior = s.runtime)
      (plain : ∀ value, j ≠ .scale value)
      (done : commit (s.refusing []) (s.advance s.runtime j s.commands).1
        (s.advance s.runtime j s.commands).2 = .ok r) :
      ∃ mid, Prepared s prior i mid ∧ Restored mid rt out r.1 := by
    subst same here
    unfold State.bound at bound
    unfold State.deferred at real
    rw [bound] at done
    dsimp only at done
    rw [real] at done
    exact ⟨kept s,.same plain,Restored.of (s := s.refusing []) done⟩
  cases call with
  | step input =>
    obtain ⟨a,j,taken,before,after⟩ := step_restored ok bound
    obtain ⟨b,again,rfl⟩ := enters
    cases Except.ok.inj (taken.symm.trans again)
    exact ⟨_,before,after _ _ real⟩
  | tell on =>
    have eq : i = s.runtime.fullScreenInput on := enters
    have src : Source s none prior i := src
    refine direct eq ?_ (fun _ no => by cases no) ok
    cases src with
    | deliver _ ok idle empty _ => cases (ok.pump_idle idle empty).symm.trans eq
    | give | tell | paste => rfl
  | give raw =>
    have eq : i = .native raw := enters
    refine direct eq ?_ (fun _ no => by cases no) ok
    subst eq
    cases src with
    | deliver _ ok idle empty _ => cases ok.pump_idle idle empty
    | give => rfl
  | write text =>
    have eq : i = .native (.text text) := enters
    simp only [perform,State.write] at ok
    split at ok
    · refine direct eq ?_ (fun _ no => by cases no) ok
      subst eq
      cases src with
      | deliver _ ok idle empty _ => cases ok.pump_idle idle empty
      | give => rfl
    · contradiction
  | paste ticket text =>
    have eq : i = .pasted ticket text := enters
    simp only [perform,State.paste] at ok
    split at ok
    · refine direct eq ?_ (fun _ no => by cases no) ok
      subst eq
      cases src with
      | deliver _ ok idle empty _ => cases ok.pump_idle idle empty
      | paste => rfl
    · contradiction
  | deliver msg =>
    obtain ⟨rfl,rfl⟩ := enters
    simp only [perform,State.deliver,bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at ok
    repeat' split at ok
    all_goals first | contradiction | skip
    rename_i ready _
    simp at ready
    have idle := ready.1.1
    obtain ⟨a,j,taken,before,after⟩ :=
      step_restored (s := s.hosted (Host.enqueue s.runtime.host [msg]).state) ok bound
    cases taken.pump_idle idle.1 idle.2
    have same : a.runtime = (s.hosted (Host.enqueue s.runtime.host [msg]).state).runtime ∧ kept a = kept s := by
      unfold Admitted admission State.refusing State.hosted accept at taken
      simp only [idle.1,idle.2,Option.isSome_none,List.isEmpty_nil,Bool.not_true,Bool.or_self,
        Bool.false_eq_true,↓reduceIte,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at taken
      split at taken
      · contradiction
      cases taken
      exact ⟨rfl,rfl⟩
    rw [same.1,same.2] at after
    exact ⟨kept s,⟨fun _ no => (by cases no),⟨_,false,rfl⟩,rfl,rfl,rfl,rfl,(fun h => {h with}),.inl ⟨⟨rfl,rfl⟩,rfl⟩⟩,after _ _ real⟩

/-- The first window has nothing saved, and it has the policy that the application gave. -/
theorem start_restored {cfg : Config μ lim} {geometry : ByteArray} {now : Instant}
    {services : Service.Config σ μ} (h : start p cfg geometry mode now services = .ok r) :
    ∃ config : Runtime.Config μ lim, ∃ initial report, config.host = cfg.host ∧
      Runtime.startWith mode p config = (initial,report) ∧
      Committed p mode now initial report r ∧ Restored none initial report r.1 := by
  simp only [start,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (rename_i size scale _ _ _ _ target _ _ x done _
       have commit := committed (p := p) (mode := mode) (s := _) (by rfl) done
       have back := Restored.of done
       cases h
       refine ⟨{context := {fonts := cfg.fonts,env := cfg.env,scale,constraints := .tight size},
                 target,host := cfg.host,controlMotion := cfg.controlMotion,applicationName := cfg.applicationName},
          _,_,rfl,rfl,?_,?_⟩
       · first | exact commit | exact commit.watch
       · exact ⟨back.1,back.2,back.3⟩)

/-! ## What the stamps have said (docs/publications.md §4) -/

/-- What the records have said about the clock of AppKit, and the last press of each button. -/
def heard (s : State σ μ ε ρ lim) : Runtime.Native.Memory := s.arrivals

/-- An event of a pointer without a stamp, or any other event. -/
def Plain (raw : RawEvent) : Prop := ∀ q, raw = .pointer q → q.gestureTimeMs = none

/-- Any event but one of a pointer. -/
def Aside (raw : RawEvent) : Prop := ∀ q, raw ≠ .pointer q

/-- Nothing that waits for a budget is an event of a pointer. So none of it has a stamp. -/
def State.Unstamped (s : State σ μ ε ρ lim) : Prop :=
  (∀ raw, s.next = some (.native raw) → Aside raw) ∧ ∀ raw ∈ s.pending, Aside raw

/-- Something that is no event of the display. -/
private theorem said_quiet {input e : HostInput μ ρ} (plain : ∀ q, e = .native (.pointer q) →
    (stamp input).or q.gestureTimeMs = none) (gate : SecureAction.State) (now : Nat) (a : Option SecureAction.Arrival) :
    SecureAction.hearAll lim now (said input e) a = a ∧ SecureAction.anyLate lim gate now (said input e) a = false := by
  refine Runtime.Native.unread (fun x mem => ?_) gate a
  unfold said at mem
  cases e with
  | native raw => exact Runtime.Native.unread_one (fun q eq => plain q (congrArg _ eq)) x mem
  | _ => unfold SecureAction.dated at mem; split at mem <;> cases mem

private theorem samples_plain {r : Magnify.Report} {raw : RawEvent} (mem : raw ∈ r.events lim) :
    ∀ q, raw ≠ .pointer q := by
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
  exact fun _ no => by cases no

private theorem key_events {e : Event} {raw : RawEvent} (mem : raw ∈ Ime.keyEvents e.editor e) :
    raw = e.raw ∨ ∃ t, raw = .text t := by
  unfold Ime.keyEvents Event.events at mem
  repeat' split at mem
  all_goals simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  all_goals first
    | exact .inl mem
    | exact mem.imp_right fun h => ⟨_,h⟩

private theorem key_tail {e : Event} {first raw : RawEvent} {rest : List RawEvent} (is : Ime.keyEvents e.editor e = first :: rest)
    (mem : raw ∈ rest) : Aside raw := by
  unfold Ime.keyEvents Event.events at is
  repeat' split at is
  all_goals cases is
  all_goals simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  all_goals rintro q rfl; cases mem

private theorem choose_silent {msg : μ} (h : choose s msg = .ok (t,e)) :
    e = .pump ∧ t.arrivals = s.arrivals ∧ t.pending = s.pending := by
  simp only [choose,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first | contradiction | (cases h; exact ⟨rfl,rfl,rfl⟩)

/-- What an admitted input does to the monitor: it hears what the input says, and nothing with a stamp waits or
comes to the runtime. -/
private structure Hears (s : State σ μ ε ρ lim) (input : HostInput μ ρ) (t : State σ μ ε ρ lim)
    (e : HostInput μ ρ) : Prop where
  heard : t.arrivals = Runtime.Native.hear s.runtime (stamp input) (Runtime.Native.Feed.input e).raw s.arrivals
  marks : ∀ raw, e = .native raw → Runtime.Native.outlasts t.runtime s.arrivals.2 (stamp input) raw = true →
    ∀ h, t.runtime.host.route.grab = some h → h.recipient.spent = true
  plain : ∀ q, e = .native (.pointer q) → q.gestureTimeMs = none
  waits : ∀ raw ∈ t.pending, Aside raw

private theorem Hears.quiet (same : t.arrivals = s.arrivals) (no : ∀ q, e ≠ .native (.pointer q))
    (waits : ∀ raw ∈ t.pending, Aside raw) : Hears s input t e :=
  ⟨same.trans (Runtime.Native.hear_aside no ..).symm,(fun raw is late => by
    subst is
    cases raw with
    | pointer q => exact absurd rfl (no q)
    | _ => cases late),fun q eq => (no q eq).elim,waits⟩

private theorem decoded_event {b : ByteArray} {e : Event} (h : Service.decode lim b = .ok (.event e)) :
    Event.decode lim b = .ok e := by
  unfold Service.decode at h
  generalize Service.aboutRecord = a at h
  generalize Service.fullScreen? b = found at h
  simp only [bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h; assumption)
    | (cases h; done)

set_option maxHeartbeats 2000000 in
private theorem accept_hears (h : accept s input = .ok (t,e)) (un : s.Unstamped) : Hears s input t e := by
  obtain ⟨next,waits⟩ := un
  simp only [accept,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (obtain ⟨rfl,same,queue⟩ := choose_silent h
       exact .quiet same (fun _ no => by cases no) (by rw [queue]; exact waits))
    | cases h
  all_goals first
    | (refine .quiet rfl (fun q eq => next _ ?_ q rfl) waits
       subst eq
       assumption)
    | (refine .quiet rfl (fun _ no => ?_) waits
       cases no
       done)
    | (refine .quiet rfl (fun _ no => ?_) waits
       cases no
       simp_all
       done)
    | skip
  · rename_i left
    refine .quiet rfl (fun q eq => waits _ (by rw [left]; exact List.mem_cons_self) q (HostInput.native.inj eq))
      fun raw mem => waits raw (by rw [left]; exact List.mem_cons_of_mem _ mem)
  · rename_i read _ _ _ _ _ _ _ _ events
    have plain : ∀ raw ∈ Ime.keyEvents _ _,Plain raw := fun raw mem q eq => by
      rcases key_events mem with is | ⟨_,is⟩
      · exact Event.decode_unstamped (decoded_event read) q (is ▸ eq)
      · rw [is] at eq; cases eq
    have rest := fun raw => key_tail (raw := raw) events
    rw [events] at plain
    exact ⟨rfl,(fun raw is yes => by cases is; exact Runtime.Native.spend_marks rfl yes),
      fun q eq => plain _ List.mem_cons_self q (HostInput.native.inj eq),rest⟩
  · rename_i events
    refine .quiet rfl (fun q eq => ?_) fun raw mem q eq => ?_
    · exact samples_plain (by rw [events]; exact List.mem_cons_self) q (HostInput.native.inj eq)
    · exact (samples_plain (by rw [events]; exact List.mem_cons_of_mem _ mem) q eq).elim

private theorem commit_heard (h : commit s rt out = .ok r) :
    r.1.arrivals = s.arrivals ∧ (∀ raw ∈ r.1.pending, raw ∈ s.pending) ∧ ∀ raw, r.1.next ≠ some (.native raw) := by
  replace h := (commit_split h).2
  have never : ∀ raw, Runtime.continuation (ρ := ρ) rt out ≠ some (.native raw) := by
    unfold Runtime.continuation
    repeat' split
    all_goals exact fun _ no => by cases no
  cases shown : out.published <;> cases menu : s.services.menu <;> cases reader : s.services.accessibility <;>
    simp only [settle,shown,menu,reader,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw,
      Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte] at h
  all_goals repeat' split at h
  all_goals first
    | contradiction
    | (cases h
       refine ⟨rfl,fun raw mem => ?_,never⟩
       dsimp only at mem
       first
         | exact mem
         | (cases mem; done)
         | (split at mem
            · cases mem
            · exact mem))

private theorem Committed.unstamped (h : commit s rt out = .ok r) (waits : ∀ raw ∈ s.pending, Aside raw) :
    r.1.Unstamped :=
  have c := commit_heard h
  ⟨fun raw eq => (c.2.2 raw eq).elim,fun raw mem => waits raw (c.2.1 raw mem)⟩

/-- The first window has heard nothing, and nothing with a stamp waits. -/
theorem start_unheard {cfg : Config μ lim} {geometry : ByteArray} {now : Instant} {services : Service.Config σ μ}
    (h : start p cfg geometry mode now services = .ok r) : heard r.1 = (none,[]) ∧ r.1.Unstamped := by
  simp only [start,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (rename_i done _
       have c := commit_heard done
       have u := Committed.unstamped done (fun _ no => by cases no)
       cases h
       exact ⟨c.1,u⟩)

private theorem accept_pump {t : State σ μ ε ρ lim} (open_ : t.finished = false) (next : t.next = none)
    (pending : t.pending = []) : accept t .pump = .ok (t,.pump) := by
  simp [accept,open_,next,pending,pure,Except.pure]

/-- The time beside the record of a call. -/
def Call.stamp : Call μ ρ → Option UInt32
  | .step input => Backend.stamp input
  | _ => none

/-- Every call but `give` keeps the monitor up to date with exactly what its budget got from the display. No
event of the pointer in it has a stamp. A hold that a release ends too late is marked. -/
theorem Call.hears {call : Call μ ρ} (ok : call.perform s = .ok r) (direct : ∀ raw, call ≠ .give raw)
    (un : s.Unstamped) {prior : Runtime.State σ μ lim} {i : HostInput μ ρ} (enters : call.enters s prior i) :
    r.1.Unstamped ∧ (∀ q, i = .native (.pointer q) → q.gestureTimeMs = none) ∧
    heard r.1 = Runtime.Native.hear s.runtime call.stamp (Runtime.Native.Feed.input i).raw (heard s) ∧
    (∀ raw, i = .native raw → Runtime.Native.outlasts prior (heard s).2 call.stamp raw = true →
      ∀ h, prior.host.route.grab = some h → h.recipient.spent = true) := by
  have aside {rt out} {t : State σ μ ε ρ lim} (done : commit t rt out = .ok r) (same : t.arrivals = s.arrivals)
      (queue : t.pending = s.pending) (none_ : call.stamp = none) (no : ∀ q, i ≠ .native (.pointer q)) :
      r.1.Unstamped ∧ (∀ q, i = .native (.pointer q) → q.gestureTimeMs = none) ∧
      heard r.1 = Runtime.Native.hear s.runtime call.stamp (Runtime.Native.Feed.input i).raw (heard s) ∧
      (∀ raw, i = .native raw → Runtime.Native.outlasts prior (heard s).2 call.stamp raw = true →
        ∀ h, prior.host.route.grab = some h → h.recipient.spent = true) := by
    refine ⟨Committed.unstamped done (by rw [queue]; exact un.2),fun q eq => (no q eq).elim,
      ((commit_heard done).1.trans same).trans (Runtime.Native.hear_aside no ..).symm,fun raw _ late => ?_⟩
    rw [none_,Runtime.Native.outlasts_none] at late
    cases late
  cases call with
  | step input =>
    obtain ⟨a,taken,rfl⟩ := enters
    have h := accept_hears (s := s.refusing []) taken un
    unfold Admitted admission State.refusing at taken
    simp only [perform,Backend.step,taken,bind,Except.bind] at ok
    exact ⟨Committed.unstamped ok h.waits,h.plain,(commit_heard ok).1.trans h.heard,h.marks⟩
  | deliver msg =>
    obtain ⟨rfl,_⟩ := enters
    simp only [perform,State.deliver,bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at ok
    repeat' split at ok
    all_goals first | contradiction | skip
    rename_i ready _
    simp at ready
    have idle := ready.1.1
    change Backend.step (s.hosted (Host.enqueue s.runtime.host [msg]).state) .pump = .ok r at ok
    unfold Backend.step at ok
    have open_ : s.finished = false := by
      cases ended : s.finished with
      | false => rfl
      | true =>
        simp [accept,State.hosted,ended,bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at ok
    have took := accept_pump (t := (s.hosted (Host.enqueue s.runtime.host [msg]).state).refusing [])
      open_ idle.1 idle.2
    unfold State.refusing at took
    simp only [took,bind,Except.bind] at ok
    exact aside ok rfl rfl rfl fun _ no => by cases no
  | tell on =>
    have eq : i = s.runtime.fullScreenInput on := enters
    exact aside (t := s.refusing []) ok rfl rfl rfl fun _ no => by rw [eq] at no; cases no
  | give raw => exact (direct raw rfl).elim
  | write text =>
    have eq : i = .native (.text text) := enters
    simp only [perform,State.write] at ok
    split at ok
    · exact aside (t := s.refusing []) ok rfl rfl rfl fun _ no => by rw [eq] at no; cases no
    · contradiction
  | paste ticket text =>
    have eq : i = .pasted ticket text := enters
    simp only [perform,State.paste] at ok
    split at ok
    · exact aside (t := s.refusing []) ok rfl rfl rfl fun _ no => by rw [eq] at no; cases no
    · contradiction

/-- If the window did not find the input late, no press in it was made too early. -/
theorem Call.prompt {call : Call μ ρ} (calm : ∀ input, call = .step input → s.late input = false)
    {prior : Runtime.State σ μ lim} {i : HostInput μ ρ} (enters : call.enters s prior i)
    (plain : ∀ q, i = .native (.pointer q) → q.gestureTimeMs = none) :
    SecureAction.anyLate lim s.runtime.host.route.gate s.runtime.host.clock.now
      (SecureAction.dated call.stamp (Runtime.Native.Feed.input i).raw) (heard s).1 = false := by
  cases none_ : call.stamp with
  | none => exact (said_quiet (lim := lim) (input := .pump) (fun q eq => plain q eq) _ _ _).2
  | some t =>
    cases call with
    | step input =>
      obtain ⟨a,taken,_⟩ := enters
      have no := calm input rfl
      have has : Backend.stamp input = some t := none_
      unfold Admitted at taken
      simp only [State.late,has,Option.isSome_some,Bool.true_and,taken,said] at no
      exact no
    | _ => cases none_

/-- Only a record has a time. -/
theorem State.late_plain (s : State σ μ ε ρ lim) {input : HostInput μ ρ} (no : ∀ b, input ≠ .display b) :
    s.late input = false := by
  cases input with
  | display b => exact (no b rfl).elim
  | _ => rfl

/-- A report about full screen has none. -/
theorem late_fullScreen (s : State σ μ ε ρ lim) {b : ByteArray} {on : Bool} (is : Service.fullScreen? b = some on) :
    s.late (.display b) = false := by
  rw [(Service.fullScreen?_eq _ _).1 is]
  have none_ : Event.stamp? (Service.fullScreenRecord on) = none := by cases on <;> decide +kernel
  simp only [State.late,stamp,none_,Option.isSome_none,Bool.false_and]

private theorem first_mem {x : RawEvent} {xs rest : List RawEvent} (h : xs = x :: rest) : x ∈ xs := by
  rw [h]
  exact List.mem_cons_self

set_option maxHeartbeats 2000000 in
private theorem accept_pointer {b : ByteArray} {q : PointerEvent}
    (h : accept s (.display b) = .ok (t,.native (.pointer q))) :
    ∃ e, Event.decode lim b = .ok e ∧ e.raw = .pointer q := by
  generalize given : HostInput.display b = input at h
  generalize got : HostInput.native (RawEvent.pointer q) = out at h
  simp only [accept,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (obtain ⟨rfl,_⟩ := choose_silent h
       cases got)
    | (cases h; cases given; done)
    | (cases h; cases got; done)
    | cases h
  all_goals cases got
  all_goals cases given
  · rename_i events _ read
    have mem := first_mem events
    rcases key_events mem with is | ⟨_,is⟩
    · exact ⟨_,decoded_event read,is.symm⟩
    · cases is
  · rename_i events _ _
    have mem := first_mem events
    exact (samples_plain mem q rfl).elim

/-- The window finds a record late only if it has a time and is a press of a button. -/
theorem late_press {b : ByteArray} (yes : s.late (.display b) = true) :
    ∃ t e q button, Event.stamp? b = some t ∧ Event.decode lim b = .ok e ∧ e.raw = .pointer q ∧
      q.action = .down button := by
  obtain ⟨has,yes⟩ := Bool.and_eq_true_iff.mp yes
  obtain ⟨t,has⟩ := Option.isSome_iff_exists.mp has
  split at yes
  · rename_i a e taken
    unfold said at yes
    cases e with
    | native raw =>
      obtain ⟨q,button,rfl,down,_⟩ := Runtime.Native.late_press yes
      unfold admission at taken
      obtain ⟨e,read,is⟩ := accept_pointer taken
      exact ⟨t,e,q,button,has,read,is,down⟩
    | _ => unfold SecureAction.dated at yes; split at yes <;> cases yes
  · cases yes

end LeanGtk.Mac.Backend
