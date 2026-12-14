import LeanGtk.Backend.Interface
import LeanGtk.Backend.Mac.Event

/-! # Single-window AppKit runtime bridge (Plan.md §3.3–4, §4.10 B-9)

Open the shim window and pass its initial geometry record to `start`.
Submit each following 128-byte record as one `HostInput.display`. Sample
the monotone clock before external input and on wake. Drain `more` with
`pump` first. Each turn returns one runtime budget, including receipts and
cancellations. For each `present` operation pass the full rectangle's width,
height and premultiplied RGBA bytes to lgtk_mac_present before advancing.
The backend has no wire output. On terminal exit close the native window.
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
  if out.published then
    let some front := rt.front | throw (.protocol "AppKit" "publication without a front")
    let image := front.surface
    if image.w != 0 && image.h != 0 then
      present := #[PresentOp.mk image.bounds .rgba image.bytes]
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
  let state := {s with runtime := rt,commands := out.retryCommands,next,pending,finished,previous}
  let idle := !more && !finished
  let external := {out with present,retryCommands := [],retry := [],wakeAt := none,exit := none}
  return (state,{
    outputs := #[external],uploaded := present.size,more,exit := out.exit
    readLimit := if idle then 128 else 0
    wakeAt := if idle then out.wakeAt.map (s.epoch + ·) else none})

/-- Launch from the first native geometry event. The initial logical viewport
and the full device surface use the same backing scale. Runtime time starts
at zero relative to the host's nanosecond sample. -/
def start (p : Program σ μ ε ρ) (cfg : Config μ lim) (geometry : ByteArray)
    (mode : Runtime.Mode μ := .ordinary) (now : Instant := 0) :
    Result (State σ μ ε ρ lim × Output μ ε) := do
  if lim.eventQueue == 0 || lim.msgsPerFrame == 0 then
    throw (.invalidArgument "AppKit requires positive input and message budgets")
  let ⟨.window (.resized size),some scale,_⟩ ← Event.decode lim geometry
    | throw (.protocol "AppKit" "initial geometry required")
  let config : Runtime.Config μ lim := {
    context := {fonts := cfg.fonts,env := cfg.env,scale,constraints := .tight size}
    target := ← target scale size cfg.background
    host := cfg.host,controlMotion := cfg.controlMotion,applicationName := cfg.applicationName}
  let (rt,out) := Runtime.startWith mode p config
  commit {runtime := rt,epoch := now,advance := fun s e cmds => Runtime.stepWith mode p s e cmds} rt out

private def accept (s : State σ μ ε ρ lim) (input : HostInput μ ρ) :
    Result (State σ μ ε ρ lim × HostInput μ ρ) := do
  if s.finished then throw (.invalidArgument "AppKit window has exited")
  if s.next.isSome || !s.pending.isEmpty then
    let .pump := input | throw (.invalidArgument "AppKit continuation must be pumped")
    if let some e := s.next then return (s,e)
    if let e :: rest := s.pending then return ({s with pending := rest},.native e)
  match input with
  | .display b =>
    let decoded ← Event.decode lim b
    if let ⟨.window (.resized size),some scale,_⟩ := decoded then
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
    let events := decoded.events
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
  let (s,e) ← accept state input
  let (rt,out) := s.advance s.runtime e s.commands
  commit s rt out

/-- The same transition for scripts and the native driver. -/
def interface : Interface (State σ μ ε ρ lim) μ ε ρ := ⟨step⟩

end LeanGtk.Mac.Backend
