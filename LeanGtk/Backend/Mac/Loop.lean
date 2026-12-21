import LeanGtk.Backend.Jobs
import LeanGtk.Backend.Mac.Backend

/-! # Single-window AppKit host scheduling (Plan.md §3.4, §4.10 B-9)

The shim owns the main thread. On its client worker, start once and
repeat perform until it returns a terminal result. Store every completed
state in a host reference. Read it back for cleanup in a finally block,
including on exceptions. A lexical binding may still hold the initial state.

Each action has its own typed response. Local task polls cap a native
wait at two milliseconds. Initial geometry has a ten-second deadline.
Opt-in menu replacement and appearance registration finish after the
frame upload and readback, before effects or further input. Native close
must clear both services, including after errors. Other desktop services
remain unsupported.
Presentation and optional byte comparison finish before another runtime
budget. Pump continuations before delivering the input held across a clock
sample. Alternate local replies with native records under sustained load.
-/
namespace LeanGtk.Mac.Loop
open LeanGtk.Backend

variable {σ μ ε ρ τ α : Type} {lim : Limits}

/-- Initial size in whole points. The first event supplies the actual
device dimensions. Durations and absolute clock readings are nanoseconds.
Stop after the first acknowledged frame plus the requested duration. -/
structure Config (μ : Type) (lim : Limits) where
  backend : Backend.Config μ lim
  size : Size := ⟨640,480⟩
  stopAfter : Option Duration := none
  checkFrames : Bool := false

/-- Exact arguments for a full premultiplied RGBA upload. -/
structure Frame where
  private mk ::
  width : UInt32
  height : UInt32
  pixels : ByteArray

/-- Count successful layer uploads and exact model-layer comparisons.
Neither count establishes screen scanout. -/
structure Stats where
  frames : Nat := 0
  checked : Nat := 0
  code : UInt32 := 0
  deriving Repr, DecidableEq

/-- A next step. Only the poll operation accepts native event bytes.
After opening, the caller owns the window until cleanup. -/
inductive Action (μ ε ρ τ α : Type) where
  | openWindow (width height : UInt32) (title : String) (next : α)
  | poll (ms : UInt32) (resume : Option ByteArray → Instant → α)
  | present (frame : Frame) (resume : Instant → α)
  | readback (frame : Frame) (resume : ByteArray → α)
  | service (request : Service.Request) (resume : ByteArray → α)
  | job (work : Jobs.Work Unit μ ε ρ τ α)
  | advance (next : α)
  | done (stats : Stats)

private abbrev Session (σ μ ε ρ : Type) (lim : Limits) :=
  Backend.State σ μ ε ρ lim × LeanGtk.Backend.Output μ ε

private inductive Phase (σ μ ε ρ : Type) (lim : Limits) where
  | opening (width height : UInt32) (title : String)
  | geometry (deadline : Instant)
  | running (session : Session σ μ ε ρ lim)

/-- Opaque scheduler state. The only retained native input is one
fixed-size record, validated by the backend before event delivery. -/
structure State (σ μ ε ρ τ : Type) (lim : Limits) where
  private mk ::
  private launch : ByteArray → Instant → Result (Session σ μ ε ρ lim)
  private phase : Phase σ μ ε ρ lim
  private now : Instant := 0
  private stopAfter : Option Duration
  private stopAt : Option Instant := none
  private checkFrames : Bool
  private frame : Option Frame := none
  private verify : Option Frame := none
  private requests : List Service.Request := []
  private work : List (Jobs.Command Unit μ ε) := []
  private jobs : Jobs.State Unit μ ρ τ lim := {}
  private staged : Option (HostInput μ ρ) := none
  private probed : Bool := false
  private preferReply : Bool := false
  stats : Stats := {}

/-- Check the shim's fixed limits before narrowing to the native ABI.
Initial geometry and title come from the program's only window. -/
def start (p : Program σ μ ε ρ) (cfg : Config μ lim) (mode : Runtime.Mode μ := .ordinary)
    (services : Service.Config σ μ := {}) :
    Result (State σ μ ε ρ τ lim) := do
  let scene := p.scene p.init.1
  if !scene.additional.isEmpty then throw (.unsupported "AppKit requires a single window")
  if scene.title.utf8ByteSize > 4096 || scene.title.contains (Char.ofNat 0) then
    throw (.invalidArgument "invalid AppKit title")
  lim.check .paragraphBytes scene.title.utf8ByteSize
  lim.check .displayReply 128
  let size ← scene.options.openingSize cfg.size lim
  let w := (Scale.one.edge size.w).toNat
  let h := (Scale.one.edge size.h).toNat
  Limits.default.check .side (max w h)
  return {
    launch := fun b t => Backend.start p cfg.backend b mode t services
    phase := .opening w.toUInt32 h.toUInt32 scene.title
    stopAfter := cfg.stopAfter,checkFrames := cfg.checkFrames }

/-- Relative delay for the native wait. Zero polls, every positive
fraction rounds up and distant deadlines saturate instead of wrapping. -/
def timeout (now : Instant) (deadline : Option Instant) : UInt32 :=
  match deadline with
  | none => 0xffffffff
  | some t => (min 0xffffffff ((t-now+999999)/1000000)).toUInt32

private def checkedFrame (op : PresentOp) : Result Frame := do
  let r := op.rect
  let w := r.x1.toNat
  let h := r.y1.toNat
  Limits.default.check .side (max w h)
  if r.x0 != 0 || r.y0 != 0 || w == 0 || h == 0 || op.format != .rgba ||
      op.bytes.size != 4*w*h then throw (.protocol "AppKit" "expected a complete RGBA surface")
  return ⟨w.toUInt32,h.toUInt32,op.bytes⟩

private def State.install (s : State σ μ ε ρ τ lim) (session : Session σ μ ε ρ lim) :
    Result (State σ μ ε ρ τ lim) := do
  let #[out] := session.2.outputs | throw (.protocol "AppKit" "expected one runtime budget")
  if let e::_ := out.errors then throw e
  for r in out.records do
    if r.request matches .privileged .. | .clipboardRead _ | .announce _ then
      throw (.unsupported "AppKit desktop services")
  let frame ← match out.present with
    | #[] => pure none
    | #[op] => some <$> checkedFrame op
    | _ => throw (.protocol "AppKit" "multiple frames per budget")
  return {s with
    phase := .running session,frame,requests := session.1.requests,work := Jobs.commands () out}

private def State.step (s : State σ μ ε ρ τ lim) (b : Backend.State σ μ ε ρ lim)
    (input : HostInput μ ρ) : Result (State σ μ ε ρ τ lim) := do
  s.install (← Backend.step b input)

private def State.geometry (s : State σ μ ε ρ τ lim) (deadline : Instant)
    (bytes : Option ByteArray) (sample : Instant) : Result (State σ μ ε ρ τ lim) := do
  let now := max s.now sample
  let some b := bytes | do
    if now ≥ deadline then throw (.protocol "AppKit" "initial geometry timed out")
    return {s with now}
  State.install {s with now} (← s.launch b now)

private def State.wake (s : State σ μ ε ρ τ lim) (b : Backend.State σ μ ε ρ lim)
    (bytes : Option ByteArray) (sample : Instant) : Result (State σ μ ε ρ τ lim) := do
  let now := max s.now sample
  let s := {s with now,probed := false}
  if s.stopAt.any (· ≤ now) then
    return ← State.step {s with stopAt := none} b (.native (.window .closed))
  if let some record := bytes then
    if record.size != 128 then throw (.protocol "AppKit" "wrong native event length")
    return ← State.step {s with staged := some (.display record),preferReply := true} b (.clock now)
  if let some (reply,jobs) := s.jobs.pop then
    return ← State.step {s with jobs,staged := some reply.single,preferReply := false} b (.clock now)
  s.step b (.clock now)

private def State.running (s : State σ μ ε ρ τ lim) (b : Backend.State σ μ ε ρ lim)
    (out : Output μ ε) : Result (Action μ ε ρ τ (Result (State σ μ ε ρ τ lim))) := do
  let now := s.now
  if let some f := s.verify then
    return .readback f fun bytes =>
      if bytes == f.pixels then .ok {s with verify := none,stats.checked := s.stats.checked+1}
      else .error (.protocol "AppKit" "layer readback mismatch")
  if let some f := s.frame then
    return .present f fun t =>
      let t := max now t
      let stopAt := if s.stats.frames == 0 then s.stopAfter.map (t+·) else s.stopAt
      .ok {s with
        now := t,stopAt,frame := none,stats.frames := s.stats.frames+1
        verify := if s.checkFrames then some f else none}
  if let req::rest := s.requests then
    return .service req fun bytes => do
      req.check bytes
      return {s with requests := rest}
  if let cmd::rest := s.work then
    return .job (← s.jobs.issue cmd fun jobs => .ok {s with work := rest,jobs})
  if let some code := out.exit then return .done {s.stats with code}
  if out.more then return .advance (s.step b .pump)
  if s.stopAt.any (· ≤ now) then
    return .advance (State.step {s with staged := none,stopAt := none} b (.native (.window .closed)))
  if let some input := s.staged then
    return .advance (State.step {s with staged := none} b input)
  if !s.probed && s.jobs.running then
    return .job (s.jobs.probe fun jobs => .ok {s with jobs,probed := true})
  if s.preferReply && s.jobs.pending then return .advance (s.wake b none now)
  let job := if s.jobs.running then some (now+2000000) else none
  let deadline := [out.wakeAt,s.stopAt,job].reduceOption.min?
  return .poll (if s.jobs.pending then 0 else timeout now deadline) (s.wake b)

/-- Choose a single checked action. The caller must use its continuation
once, after completing the action. A spurious wake simply resamples time. -/
def State.plan (state : State σ μ ε ρ τ lim) (sample : Instant) :
    Result (Action μ ε ρ τ (Result (State σ μ ε ρ τ lim))) := do
  let now := max state.now sample
  let s := {state with now}
  match s.phase with
  | .opening w h title =>
    return .openWindow w h title (.ok {s with phase := .geometry (now+10000000000)})
  | .geometry deadline => return .poll (timeout now (some deadline)) (s.geometry deadline)
  | .running (b,out) => s.running b out

/-- Native bindings for the serialized worker. The readback budget is
exactly one submitted frame and is requested only in verification mode. -/
structure Ops (m : Type → Type) (μ ε ρ τ : Type) where
  now : m Instant
  openWindow : UInt32 → UInt32 → String → m Unit
  closeWindow : m Unit
  next : UInt32 → m (Option ByteArray)
  present : UInt32 → UInt32 → ByteArray → m Unit
  readback : UInt32 → UInt32 → UInt32 → m ByteArray
  jobs : Jobs.Ops m μ ε ρ τ

variable {m : Type → Type} [Monad m]

/-- Interpret one turn. Return terminal statistics on the left or the
next scheduler state on the right. Native exceptions unwind to the host.
For opt-in services, use Service.send or Request.packet and enforce the response budget
(zero bytes for menu and appearance) at the native boundary. -/
def perform (ops : Ops m μ ε ρ τ) (s : State σ μ ε ρ τ lim)
    (service : Option (Service.Request → m ByteArray) := none) :
    m (Result (Sum Stats (State σ μ ε ρ τ lim))) := do
  match s.plan (← ops.now) with
  | .error e => return .error e
  | .ok action =>
    let result ← match action with
      | .done stats => return .ok (.inl stats)
      | .advance next => pure next
      | .service req resume => do
        let some send := service | return .error (.unsupported "missing AppKit service binding")
        pure (resume (← send req))
      | .job work => Jobs.perform ops.jobs work
      | .openWindow w h title next => do ops.openWindow w h title; pure next
      | .present f resume => do
        ops.present f.width f.height f.pixels
        pure (resume (← ops.now))
      | .readback f resume => do
        pure (resume (← ops.readback f.width f.height f.pixels.size.toUInt32))
      | .poll ms resume => do
        let bytes ← ops.next ms
        pure (resume bytes (← ops.now))
    return Sum.inr <$> result

/-- Run exactly once on normal return and failures, using the last
completed state. Never close a window whose open operation failed. -/
def cleanup [MonadFinally m] (ops : Ops m μ ε ρ τ) (s : State σ μ ε ρ τ lim) : m Unit := do
  try s.jobs.cleanup ops.jobs
  finally unless s.phase matches .opening .. do ops.closeWindow

end LeanGtk.Mac.Loop
