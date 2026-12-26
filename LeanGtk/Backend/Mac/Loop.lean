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
must clear all services including pending panels, even on errors. Pasteboard
calls complete synchronously. Poll an outstanding panel once per event
cycle so the window can still process timers, tasks and close requests.
Once a frame is shown, the window gets the title and the size bounds of the
view in that frame, before services, effects or further input.
Presentation and optional byte comparison finish before another runtime
budget. Mac.Surfaces decides how a frame reaches the layer. Pump
continuations before delivering the input held across a clock sample. Alternate local replies with native records under sustained load.
-/
namespace LeanGtk.Mac.Loop
open LeanGtk.Backend

variable {σ μ ε ρ τ α : Type} {lim : Limits}

/-- Initial size in whole points. The first event supplies the actual
device dimensions. Durations and absolute clock readings are nanoseconds.
Stop after the first acknowledged frame plus the requested duration. -/
structure Config (μ : Type) (lim : Limits) where
  /-- Fonts, background and the other settings of the runtime. -/
  backend : Backend.Config μ lim
  /-- Size of the content, in points, for a window without `WindowOptions.initial`. -/
  size : Size := ⟨640,480⟩
  /-- Close the window this many nanoseconds after the first frame. `none` runs until the program
  ends. -/
  stopAfter : Option Duration := none
  /-- Read every frame back and compare it with what was drawn. A difference ends the run with an
  error. For tests. -/
  checkFrames : Bool := false
  /-- Show frames through reused surfaces. Without them every frame copies the
  whole image, as it also does when no surface can be had. -/
  layerSurfaces : Bool := true

/-- A complete premultiplied RGBA frame. The damage covers what changed since
the frame presented before. -/
structure Frame where
  private mk ::
  width : UInt32
  height : UInt32
  pixels : ByteArray
  damage : IRect

/-- Count successful layer uploads and exact model-layer comparisons.
Neither count establishes screen scanout. The other frames went through the
image path. -/
structure Stats where
  /-- Number of frames shown. -/
  frames : Nat := 0
  /-- Frames that were read back and found equal. Zero without `Config.checkFrames`. -/
  checked : Nat := 0
  /-- The exit code. 0 is a normal end. -/
  code : UInt32 := 0
  /-- Frames shown through a surface. -/
  surfaces : Nat := 0
  /-- Those among them whose surface had shown an earlier frame. -/
  reused : Nat := 0
  /-- Commands that were refused or that this driver cannot carry out, records of `Service.optional`
  that were refused, and paths of file panels that were refused. They do not end the run. -/
  refused : Nat := 0
  /-- Why the first of them was. -/
  refusal : Option Error := none
  deriving Repr, DecidableEq

/-- Count refused commands and keep the first reason. -/
def Stats.refuse (s : Stats) (reasons : List Error) : Stats :=
  {s with refused := s.refused + reasons.length,refusal := s.refusal <|> reasons.head?}

/-- What a view asks of its window besides the picture. Sizes are of the content, in whole points. -/
structure Settings where
  /-- Text of the title bar. -/
  title : String
  /-- Smallest width and height. Zero sets no bound. -/
  least : UInt32 × UInt32 := (0,0)
  /-- Largest width and height. Zero sets no bound. -/
  most : UInt32 × UInt32 := (0,0)
  deriving DecidableEq, Repr

/-- Read them off a scene, after checking them. -/
def Settings.of (lim : Limits) (scene : Scene μ) : Result Settings := do
  if scene.title.utf8ByteSize > 4096 || scene.title.contains (Char.ofNat 0) then
    throw (.invalidArgument "invalid AppKit title")
  lim.check .paragraphBytes scene.title.utf8ByteSize
  scene.options.validate lim .one
  let sides := fun (s : Option Size) => match s with
    | none => ((0,0) : UInt32 × UInt32)
    | some s => ((Scale.one.edge s.w).toNat.toUInt32,(Scale.one.edge s.h).toNat.toUInt32)
  return ⟨scene.title,sides scene.options.minimum,sides scene.options.maximum⟩

/-- A next step. Only the poll operation accepts native event bytes.
After opening, the caller owns the window until cleanup. -/
inductive Action (μ ε ρ τ α : Type) where
  | openWindow (width height : UInt32) (title : String) (next : α)
  /-- Give the window its title and bounds. -/
  | configure (settings : Settings) (next : α)
  | poll (ms : UInt32) (resume : Option ByteArray → Instant → α)
  | present (frame : Frame) (resume : Instant → α)
  | readback (frame : Frame) (resume : ByteArray → α)
  | service (request : Service.Request) (resume : ByteArray → α)
  | accessibility (publication : Ax.Publication) (next : α)
  | transfer (request : Service.TransferCall) (budget : UInt32) (resume : ByteArray → α)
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
bounded native record, validated by the backend before event delivery. -/
structure State (σ μ ε ρ τ : Type) (lim : Limits) where
  private mk ::
  private launch : ByteArray → Instant → Result (Session σ μ ε ρ lim)
  private phase : Phase σ μ ε ρ lim
  /-- What the view of a model asks of the window. -/
  asks : σ → Result Settings
  /-- What the window has. -/
  settings : Settings
  private wanted : Settings
  private now : Instant := 0
  private stopAfter : Option Duration
  private stopAt : Option Instant := none
  private checkFrames : Bool
  private frame : Option Frame := none
  private surfaces : Surfaces.Pool := {}
  private verify : Option Frame := none
  private accessibility : Option Ax.Publication := none
  private requests : List Service.Request := []
  private work : List (Sum (Jobs.Command Unit μ ε) (Commands.Receipt μ ε)) := []
  private board : Pasteboard.State μ lim := .empty μ lim
  private panels : Panels.State lim := .empty lim
  private panelProbed : Bool := false
  private replies : List μ := []
  private delivering : Bool := false
  private delivered : Bool := false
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
  let _ ← Settings.of lim scene
  lim.check .displayReply 128
  let size ← scene.options.openingSize cfg.size lim
  let w := (Scale.one.edge size.w).toNat
  let h := (Scale.one.edge size.h).toNat
  Limits.default.check .side (max w h)
  return {
    launch := fun b t => Backend.start p cfg.backend b mode t services
    phase := .opening w.toUInt32 h.toUInt32 scene.title
    asks := fun m => Settings.of lim (p.scene m)
    settings := {title := scene.title},wanted := {title := scene.title}
    stopAfter := cfg.stopAfter,checkFrames := cfg.checkFrames }

/-- Relative delay for the native wait. Zero polls, every positive
fraction rounds up and distant deadlines saturate instead of wrapping. -/
def timeout (now : Instant) (deadline : Option Instant) : UInt32 :=
  match deadline with
  | none => 0xffffffff
  | some t => (min 0xffffffff ((t-now+999999)/1000000)).toUInt32

private def checkedFrame (op : PresentOp) (damage : IRect) : Result Frame := do
  let r := op.rect
  let w := r.x1.toNat
  let h := r.y1.toNat
  Limits.default.check .side (max w h)
  if r.x0 != 0 || r.y0 != 0 || w == 0 || h == 0 || op.format != .rgba ||
      op.bytes.size != 4*w*h then throw (.protocol "AppKit" "expected a complete RGBA surface")
  return ⟨w.toUInt32,h.toUInt32,op.bytes,damage⟩

private def submission (present : Array PresentOp) (damage : IRect) : Result (Option Frame) :=
  match present.toList with
  | [] => .ok none
  | [op] => some <$> checkedFrame op damage
  | _ => .error (.protocol "AppKit" "multiple frames per budget")

/-- Why AppKit does not carry out an accepted command. Text that is dragged inside the window is
the runtime's own work. -/
def declined (r : Commands.Receipt μ ε) : Option Error :=
  match r.request with
  | .announce _ | .privileged _ (.openURI _) | .privileged _ (.notify _)
  | .privileged _ (.removeNotification _) => some (.unsupported "AppKit desktop services")
  | _ => none

-- Jobs and native transfers in command order, then the cancellations.
private def handoff (out : HostOutput μ ε) :
    List (Sum (Jobs.Command Unit μ ε) (Commands.Receipt μ ε)) :=
  (out.records.filterMap fun r => match r.request with
    | .app id e => some (.inl (.effect () id e))
    | .task id job => some (.inl (.launch () id job))
    | .privileged _ (.clipboardWrite _) | .clipboardRead _ | .privileged _ (.openDialog _) =>
      some (.inr r)
    | _ => none) ++ out.cancelTasks.map fun id => .inl (.cancel () id)

/-- Take over the result of one backend step: its frame, its work and its diagnostics. The first
error that is not the refusal of a command ends the loop. Refused commands are only counted. -/
def State.install (s : State σ μ ε ρ τ lim)
    (session : Backend.State σ μ ε ρ lim × LeanGtk.Backend.Output μ ε) :
    Result (State σ μ ε ρ τ lim) := do
  let [out] := session.2.outputs.toList | throw (.protocol "AppKit" "expected one runtime budget")
  if let e::_ := out.failures then throw e
  let frame ← submission out.present session.1.damage
  let wanted ← if out.published then s.asks session.1.runtime.model else .ok s.wanted
  return {s with
    phase := .running session,frame,wanted,accessibility := session.1.accessibility,requests := session.1.requests
    work := handoff out,stats := s.stats.refuse (out.refusals ++ out.records.filterMap declined)}

private def State.step (s : State σ μ ε ρ τ lim) (b : Backend.State σ μ ε ρ lim)
    (input : HostInput μ ρ) : Result (State σ μ ε ρ τ lim) := do
  let next ← Backend.step b input
  {s with stats := s.stats.refuse next.1.refused}.install next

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
  let s := {s with now,probed := false,panelProbed := false,delivered := false}
  if s.stopAt.any (· ≤ now) then
    return ← State.step {s with stopAt := none} b (.native (.window .closed))
  if let some record := bytes then
    if record.size > Service.inputLimit lim b.services.accessibility ||
        (record.size != 128 && !(b.services.accessibility && Service.isAction record)) then
      throw (.protocol "AppKit" "wrong native event length")
    return ← State.step {s with staged := some (.display record),preferReply := true} b (.clock now)
  if let some (reply,jobs) := s.jobs.pop then
    return ← State.step {s with jobs,staged := some reply.single,preferReply := false} b (.clock now)
  s.step b (.clock now)

private def State.enqueue (s : State σ μ ε ρ τ lim) (msg : μ) :
    Result (State σ μ ε ρ τ lim) := do
  Transfer.check lim .eventQueue (s.replies.length + 1)
  return {s with replies := s.replies ++ [msg]}

private abbrev Turn (σ μ ε ρ τ : Type) (lim : Limits) :=
  Action μ ε ρ τ (Result (State σ μ ε ρ τ lim))

private def call (request : Service.TransferCall)
    (resume : ByteArray → Result (State σ μ ε ρ τ lim)) : Turn σ μ ε ρ τ lim :=
  let cap := request.budget lim
  .transfer request cap fun bytes =>
    if bytes.size > cap.toNat then .error (.protocol "AppKit" "oversized transfer reply")
    else resume bytes

private def State.panelResult (s : State σ μ ε ρ τ lim) (notify : Panels.Completion → μ)
    (bytes : ByteArray) : Result (State σ μ ε ρ τ lim) := do
  if bytes.isEmpty then return s
  let (panels,result) ← s.panels.receive bytes
  let some result := result | return s
  State.enqueue {s with panels,stats := s.stats.refuse panels.refusal.toList} (notify result)

private def State.refuse (s : State σ μ ε ρ τ lim) (reason : Error) :
    Result (Turn σ μ ε ρ τ lim) :=
  .ok (.advance (.ok {s with stats := s.stats.refuse [reason]}))

private def State.issue (s : State σ μ ε ρ τ lim) (b : Backend.State σ μ ε ρ lim)
    (r : Commands.Receipt μ ε) : Result (Turn σ μ ε ρ τ lim) := do
  if b.runtime.closed || b.runtime.closing then return .advance (.ok s)
  let c ← b.transferClock s.now
  match r.request with
  | .privileged token (.openDialog d) =>
    let some notify := b.services.panel | return ← s.refuse (.unsupported "AppKit panels")
    if s.panels.pending.isSome || (c.ledger.deadline? lim token).isNone then
      return .advance (s.enqueue (notify (.failed d)))
    let (panels,packet) ← s.panels.dispatch c r
    return call (.submit packet) (State.panelResult {s with panels,panelProbed := true} notify)
  | .privileged _ (.clipboardWrite _) | .clipboardRead _ =>
    unless b.services.pasteboard do return ← s.refuse (.unsupported "AppKit pasteboard")
    -- A frame or another transfer may have taken longer than the activation lasts.
    if let .privileged token _ := r.request then
      if (c.ledger.deadline? lim token).isNone then return ← s.refuse Cmd.denied
    let (waiting,packet) ← s.board.dispatch c r
    return call (.submit packet) fun bytes => do
      let (board,some result) ← waiting.receive bytes
        | throw (.protocol "AppKit" "missing pasteboard reply")
      let s := {s with board}
      match result with
      | .pasted msg => s.enqueue msg
      | .copied | .cancelled | .failed => return s
  | _ => throw (.protocol "AppKit" "unexpected transfer receipt")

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
  if s.wanted ≠ s.settings then
    return .configure s.wanted (.ok {s with settings := s.wanted})
  if let req::rest := s.requests then
    return .service req fun bytes => do
      req.check bytes
      return {s with requests := rest}
  if let some publication := s.accessibility then
    return .accessibility publication (.ok {s with accessibility := none})
  if let .inr receipt::rest := s.work then
    return ← State.issue {s with work := rest} b receipt
  if let .inl cmd::rest := s.work then
    return .job (← s.jobs.issue cmd fun jobs => .ok {s with work := rest,jobs})
  if b.runtime.closed || b.runtime.closing || out.exit.isSome then
    let (panels,cancel) := s.panels.cancel s.panels.serial
    if let some (packet,_) := cancel then
      return call (.revoke packet) fun _ => .ok {s with panels,replies := [],delivering := false}
  if let some code := out.exit then return .done {s.stats with code}
  if out.more then return .advance (s.step b .pump)
  if s.stopAt.any (· ≤ now) then
    return .advance (State.step {s with staged := none,stopAt := none} b (.native (.window .closed)))
  if let some input := s.staged then
    return .advance (State.step {s with staged := none} b input)
  if !b.runtime.closing && !b.runtime.closed then
    -- Offer native input between completions, including when a paste
    -- callback immediately requests another paste.
    if let msg::rest := (if s.delivered then [] else s.replies) then
      if !s.delivering then
        return .advance (State.step {s with delivering := true} b (.clock now))
      return .advance do
        State.install {s with replies := rest,delivering := false,delivered := true} (← b.deliver msg)
    if !s.panelProbed && s.panels.pending.isSome then
      let some notify := b.services.panel | throw (.protocol "AppKit" "missing panel handler")
      return call (.pollPanel s.panels.serial) (State.panelResult {s with panelProbed := true} notify)
  if !s.probed && s.jobs.running then
    return .job (s.jobs.probe fun jobs => .ok {s with jobs,probed := true})
  if s.preferReply && s.jobs.pending then return .advance (s.wake b none now)
  let job := if s.jobs.running then some (now+2000000) else none
  let panel := if s.panels.pending.isSome then some (now+16000000) else none
  let deadline := [out.wakeAt,s.stopAt,job,panel].reduceOption.min?
  return .poll (if s.jobs.pending || (!s.replies.isEmpty && !b.runtime.closing) then 0 else timeout now deadline) (s.wake b)

@[noinline] private def geometryTimeout : Duration := 10000000000

/-- Choose a single checked action. The caller must use its continuation
once, after completing the action. A spurious wake simply resamples time. -/
def State.plan (state : State σ μ ε ρ τ lim) (sample : Instant) :
    Result (Action μ ε ρ τ (Result (State σ μ ε ρ τ lim))) := do
  let now := max state.now sample
  let s := {state with now}
  match s.phase with
  | .opening w h title =>
    return .openWindow w h title (.ok {s with phase := .geometry (now+geometryTimeout)})
  | .geometry deadline => return .poll (timeout now (some deadline)) (s.geometry deadline)
  | .running (b,out) => s.running b out

/-- The frame that was drawn and is still to be shown. -/
def State.owed (s : State σ μ ε ρ τ lim) : Option Frame :=
  match s.phase with
  | .running _ => s.frame
  | _ => none

/-- The frame that was shown and is still to be compared. -/
def State.unchecked (s : State σ μ ε ρ τ lim) : Option Frame :=
  match s.phase with
  | .running _ => s.verify
  | _ => none

/-- What the shown view asks of the window and the window does not have yet. -/
def State.unset (s : State σ μ ε ρ τ lim) : Option Settings :=
  match s.phase with
  | .running _ => if s.wanted = s.settings then none else some s.wanted
  | _ => none

/-- A comparison comes before everything else, and a waiting frame right after it. -/
theorem State.plan_frame (s : State σ μ ε ρ τ lim) (t : Instant) (w : Settings)
    (h : s.unset = some w) :
    (∀ g, s.unchecked = some g → ∃ r, s.plan t = .ok (.readback g r)) ∧
    (s.unchecked = none → ∀ f, s.owed = some f → ∃ r, s.plan t = .ok (.present f r)) := by
  unfold State.unset at h
  split at h
  next session e =>
    refine ⟨fun g u => ?_,fun u f o => ?_⟩
    · simp only [State.unchecked,e] at u
      exact ⟨_,by simp only [State.plan,State.running,e,u]; rfl⟩
    · simp only [State.owed,State.unchecked,e] at u o
      exact ⟨_,by simp only [State.plan,State.running,e,u,o]; rfl⟩
  next => contradiction

/-- With no frame waiting, the window is given what it lacks before anything else. -/
theorem State.plan_unset (s : State σ μ ε ρ τ lim) (t : Instant) (w : Settings)
    (h : s.unset = some w) (o : s.owed = none) (u : s.unchecked = none) :
    ∃ n, s.plan t = .ok (.configure w (.ok n)) ∧ n.unset = none ∧ n.settings = w := by
  unfold State.unset at h
  split at h
  next session e =>
    simp only [State.owed,State.unchecked,e] at o u
    split at h
    next => contradiction
    next ne =>
      cases h
      exact ⟨_,by simp only [State.plan,State.running,e,o,u,ne_eq,ne,not_false_eq_true,↓reduceIte]; rfl,by simp [State.unset],rfl⟩
  next => contradiction

/-- Taking over a budget that published a view asks for what this view wants. -/
theorem State.install_asks (s n : State σ μ ε ρ τ lim) (b : Backend.State σ μ ε ρ lim)
    (o : LeanGtk.Backend.Output μ ε) (out : HostOutput μ ε) (one : o.outputs = #[out])
    (h : s.install (b,o) = .ok n) :
    n.asks = s.asks ∧ n.settings = s.settings ∧ (out.published = true →
      ∃ w, s.asks b.runtime.model = .ok w ∧ n.unset = if w = s.settings then none else some w) := by
  have single : o.outputs.toList = [out] := by rw [one]
  simp only [State.install,single,bind,Except.bind,pure,Except.pure] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h
       refine ⟨rfl,rfl,fun p => ?_⟩
       simp_all [State.unset])

/-- Native bindings for the serialized worker. The readback budget is
exactly one submitted frame and is requested only in verification mode. -/
structure Ops (m : Type → Type) (μ ε ρ τ : Type) where
  now : m Instant
  openWindow : UInt32 → UInt32 → String → m Unit
  closeWindow : m Unit
  /-- Give the open window its title and bounds. -/
  configure : Settings → m Unit
  next : UInt32 → m (Option ByteArray)
  present : UInt32 → UInt32 → ByteArray → m Unit
  readback : UInt32 → UInt32 → UInt32 → m ByteArray
  jobs : Jobs.Ops m μ ε ρ τ

variable {m : Type → Type} [Monad m]

/-- Show one frame through a reused surface if the host offers them. -/
private def show' (ops : Ops m μ ε ρ τ) (surfaces : Option (Surfaces.Ops m)) (f : Frame)
    (p : Surfaces.Pool) : m (Surfaces.Pool × Surfaces.Outcome) := do
  if let some native := surfaces then
    if size : f.pixels.size = 4 * f.width.toNat * f.height.toNat then
      return ← Surfaces.present lim native ops.present p
        ⟨f.width.toNat,f.height.toNat,f.pixels,size⟩ f.damage
  ops.present f.width f.height f.pixels
  return ({},.image)

private def State.showed (s : State σ μ ε ρ τ lim) (r : Surfaces.Pool × Surfaces.Outcome) :
    State σ μ ε ρ τ lim :=
  {s with
    surfaces := r.1
    stats.surfaces := s.stats.surfaces + if r.2 = .image then 0 else 1
    stats.reused := s.stats.reused + if r.2 = .reused then 1 else 0}

/-- Interpret one turn. Return terminal statistics on the left or the
next scheduler state on the right. Native exceptions unwind to the host.
For opt-in services, use Service.send or Request.packet and enforce the response budget
(zero bytes for menu and appearance) at the native boundary. Without surface
operations every frame takes the image path. -/
def perform (ops : Ops m μ ε ρ τ) (s : State σ μ ε ρ τ lim)
    (service : Option (Service.Request → m ByteArray) := none)
    (transfer : Option (Service.TransferCall → UInt32 → m ByteArray) := none)
    (accessibility : Option (UInt64 → Ax.Rows → m Unit) := none)
    (surfaces : Option (Surfaces.Ops m) := none) :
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
      | .accessibility publication next => do
        let some publish := accessibility | return .error (.unsupported "missing AppKit AX binding")
        publish publication.revision publication.rows
        pure next
      | .transfer req budget resume => do
        let some send := transfer | return .error (.unsupported "missing AppKit transfer binding")
        pure (resume (← send req budget))
      | .job work => Jobs.perform ops.jobs work
      | .openWindow w h title next => do ops.openWindow w h title; pure next
      | .configure settings next => do ops.configure settings; pure next
      | .present f resume => do
        let shown ← show' (lim := lim) ops surfaces f s.surfaces
        pure ((resume (← ops.now)).map (·.showed shown))
      | .readback f resume => do
        let raw ← ops.readback f.width f.height f.pixels.size.toUInt32
        pure (resume (s.surfaces.decode raw))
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
