import LeanGtk.Backend.Jobs
import LeanGtk.Backend.Mac.Backend
import LeanGtk.Backend.Mac.Files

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

A record about files from outside waits until everything before it is done. For files over the window the
shim then gets the answer of the view that is shown at that place. For a drop the names are fetched, and
the message of that view is delivered at once. For files opened with the app the names are fetched too, and
one message for each file joins the queue of replies, which are delivered one at a time in order. Whatever is
wrong with a record or with the names is counted and does not end the run.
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
  that were refused, paths of file panels that were refused, and records and names of files from outside
  that were refused. They do not end the run. -/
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
  /-- Fetch the names of this drop, at most so many bytes. `none` if the host cannot. -/
  | files (serial : UInt32) (budget : UInt32) (resume : Option ByteArray → α)
  /-- The same for files that were opened with the app. -/
  | opened (serial : UInt32) (budget : UInt32) (resume : Option ByteArray → α)
  /-- Tell the shim whether the view at the last place that it reported takes files. The answer is
  false if the host cannot. -/
  | dragAnswer (takes : Bool) (resume : Bool → α)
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
  /-- What the shim reported last about files from outside, until it is dealt with. -/
  notice : Option Files.Notice := none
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

/-- Take note of a record about files from outside. `none` for any other record. A bad one is counted. -/
def State.note (s : State σ μ ε ρ τ lim) (record : ByteArray) : Option (State σ μ ε ρ τ lim) :=
  match Files.notice? lim record with
  | .ok none => none
  | .ok (some n) => some {s with notice := some n}
  | .error e => some {s with stats := s.stats.refuse [e]}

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
    if record.size = 128 then
      if let some s := s.note record then return ← State.step {s with preferReply := true} b (.clock now)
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

/-- Take over the names of a drop. Refused names are counted. A place where no view takes files is no
error: the drop has no effect. -/
def State.dropped (s : State σ μ ε ρ τ lim) (b : Backend.State σ μ ε ρ lim) (serial : UInt32)
    (place : Point) (reply : Option ByteArray) : Result (State σ μ ε ρ τ lim) :=
  let s := {s with notice := none}
  let files := match reply with
    | some bytes => Files.receive lim serial bytes
    | none => .error (.unsupported "AppKit file drops")
  match files with
  | .error e => .ok {s with stats := s.stats.refuse [e]}
  | .ok files => match Files.message b place files with
    | none => .ok s
    | some msg => do s.install (← b.deliver msg)

/-- Take over the names of files that were opened with the app: one message for each joins the queue. If
anything is wrong with one of them, or there is no handler, all are refused, which counts once. -/
def State.opened (s : State σ μ ε ρ τ lim) (b : Backend.State σ μ ε ρ lim) (serial : UInt32)
    (reply : Option ByteArray) : State σ μ ε ρ τ lim :=
  let s := {s with notice := none}
  let files := match reply with
    | some bytes => Files.receive lim serial bytes
    | none => .error (.unsupported "files opened with the app")
  match files.bind (Files.opened lim b.services.opened s.replies.length) with
  | .error e => {s with stats := s.stats.refuse [e]}
  | .ok msgs => {s with replies := s.replies ++ msgs}

/-- What to do about a record. A window that is closing takes no files. -/
private def State.attend (s : State σ μ ε ρ τ lim) (b : Backend.State σ μ ε ρ lim) :
    Files.Notice → Turn σ μ ε ρ τ lim
  | .dropped serial place =>
    if b.runtime.closed || b.runtime.closing then .advance (.ok {s with notice := none})
    else .files serial (Files.budget lim) (s.dropped b serial place)
  | .opened serial =>
    if b.runtime.closed || b.runtime.closing then
      .advance (.ok {s with notice := none,stats := s.stats.refuse [.unsupported "files for a window that closes"]})
    else .opened serial (Files.budget lim) fun reply => .ok (s.opened b serial reply)
  | n =>
    let takes := !b.runtime.closed && !b.runtime.closing && Files.answer b n == some true
    .dragAnswer takes fun told => .ok {s with
      notice := none
      stats := if told then s.stats else s.stats.refuse [.unsupported "AppKit drag answers"]}

/-- The rest of `running`, when everything that a budget left is done. -/
private def State.ready (s : State σ μ ε ρ τ lim) (b : Backend.State σ μ ε ρ lim)
    (out : Output μ ε) : Result (Action μ ε ρ τ (Result (State σ μ ε ρ τ lim))) := do
  let now := s.now
  if s.stopAt.any (· ≤ now) then
    return .advance (State.step {s with staged := none,stopAt := none} b (.native (.window .closed)))
  if let some input := s.staged then
    return .advance (State.step {s with staged := none} b input)
  if let some n := s.notice then return s.attend b n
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
  s.ready b out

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

/-- The window's program, once the window is open. If no frame is owed, its view is the one that is shown. -/
def State.program (s : State σ μ ε ρ τ lim) : Option (Backend.State σ μ ε ρ lim) :=
  match s.phase with
  | .running (b,_) => some b
  | _ => none

private theorem State.issue_files (s : State σ μ ε ρ τ lim) (b : Backend.State σ μ ε ρ lim)
    (r : Commands.Receipt μ ε) (serial cap : UInt32)
    (resume : Option ByteArray → Result (State σ μ ε ρ τ lim)) :
    s.issue b r ≠ .ok (.files serial cap resume) := by
  intro h
  simp only [State.issue,State.refuse,call,bind,Except.bind,pure,Except.pure] at h
  repeat' first
    | contradiction
    | (cases h; done)
    | split at h

private theorem State.ready_files (s : State σ μ ε ρ τ lim) (b : Backend.State σ μ ε ρ lim)
    (out : Output μ ε) (serial cap : UInt32) (resume : Option ByteArray → Result (State σ μ ε ρ τ lim))
    (h : s.ready b out = .ok (.files serial cap resume)) :
    ∃ place, s.notice = some (.dropped serial place) ∧ cap = Files.budget lim ∧
      resume = s.dropped b serial place := by
  simp only [State.ready,bind,Except.bind,pure,Except.pure] at h
  repeat' first
    | contradiction
    | (cases h; done)
    | split at h
  next n has =>
    cases n <;> simp only [State.attend] at h
    · split at h
      · cases h
      · cases h
        exact ⟨_,has,rfl,rfl⟩
    · split at h <;> cases h
    all_goals cases h

private theorem State.running_files (s : State σ μ ε ρ τ lim) (b : Backend.State σ μ ε ρ lim)
    (out : Output μ ε) (serial cap : UInt32) (resume : Option ByteArray → Result (State σ μ ε ρ τ lim))
    (h : s.running b out = .ok (.files serial cap resume)) :
    s.frame = none ∧ ∃ place, s.notice = some (.dropped serial place) ∧ cap = Files.budget lim ∧
      resume = s.dropped b serial place := by
  simp only [State.running,bind,Except.bind,pure,Except.pure] at h
  repeat' first
    | contradiction
    | (cases h; done)
    | exact absurd h (State.issue_files _ _ _ _ _ _)
    | split at h
  all_goals exact ⟨by cases k : s.frame <;> simp_all,State.ready_files _ _ _ _ _ _ h⟩

/-- Names are only asked for when a drop was reported, for its number, and after the frame is shown. The
reply is taken over by `State.dropped`, for the same program. -/
theorem State.plan_files (s : State σ μ ε ρ τ lim) (t : Instant) (serial cap : UInt32)
    (resume : Option ByteArray → Result (State σ μ ε ρ τ lim))
    (h : s.plan t = .ok (.files serial cap resume)) :
    ∃ place b, s.notice = some (.dropped serial place) ∧ s.program = some b ∧ s.owed = none ∧
      cap = Files.budget lim ∧ resume = State.dropped {s with now := max s.now t} b serial place := by
  unfold State.plan at h
  dsimp only at h
  split at h
  · cases h
  · cases h
  next b out e =>
    obtain ⟨owed,place,has,rfl,rfl⟩ := State.running_files _ _ _ _ _ _ h
    exact ⟨place,b,has,by simp [State.program,e],by simp [State.owed,e]; exact owed,rfl,rfl⟩

private theorem State.issue_opened (s : State σ μ ε ρ τ lim) (b : Backend.State σ μ ε ρ lim)
    (r : Commands.Receipt μ ε) (serial cap : UInt32)
    (resume : Option ByteArray → Result (State σ μ ε ρ τ lim)) :
    s.issue b r ≠ .ok (.opened serial cap resume) := by
  intro h
  simp only [State.issue,State.refuse,call,bind,Except.bind,pure,Except.pure] at h
  repeat' first
    | contradiction
    | (cases h; done)
    | split at h

private theorem State.ready_opened (s : State σ μ ε ρ τ lim) (b : Backend.State σ μ ε ρ lim)
    (out : Output μ ε) (serial cap : UInt32) (resume : Option ByteArray → Result (State σ μ ε ρ τ lim))
    (h : s.ready b out = .ok (.opened serial cap resume)) :
    s.notice = some (.opened serial) ∧ (b.runtime.closed || b.runtime.closing) = false ∧
      cap = Files.budget lim ∧ resume = fun reply => .ok (s.opened b serial reply) := by
  simp only [State.ready,bind,Except.bind,pure,Except.pure] at h
  repeat' first
    | contradiction
    | (cases h; done)
    | split at h
  next n has =>
    cases n <;> simp only [State.attend] at h
    · split at h <;> cases h
    · split at h
      · cases h
      next stays =>
        cases h
        exact ⟨has,by simpa using stays,rfl,rfl⟩
    all_goals cases h

private theorem State.running_opened (s : State σ μ ε ρ τ lim) (b : Backend.State σ μ ε ρ lim)
    (out : Output μ ε) (serial cap : UInt32) (resume : Option ByteArray → Result (State σ μ ε ρ τ lim))
    (h : s.running b out = .ok (.opened serial cap resume)) :
    s.frame = none ∧ s.notice = some (.opened serial) ∧
      (b.runtime.closed || b.runtime.closing) = false ∧
      cap = Files.budget lim ∧ resume = fun reply => .ok (s.opened b serial reply) := by
  simp only [State.running,bind,Except.bind,pure,Except.pure] at h
  repeat' first
    | contradiction
    | (cases h; done)
    | exact absurd h (State.issue_opened _ _ _ _ _ _)
    | split at h
  all_goals exact ⟨by cases k : s.frame <;> simp_all,State.ready_opened _ _ _ _ _ _ h⟩

/-- Names of opened files are only asked for when such files were reported, for their number, after the
frame is shown and while the window stays open. The reply is taken over by `State.opened`, for the same
program. With `State.plan_files` these are all the ways to ask for names. -/
theorem State.plan_opened (s : State σ μ ε ρ τ lim) (t : Instant) (serial cap : UInt32)
    (resume : Option ByteArray → Result (State σ μ ε ρ τ lim))
    (h : s.plan t = .ok (.opened serial cap resume)) :
    ∃ b, s.notice = some (.opened serial) ∧ s.program = some b ∧ s.owed = none ∧
      (b.runtime.closed || b.runtime.closing) = false ∧ cap = Files.budget lim ∧
      resume = fun reply => .ok (State.opened {s with now := max s.now t} b serial reply) := by
  unfold State.plan at h
  dsimp only at h
  split at h
  · cases h
  · cases h
  next b out e =>
    obtain ⟨owed,has,stays,rfl,rfl⟩ := State.running_opened _ _ _ _ _ _ h
    exact ⟨b,has,by simp [State.program,e],by simp [State.owed,e]; exact owed,stays,rfl,rfl⟩

/-- The messages that wait for delivery, the next one first: files opened with the app, and answers of
panels and of the pasteboard. -/
def State.queued (s : State σ μ ε ρ τ lim) : List μ := s.replies

/-- Whether the window closes or the program quits. -/
def State.ending (s : State σ μ ε ρ τ lim) : Bool :=
  match s.phase with
  | .running (b,out) => b.runtime.closed || b.runtime.closing || out.exit.isSome
  | _ => false

/-- Taking over opened files cannot fail. Either every file has its message at the end of the queue, or
nothing changes but the count of what was refused, and then the reply is bad, there is no handler, or the
queue has no room. -/
theorem State.opened_once (s : State σ μ ε ρ τ lim) (b : Backend.State σ μ ε ρ lim) (serial : UInt32)
    (reply : Option ByteArray) :
    (s.opened b serial reply).notice = none ∧ (s.opened b serial reply).program = s.program ∧
    ((∃ bytes p receive, reply = some bytes ∧ Files.receive lim serial bytes = .ok p ∧
        b.services.opened = some receive ∧
        (s.opened b serial reply).queued = s.queued ++ p.files.toList.map receive ∧
        (s.opened b serial reply).queued.length ≤ lim.eventQueue ∧
        (s.opened b serial reply).stats = s.stats) ∨
      ((s.opened b serial reply).queued = s.queued ∧
        (s.opened b serial reply).stats.refused = s.stats.refused + 1 ∧
        ∀ bytes p receive, reply = some bytes → Files.receive lim serial bytes = .ok p →
          b.services.opened = some receive →
          min lim.eventQueue Limits.default.eventQueue < s.queued.length + p.files.size)) := by
  cases reply with
  | none =>
    refine ⟨rfl,rfl,.inr ⟨rfl,rfl,?_⟩⟩
    intro _ _ _ h; cases h
  | some bytes =>
    cases good : Files.receive lim serial bytes with
    | error e =>
      simp only [State.opened,good,Except.bind]
      refine ⟨trivial,rfl,.inr ⟨rfl,rfl,?_⟩⟩
      intro _ _ _ h k; cases h; rw [good] at k; cases k
    | ok p =>
      cases to : Files.opened lim b.services.opened s.replies.length p with
      | error e =>
        simp only [State.opened,good,Except.bind,to]
        refine ⟨trivial,rfl,.inr ⟨rfl,rfl,?_⟩⟩
        intro _ q receive h k has
        cases h; rw [good] at k; cases k
        exact Files.opened_error lim receive _ p e (has ▸ to)
      | ok msgs =>
        obtain ⟨receive,has,rfl,fits⟩ := Files.opened_ok lim _ _ p msgs to
        simp only [State.opened,good,Except.bind,to]
        exact ⟨trivial,rfl,.inl ⟨bytes,p,receive,rfl,good,has,rfl,
          by simpa [State.queued] using fits,trivial⟩⟩

private theorem State.issue_answer (s : State σ μ ε ρ τ lim) (b : Backend.State σ μ ε ρ lim)
    (r : Commands.Receipt μ ε) (takes : Bool) (resume : Bool → Result (State σ μ ε ρ τ lim)) :
    s.issue b r ≠ .ok (.dragAnswer takes resume) := by
  intro h
  simp only [State.issue,State.refuse,call,bind,Except.bind,pure,Except.pure] at h
  repeat' first
    | contradiction
    | (cases h; done)
    | split at h

private theorem State.ready_answer (s : State σ μ ε ρ τ lim) (b : Backend.State σ μ ε ρ lim)
    (out : Output μ ε) (takes : Bool) (resume : Bool → Result (State σ μ ε ρ τ lim))
    (h : s.ready b out = .ok (.dragAnswer takes resume)) :
    ∃ n, s.notice = some n ∧
      takes = (!b.runtime.closed && !b.runtime.closing && Files.answer b n == some true) ∧
      ∀ told, ∃ next, resume told = .ok next ∧ next.notice = none := by
  simp only [State.ready,bind,Except.bind,pure,Except.pure] at h
  repeat' first
    | contradiction
    | (cases h; done)
    | split at h
  next n has =>
    cases n <;> simp only [State.attend] at h
    · split at h <;> cases h
    · split at h <;> cases h
    all_goals
      cases h
      exact ⟨_,has,rfl,fun _ => ⟨_,rfl,rfl⟩⟩

private theorem State.running_answer (s : State σ μ ε ρ τ lim) (b : Backend.State σ μ ε ρ lim)
    (out : Output μ ε) (takes : Bool) (resume : Bool → Result (State σ μ ε ρ τ lim))
    (h : s.running b out = .ok (.dragAnswer takes resume)) :
    s.frame = none ∧ ∃ n, s.notice = some n ∧
      takes = (!b.runtime.closed && !b.runtime.closing && Files.answer b n == some true) ∧
      ∀ told, ∃ next, resume told = .ok next ∧ next.notice = none := by
  simp only [State.running,bind,Except.bind,pure,Except.pure] at h
  repeat' first
    | contradiction
    | (cases h; done)
    | exact absurd h (State.issue_answer _ _ _ _ _)
    | split at h
  all_goals exact ⟨by cases k : s.frame <;> simp_all,State.ready_answer _ _ _ _ _ h⟩

/-- An answer for the pointer is that of `Files.answer` for the program whose frame is shown, and is given
once for a record. -/
theorem State.plan_answer (s : State σ μ ε ρ τ lim) (t : Instant) (takes : Bool)
    (resume : Bool → Result (State σ μ ε ρ τ lim)) (h : s.plan t = .ok (.dragAnswer takes resume)) :
    ∃ n b, s.notice = some n ∧ s.program = some b ∧ s.owed = none ∧
      takes = (!b.runtime.closed && !b.runtime.closing && Files.answer b n == some true) ∧
      ∀ told, ∃ next, resume told = .ok next ∧ next.notice = none := by
  unfold State.plan at h
  dsimp only at h
  split at h
  · cases h
  · cases h
  next b out e =>
    obtain ⟨owed,n,has,same,once⟩ := State.running_answer _ _ _ _ _ h
    exact ⟨n,b,has,by simp [State.program,e],by simp [State.owed,e]; exact owed,same,once⟩

private theorem State.install_program (s n : State σ μ ε ρ τ lim)
    (o : Backend.State σ μ ε ρ lim × LeanGtk.Backend.Output μ ε) (h : s.install o = .ok n) :
    n.program = some o.1 := by
  simp only [State.install,bind,Except.bind,pure,Except.pure] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h; rfl)

/-- Names that are refused, or that the host does not have, are counted, and the program stays. -/
theorem State.dropped_refused (s : State σ μ ε ρ τ lim) (b : Backend.State σ μ ε ρ lim) (serial : UInt32)
    (place : Point) (reply : Option ByteArray)
    (bad : ∀ bytes p, reply = some bytes → Files.receive lim serial bytes ≠ .ok p) :
    ∃ n, s.dropped b serial place reply = .ok n ∧ n.program = s.program ∧
      n.stats.refused = s.stats.refused + 1 := by
  cases reply with
  | none =>
    exact ⟨{s with notice := none,stats := s.stats.refuse [.unsupported "AppKit file drops"]},rfl,rfl,rfl⟩
  | some bytes =>
    cases e : Files.receive lim serial bytes with
    | ok p => exact absurd e (bad bytes p rfl)
    | error why =>
      refine ⟨{s with notice := none,stats := s.stats.refuse [why]},?_,rfl,rfl⟩
      simp only [State.dropped,e]

/-- Without a view that takes files there, nothing changes. -/
theorem State.dropped_nowhere (s : State σ μ ε ρ τ lim) (b : Backend.State σ μ ε ρ lim) (serial : UInt32)
    (place : Point) (bytes : ByteArray) (p : FileDrop.Payload lim)
    (good : Files.receive lim serial bytes = .ok p) (no : Files.message b place p = none) :
    ∃ n, s.dropped b serial place (some bytes) = .ok n ∧ n.program = s.program ∧ n.stats = s.stats := by
  refine ⟨{s with notice := none},?_,rfl,rfl⟩
  simp only [State.dropped,good,no]

/-- A message for a drop is delivered once, to the program that its place was looked up in. -/
theorem State.dropped_message (s n : State σ μ ε ρ τ lim) (b : Backend.State σ μ ε ρ lim)
    (serial : UInt32) (place : Point) (bytes : ByteArray) (p : FileDrop.Payload lim) (msg : μ)
    (good : Files.receive lim serial bytes = .ok p) (to : Files.message b place p = some msg)
    (h : s.dropped b serial place (some bytes) = .ok n) :
    ∃ out, b.deliver msg = .ok out ∧ n.program = some out.1 := by
  simp only [State.dropped,good,to,bind,Except.bind] at h
  split at h
  · contradiction
  next out e => exact ⟨out,e,State.install_program _ _ _ h⟩

private theorem State.install_notice (s n : State σ μ ε ρ τ lim)
    (o : Backend.State σ μ ε ρ lim × LeanGtk.Backend.Output μ ε) (h : s.install o = .ok n) :
    n.notice = s.notice := by
  simp only [State.install,bind,Except.bind,pure,Except.pure] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h; rfl)

/-- However the names are taken over, the drop is dealt with. -/
theorem State.dropped_once (s n : State σ μ ε ρ τ lim) (b : Backend.State σ μ ε ρ lim) (serial : UInt32)
    (place : Point) (reply : Option ByteArray) (h : s.dropped b serial place reply = .ok n) :
    n.notice = none := by
  simp only [State.dropped,bind,Except.bind] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h; rfl)
    | exact State.install_notice _ _ _ h

/-! ## The queue of messages -/

private def WorkEvery (P : α → Prop) : Jobs.Work Unit μ ε ρ τ α → Prop
  | .ready next | .cancel _ next => P next
  | .effect (late := late) _ resume => (∀ r, P (resume r)) ∧ ∀ x, late = some x → P (x.2 ())
  | .launch _ resume => ∀ handle, P (resume handle)
  | .probe _ resume => ∀ r, P (resume r)
  | .arrived resume => ∀ r, P (resume r)

/-- Whatever the host answers to this action, the way it goes on has this property. -/
def Action.Every (P : α → Prop) : Action μ ε ρ τ α → Prop
  | .openWindow _ _ _ next | .configure _ next | .accessibility _ next | .advance next => P next
  | .poll _ resume => ∀ bytes t, P (resume bytes t)
  | .present _ resume => ∀ t, P (resume t)
  | .readback _ resume | .service _ resume | .transfer _ _ resume => ∀ bytes, P (resume bytes)
  | .files _ _ resume | .opened _ _ resume => ∀ reply, P (resume reply)
  | .dragAnswer _ resume => ∀ told, P (resume told)
  | .job work => WorkEvery P work
  | .done _ => True

/-- What one turn may do to the messages that wait: put some at the end, deliver the first one to the
program and take it off, or drop them because the window is ending. -/
def State.Kept (s n : State σ μ ε ρ τ lim) : Prop :=
  (∃ more, n.queued = s.queued ++ more) ∨
  (∃ msg rest b out, s.queued = msg :: rest ∧ n.queued = rest ∧ s.program = some b ∧
    b.deliver msg = .ok out ∧ n.program = some out.1) ∨
  (s.ending = true ∧ n.queued = [])

/-- The result, if there is one, has this queue with something behind it. -/
private def Grown (q : List μ) (r : Result (State σ μ ε ρ τ lim)) : Prop :=
  ∀ n, r = .ok n → ∃ more, n.queued = q ++ more

private theorem grown_of {q : List μ} (s : State σ μ ε ρ τ lim) (e : s.queued = q) :
    Grown q (.ok s) := fun _ h => ⟨[],by cases h; simp [e]⟩

private theorem grown_error (q : List μ) (e : Error) :
    Grown q (.error e : Result (State σ μ ε ρ τ lim)) := fun _ h => by cases h

private theorem install_queued (s n : State σ μ ε ρ τ lim) (x) (h : s.install x = .ok n) :
    n.queued = s.queued := by
  simp only [State.install,bind,Except.bind,pure,Except.pure] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h; rfl)

private theorem grown_install {q : List μ} (s : State σ μ ε ρ τ lim) (e : s.queued = q) (x) :
    Grown q (s.install x) := fun n h => ⟨[],by simp [install_queued s n x h,e]⟩

private theorem grown_step {q : List μ} (s : State σ μ ε ρ τ lim) (e : s.queued = q) (b) (input) :
    Grown q (s.step b input) := by
  simp only [State.step,bind,Except.bind]
  split
  · exact grown_error _ _
  · refine grown_install _ ?_ _
    exact e

private theorem grown_geometry (s : State σ μ ε ρ τ lim) (d) (bytes) (t) :
    Grown s.queued (s.geometry d bytes t) := by
  simp only [State.geometry,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw]
  repeat' split
  all_goals first
    | exact grown_error _ _
    | exact grown_of _ rfl
    | exact grown_install _ rfl _

private theorem note_queued (s n : State σ μ ε ρ τ lim) (r) (h : s.note r = some n) :
    n.queued = s.queued := by
  simp only [State.note] at h
  split at h <;> cases h <;> rfl

private theorem grown_wake (s : State σ μ ε ρ τ lim) (b) (bytes) (t) :
    Grown s.queued (s.wake b bytes t) := by
  simp only [State.wake,bind,Except.bind,throw,throwThe,MonadExceptOf.throw]
  repeat' split
  all_goals first
    | exact grown_error _ _
    | exact grown_step _ rfl _ _
    | (rename_i n e
       have same := note_queued _ _ _ e
       refine grown_step _ ?_ _ _
       exact same)

private theorem grown_enqueue (s : State σ μ ε ρ τ lim) (msg) : Grown s.queued (s.enqueue msg) := by
  simp only [State.enqueue,bind,Except.bind,pure,Except.pure]
  split
  · exact grown_error _ _
  · exact fun n h => ⟨[msg],by cases h; rfl⟩

private theorem grown_panel (s : State σ μ ε ρ τ lim) (notify) (bytes) :
    Grown s.queued (s.panelResult notify bytes) := by
  simp only [State.panelResult,bind,Except.bind,pure,Except.pure]
  repeat' split
  all_goals first
    | exact grown_error _ _
    | exact grown_of _ rfl
    | exact grown_enqueue {s with panels := _,stats := _} _

private theorem grown_dropped (s : State σ μ ε ρ τ lim) (b) (serial) (place) (reply) :
    Grown s.queued (s.dropped b serial place reply) := by
  simp only [State.dropped,bind,Except.bind]
  repeat' split
  all_goals first
    | exact grown_error _ _
    | exact grown_of _ rfl
    | exact grown_install _ rfl _

private theorem grown_opened (s : State σ μ ε ρ τ lim) (b) (serial) (reply) :
    Grown s.queued (.ok (s.opened b serial reply)) := by
  intro n h
  cases h
  simp only [State.opened]
  split
  · exact ⟨[],by simp [State.queued]⟩
  · exact ⟨_,rfl⟩

private theorem grown_call (q : List μ) (request) (resume : ByteArray → Result (State σ μ ε ρ τ lim))
    (h : ∀ bytes, Grown q (resume bytes)) :
    (call (ε := ε) (ρ := ρ) (τ := τ) request resume).Every (Grown q) := by
  intro bytes
  dsimp only
  split
  · exact grown_error _ _
  · exact h bytes

private theorem grown_issue (s : State σ μ ε ρ τ lim) (b) (r) (act) (h : s.issue b r = .ok act) :
    act.Every (Grown s.queued) := by
  simp only [State.issue,State.refuse,bind,Except.bind,pure,Except.pure,throw,throwThe,
    MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h
       first
         | exact grown_of _ rfl
         | exact grown_enqueue s _
         | exact grown_call _ _ _ fun _ => grown_panel {s with panels := _,panelProbed := true} _ _
         | (refine grown_call _ _ _ fun bytes => ?_
            repeat' split
            all_goals first
              | exact grown_error _ _
              | exact grown_of _ rfl
              | exact grown_enqueue {s with board := _} _))

private theorem grown_attend (s : State σ μ ε ρ τ lim) (b) (n) : (s.attend b n).Every (Grown s.queued) := by
  cases n <;> simp only [State.attend]
  · split
    · exact grown_of _ rfl
    · exact fun _ => grown_dropped s _ _ _ _
  · split
    · exact grown_of _ rfl
    · exact fun _ => grown_opened s _ _ _
  all_goals exact fun _ => grown_of _ rfl

private theorem grown_job (q : List μ) (jobs : Jobs.State Unit μ ρ τ lim) (cmd : Jobs.Command Unit μ ε)
    (f : Jobs.State Unit μ ρ τ lim → State σ μ ε ρ τ lim) (work) (same : ∀ j, (f j).queued = q)
    (h : jobs.issue cmd (fun j => .ok (f j)) = .ok work) : WorkEvery (Grown q) work := by
  have good : ∀ j, Grown q (.ok (f j)) := fun j => grown_of _ (same j)
  simp only [Jobs.State.issue,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h
       first
         | exact good _
         | exact fun _ => good _
         | exact ⟨fun _ => good _,fun x e => by cases e; exact good _⟩)

private theorem grown_probe (q : List μ) (jobs : Jobs.State Unit μ ρ τ lim)
    (f : Jobs.State Unit μ ρ τ lim → State σ μ ε ρ τ lim) (same : ∀ j, (f j).queued = q) :
    WorkEvery (ε := ε) (Grown q) (jobs.probe fun j => .ok (f j)) := by
  intro r
  dsimp only [Id.run]
  repeat' split
  all_goals exact grown_of _ (same _)

private theorem Action.Every.imp {P Q : α → Prop} (h : ∀ x, P x → Q x) {act : Action μ ε ρ τ α}
    (a : act.Every P) : act.Every Q := by
  cases act with
  | job work =>
    cases work <;> simp only [Action.Every,WorkEvery] at a ⊢
    case effect => exact ⟨fun r => h _ (a.1 r),fun x e => h _ (a.2 x e)⟩
    all_goals first | exact h _ a | exact fun _ => h _ (a _)
  | done => trivial
  | _ => simp only [Action.Every] at a ⊢; first | exact h _ a | exact fun _ => h _ (a _) | exact fun _ _ => h _ (a _ _)

private theorem kept_ready (s : State σ μ ε ρ τ lim) (b) (out) (phase : s.phase = .running (b,out)) (act)
    (h : s.ready b out = .ok act) : act.Every fun r => ∀ n, r = .ok n → s.Kept n := by
  have grow : ∀ {act : Turn σ μ ε ρ τ lim}, act.Every (Grown s.queued) →
      act.Every fun r => ∀ n, r = .ok n → s.Kept n :=
    fun a => a.imp fun r g n e => .inl (g n e)
  simp only [State.ready,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h
       first
         | exact grow (grown_attend s _ _)
         | exact grow (grown_step _ rfl _ _)
         | exact grow (grown_call _ _ _ fun _ => grown_panel {s with panelProbed := true} _ _)
         | exact grow (grown_probe _ s.jobs (fun j => {s with jobs := j,probed := true}) fun _ => rfl)
         | exact grow (grown_wake s _ _ _)
         | exact grow fun _ _ => grown_wake s _ _ _
         | exact fun _ e => by cases e
         | (rename_i msg rest q _ _ o to
            intro n e
            refine .inr (.inl ⟨msg,rest,b,o,?_,install_queued _ n _ e,by simp [State.program,phase],
              to,State.install_program _ _ _ e⟩)
            split at q
            · cases q
            · exact q))

/-- One turn keeps the messages in order. It adds behind them, or delivers the first one and takes it off
in the same step, or drops them when the window is ending. -/
theorem State.plan_queued (s : State σ μ ε ρ τ lim) (t : Instant)
    (act : Action μ ε ρ τ (Result (State σ μ ε ρ τ lim))) (h : s.plan t = .ok act) :
    act.Every fun r => ∀ n, r = .ok n → s.Kept n := by
  have grow : ∀ {act : Turn σ μ ε ρ τ lim}, act.Every (Grown s.queued) →
      act.Every fun r => ∀ n, r = .ok n → s.Kept n :=
    fun a => a.imp fun r g n e => .inl (g n e)
  unfold State.plan at h
  dsimp only at h
  split at h
  next => cases h; exact grow (grown_of _ rfl)
  next => cases h; exact grow fun _ _ => grown_geometry {s with now := _} _ _ _
  next b out e =>
    simp only [State.running,bind,Except.bind,pure,Except.pure] at h
    repeat' split at h
    all_goals first
      | contradiction
      | (cases h
         first
           | trivial
           | exact grow (grown_of _ rfl)
           | exact grow (grown_step {s with now := _} rfl _ _)
           | exact grow fun _ => grown_of _ rfl
           | (refine grow fun bytes => ?_
              dsimp only
              repeat' split
              all_goals first | exact grown_of _ rfl | exact grown_error _ _)
           | (intro bytes n e
              dsimp only at e
              split at e
              · cases e
              · cases e
                refine .inr (.inr ⟨?_,rfl⟩)
                simp_all [State.ending]))
      | (have g := grown_issue _ _ _ _ h; exact grow g)
      | (rename_i w; cases h
         exact grow (grown_job _ s.jobs _ (fun j => {s with now := max s.now t,work := _,jobs := j}) _
           (fun _ => rfl) w))
      | exact kept_ready {s with now := max s.now t} b out e act h

/-! ## Carrying out a turn -/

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
  /-- Tell the shim whether the last place that it reported takes files, for the pointer. -/
  dragAnswer : Option (Bool → m Unit) := none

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
      | .files serial budget resume | .opened serial budget resume => match transfer with
        | some send => do pure (resume (some (← send (.files serial) budget)))
        | none => pure (resume none)
      | .dragAnswer takes resume => match ops.dragAnswer with
        | some tell => do tell takes; pure (resume true)
        | none => pure (resume false)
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
