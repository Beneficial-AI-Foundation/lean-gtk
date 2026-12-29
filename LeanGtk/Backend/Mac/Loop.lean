import LeanGtk.Backend.LateQueue
import LeanGtk.Backend.Mac.Backend
import LeanGtk.Backend.Mac.Files
import LeanGtk.Backend.Mac.Merge
import LeanGtk.Backend.Mac.Screen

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
budget. A frame that changed no pixel is counted and not presented, unless it is the first; everything else
of its turn happens (`Frame.due`, B-8, docs/macos-frames-plan.md §5.2).
Mac.Surfaces decides how a frame reaches the layer. Pump
continuations before delivering the input held across a clock sample. Alternate local replies with native records under sustained load.

A record about files from outside waits until everything before it is done. For files over the window the
shim then gets the answer of the view that is shown at that place. For a drop the names are fetched, and
the message of that view is delivered at once. For files opened with the app the names are fetched too, and
one message for each file joins the queue of replies, which are delivered one at a time in order. Whatever is
wrong with a record or with the names is counted and does not end the run.

The key for a paste in a text field asks for one read of the clipboard. Its text goes to the router of the
window with the ticket of that request, before any further input, and never to the program as a message. A
read without a text is counted, and the field stays as it is.

Before each wait the shim knows which editor an input method may write to and where its caret is (`Mac.Ime`). A
record of composed text waits in a queue of its own. Its texts are given to the editor one at a time, before the
loop waits again. A record that is refused is counted and does not end the run. A host without that call gets
the text of a key from the key itself.

A changed shape of the mouse pointer is handed over after the frame, the settings and the editor of the view that
it belongs to, but not while the window is minimized or ends (`Mac.Pointer`).

`Mac.Screen` decides when the window is asked for full screen or to leave it: after the title and the bounds
of the same view, so for the first view when the window is shown. A report of the shim is noted when it is
read. So a wish of the time before goes to AppKit first, and then the program is told.

**Late answers** (`Backend/Jobs.lean`). A host with `Ops.jobs.arrived` ends the wait of `Ops.next` from
another thread after it has put an answer where `arrived` finds it. The loop does not learn why a wait ended,
so it asks after every one, when nothing else is left to do, and blocks again only after the answer that
there is none (`State.ear`). `State.planned` is the plan without regard to late answers, and for a host
without them it is the plan (`Spec/Correctness/MacLate.lean`).

**Input that waits** (docs/macos-frames-plan.md §5.4, H-3, H-9). While a frame is built, records wait in the
shim. After a move, a scroll or a pinch, `State.read` takes the records behind it for as long as they merge
(`Mac.Merge`), without waiting for more. `State.wake` gets the merged record. The first record that does not
merge is kept in `State.ahead`. It is still the front of the queue: the next wait delivers it, through the
same `State.wake`, before the shim is asked again. So texts of input methods, notices about files, reports
about full screen and what a record says about a minimized window are looked at one by one and in order. None of
them merges: only a move, a scroll or a pinch is ever taken into the next record, and `State.wake` just stages
those. When the window closes or the run ends, a record in `ahead` is dropped together with those that still
wait in the shim: no input is delivered after that. `Config.mergeInput := false` turns all of it off.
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
  /-- Take input that waited while a frame was built as one record where `Mac.Merge` allows it. So a program that
  is slower than its input keeps up with it. What it gives up: of pointer moves with the same modifiers, also
  during a drag, it gets only the last place. Precise scrolls (a trackpad) at one place and in one direction
  arrive as one with the sum of the distances, so a control that moves one step for each scroll moves fewer
  steps. The changes of a pinch at one place and in one direction arrive as one with their product. Everything
  else arrives one by one and in order, also the clicks of a wheel, and nothing is merged across it. A secure
  action waits for its delay again after merged input. Turn it off in a program that needs every position, for
  example to draw with the pointer. -/
  mergeInput : Bool := true

/-- A complete premultiplied RGBA frame. The damage covers what changed since
the frame presented before. -/
structure Frame where
  private mk ::
  width : UInt32
  height : UInt32
  pixels : ByteArray
  damage : IRect

/-- Whether a frame goes to the window: the first one always, a later one if it changed a pixel. `shown` is
the number of frames that the window was given. -/
def Frame.due (shown : Nat) (f : Frame) : Bool := shown = 0 || !decide f.damage.IsEmpty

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
  that were refused, choices in the system menu whose row is gone, changed or disabled
  (`Error.notFound "row of a menu choice"`), accessibility actions of an older tree whose view is gone or
  no longer offers them, paths of file panels that were refused, records and names of files
  from outside that were refused, pastes into a text field for which the clipboard had no text or too much of
  it, changes of full screen that no report followed, refused texts of input methods, shapes of the mouse
  pointer that the host refused, and late answers that no effect waited for. They do not end the run. -/
  refused : Nat := 0
  /-- Why the first of them was. -/
  refusal : Option Error := none
  /-- Publications that changed no pixel and were not presented. `frames` does not count them. -/
  unchanged : Nat := 0
  /-- Records of the input that were merged into the one after them and not delivered on their own. Zero without
  `Config.mergeInput`. -/
  merged : Nat := 0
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
  /-- Whether it asks for full screen. The largest size does not apply then. -/
  full : Bool := false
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
  return ⟨scene.title,sides scene.options.minimum,sides scene.options.maximum,scene.options.fullScreen⟩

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
  /-- Ask for full screen, or to leave it. The answer is false if a change was under way, so that this one
  was not asked for. `none` if the host cannot. -/
  | fullScreen (on : Bool) (resume : Option Bool → α)
  /-- Tell the shim which editor an input method writes to, if any, and the place of its caret in 1/64 point.
  The answer is false if the host cannot, and then the shim never sends such text. -/
  | ime (ask : Win.Ime.Ask) (resume : Bool → α)
  /-- Give the mouse pointer this shape while it is over the content. The answer is false if the host refused,
  and true also for a host that has no such call. -/
  | pointer (shape : PointerShape) (resume : Bool → α)
  | job (work : Jobs.Work Unit μ ε ρ τ α)
  | advance (next : α)
  | done (stats : Stats)

private abbrev Session (σ μ ε ρ : Type) (lim : Limits) :=
  Backend.State σ μ ε ρ lim × LeanGtk.Backend.Output μ ε

private inductive Phase (σ μ ε ρ : Type) (lim : Limits) where
  | opening (width height : UInt32) (title : String)
  | geometry (deadline : Instant)
  | running (session : Session σ μ ε ρ lim)

/-- Opaque scheduler state. The only retained native input is two bounded
native records, the staged one and the one in `ahead`, validated by the backend before event delivery. -/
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
  /-- Texts of the clipboard for the text field that asked, with their tickets. They wait until the budget
  in which they were read is done. -/
  private pasted : List (Nat × String) := []
  private delivering : Bool := false
  private delivered : Bool := false
  private jobs : Jobs.State Unit μ ρ τ lim := {}
  private staged : Option (HostInput μ ρ) := none
  private probed : Bool := false
  private preferReply : Bool := false
  /-- What the loop knows about full screen. -/
  screen : Screen := {}
  /-- The report about full screen that the program is told in this input. -/
  private told : Option Bool := none
  /-- What the shim reported last about files from outside, until it is dealt with. -/
  notice : Option Files.Notice := none
  /-- What the loop knows about input methods, and their texts that wait for the editor. -/
  ime : Ime.State := {}
  /-- Whether the host is to be asked for a late answer before the next wait. -/
  ear : LateEar := .asleep
  /-- The shape of the mouse pointer. -/
  pointer : Pointer.State := {}
  /-- `Config.mergeInput`. -/
  mergeInput : Bool := true
  /-- A record that was read already and did not merge with the one before it. The next wait delivers it and does
  not block. -/
  ahead : Option ByteArray := none
  /-- The staged record stands for more than one. -/
  merged : Bool := false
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
    stopAfter := cfg.stopAfter,checkFrames := cfg.checkFrames,mergeInput := cfg.mergeInput }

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
    | .privileged _ (.clipboardWrite _) | .clipboardRead _ | .fieldPaste _
    | .privileged _ (.openDialog _) => some (.inr r)
    | _ => none) ++ out.cancelTasks.map fun id => .inl (.cancel () id)

/-- Take over the result of one backend step: its frame, if it is due, its work and its diagnostics. The first
error that is not the refusal of a command ends the loop. Refused commands are only counted. -/
def State.install (s : State σ μ ε ρ τ lim)
    (session : Backend.State σ μ ε ρ lim × LeanGtk.Backend.Output μ ε) :
    Result (State σ μ ε ρ τ lim) := do
  let [out] := session.2.outputs.toList | throw (.protocol "AppKit" "expected one runtime budget")
  if let e::_ := out.failures then throw e
  let drawn ← submission out.present session.1.damage
  let frame := drawn.filter (·.due s.stats.frames)
  let wanted ← if out.published then s.asks session.1.runtime.model else .ok s.wanted
  return {s with
    screen := if out.published then s.screen.view s.told wanted.full else s.screen
    told := if session.2.more then s.told else none
    ime := s.ime.follow session.1.runtime out.published
    pointer := s.pointer.follow out.pointer
    phase := .running session,frame,wanted,accessibility := session.1.accessibility,requests := session.1.requests
    work := handoff out
    stats := {s.stats.refuse (out.refusals ++ out.records.filterMap declined) with
      unchanged := s.stats.unchanged + if drawn.isSome && frame.isNone then 1 else 0}}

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

/-- Take note of a report about full screen. The program is told by the record itself. -/
def State.hear (s : State σ μ ε ρ τ lim) (record : ByteArray) : State σ μ ε ρ τ lim :=
  match Service.fullScreen? record with
  | some on => {s with screen := s.screen.report on}
  | none => s

/-- Take a record of composed text. The program is not told yet. A refusal is counted. -/
def State.compose (s : State σ μ ε ρ τ lim) (record : ByteArray) : State σ μ ε ρ τ lim :=
  let took := s.ime.take lim record
  {s with ime := took.1,stats := s.stats.refuse took.2.toList}

private def State.wake (s : State σ μ ε ρ τ lim) (b : Backend.State σ μ ε ρ lim)
    (bytes : Option ByteArray) (sample : Instant) : Result (State σ μ ε ρ τ lim) := do
  let now := max s.now sample
  let s := {s with
    now,probed := false,panelProbed := false,delivered := false,told := none
    pointer.away := Pointer.awayAfter s.pointer.away bytes}
  if s.stopAt.any (· ≤ now) then
    return ← State.step {s with stopAt := none} b (.native (.window .closed))
  if let some record := bytes then
    if Ime.isText record then
      return ← State.step {s.compose record with preferReply := true} b (.clock now)
    if record.size > Service.inputLimit lim b.services.accessibility ||
        (record.size != 128 && !(b.services.accessibility && Service.isAction record)) then
      throw (.protocol "AppKit" "wrong native event length")
    if record.size = 128 then
      if let some s := s.note record then return ← State.step {s with preferReply := true} b (.clock now)
    let s := s.hear record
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

/-- Why nothing was pasted into a text field, although the user asked for it. -/
def noText : Error := .unsupported "a paste without text on the clipboard, or with too much of it"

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
  | .privileged _ (.clipboardWrite _) | .clipboardRead _ | .fieldPaste _ =>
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
      | .field ticket text => return {s with pasted := s.pasted ++ [(ticket,text)]}
      | .failed =>
        if r.request.ticket?.isNone then return s
        return {s with stats := s.stats.refuse [noText]}
      | .copied | .cancelled => return s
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

/-- Give the editor the next text of an input method. Without the focus there is none any more. -/
private def State.typed (s : State σ μ ε ρ τ lim) (b : Backend.State σ μ ε ρ lim) :
    Result (State σ μ ε ρ τ lim) :=
  match s.ime.release b.runtime with
  | (ime,none) => .ok {s with ime}
  | (ime,some text) => do State.install {s with ime} (← b.write text)

/-- The report about full screen in an input. -/
private def reported : HostInput μ ρ → Option Bool
  | .display record => Service.fullScreen? record
  | _ => none

/-- Go on after a request for full screen. -/
def State.answered (s : State σ μ ε ρ τ lim) : Option Bool → State σ μ ε ρ τ lim
  | some taken => {s with screen := s.screen.asked s.now taken}
  | none => {s with screen := s.screen.refused,stats := s.stats.refuse [.unsupported "AppKit full screen"]}

/-- The time of a turn for a sample of the clock. It never goes back. -/
def State.time (s : State σ μ ε ρ τ lim) (sample : Instant) : Instant := max s.now sample

/-- The report about full screen that was read and that the program was not told yet. -/
def State.untold (s : State σ μ ε ρ τ lim) : Option Bool := s.staged.bind reported

/-- Whether the time of `Config.stopAfter` is over. The loop closes the window then. -/
def State.expired (s : State σ μ ε ρ τ lim) (now : Instant) : Bool := s.stopAt.any (· ≤ now)

/-- Whether the window has to get its bounds again, because a change of full screen is over. -/
def State.unbounded (s : State σ μ ε ρ τ lim) : Bool :=
  s.screen.stale && (s.settings.least != (0,0) || s.settings.most != (0,0))

/-- What the window is given of these settings: no largest size while full screen is asked for, while the
window has it and during a change. -/
def State.bounds (s : State σ μ ε ρ τ lim) (settings : Settings) : Settings :=
  if s.screen.free then {settings with most := (0,0)} else settings

/-- The window that gets a staged input. Nobody looked at the places between merged records, so they must not count
as rest on a secure action (H-8): the delay starts anew. A report about full screen never stands for several. It
also starts anew before a press that its stamp shows to be made too early (`State.late`, docs/publications.md §4). -/
private def State.receiver (s : State σ μ ε ρ τ lim) (b : Backend.State σ μ ε ρ lim) (input : HostInput μ ρ) :
    Backend.State σ μ ε ρ lim :=
  if (s.merged && (reported input).isNone) || b.late input then b.interrupted else b

/-- The rest of `running`, when everything that a budget left is done. -/
private def State.ready (s : State σ μ ε ρ τ lim) (b : Backend.State σ μ ε ρ lim)
    (out : Output μ ε) : Result (Action μ ε ρ τ (Result (State σ μ ε ρ τ lim))) := do
  let now := s.now
  if s.stopAt.any (· ≤ now) then
    return .advance (State.step {s with staged := none,stopAt := none} b (.native (.window .closed)))
  -- Before the next input, which may be a key that the user pressed after the one for the paste.
  if let (ticket,text)::rest := s.pasted then
    if b.runtime.closing || b.runtime.closed then return .advance (.ok {s with pasted := []})
    return .advance do State.install {s with pasted := rest} (← b.paste ticket text)
  if let some input := s.staged then
    return .advance (State.step {s with staged := none,merged := false,told := reported input}
      (s.receiver b input) input)
  if !s.ime.waiting.isEmpty then return .advance (s.typed b)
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
  let deadline := [out.wakeAt,s.stopAt,job,panel,s.screen.until?].reduceOption.min?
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
    return .configure s.wanted (.ok {s with settings := s.wanted,screen := s.screen.bounded})
  if s.unbounded then
    return .configure s.settings (.ok {s with screen := s.screen.bounded})
  if s.screen.late now then
    return .advance (.ok {s with
      screen := s.screen.lapse,stats := s.stats.refuse [.unsupported "a change of full screen without a report"]})
  if let (some on,false) := (s.screen.due,b.runtime.closed || b.runtime.closing || out.exit.isSome) then
    return .fullScreen on fun answer => .ok (s.answered answer)
  if s.ime.wish ≠ s.ime.told then
    let ask := s.ime.ask b.runtime
    return .ime ask fun _ => .ok {s with ime.wish := ask,ime.told := ask}
  if let (some shape,false) := (s.pointer.due,b.runtime.closed || b.runtime.closing || out.exit.isSome) then
    return .pointer shape fun done => .ok {s with
      pointer := s.pointer.asked shape
      stats := if done then s.stats else s.stats.refuse [.unsupported "AppKit mouse pointer"]}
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
  if let some code := out.exit then
    return .done {s.stats with
      code,refused := s.stats.refused + s.jobs.refused,refusal := s.stats.refusal <|> s.jobs.refusal}
  if out.more then return .advance (s.step b .pump)
  s.ready b out

@[noinline] private def geometryTimeout : Duration := 10000000000

/-- The plan without regard to late answers. -/
def State.planned (state : State σ μ ε ρ τ lim) (sample : Instant) :
    Result (Action μ ε ρ τ (Result (State σ μ ε ρ τ lim))) := do
  let now := max state.now sample
  let s := {state with now}
  match s.phase with
  | .opening w h title =>
    return .openWindow w h title (.ok {s with phase := .geometry (now+geometryTimeout)})
  | .geometry deadline => return .poll (timeout now (some deadline)) (s.geometry deadline)
  | .running (b,out) => s.running b out

/-- Choose a single checked action. The caller must use its continuation
once, after completing the action. A spurious wake simply resamples time.
Where the loop would wait, it first asks for a late answer if it was woken,
and does not block while there may be more. -/
def State.plan (state : State σ μ ε ρ τ lim) (sample : Instant) :
    Result (Action μ ε ρ τ (Result (State σ μ ε ρ τ lim))) :=
  match state.ear with
  | .asleep => state.planned sample
  | .woken => match state.planned sample with
    | .ok (.poll ..) => .ok (.job (state.jobs.arrive fun jobs more =>
        .ok {state with jobs,ear := .asked more}))
    | other => other
  | .more => match state.planned sample with
    | .ok (.poll _ resume) => .ok (.poll 0 resume)
    | other => other

/-- After a wait: ask for late answers, if the host has them. -/
def State.woke (s : State σ μ ε ρ τ lim) (asks : Bool) : State σ μ ε ρ τ lim :=
  {s with ear := s.ear.heard asks}

/-- Neither a wait nor application work, so late answers have no part in it. -/
def Action.apart : Action μ ε ρ τ α → Bool
  | .poll .. | .job _ => false
  | _ => true

/-- What has nothing to do with late answers is planned as without them. -/
theorem State.plan_same (s : State σ μ ε ρ τ lim) (t : Instant)
    {act : Action μ ε ρ τ (Result (State σ μ ε ρ τ lim))} (h : s.planned t = .ok act)
    (a : act.apart = true) : s.plan t = .ok act := by
  unfold State.plan
  cases s.ear with
  | asleep => exact h
  | woken | more => simp only [h]; cases act <;> first | rfl | cases a

/-- The question for a late answer. -/
private def State.ask (s : State σ μ ε ρ τ lim) : Action μ ε ρ τ (Result (State σ μ ε ρ τ lim)) :=
  .job (s.jobs.arrive fun jobs more => .ok {s with jobs,ear := .asked more})

private theorem State.plan_cases (s : State σ μ ε ρ τ lim) (t : Instant)
    {act : Action μ ε ρ τ (Result (State σ μ ε ρ τ lim))} (h : s.plan t = .ok act) :
    s.planned t = .ok act ∨ ∃ ms resume, s.planned t = .ok (.poll ms resume) ∧
      ((s.ear = .woken ∧ act = s.ask) ∨ (s.ear = .more ∧ act = .poll 0 resume)) := by
  unfold State.plan at h
  cases e : s.ear with
  | asleep => rw [e] at h; exact .inl h
  | woken =>
    rw [e] at h
    simp only at h
    split at h
    next ms resume p => exact .inr ⟨ms,resume,p,.inl ⟨rfl,(Except.ok.inj h).symm⟩⟩
    next => exact .inl h
  | more =>
    rw [e] at h
    simp only at h
    split at h
    next ms resume p => exact .inr ⟨ms,resume,p,.inr ⟨rfl,(Except.ok.inj h).symm⟩⟩
    next => exact .inl h

/-- Late answers add one action, the question for them, and turn a wait into one that does not block. -/
theorem State.plan_from (s : State σ μ ε ρ τ lim) (t : Instant)
    {act : Action μ ε ρ τ (Result (State σ μ ε ρ τ lim))} (h : s.plan t = .ok act) :
    s.planned t = .ok act ∨ ∃ ms resume, s.planned t = .ok (.poll ms resume) ∧
      ((s.ear = .woken ∧ ∃ work, act = .job work) ∨ (s.ear = .more ∧ act = .poll 0 resume)) :=
  (s.plan_cases t h).imp id fun ⟨ms,resume,p,k⟩ => ⟨ms,resume,p,k.imp (fun ⟨e,a⟩ => ⟨e,_,a⟩) id⟩

/-- What has nothing to do with late answers was planned without them. -/
theorem State.plan_only (s : State σ μ ε ρ τ lim) (t : Instant)
    {act : Action μ ε ρ τ (Result (State σ μ ε ρ τ lim))} (h : s.plan t = .ok act)
    (a : act.apart = true) : s.planned t = .ok act := by
  rcases s.plan_cases t h with h | ⟨_,_,_,⟨_,e⟩ | ⟨_,e⟩⟩
  · exact h
  · subst e; cases a
  · subst e; cases a

/-- A wait goes on as the one that was planned without late answers. -/
theorem State.plan_poll (s : State σ μ ε ρ τ lim) (t : Instant) {ms : UInt32}
    {resume : Option ByteArray → Instant → Result (State σ μ ε ρ τ lim)}
    (h : s.plan t = .ok (.poll ms resume)) : ∃ ms, s.planned t = .ok (.poll ms resume) := by
  rcases s.plan_cases t h with h | ⟨_,_,p,⟨_,e⟩ | ⟨_,e⟩⟩
  · exact ⟨_,h⟩
  · cases e
  · cases e; exact ⟨_,p⟩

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
      exact ⟨_,s.plan_same t (by simp only [State.planned,State.running,e,u]; rfl) rfl⟩
    · simp only [State.owed,State.unchecked,e] at u o
      exact ⟨_,s.plan_same t (by simp only [State.planned,State.running,e,u,o]; rfl) rfl⟩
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
      exact ⟨_,s.plan_same t (by
        simp only [State.planned,State.running,e,o,u,ne_eq,ne,not_false_eq_true,↓reduceIte]; rfl) rfl,
        by simp [State.unset],rfl⟩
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

private theorem submission_one (op : PresentOp) (d : IRect) (x : Option Frame)
    (h : submission #[op] d = .ok x) : ∃ f : Frame, x = some f ∧ f.pixels = op.bytes ∧ f.damage = d ∧
      f.width = op.rect.x1.toNat.toUInt32 ∧ f.height = op.rect.y1.toNat.toUInt32 := by
  simp only [submission,checkedFrame,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw,
    Functor.map,Except.map] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h; rename_i e; repeat' split at e
       all_goals first
         | contradiction
         | (cases e; exact ⟨_,rfl,rfl,rfl,rfl,rfl⟩))

/-- An installation keeps the frame of its budget if it is due, and counts it as unchanged otherwise. -/
theorem State.install_due (s n : State σ μ ε ρ τ lim) (b : Backend.State σ μ ε ρ lim)
    (o : LeanGtk.Backend.Output μ ε) (out : HostOutput μ ε) (one : o.outputs = #[out])
    (h : s.install (b,o) = .ok n) :
    n.stats.frames = s.stats.frames ∧
    (out.present = #[] → n.owed = none ∧ n.stats.unchanged = s.stats.unchanged) ∧
    ∀ op, out.present = #[op] → ∃ f : Frame, f.pixels = op.bytes ∧ f.damage = b.damage ∧
      f.width = op.rect.x1.toNat.toUInt32 ∧ f.height = op.rect.y1.toNat.toUInt32 ∧
      n.owed = (if f.due s.stats.frames then some f else none) ∧
      n.stats.unchanged = s.stats.unchanged + if f.due s.stats.frames then 0 else 1 := by
  have single : o.outputs.toList = [out] := by rw [one]
  simp only [State.install,single,bind,Except.bind,pure,Except.pure] at h
  split at h
  · contradiction
  split at h
  · contradiction
  rename_i drawn sent
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h
       refine ⟨rfl,fun empty => ?_,fun op only => ?_⟩
       · rw [empty] at sent
         cases sent
         simp_all [State.owed]
       · rw [only] at sent
         obtain ⟨f,rfl,pixels,damage,width,height⟩ := submission_one op _ _ sent
         refine ⟨f,pixels,damage,width,height,?_⟩
         cases due : f.due s.stats.frames <;> simp_all [State.owed])

/-- Whether an action hands a frame to the window or reads one back from it. -/
def Action.shows : Action μ ε ρ τ α → Bool
  | .present .. | .readback .. => true
  | _ => false

private theorem State.issue_shows (s : State σ μ ε ρ τ lim) (b : Backend.State σ μ ε ρ lim)
    (r : Commands.Receipt μ ε) (act : Turn σ μ ε ρ τ lim) (h : s.issue b r = .ok act) : act.shows = false := by
  simp only [State.issue,State.refuse,call,bind,Except.bind,pure,Except.pure,throw,throwThe,
    MonadExceptOf.throw] at h
  repeat' first
    | contradiction
    | (cases h; rfl)
    | split at h

private theorem State.ready_shows (s : State σ μ ε ρ τ lim) (b : Backend.State σ μ ε ρ lim)
    (out : Output μ ε) (act : Turn σ μ ε ρ τ lim) (h : s.ready b out = .ok act) : act.shows = false := by
  simp only [State.ready,call,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at h
  repeat' first
    | contradiction
    | (cases h; rfl)
    | split at h
  next n _ =>
    cases n <;> simp only [State.attend] at h
    all_goals first
      | (cases h; rfl)
      | (split at h <;> cases h <;> rfl)

private theorem State.running_shows (s : State σ μ ε ρ τ lim) (b : Backend.State σ μ ε ρ lim)
    (out : Output μ ε) (owed : s.frame = none) (unchecked : s.verify = none)
    (act : Turn σ μ ε ρ τ lim) (h : s.running b out = .ok act) : act.shows = false := by
  simp only [State.running,call,owed,unchecked,bind,Except.bind,pure,Except.pure] at h
  repeat' first
    | contradiction
    | (cases h; rfl)
    | exact State.issue_shows _ _ _ _ h
    | exact State.ready_shows _ _ _ _ h
    | split at h

/-- When no frame waits to be shown or compared, the next action neither presents nor reads back. -/
theorem State.plan_shows (s : State σ μ ε ρ τ lim) (t : Instant) (owed : s.owed = none)
    (unchecked : s.unchecked = none) (act : Action μ ε ρ τ (Result (State σ μ ε ρ τ lim)))
    (h : s.plan t = .ok act) : act.shows = false := by
  cases shows : act.shows with
  | false => rfl
  | true =>
    replace h := s.plan_only t h (by cases act <;> first | rfl | cases shows)
    rw [← shows]
    unfold State.planned at h
    dsimp only at h
    split at h
    · cases h; rfl
    · cases h; rfl
    next e =>
      simp only [State.owed,State.unchecked,e] at owed unchecked
      exact State.running_shows _ _ _ (by exact owed) (by exact unchecked) _ h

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
  replace h := s.plan_only t h rfl
  unfold State.planned at h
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
  replace h := s.plan_only t h rfl
  unfold State.planned at h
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
  replace h := s.plan_only t h rfl
  unfold State.planned at h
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

/-! ## The queue of messages, and the texts of input methods -/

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
  | .fullScreen _ resume => ∀ answer, P (resume answer)
  | .ime _ resume | .pointer _ resume => ∀ told, P (resume told)
  | .job work => WorkEvery P work
  | .done _ => True

/-- What one turn may do to the messages that wait: put some at the end, deliver the first one to the
program and take it off, or drop them because the window is ending. -/
def State.Kept (s n : State σ μ ε ρ τ lim) : Prop :=
  (∃ more, n.queued = s.queued ++ more) ∨
  (∃ msg rest b out, s.queued = msg :: rest ∧ n.queued = rest ∧ s.program = some b ∧
    b.deliver msg = .ok out ∧ n.program = some out.1) ∨
  (s.ending = true ∧ n.queued = [])

/-- The state about input methods is this one, or what `Ime.State.follow` makes of it for the program that the
loop has now. -/
def State.Follows (n : State σ μ ε ρ τ lim) (i : Ime.State) : Prop :=
  n.ime = i ∨ ∃ b published, n.program = some b ∧ n.ime = i.follow b.runtime published

/-- What one turn may do to the texts of input methods, besides following the focus: nothing, take a record
that was read in a wait, tell the shim the editor, or take the first text off. This text is given to the
program in the same step, or there is no editor for it any more. -/
def State.Types (s : State σ μ ε ρ τ lim) (act : Action μ ε ρ τ (Result (State σ μ ε ρ τ lim)))
    (n : State σ μ ε ρ τ lim) : Prop :=
  ∃ i, n.Follows i ∧
    (i = s.ime ∨
      (∃ ms resume record, act = .poll ms resume ∧ Ime.isText record = true ∧
        i = (s.ime.take lim record).1) ∨
      (∃ ask resume, act = .ime ask resume ∧ i = {s.ime with wish := ask,told := ask}) ∨
      ∃ b, s.program = some b ∧ (s.ime.release b.runtime = (i,none) ∨
        ∃ text out, s.ime.release b.runtime = (i,some text) ∧ b.write text = .ok out ∧
          n.program = some out.1))

/-- What `State.planned` never changes: what is known about late answers, whether input is merged, the record that
was read ahead, and how many were merged. -/
private abbrev Steady := LateEar × Bool × Option ByteArray × Nat

private def State.steady (s : State σ μ ε ρ τ lim) : Steady := (s.ear,s.mergeInput,s.ahead,s.stats.merged)

/-- The messages that wait, what is known about input methods, and what a turn does not touch. -/
private def State.held (s : State σ μ ε ρ τ lim) : List μ × Ime.State × Steady := (s.queued,s.ime,s.steady)

/-- The result, if there is one, has this queue with something behind it, and followed the focus at most. -/
private def Grown (q : List μ × Ime.State × Steady) (r : Result (State σ μ ε ρ τ lim)) : Prop :=
  ∀ n, r = .ok n → (∃ more, n.queued = q.1 ++ more) ∧ n.Follows q.2.1 ∧ n.steady = q.2.2

private theorem grown_of {q : List μ × Ime.State × Steady} (s : State σ μ ε ρ τ lim) (e : s.held = q) :
    Grown q (.ok s) := fun _ h => by cases h; cases e; exact ⟨⟨[],by simp [State.held]⟩,.inl rfl,rfl⟩

private theorem grown_error (q : List μ × Ime.State × Steady) (e : Error) :
    Grown q (.error e : Result (State σ μ ε ρ τ lim)) := fun _ h => by cases h

private theorem install_queued (s n : State σ μ ε ρ τ lim) (x) (h : s.install x = .ok n) :
    n.queued = s.queued := by
  simp only [State.install,bind,Except.bind,pure,Except.pure] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h; rfl)

private theorem install_steady (s n : State σ μ ε ρ τ lim) (x) (h : s.install x = .ok n) :
    n.steady = s.steady := by
  simp only [State.install,bind,Except.bind,pure,Except.pure] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h; rfl)

/-- After an installation the focus was followed. -/
theorem State.install_ime (s n : State σ μ ε ρ τ lim)
    (o : Backend.State σ μ ε ρ lim × LeanGtk.Backend.Output μ ε) (h : s.install o = .ok n) :
    ∃ published, n.ime = s.ime.follow o.1.runtime published := by
  simp only [State.install,bind,Except.bind,pure,Except.pure] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h; exact ⟨_,rfl⟩)

private theorem grown_install {q : List μ × Ime.State × Steady} (s : State σ μ ε ρ τ lim) (e : s.held = q) (x) :
    Grown q (s.install x) := fun n h => by
  cases e
  obtain ⟨published,k⟩ := State.install_ime s n x h
  exact ⟨⟨[],by simp [install_queued s n x h,State.held]⟩,
    .inr ⟨_,published,State.install_program _ _ _ h,k⟩,install_steady s n x h⟩

private theorem grown_step {q : List μ × Ime.State × Steady} (s : State σ μ ε ρ τ lim) (e : s.held = q) (b) (input) :
    Grown q (s.step b input) := by
  simp only [State.step,bind,Except.bind]
  split
  · exact grown_error _ _
  · refine grown_install _ ?_ _
    exact e

private theorem grown_geometry (s : State σ μ ε ρ τ lim) (d) (bytes) (t) :
    Grown s.held (s.geometry d bytes t) := by
  simp only [State.geometry,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw]
  repeat' split
  all_goals first
    | exact grown_error _ _
    | exact grown_of _ rfl
    | exact grown_install _ rfl _

private theorem note_held (s n : State σ μ ε ρ τ lim) (r) (h : s.note r = some n) :
    n.held = s.held := by
  simp only [State.note] at h
  split at h <;> cases h <;> rfl

private theorem hear_held (s : State σ μ ε ρ τ lim) (r) : (s.hear r).held = s.held := by
  unfold State.hear
  split <;> rfl

private theorem grown_wake (s : State σ μ ε ρ τ lim) (b) (bytes) (t) :
    ∃ i, (i = s.ime ∨ ∃ record, Ime.isText record = true ∧ i = (s.ime.take lim record).1) ∧
      Grown (s.queued,i,s.steady) (s.wake b bytes t) := by
  have heard := fun s : State σ μ ε ρ τ lim => hear_held s
  simp only [State.wake,bind,Except.bind,throw,throwThe,MonadExceptOf.throw]
  generalize State.hear (σ := σ) (μ := μ) (ε := ε) (ρ := ρ) (τ := τ) (lim := lim) = hear at heard ⊢
  repeat' split
  all_goals first
    | (refine ⟨_,.inr ⟨_,by assumption,rfl⟩,?_⟩; exact grown_step _ rfl _ _)
    | refine ⟨_,.inl rfl,?_⟩
  all_goals first
    | with_reducible exact grown_error _ _
    | (refine grown_step _ ?_ _ _
       first
         | (rename_i n e; have same := note_held _ _ _ e; exact same)
         | rfl
         | exact heard _ _)

private theorem grown_enqueue (s : State σ μ ε ρ τ lim) (msg) : Grown s.held (s.enqueue msg) := by
  simp only [State.enqueue,bind,Except.bind,pure,Except.pure]
  split
  · exact grown_error _ _
  · exact fun n h => by cases h; exact ⟨⟨[msg],rfl⟩,.inl rfl,rfl⟩

private theorem grown_panel (s : State σ μ ε ρ τ lim) (notify) (bytes) :
    Grown s.held (s.panelResult notify bytes) := by
  simp only [State.panelResult,bind,Except.bind,pure,Except.pure]
  repeat' split
  all_goals first
    | exact grown_error _ _
    | exact grown_of _ rfl
    | exact grown_enqueue {s with panels := _,stats := _} _

private theorem grown_dropped (s : State σ μ ε ρ τ lim) (b) (serial) (place) (reply) :
    Grown s.held (s.dropped b serial place reply) := by
  simp only [State.dropped,bind,Except.bind]
  repeat' split
  all_goals first
    | exact grown_error _ _
    | exact grown_of _ rfl
    | exact grown_install _ rfl _

private theorem grown_opened (s : State σ μ ε ρ τ lim) (b) (serial) (reply) :
    Grown s.held (.ok (s.opened b serial reply)) := by
  intro n h
  cases h
  simp only [State.opened]
  split
  · exact ⟨⟨[],by simp [State.queued,State.held]⟩,.inl rfl,rfl⟩
  · exact ⟨⟨_,rfl⟩,.inl rfl,rfl⟩

private theorem grown_call (q : List μ × Ime.State × Steady) (request) (resume : ByteArray → Result (State σ μ ε ρ τ lim))
    (h : ∀ bytes, Grown q (resume bytes)) :
    (call (ε := ε) (ρ := ρ) (τ := τ) request resume).Every (Grown q) := by
  intro bytes
  dsimp only
  split
  · exact grown_error _ _
  · exact h bytes

private theorem grown_issue (s : State σ μ ε ρ τ lim) (b) (r) (act) (h : s.issue b r = .ok act) :
    act.Every (Grown s.held) := by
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

private theorem grown_attend (s : State σ μ ε ρ τ lim) (b) (n) : (s.attend b n).Every (Grown s.held) := by
  cases n <;> simp only [State.attend]
  · split
    · exact grown_of _ rfl
    · exact fun _ => grown_dropped s _ _ _ _
  · split
    · exact grown_of _ rfl
    · exact fun _ => grown_opened s _ _ _
  all_goals exact fun told => grown_of _ (by cases told <;> rfl)

private theorem grown_job (q : List μ × Ime.State × Steady) (jobs : Jobs.State Unit μ ρ τ lim) (cmd : Jobs.Command Unit μ ε)
    (f : Jobs.State Unit μ ρ τ lim → State σ μ ε ρ τ lim) (work) (same : ∀ j, (f j).held = q)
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

private theorem grown_probe (q : List μ × Ime.State × Steady) (jobs : Jobs.State Unit μ ρ τ lim)
    (f : Jobs.State Unit μ ρ τ lim → State σ μ ε ρ τ lim) (same : ∀ j, (f j).held = q) :
    WorkEvery (ε := ε) (Grown q) (jobs.probe fun j => .ok (f j)) := by
  intro r
  dsimp only [Id.run]
  repeat' split
  all_goals exact grown_of _ (same _)

/-- A property of every way to go on may be weakened. -/
theorem Action.Every.imp {P Q : α → Prop} (h : ∀ x, P x → Q x) {act : Action μ ε ρ τ α}
    (a : act.Every P) : act.Every Q := by
  cases act with
  | job work =>
    cases work <;> simp only [Action.Every,WorkEvery] at a ⊢
    case effect => exact ⟨fun r => h _ (a.1 r),fun x e => h _ (a.2 x e)⟩
    all_goals first | exact h _ a | exact fun _ => h _ (a _)
  | done => trivial
  | _ => simp only [Action.Every] at a ⊢; first | exact h _ a | exact fun _ => h _ (a _) | exact fun _ _ => h _ (a _ _)

/-- What holds for every way a turn goes on. -/
private def Moved (s : State σ μ ε ρ τ lim) (act : Turn σ μ ε ρ τ lim) : Prop :=
  act.Every fun r => ∀ n, r = .ok n → (s.Kept n ∧ s.Types act n) ∧ n.steady = s.steady

private theorem moved {s : State σ μ ε ρ τ lim} {act : Turn σ μ ε ρ τ lim} (a : act.Every (Grown s.held)) :
    Moved s act :=
  a.imp fun _ g n e => ⟨⟨.inl (g n e).1,s.ime,(g n e).2.1,.inl rfl⟩,(g n e).2.2⟩

private theorem moved_wake (s : State σ μ ε ρ τ lim) (b) (ms) : Moved s (.poll ms (s.wake b)) := by
  intro bytes t n e
  obtain ⟨i,from_,g⟩ := grown_wake s b bytes t
  exact ⟨⟨.inl (g n e).1,i,(g n e).2.1,from_.imp id fun ⟨r,k⟩ => .inl ⟨_,_,r,rfl,k⟩⟩,(g n e).2.2⟩

private theorem moved_next (s : State σ μ ε ρ τ lim) (b) (t) : Moved s (.advance (s.wake b none t)) := by
  refine moved ?_
  simp only [Action.Every,State.wake]
  repeat' split
  all_goals exact grown_step _ rfl _ _

private theorem moved_typed (s : State σ μ ε ρ τ lim) (b) (out) (phase : s.phase = .running (b,out)) :
    Moved s (.advance (s.typed b)) := by
  intro n e
  have at_ : s.program = some b := by simp [State.program,phase]
  simp only [State.typed,bind,Except.bind] at e
  split at e
  next i none_ =>
    cases e
    exact ⟨⟨.inl ⟨[],by simp [State.queued]⟩,i,.inl rfl,.inr (.inr (.inr ⟨b,at_,.inl none_⟩))⟩,rfl⟩
  next i text some_ =>
    split at e
    · cases e
    next o wrote =>
      have g := grown_install {s with ime := i} rfl o n e
      exact ⟨⟨.inl g.1,i,g.2.1,.inr (.inr (.inr ⟨b,at_,.inr ⟨text,o,some_,wrote,State.install_program _ _ _ e⟩⟩))⟩,g.2.2⟩

private theorem kept_ready (s : State σ μ ε ρ τ lim) (b) (out) (phase : s.phase = .running (b,out)) (act)
    (h : s.ready b out = .ok act) : Moved s act := by
  simp only [State.ready,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h
       first
         | exact moved (grown_attend s _ _)
         | exact moved (grown_step _ rfl _ _)
         | exact moved_typed s b out phase
         | exact moved (grown_call _ _ _ fun _ => grown_panel {s with panelProbed := true} _ _)
         | exact moved (grown_probe _ s.jobs (fun j => {s with jobs := j,probed := true}) fun _ => rfl)
         | exact moved_next s _ _
         | exact moved_wake s _ _
         | (intro _ e; cases e; done)
         | exact moved (grown_of _ rfl)
         | exact moved (grown_install _ rfl _)
         | (rename_i msg rest q _ _ o to
            intro n e
            obtain ⟨published,k⟩ := State.install_ime _ n _ e
            refine ⟨⟨.inr (.inl ⟨msg,rest,b,o,?_,install_queued _ n _ e,by simp [State.program,phase],
              to,State.install_program _ _ _ e⟩),_,
              .inr ⟨_,published,State.install_program _ _ _ e,k⟩,.inl rfl⟩,by have k := install_steady _ _ _ e; exact k⟩
            split at q
            · cases q
            · exact q))

private theorem State.planned_moves (s : State σ μ ε ρ τ lim) (t : Instant)
    (act : Action μ ε ρ τ (Result (State σ μ ε ρ τ lim))) (h : s.planned t = .ok act) : Moved s act := by
  unfold State.planned at h
  dsimp only at h
  split at h
  next => cases h; exact moved (grown_of _ rfl)
  next => cases h; exact moved fun _ _ => grown_geometry {s with now := _} _ _ _
  next b out e =>
    simp only [State.running,bind,Except.bind,pure,Except.pure] at h
    repeat' split at h
    all_goals first
      | contradiction
      | (cases h
         first
           | trivial
           | exact moved (grown_of _ rfl)
           | exact moved (grown_step {s with now := _} rfl _ _)
           | (rintro told n ⟨⟩
              exact ⟨⟨.inl ⟨[],by simp [State.queued]⟩,_,.inl rfl,.inr (.inr (.inl ⟨_,_,rfl,rfl⟩))⟩,rfl⟩)
           | exact moved fun _ => grown_of _ rfl
           | exact moved fun answer => grown_of _ (by cases answer <;> rfl)
           | (refine moved fun bytes => ?_
              dsimp only
              repeat' split
              all_goals first | exact grown_of _ rfl | exact grown_error _ _)
           | (intro bytes n e
              dsimp only at e
              split at e
              · cases e
              · cases e
                refine ⟨⟨.inr (.inr ⟨?_,rfl⟩),_,.inl rfl,.inl rfl⟩,rfl⟩
                simp_all [State.ending]))
      | (have g := grown_issue _ _ _ _ h; exact moved g)
      | (rename_i w; cases h
         exact moved (grown_job _ s.jobs _ (fun j => {s with now := max s.now t,work := _,jobs := j}) _
           (fun _ => rfl) w))
      | exact kept_ready {s with now := max s.now t} b out e act h

/-- One turn keeps the messages in order. It adds behind them, or delivers the first one and takes it off
in the same step, or drops them when the window is ending. `State.Types` says what it does to texts. -/
theorem State.plan_moves (s : State σ μ ε ρ τ lim) (t : Instant)
    (act : Action μ ε ρ τ (Result (State σ μ ε ρ τ lim))) (h : s.plan t = .ok act) :
    act.Every fun r => ∀ n, r = .ok n → s.Kept n ∧ s.Types act n := by
  rcases s.plan_cases t h with h | ⟨_,_,p,⟨_,rfl⟩ | ⟨_,rfl⟩⟩
  · exact (s.planned_moves t act h).imp fun _ g n e => (g n e).1
  · intro reply n e
    dsimp only at e
    split at e <;> cases e <;> exact ⟨.inl ⟨[],by simp [State.queued]⟩,s.ime,.inl rfl,.inl rfl⟩
  · intro bytes t n e
    obtain ⟨⟨k,i,f,c⟩,_⟩ := s.planned_moves _ _ p bytes t n e
    refine ⟨k,i,f,c.imp id (Or.imp ?_ (Or.imp ?_ id))⟩
    · rintro ⟨_,_,r,_,x⟩; exact ⟨_,_,r,rfl,x⟩
    · rintro ⟨_,_,x,_⟩; cases x

/-- Whatever the plan without late answers does, and however it goes on, the loop still knows the same about
late answers. -/
theorem State.planned_ear (s : State σ μ ε ρ τ lim) (t : Instant)
    (act : Action μ ε ρ τ (Result (State σ μ ε ρ τ lim))) (h : s.planned t = .ok act) :
    act.Every fun r => ∀ n, r = .ok n → n.ear = s.ear :=
  (s.planned_moves t act h).imp fun _ g n e => congrArg Prod.fst (g n e).2

/-- Whatever the plan does, and however it goes on: the choice about merging, the record that was read ahead and
the number of merged records stay. Only `perform` changes the last two, after a wait. -/
theorem State.plan_ahead (s : State σ μ ε ρ τ lim) (t : Instant)
    (act : Action μ ε ρ τ (Result (State σ μ ε ρ τ lim))) (h : s.plan t = .ok act) :
    act.Every fun r => ∀ n, r = .ok n →
      n.mergeInput = s.mergeInput ∧ n.ahead = s.ahead ∧ n.stats.merged = s.stats.merged := by
  have good : ∀ n : State σ μ ε ρ τ lim, n.steady = s.steady →
      n.mergeInput = s.mergeInput ∧ n.ahead = s.ahead ∧ n.stats.merged = s.stats.merged := by
    intro n e
    simp only [State.steady,Prod.mk.injEq] at e
    exact e.2
  rcases s.plan_cases t h with h | ⟨_,_,p,⟨_,rfl⟩ | ⟨_,rfl⟩⟩
  · exact (s.planned_moves t act h).imp fun _ g n e => good n (g n e).2
  · intro reply n e
    dsimp only at e
    split at e <;> cases e <;> exact ⟨rfl,rfl,rfl⟩
  · intro bytes t n e
    exact good n (s.planned_moves _ _ p bytes t n e).2

/-- One turn keeps the messages in order, as `State.plan_moves` says. -/
theorem State.plan_queued (s : State σ μ ε ρ τ lim) (t : Instant)
    (act : Action μ ε ρ τ (Result (State σ μ ε ρ τ lim))) (h : s.plan t = .ok act) :
    act.Every fun r => ∀ n, r = .ok n → s.Kept n :=
  (s.plan_moves t act h).imp fun _ g n e => (g n e).1

/-! ## Pastes into a text field -/

/-- Texts that were read from the clipboard for a text field and that the router does not have yet, each
with its ticket. -/
def State.texts (s : State σ μ ε ρ τ lim) : List (Nat × String) := s.pasted

/-- The ticket of the paste whose turn it is, if the next work that an input left is a paste. -/
def State.asked? (s : State σ μ ε ρ τ lim) : Option Nat :=
  match s.work with
  | .inr r :: _ => r.request.ticket?
  | _ => none

/-- The tickets of all pastes that an input left as work, in order. -/
def State.tickets (s : State σ μ ε ρ τ lim) : List Nat :=
  s.work.filterMap fun
    | .inr r => r.request.ticket?
    | .inl _ => none

/-- Whether an answer of the pasteboard is still to come. -/
def State.reading (s : State σ μ ε ρ τ lim) : Bool := s.board.busy

/-- What one turn may do to the texts for a text field: nothing; put the text of one finished read at the end,
with the ticket of the paste whose turn it was; give the first text to the router of the window and take it
off; or drop them because the window is ending. No message comes from any of it. -/
def State.Pastes (s : State σ μ ε ρ τ lim) (act : Action μ ε ρ τ (Result (State σ μ ε ρ τ lim)))
    (n : State σ μ ε ρ τ lim) : Prop :=
  n.texts = s.texts ∨
  (∃ ticket request budget resume bytes text, s.asked? = some ticket ∧
    act = .transfer request budget resume ∧ resume bytes = .ok n ∧ Pasteboard.Holds lim bytes text ∧
    n.texts = s.texts ++ [(ticket,text)] ∧ n.queued = s.queued) ∨
  (∃ ticket text rest b out, s.texts = (ticket,text) :: rest ∧ n.texts = rest ∧ s.program = some b ∧
    b.paste ticket text = .ok out ∧ n.program = some out.1 ∧ n.queued = s.queued) ∨
  (s.ending = true ∧ n.texts = [])

/-- The result, if there is one, has these texts and this pasteboard. -/
private def Still (s : State σ μ ε ρ τ lim) (r : Result (State σ μ ε ρ τ lim)) : Prop :=
  ∀ n, r = .ok n → n.pasted = s.pasted ∧ n.board = s.board

private theorem still_of {s : State σ μ ε ρ τ lim} (t : State σ μ ε ρ τ lim) (a : t.pasted = s.pasted)
    (b : t.board = s.board) : Still s (.ok t) := fun _ h => by cases h; exact ⟨a,b⟩

private theorem still_error (s : State σ μ ε ρ τ lim) (e : Error) : Still s (.error e) :=
  fun _ h => by cases h

private theorem install_still {s : State σ μ ε ρ τ lim} (t : State σ μ ε ρ τ lim) (a : t.pasted = s.pasted)
    (b : t.board = s.board) (x) : Still s (t.install x) := by
  intro n h
  simp only [State.install,bind,Except.bind,pure,Except.pure] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h; exact ⟨a,b⟩)

private theorem step_still {s : State σ μ ε ρ τ lim} (t : State σ μ ε ρ τ lim) (a : t.pasted = s.pasted)
    (b : t.board = s.board) (x) (input) : Still s (t.step x input) := by
  simp only [State.step,bind,Except.bind]
  split
  · exact still_error _ _
  · exact install_still _ (by exact a) (by exact b) _

private theorem note_still (s n : State σ μ ε ρ τ lim) (r) (h : s.note r = some n) :
    n.pasted = s.pasted ∧ n.board = s.board := by
  simp only [State.note] at h
  split at h <;> cases h <;> exact ⟨rfl,rfl⟩

private theorem hear_still (s : State σ μ ε ρ τ lim) (r) :
    (s.hear r).pasted = s.pasted ∧ (s.hear r).board = s.board := by
  unfold State.hear
  split <;> exact ⟨rfl,rfl⟩

private theorem wake_still (s : State σ μ ε ρ τ lim) (b) (bytes) (t) : Still s (s.wake b bytes t) := by
  have heard := fun s : State σ μ ε ρ τ lim => hear_still s
  simp only [State.wake,bind,Except.bind,throw,throwThe,MonadExceptOf.throw]
  generalize State.hear (σ := σ) (μ := μ) (ε := ε) (ρ := ρ) (τ := τ) (lim := lim) = hear at heard ⊢
  repeat' split
  all_goals first
    | with_reducible exact still_error _ _
    | (refine step_still _ ?_ ?_ _ _ <;> first
         | (rename_i n e; have same := note_still _ _ _ e; exact same.1)
         | (rename_i n e; have same := note_still _ _ _ e; exact same.2)
         | rfl
         | exact (heard _ _).1
         | exact (heard _ _).2)

private theorem geometry_still (s : State σ μ ε ρ τ lim) (d) (bytes) (t) : Still s (s.geometry d bytes t) := by
  simp only [State.geometry,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw]
  repeat' split
  all_goals first
    | exact still_error _ _
    | exact still_of _ rfl rfl
    | exact install_still _ rfl rfl _

private theorem enqueue_still {s : State σ μ ε ρ τ lim} (t : State σ μ ε ρ τ lim) (a : t.pasted = s.pasted)
    (b : t.board = s.board) (msg) : Still s (t.enqueue msg) := by
  simp only [State.enqueue,bind,Except.bind,pure,Except.pure]
  split
  · exact still_error _ _
  · exact still_of _ a b

private theorem panel_still {s : State σ μ ε ρ τ lim} (t : State σ μ ε ρ τ lim) (a : t.pasted = s.pasted)
    (b : t.board = s.board) (notify) (bytes) : Still s (t.panelResult notify bytes) := by
  simp only [State.panelResult,bind,Except.bind,pure,Except.pure]
  repeat' split
  all_goals first
    | exact still_error _ _
    | exact still_of _ a b
    | exact enqueue_still _ (by exact a) (by exact b) _

private theorem call_still {s : State σ μ ε ρ τ lim} (request)
    (resume : ByteArray → Result (State σ μ ε ρ τ lim)) (h : ∀ bytes, Still s (resume bytes)) :
    (call (ε := ε) (ρ := ρ) (τ := τ) request resume).Every (Still s) := by
  intro bytes
  dsimp only
  split
  · exact still_error _ _
  · exact h bytes

private theorem attend_still (s : State σ μ ε ρ τ lim) (b) (n) : (s.attend b n).Every (Still s) := by
  cases n <;> simp only [State.attend]
  · split
    · exact still_of _ rfl rfl
    · intro reply
      simp only [State.dropped,bind,Except.bind]
      repeat' split
      all_goals first
        | exact still_error _ _
        | exact still_of _ rfl rfl
        | exact install_still _ rfl rfl _
  · split
    · exact still_of _ rfl rfl
    · intro reply
      simp only [State.opened]
      split <;> exact still_of _ rfl rfl
  all_goals exact fun _ => still_of _ rfl rfl

private theorem job_still {s : State σ μ ε ρ τ lim} (jobs : Jobs.State Unit μ ρ τ lim)
    (cmd : Jobs.Command Unit μ ε) (f : Jobs.State Unit μ ρ τ lim → State σ μ ε ρ τ lim) (work)
    (good : ∀ j, Still s (.ok (f j))) (h : jobs.issue cmd (fun j => .ok (f j)) = .ok work) :
    WorkEvery (Still s) work := by
  simp only [Jobs.State.issue,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h
       first
         | exact good _
         | exact fun _ => good _
         | exact ⟨fun _ => good _,fun x e => by cases e; exact good _⟩)

private theorem typed_still (s : State σ μ ε ρ τ lim) (b) : Still s (s.typed b) := by
  simp only [State.typed,bind,Except.bind]
  repeat' split
  all_goals first
    | exact still_error _ _
    | exact still_of _ rfl rfl
    | exact install_still _ rfl rfl _

/-- What holds for every way a turn goes on. -/
private def Handled (s : State σ μ ε ρ τ lim) (act : Turn σ μ ε ρ τ lim) : Prop :=
  act.Every fun r => ∀ n, r = .ok n → s.Pastes act n ∧ (s.reading = false → n.reading = false)

private theorem handled {s : State σ μ ε ρ τ lim} {act : Turn σ μ ε ρ τ lim} (a : act.Every (Still s)) :
    Handled s act :=
  a.imp fun _ g n e => ⟨.inl (g n e).1,by simp only [State.reading,(g n e).2]; exact id⟩

private theorem handled_issue (s t : State σ μ ε ρ τ lim) (b) (r) (act) (a : t.pasted = s.pasted)
    (c : t.board = s.board) (q : t.replies = s.replies) (turn : s.asked? = r.request.ticket?)
    (h : t.issue b r = .ok act) : Handled s act := by
  simp only [State.issue,State.refuse,bind,Except.bind,pure,Except.pure,throw,throwThe,
    MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h
       first
         | exact handled (still_of _ a c)
         | exact handled (enqueue_still _ a c _)
         | exact handled (call_still _ _ fun _ => panel_still {t with panels := _,panelProbed := true} a c _ _)
         | (intro bytes n e
            dsimp only at e
            split at e
            · cases e
            split at e
            · cases e
            next x got =>
              obtain ⟨board,result⟩ := x
              cases result with
              | none => cases e
              | some result =>
                have free := Pasteboard.State.receive_free got
                cases result with
                | pasted msg =>
                  have k := enqueue_still (s := {t with board}) _ rfl rfl msg n e
                  exact ⟨.inl (k.1.trans a),fun _ => by simp only [State.reading,k.2]; exact free⟩
                | field ticket text =>
                  cases e
                  obtain ⟨asked,held⟩ := Pasteboard.State.dispatch_field (r := r) (by assumption) got
                  exact ⟨.inr (.inl ⟨ticket,_,_,_,bytes,text,turn.trans asked,rfl,by simp_all,held,
                    by simp [State.texts,a],q⟩),fun _ => free⟩
                | failed =>
                  dsimp only at e
                  first
                    | (split at e <;> cases e <;> exact ⟨.inl a,fun _ => free⟩)
                    | (cases e; exact ⟨.inl a,fun _ => free⟩)
                | copied => cases e; exact ⟨.inl a,fun _ => free⟩
                | cancelled => cases e; exact ⟨.inl a,fun _ => free⟩))

private theorem handled_ready (s : State σ μ ε ρ τ lim) (b) (out) (phase : s.phase = .running (b,out)) (act)
    (h : s.ready b out = .ok act) : Handled s act := by
  have at_ : s.program = some b := by simp [State.program,phase]
  simp only [State.ready,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h
       first
         | (intro _ e; cases e; done)
         | exact handled (attend_still s b _)
         | exact handled (step_still _ rfl rfl _ _)
         | exact handled (install_still _ rfl rfl _)
         | exact handled (typed_still s b)
         | exact handled (call_still _ _ fun _ => panel_still {s with panelProbed := true} rfl rfl _ _)
         | exact handled (wake_still s b _ _)
         | exact handled fun bytes u => wake_still s b bytes u
         | (refine handled fun r => ?_
            dsimp only [Id.run]
            repeat' split
            all_goals exact still_of _ rfl rfl)
         | (rename_i over
            intro n e
            cases e
            refine ⟨.inr (.inr (.inr ⟨?_,rfl⟩)),id⟩
            rcases (Bool.or_eq_true _ _).mp over with x | x <;> simp [State.ending,phase,x]
            done)
         | (rename_i ticket text rest q _ _ o gave
            intro n e
            have k := install_still (s := {s with pasted := rest}) _ rfl rfl _ n e
            exact ⟨.inr (.inr (.inl ⟨ticket,text,rest,b,o,q,k.1,at_,gave,
              State.install_program _ _ _ e,by have k := install_queued _ n _ e; exact k⟩)),
              by simp only [State.reading,k.2]; exact id⟩))

private theorem asked_of {s : State σ μ ε ρ τ lim} {r} {rest} (h : s.work = .inr r :: rest) :
    s.asked? = r.request.ticket? := by simp [State.asked?,h]

private theorem State.planned_pastes (s : State σ μ ε ρ τ lim) (t : Instant)
    (act : Action μ ε ρ τ (Result (State σ μ ε ρ τ lim))) (h : s.planned t = .ok act) : Handled s act := by
  unfold State.planned at h
  dsimp only at h
  split at h
  next => cases h; exact handled (still_of _ rfl rfl)
  next =>
    cases h
    exact handled (s := {s with now := max s.now t}) fun bytes u => geometry_still _ _ _ _
  next b out phase =>
    simp only [State.running,bind,Except.bind,pure,Except.pure] at h
    repeat' split at h
    all_goals first
      | contradiction
      | (cases h
         first
           | trivial
           | exact handled (still_of _ rfl rfl)
           | exact handled (step_still _ rfl rfl _ _)
           | exact handled fun _ => still_of _ rfl rfl
           | exact handled fun answer => still_of _ (by cases answer <;> rfl) (by cases answer <;> rfl)
           | exact handled (call_still _ _ fun _ => still_of _ rfl rfl)
           | (refine handled fun bytes => ?_
              dsimp only
              repeat' split
              all_goals first | exact still_of _ rfl rfl | exact still_error _ _))
      | (refine handled_issue s _ _ _ _ ?_ ?_ ?_ (asked_of (by assumption)) h <;> rfl)
      | (rename_i w; cases h
         exact handled (job_still s.jobs _ (fun j => {s with now := max s.now t,work := _,jobs := j}) _
           (fun _ => still_of _ rfl rfl) w))
      | exact handled_ready {s with now := max s.now t} b out phase act h

/-- One turn does to the texts for a text field what `State.Pastes` says, whatever the host answers. A
pasteboard that is free before a turn is free after it. -/
theorem State.plan_pastes (s : State σ μ ε ρ τ lim) (t : Instant)
    (act : Action μ ε ρ τ (Result (State σ μ ε ρ τ lim))) (h : s.plan t = .ok act) :
    act.Every fun r => ∀ n, r = .ok n → s.Pastes act n ∧ (s.reading = false → n.reading = false) := by
  rcases s.plan_cases t h with h | ⟨_,_,p,⟨_,rfl⟩ | ⟨_,rfl⟩⟩
  · exact s.planned_pastes t act h
  · intro reply n e
    dsimp only at e
    split at e <;> cases e <;> exact ⟨.inl rfl,id⟩
  · intro bytes t n e
    obtain ⟨k,free⟩ := s.planned_pastes _ _ p bytes t n e
    refine ⟨k.imp id (Or.imp ?_ id),free⟩
    rintro ⟨_,_,_,_,_,_,_,x,_⟩
    cases x

/-- A loop starts with no paste, and its pasteboard is free. -/
theorem start_texts (p : Program σ μ ε ρ) (cfg : Config μ lim) (mode : Runtime.Mode μ)
    (services : Service.Config σ μ) (s : State σ μ ε ρ τ lim) (h : start p cfg mode services = .ok s) :
    s.tickets = [] ∧ s.texts = [] ∧ s.reading = false := by
  simp only [start,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h; exact ⟨rfl,rfl,rfl⟩)

private theorem handoff_tickets (out : HostOutput μ ε) :
    (handoff out).filterMap (fun | .inr r => r.request.ticket? | .inl _ => none) =
      out.records.filterMap (·.request.ticket?) := by
  simp only [handoff,List.filterMap_append,List.filterMap_filterMap,List.filterMap_map]
  have none_ : ∀ l : List TaskId, l.filterMap ((fun | .inr r => r.request.ticket? | .inl _ => none :
      Sum (Jobs.Command Unit μ ε) (Commands.Receipt μ ε) → Option Nat) ∘ fun id => .inl (.cancel () id)) = [] := by
    intro l
    induction l <;> simp_all
  rw [none_,List.append_nil]
  congr 1
  funext r
  obtain ⟨_,request⟩ := r
  cases request with
  | privileged _ op => cases op <;> rfl
  | _ => rfl

/-- Taking over an input leaves the pastes that it asked for, in order. -/
theorem State.install_tickets (s n : State σ μ ε ρ τ lim)
    (o : Backend.State σ μ ε ρ lim × LeanGtk.Backend.Output μ ε) (h : s.install o = .ok n) :
    ∃ out, o.2.outputs = #[out] ∧ n.tickets = out.records.filterMap (·.request.ticket?) := by
  simp only [State.install,bind,Except.bind,pure,Except.pure] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h
       refine ⟨_,by rw [← Array.toList_inj]; assumption,?_⟩
       exact handoff_tickets _)

/-! ## Full screen -/

/-- What a turn may do to the wish for full screen: nothing new, or take over that of the view which was
published in this turn. -/
def State.Heeds (s n : State σ μ ε ρ τ lim) : Prop :=
  (n.screen.wish = s.screen.wish ∧ (n.screen.fresh = true → s.screen.fresh = true)) ∨
  (n.screen.wish ≠ s.screen.wish ∧ ∃ b w, n.program = some b ∧
    s.asks b.runtime.model = .ok w ∧ n.screen.wish = w.full)

/-- What a turn may do to a report that the program was not told yet: nothing, or tell the program, or
close the window because its time is over. -/
def State.Tells (s n : State σ μ ε ρ τ lim) (now : Instant) : Prop :=
  ∀ on, s.untold = some on → n.untold = some on ∨ s.expired now = true ∨
    ∃ b out, s.program = some b ∧ (128 ≤ lim.displayReply → b.tell on = .ok out) ∧ n.program = some out.1

/-- Nothing about full screen changes but the wish. -/
private def Heeded (s : State σ μ ε ρ τ lim) (r : Result (State σ μ ε ρ τ lim)) : Prop :=
  ∀ n, r = .ok n → s.Heeds n ∧ n.screen.has = s.screen.has ∧ n.staged = s.staged

/-- The two fields that most steps keep. -/
private def Same (s t : State σ μ ε ρ τ lim) : Prop := t.screen = s.screen ∧ t.staged = s.staged

private theorem heeded_of {s t : State σ μ ε ρ τ lim} (e : Same s t) : Heeded s (.ok t) := by
  intro n h
  cases h
  exact ⟨.inl ⟨by rw [e.1],by rw [e.1]; exact id⟩,by rw [e.1],e.2⟩

private theorem heeded_error (s : State σ μ ε ρ τ lim) (e : Error) : Heeded s (.error e) :=
  fun _ h => by cases h

/-- The screen after an installation: the published view may change the wish. -/
theorem State.install_screen (s n : State σ μ ε ρ τ lim)
    (o : Backend.State σ μ ε ρ lim × LeanGtk.Backend.Output μ ε) (h : s.install o = .ok n) :
    n.screen = s.screen ∨ ∃ w, s.asks o.1.runtime.model = .ok w ∧ n.screen = s.screen.view s.told w.full := by
  simp only [State.install,bind,Except.bind,pure,Except.pure] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h; simp_all)

private theorem install_staged (s n : State σ μ ε ρ τ lim) (x) (h : s.install x = .ok n) :
    n.staged = s.staged := by
  simp only [State.install,bind,Except.bind,pure,Except.pure] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h; rfl)

private theorem heeded_install {s t : State σ μ ε ρ τ lim} (asks : t.asks = s.asks)
    (wish : t.screen.wish = s.screen.wish) (fresh : t.screen.fresh = true → s.screen.fresh = true)
    (x) (n) (h : t.install x = .ok n) :
    s.Heeds n ∧ n.screen.has = t.screen.has ∧ n.staged = t.staged := by
  rcases State.install_screen _ _ _ h with e | ⟨w,ask,e⟩
  · exact ⟨.inl ⟨by rw [e,wish],by rw [e]; exact fresh⟩,by rw [e],install_staged _ _ _ h⟩
  · refine ⟨?_,by rw [e]; unfold Screen.view; split <;> rfl,install_staged _ _ _ h⟩
    by_cases same : w.full = t.screen.wish
    · rw [same,Screen.view_same] at e
      exact .inl ⟨by rw [e,wish],by rw [e]; exact fresh⟩
    · have now : n.screen.wish = w.full := by rw [e]; unfold Screen.view; rw [ite_eq_right same]; rfl
      exact .inr ⟨by rw [now,← wish]; exact same,_,w,State.install_program _ _ _ h,asks ▸ ask,now⟩

private theorem heeded_step {s t : State σ μ ε ρ τ lim} (asks : t.asks = s.asks)
    (same : Same s t) (b) (input) : Heeded s (t.step b input) := by
  simp only [State.step,bind,Except.bind]
  split
  · exact heeded_error _ _
  · intro n h
    have k := heeded_install (s := s) (by exact asks) (by exact congrArg _ same.1)
      (by exact fun f => same.1 ▸ f) _ n h
    exact ⟨k.1,k.2.1.trans (congrArg _ same.1),k.2.2.trans same.2⟩

private theorem heeded_hear (s : State σ μ ε ρ τ lim) (r) :
    (s.hear r).asks = s.asks ∧ (s.hear r).screen.wish = s.screen.wish ∧
    ((s.hear r).screen.fresh = true → s.screen.fresh = true) := by
  unfold State.hear
  split <;> simp_all [Screen.report,Screen.settle]

private theorem note_screen (s n : State σ μ ε ρ τ lim) (r) (h : s.note r = some n) :
    Same s n ∧ n.asks = s.asks := by
  simp only [State.note] at h
  split at h <;> cases h <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

private theorem heeds_wake (s : State σ μ ε ρ τ lim) (b) (bytes) (t) (n)
    (h : s.wake b bytes t = .ok n) : s.Heeds n ∧ (bytes = none → n.screen.has = s.screen.has) := by
  revert n
  have heard := fun (s : State σ μ ε ρ τ lim) r => heeded_hear s r
  simp only [State.wake,bind,Except.bind,throw,throwThe,MonadExceptOf.throw]
  generalize State.hear (σ := σ) (μ := μ) (ε := ε) (ρ := ρ) (τ := τ) (lim := lim) = hear at heard ⊢
  -- A turn with a clock step may also stage a reply, so only the wish and the state count here.
  have plain : ∀ {t : State σ μ ε ρ τ lim} (input : HostInput μ ρ), t.asks = s.asks → t.screen = s.screen →
      ∀ n, t.step b input = .ok n → s.Heeds n ∧ (bytes = none → n.screen.has = s.screen.has) := by
    intro t input asks same n h
    simp only [State.step,bind,Except.bind] at h
    split at h
    · contradiction
    · have k := heeded_install (s := s) (by exact asks) (by exact congrArg _ same)
        (by exact fun f => same ▸ f) _ n h
      exact ⟨k.1,fun _ => k.2.1.trans (congrArg _ same)⟩
  repeat' split
  all_goals first
    | with_reducible exact fun _ h => by cases h
    | (rename_i n e
       have same := note_screen _ _ _ e
       exact plain _ (by exact same.2) (by exact same.1.1))
    | exact plain _ (by rfl) (by rfl)
    | (intro n h
       simp only [State.step,bind,Except.bind] at h
       split at h
       · contradiction
       · have k := heeded_install (s := s) (by exact (heard _ _).1) (by exact (heard _ _).2.1)
           (by exact (heard _ _).2.2) _ n h
         exact ⟨k.1,nofun⟩)

private theorem heeded_typed (s : State σ μ ε ρ τ lim) (b) : Heeded s (s.typed b) := by
  simp only [State.typed,bind,Except.bind]
  repeat' split
  all_goals first
    | exact heeded_error _ _
    | exact heeded_of ⟨rfl,rfl⟩
    | exact heeded_install (s := s) (by rfl) (by rfl) (by exact id) _

private theorem heeded_enqueue {s t : State σ μ ε ρ τ lim} (e : Same s t) (msg) :
    Heeded s (t.enqueue msg) := by
  simp only [State.enqueue,bind,Except.bind,pure,Except.pure]
  split
  · exact heeded_error _ _
  · exact heeded_of e

private theorem heeded_panel {s t : State σ μ ε ρ τ lim} (e : Same s t) (notify) (bytes) :
    Heeded s (t.panelResult notify bytes) := by
  simp only [State.panelResult,bind,Except.bind,pure,Except.pure]
  repeat' split
  all_goals first
    | exact heeded_error _ _
    | exact heeded_of e
    | exact heeded_enqueue (by exact e) _

private theorem heeded_call (s : State σ μ ε ρ τ lim) (request)
    (resume : ByteArray → Result (State σ μ ε ρ τ lim)) (h : ∀ bytes, Heeded s (resume bytes)) :
    (call (ε := ε) (ρ := ρ) (τ := τ) request resume).Every (Heeded s) := by
  intro bytes
  dsimp only
  split
  · exact heeded_error _ _
  · exact h bytes

private theorem heeded_issue (s t : State σ μ ε ρ τ lim) (e : Same s t) (b) (r) (act)
    (h : t.issue b r = .ok act) : act.Every (Heeded s) := by
  simp only [State.issue,State.refuse,bind,Except.bind,pure,Except.pure,throw,throwThe,
    MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h
       first
         | exact heeded_of e
         | exact heeded_enqueue (by exact e) _
         | exact heeded_call _ _ _ fun _ => heeded_panel (by exact e) _ _
         | (refine heeded_call _ _ _ fun bytes => ?_
            repeat' split
            all_goals first
              | exact heeded_error _ _
              | exact heeded_of e
              | exact heeded_enqueue (by exact e) _))

private theorem heeded_dropped (s : State σ μ ε ρ τ lim) (b) (serial) (place) (reply) :
    Heeded s (s.dropped b serial place reply) := by
  simp only [State.dropped,bind,Except.bind]
  repeat' split
  all_goals first
    | exact heeded_error _ _
    | exact heeded_of ⟨rfl,rfl⟩
    | exact heeded_install (s := s) (t := {s with notice := none}) (by rfl) (by rfl) (by exact id) _

private theorem heeded_opened (s : State σ μ ε ρ τ lim) (b) (serial) (reply) :
    Heeded s (.ok (s.opened b serial reply)) := by
  refine heeded_of ?_
  simp only [State.opened]
  split <;> exact ⟨rfl,rfl⟩

private theorem heeded_attend (s : State σ μ ε ρ τ lim) (b) (n) : (s.attend b n).Every (Heeded s) := by
  cases n <;> simp only [State.attend]
  · split
    · exact heeded_of ⟨rfl,rfl⟩
    · exact fun _ => heeded_dropped s _ _ _ _
  · split
    · exact heeded_of ⟨rfl,rfl⟩
    · exact fun _ => heeded_opened s _ _ _
  all_goals exact fun _ => heeded_of ⟨rfl,rfl⟩

private theorem heeded_job (s : State σ μ ε ρ τ lim) (jobs : Jobs.State Unit μ ρ τ lim)
    (cmd : Jobs.Command Unit μ ε) (f : Jobs.State Unit μ ρ τ lim → State σ μ ε ρ τ lim) (work)
    (same : ∀ j, Same s (f j)) (h : jobs.issue cmd (fun j => .ok (f j)) = .ok work) :
    WorkEvery (Heeded s) work := by
  have good : ∀ j, Heeded s (.ok (f j)) := fun j => heeded_of (same j)
  simp only [Jobs.State.issue,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h
       first
         | exact good _
         | exact fun _ => good _
         | exact ⟨fun _ => good _,fun x e => by cases e; exact good _⟩)

private theorem heeded_probe (s : State σ μ ε ρ τ lim) (jobs : Jobs.State Unit μ ρ τ lim)
    (f : Jobs.State Unit μ ρ τ lim → State σ μ ε ρ τ lim) (same : ∀ j, Same s (f j)) :
    WorkEvery (ε := ε) (Heeded s) (jobs.probe fun j => .ok (f j)) := by
  intro r
  dsimp only [Id.run]
  repeat' split
  all_goals exact heeded_of (same _)

/-- What holds for every way a turn goes on. -/
private def Turned (s : State σ μ ε ρ τ lim) (now : Instant) (act : Turn σ μ ε ρ τ lim) : Prop :=
  act.Every fun r => ∀ n, r = .ok n →
    s.Heeds n ∧ (n.screen.has = s.screen.has ∨ ∃ ms resume, act = .poll ms resume) ∧ s.Tells n now

private theorem turned (s : State σ μ ε ρ τ lim) (now) {act : Turn σ μ ε ρ τ lim}
    (a : act.Every (Heeded s)) : Turned s now act :=
  a.imp fun _ g n e => ⟨(g n e).1,.inl (g n e).2.1,fun _ u => .inl (by
    unfold State.untold at u ⊢; rw [(g n e).2.2]; exact u)⟩

private theorem tells_none {s : State σ μ ε ρ τ lim} (h : ∀ i, s.staged = some i → False) (n) (now) :
    s.Tells n now := by
  intro on u
  cases k : s.staged with
  | none => simp [State.untold,k] at u
  | some i => exact (h i k).elim

private theorem step_tells (s n : State σ μ ε ρ τ lim) (b) (input) (on)
    (h : reported input = some on) (ok : s.step b input = .ok n) :
    ∃ out : Backend.State σ μ ε ρ lim × LeanGtk.Backend.Output μ ε,
      (128 ≤ lim.displayReply → b.tell on = .ok out) ∧ n.program = some out.1 := by
  simp only [State.step,bind,Except.bind] at ok
  split at ok
  · contradiction
  next out e =>
    refine ⟨out,fun room => ?_,State.install_program _ _ _ ok⟩
    cases input <;> simp only [reported] at h <;> try contradiction
    rw [(Service.fullScreen?_eq _ _).1 h] at e
    exact Backend.step_fullScreen_ok b on room out e

/-- The step that takes the input which waits. -/
private theorem turned_staged (s : State σ μ ε ρ τ lim) (b) (out) (phase : s.phase = .running (b,out))
    (input) (has : s.staged = some input) :
    Turned (ε := ε) s s.now
      (.advance (State.step {s with staged := none,merged := false,told := reported input}
        (s.receiver b input) input)) := by
  intro n e
  have told := fun on u => step_tells _ n _ input on u e
  simp only [State.step,bind,Except.bind] at e
  split at e
  · contradiction
  · have k := heeded_install (s := s) (by rfl) (by rfl) (by exact id) _ n e
    refine ⟨k.1,.inl k.2.1,fun on u => .inr (.inr ?_)⟩
    simp only [State.untold,has,Option.bind_some] at u
    obtain ⟨o,tell,after⟩ := told on u
    have same : s.receiver b input = b := by
      have calm : b.late input = false := by
        cases input <;> simp only [reported] at u <;> try contradiction
        exact Backend.late_fullScreen b u
      simp [State.receiver,u,calm]
    rw [same] at tell
    exact ⟨b,o,by simp [State.program,phase],tell,after⟩

private theorem turned_over (s : State σ μ ε ρ τ lim) (b) (input) (over : s.expired s.now = true) :
    Turned (ε := ε) s s.now (.advance (State.step {s with staged := none,stopAt := none} b input)) := by
  intro n e
  simp only [State.step,bind,Except.bind] at e
  split at e
  · contradiction
  · have k := heeded_install (s := s) (by rfl) (by rfl) (by exact id) _ n e
    exact ⟨k.1,.inl k.2.1,fun _ _ => .inr (.inl over)⟩

private theorem turned_ready (s : State σ μ ε ρ τ lim) (b) (out) (phase : s.phase = .running (b,out)) (act)
    (h : s.ready b out = .ok act) : Turned s s.now act := by
  simp only [State.ready,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h
       first
         | (rename_i over; exact turned_over s b _ over)
         | (rename_i has; exact turned_staged s b out phase _ has)
         | exact turned s _ (heeded_attend s _ _)
         | exact turned s _ (heeded_step (by rfl) (by exact ⟨rfl,rfl⟩) _ _)
         | exact turned s _ (heeded_typed s _)
         | exact turned s _ (heeded_call _ _ _ fun _ => heeded_panel (by exact ⟨rfl,rfl⟩) _ _)
         | exact turned s _ (heeded_probe s s.jobs (fun j => {s with jobs := j,probed := true}) fun _ => ⟨rfl,rfl⟩)
         | exact fun n e => ⟨(heeds_wake s _ _ _ n e).1,.inl ((heeds_wake s _ _ _ n e).2 rfl),
             tells_none (by assumption) _ _⟩
         | exact fun _ _ n e => ⟨(heeds_wake s _ _ _ n e).1,.inr ⟨_,_,rfl⟩,tells_none (by assumption) _ _⟩
         | exact turned s _ (heeded_error _ _)
         | exact turned s _ (heeded_of (by exact ⟨rfl,rfl⟩))
         | exact turned s _ (heeded_install (s := s) (by rfl) (by rfl) (by exact id) _))

private theorem State.planned_heeds (s : State σ μ ε ρ τ lim) (t : Instant)
    (act : Action μ ε ρ τ (Result (State σ μ ε ρ τ lim))) (h : s.planned t = .ok act) :
    Turned s (max s.now t) act := by
  unfold State.planned at h
  dsimp only at h
  split at h
  next => cases h; exact turned s _ (heeded_of ⟨rfl,rfl⟩)
  next =>
    cases h
    refine turned s _ fun bytes t => ?_
    simp only [State.geometry,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw]
    repeat' split
    all_goals first
      | exact heeded_error _ _
      | exact heeded_of ⟨rfl,rfl⟩
      | exact heeded_install (s := s) (by rfl) (by rfl) (by exact id) _
  next b out e =>
    simp only [State.running,bind,Except.bind,pure,Except.pure] at h
    repeat' split at h
    all_goals first
      | contradiction
      | (cases h
         first
           | trivial
           | exact turned s _ (heeded_of ⟨rfl,rfl⟩)
           | exact turned s _ (heeded_step (by rfl) (by exact ⟨rfl,rfl⟩) _ _)
           | exact turned s _ fun _ => heeded_of ⟨rfl,rfl⟩
           | (rename_i ask
              refine turned s _ fun answer => ?_
              have fresh := ((Screen.due_some _ _).1 (Prod.mk.inj ask).1).2.2.1
              rintro n k
              cases k
              cases answer <;> exact ⟨.inl ⟨rfl,by first | exact fun _ => fresh | exact nofun⟩,rfl,rfl⟩)
           | (refine turned s _ fun bytes => ?_
              dsimp only
              repeat' split
              all_goals first | exact heeded_of ⟨rfl,rfl⟩ | exact heeded_error _ _)
           | (refine turned s _ fun n k => ?_
              cases k
              first
                | exact ⟨.inl ⟨rfl,id⟩,rfl,rfl⟩
                | exact ⟨.inl ⟨rfl,fun f => ((Bool.and_eq_true ..).mp f).1⟩,rfl,rfl⟩))
      | exact turned s _ (heeded_issue s _ (by exact ⟨rfl,rfl⟩) _ _ _ h)
      | (rename_i w; cases h
         exact turned s _ (heeded_job s s.jobs _ (fun j => {s with now := max s.now t,work := _,jobs := j}) _
           (fun _ => ⟨rfl,rfl⟩) w))
      | exact turned_ready {s with now := max s.now t} b out e act h

/-- One turn takes over the wish of a view when that view is published, and no other way. What the window has
changes only by a wait. A report that was read stays until the program is told. -/
theorem State.plan_heeds (s : State σ μ ε ρ τ lim) (t : Instant)
    (act : Action μ ε ρ τ (Result (State σ μ ε ρ τ lim))) (h : s.plan t = .ok act) :
    act.Every fun r => ∀ n, r = .ok n →
      s.Heeds n ∧ (n.screen.has = s.screen.has ∨ ∃ ms resume, act = .poll ms resume) ∧
      s.Tells n (max s.now t) := by
  rcases s.plan_cases t h with h | ⟨ms,resume,p,⟨_,rfl⟩ | ⟨_,rfl⟩⟩
  rotate_left
  · intro reply n e
    dsimp only at e
    split at e <;> cases e <;> exact ⟨.inl ⟨rfl,id⟩,.inl rfl,fun _ u => .inl u⟩
  · intro bytes t n e
    have k := s.planned_heeds _ _ p bytes t n e
    exact ⟨k.1,.inr ⟨_,_,rfl⟩,k.2.2⟩
  exact s.planned_heeds t act h

private theorem State.issue_fullScreen (s : State σ μ ε ρ τ lim) (b : Backend.State σ μ ε ρ lim)
    (r : Commands.Receipt μ ε) (on : Bool) (resume : Option Bool → Result (State σ μ ε ρ τ lim)) :
    s.issue b r ≠ .ok (.fullScreen on resume) := by
  intro h
  simp only [State.issue,State.refuse,call,bind,Except.bind,pure,Except.pure] at h
  repeat' first
    | contradiction
    | (cases h; done)
    | split at h

private theorem State.ready_fullScreen (s : State σ μ ε ρ τ lim) (b : Backend.State σ μ ε ρ lim)
    (out : Output μ ε) (on : Bool) (resume : Option Bool → Result (State σ μ ε ρ τ lim)) :
    s.ready b out ≠ .ok (.fullScreen on resume) := by
  intro h
  simp only [State.ready,call,bind,Except.bind,pure,Except.pure] at h
  repeat' first
    | contradiction
    | (cases h; done)
    | split at h
  next n _ =>
    cases n <;> simp only [State.attend] at h
    · split at h <;> cases h
    · split at h <;> cases h
    all_goals cases h

/-- Full screen is only asked for if that is due, after the frame, the title and the bounds of the view that
wants it, and not for a window that ends. -/
theorem State.plan_asks (s : State σ μ ε ρ τ lim) (t : Instant) (on : Bool)
    (resume : Option Bool → Result (State σ μ ε ρ τ lim)) (h : s.plan t = .ok (.fullScreen on resume)) :
    s.screen.due = some on ∧ s.ending = false ∧ s.owed = none ∧ s.unset = none ∧ s.unbounded = false ∧
      resume = fun answer => .ok (State.answered {s with now := max s.now t} answer) := by
  replace h := s.plan_only t h rfl
  unfold State.planned at h
  dsimp only at h
  split at h
  · cases h
  · cases h
  next b out e =>
    simp only [State.running,bind,Except.bind,pure,Except.pure] at h
    repeat' first
      | contradiction
      | (cases h; done)
      | exact absurd h (State.issue_fullScreen _ _ _ _ _)
      | exact absurd h (State.ready_fullScreen _ _ _ _ _)
      | split at h
    cases h
    rename_i no same bounded _ _ ask
    obtain ⟨due,stays⟩ := Prod.mk.inj ask
    refine ⟨due,by simp only [State.ending,e]; exact stays,?_,?_,?_,rfl⟩
    · simp only [State.owed,e]
      cases k : s.frame with
      | none => rfl
      | some f => exact (no f k).elim
    · simp only [State.unset,e]
      exact ite_eq_left (Decidable.not_not.mp same)
    · exact Bool.eq_false_iff.mpr bounded

private theorem State.issue_waits (s : State σ μ ε ρ τ lim) (b : Backend.State σ μ ε ρ lim)
    (r : Commands.Receipt μ ε) (act) (h : s.issue b r = .ok act) :
    (∀ ms resume, act ≠ .poll ms resume) ∧ ∀ stats, act ≠ .done stats := by
  simp only [State.issue,State.refuse,call,bind,Except.bind,pure,Except.pure] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h; refine ⟨fun _ _ e => ?_,fun _ e => ?_⟩ <;> cases e; done)

private theorem none_of {o : Option α} (h : ∀ i, o = some i → False) : o = none := by
  cases o with
  | none => rfl
  | some i => exact (h i rfl).elim

private theorem State.ready_waits (s : State σ μ ε ρ τ lim) (b : Backend.State σ μ ε ρ lim)
    (out : Output μ ε) (act) (h : s.ready b out = .ok act) :
    (∀ stats, act ≠ .done stats) ∧
    ∀ ms resume, act = .poll ms resume → s.staged = none ∧ resume = s.wake b ∧ s.ime.waiting = [] := by
  simp only [State.ready,call,bind,Except.bind,pure,Except.pure] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h; refine ⟨fun _ e => ?_,fun _ _ e => ?_⟩ <;> cases e; done)
    | (cases h
       refine ⟨by rintro _ ⟨⟩,fun ms resume e => ?_⟩
       cases e
       exact ⟨none_of (by assumption),rfl,by simp_all⟩)
    | (rename_i n _
       cases n <;> simp only [State.attend] at h
       · split at h <;> (cases h; refine ⟨fun _ e => ?_,fun _ _ e => ?_⟩ <;> cases e; done)
       · split at h <;> (cases h; refine ⟨fun _ e => ?_,fun _ _ e => ?_⟩ <;> cases e; done)
       all_goals cases h; refine ⟨fun _ e => ?_,fun _ _ e => ?_⟩ <;> cases e; done)

/-- The loop does not wait or end while something about full screen is to be done. When it waits, it goes on
with `wake`. -/
private theorem State.running_waits (s : State σ μ ε ρ τ lim) (b : Backend.State σ μ ε ρ lim)
    (out : Output μ ε) (act) (h : s.running b out = .ok act) :
    (∀ ms resume, act = .poll ms resume → s.staged = none ∧ s.unbounded = false ∧
      s.screen.late s.now = false ∧ (s.screen.due = none ∨ (b.runtime.closed || b.runtime.closing || out.exit.isSome) = true) ∧
      resume = s.wake b ∧ s.ime.waiting = [] ∧ s.ime.wish = s.ime.told) ∧
    ∀ stats, act = .done stats → (b.runtime.closed || b.runtime.closing || out.exit.isSome) = true := by
  simp only [State.running,bind,Except.bind,pure,Except.pure] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h; refine ⟨fun _ _ e => ?_,fun _ e => ?_⟩ <;> cases e; done)
    | (have k := State.issue_waits _ _ _ _ h
       exact ⟨fun _ _ e => (k.1 _ _ e).elim,fun _ e => (k.2 _ e).elim⟩)
    | (cases h; exact ⟨by rintro _ _ ⟨⟩,fun _ _ => by simp_all⟩)
    | (have k := State.ready_waits _ _ _ _ h
       refine ⟨fun ms resume e => ⟨(k.2 ms resume e).1,?_,?_,?_,(k.2 ms resume e).2.1,
         (k.2 ms resume e).2.2,by simp_all⟩,fun _ e => (k.1 _ e).elim⟩
       · simp_all
       · simp_all
       · cases due : s.screen.due with
         | none => exact .inl rfl
         | some on =>
           refine .inr ?_
           cases stays : (b.runtime.closed || b.runtime.closing || out.exit.isSome) with
           | true => rfl
           | false => simp_all)

private theorem State.planned_waits (s : State σ μ ε ρ τ lim) (t : Instant)
    (act : Action μ ε ρ τ (Result (State σ μ ε ρ τ lim))) (h : s.planned t = .ok act) :
    (∀ ms resume, act = .poll ms resume → s.program.isSome → s.untold = none ∧ s.unbounded = false ∧
      s.screen.late (max s.now t) = false ∧ (s.screen.due = none ∨ s.ending = true)) ∧
    ∀ stats, act = .done stats → s.ending = true := by
  unfold State.planned at h
  dsimp only at h
  split at h
  next e => cases h; refine ⟨fun _ _ e => ?_,fun _ e => ?_⟩ <;> cases e; done
  next e => cases h; exact ⟨fun _ _ _ p => by simp [State.program,e] at p,nofun⟩
  next b out e =>
    have k := State.running_waits _ _ _ _ h
    refine ⟨fun ms resume p _ => ?_,fun stats p => by simp only [State.ending,e]; exact k.2 stats p⟩
    have w := k.1 ms resume p
    exact ⟨by simp [State.untold,show s.staged = none from w.1],w.2.1,
      w.2.2.1,w.2.2.2.1.imp id fun ends => by simp only [State.ending,e]; exact ends⟩

/-- An open window does not wait for input while a request for full screen is due, while its bounds are to be
given again, before the program is told a report, or when a report is overdue. The loop ends only with the window or the program. -/
theorem State.plan_waits (s : State σ μ ε ρ τ lim) (t : Instant)
    (act : Action μ ε ρ τ (Result (State σ μ ε ρ τ lim))) (h : s.plan t = .ok act) :
    (∀ ms resume, act = .poll ms resume → s.program.isSome → s.untold = none ∧ s.unbounded = false ∧
      s.screen.late (max s.now t) = false ∧ (s.screen.due = none ∨ s.ending = true)) ∧
    ∀ stats, act = .done stats → s.ending = true := by
  rcases s.plan_cases t h with h | ⟨_,_,p,⟨_,rfl⟩ | ⟨_,rfl⟩⟩
  · exact s.planned_waits t act h
  · exact ⟨nofun,nofun⟩
  · exact ⟨fun _ _ e => by cases e; exact (s.planned_waits t _ p).1 _ _ rfl,nofun⟩

set_option maxRecDepth 4000 in
private theorem note_fullScreen (s : State σ μ ε ρ τ lim) (on : Bool) :
    s.note (Service.fullScreenRecord on) = none := by
  have e : Files.notice? lim (Service.fullScreenRecord on) = .ok none := by
    cases on <;> rfl
  simp only [State.note,e]

set_option maxRecDepth 4000 in
private theorem text_fullScreen (on : Bool) : Ime.isText (Service.fullScreenRecord on) = false := by
  cases on <;> rfl

/-- A report that is read during a wait: the window has this state, a view that is published in the same turn
may change the wish, and the program is to be told, unless the time of the window is over. -/
theorem State.plan_report (s n : State σ μ ε ρ τ lim) (t sample : Instant) (ms : UInt32)
    (resume : Option ByteArray → Instant → Result (State σ μ ε ρ τ lim)) (on : Bool)
    (h : s.plan t = .ok (.poll ms resume)) (opened : s.program.isSome)
    (ok : resume (some (Service.fullScreenRecord on)) sample = .ok n) :
    s.expired (max (max s.now t) sample) = true ∨
    (n.untold = some on ∧ ∃ wish, n.screen = (s.screen.report on).view none wish) := by
  obtain ⟨_,h⟩ := s.plan_poll t h
  unfold State.planned at h
  dsimp only at h
  split at h
  next e => cases h
  next e => simp [State.program,e] at opened
  next b out e =>
    obtain ⟨_,_,_,_,rfl,_⟩ := (State.running_waits _ _ _ _ h).1 _ resume rfl
    by_cases over : s.expired (max (max s.now t) sample) = true
    · exact .inl over
    · refine .inr ?_
      have size := Service.fullScreenRecord_size on
      have quiet := fun s : State σ μ ε ρ τ lim => note_fullScreen s on
      have other := text_fullScreen on
      have hears := (Service.fullScreen?_eq _ on).2 rfl
      have waits : reported (μ := μ) (ρ := ρ) (.display (Service.fullScreenRecord on)) = some on := hears
      generalize Service.fullScreenRecord on = record at *
      simp only [State.expired] at over
      simp only [State.wake,over,other,size,quiet,State.hear,hears,bind,Except.bind,reduceIte,
        Bool.false_eq_true,throw,throwThe,MonadExceptOf.throw] at ok
      split at ok
      · contradiction
      · simp only [State.step,bind,Except.bind] at ok
        split at ok
        · contradiction
        · refine ⟨by rw [State.untold,install_staged _ _ _ ok]; exact waits,?_⟩
          rcases State.install_screen _ _ _ ok with e | ⟨w,_,e⟩
          · exact ⟨_,e.trans (Screen.view_same _ none).symm⟩
          · exact ⟨_,e⟩

/-! ## Input methods -/

private theorem State.issue_ime (s : State σ μ ε ρ τ lim) (b : Backend.State σ μ ε ρ lim)
    (r : Commands.Receipt μ ε) (ask) (resume : Bool → Result (State σ μ ε ρ τ lim)) :
    s.issue b r ≠ .ok (.ime ask resume) := by
  intro h
  simp only [State.issue,State.refuse,call,bind,Except.bind,pure,Except.pure] at h
  repeat' first
    | contradiction
    | (cases h; done)
    | split at h

private theorem State.ready_ime (s : State σ μ ε ρ τ lim) (b : Backend.State σ μ ε ρ lim)
    (out : Output μ ε) (ask) (resume : Bool → Result (State σ μ ε ρ τ lim)) :
    s.ready b out ≠ .ok (.ime ask resume) := by
  intro h
  simp only [State.ready,call,bind,Except.bind,pure,Except.pure] at h
  repeat' first
    | contradiction
    | (cases h; done)
    | split at h
  next n _ =>
    cases n <;> simp only [State.attend] at h
    · split at h <;> cases h
    · split at h <;> cases h
    all_goals cases h

/-- The shim is told an editor only if it does not know it yet, after the frame, the title and the bounds of
the view. Afterwards it knows what `Ime.State.ask` said for the program that the window shows. -/
theorem State.plan_ime (s : State σ μ ε ρ τ lim) (t : Instant) (ask : Win.Ime.Ask)
    (resume : Bool → Result (State σ μ ε ρ τ lim)) (h : s.plan t = .ok (.ime ask resume)) :
    s.ime.wish ≠ s.ime.told ∧ s.owed = none ∧ s.unset = none ∧
      (∃ b, s.program = some b ∧ ask = s.ime.ask b.runtime) ∧
      resume = fun _ => .ok {s with now := max s.now t,ime.wish := ask,ime.told := ask} := by
  replace h := s.plan_only t h rfl
  unfold State.planned at h
  dsimp only at h
  split at h
  · cases h
  · cases h
  next b out e =>
    simp only [State.running,bind,Except.bind,pure,Except.pure] at h
    repeat' first
      | contradiction
      | (cases h; done)
      | exact absurd h (State.issue_ime _ _ _ _ _)
      | exact absurd h (State.ready_ime _ _ _ _ _)
      | split at h
    cases h
    rename_i no same _ _ _ _ differs
    refine ⟨differs,?_,?_,⟨b,by simp [State.program,e],rfl⟩,rfl⟩
    · simp only [State.owed,e]
      cases k : s.frame with
      | none => rfl
      | some f => exact (no f k).elim
    · simp only [State.unset,e]
      exact ite_eq_left (Decidable.not_not.mp same)

private theorem ready_texts (s : State σ μ ε ρ τ lim) (b) (out) (ms) (resume)
    (h : s.ready b out = .ok (.poll ms resume)) : s.texts = [] := by
  cases waits : s.pasted with
  | nil => exact waits
  | cons one rest =>
    simp only [State.ready,waits,bind,Except.bind,pure,Except.pure] at h
    repeat' split at h
    all_goals first | contradiction | cases h

/-- An open window does not wait for input while the clipboard is still to be read for a text field, or while
the router does not have a text that was read. -/
theorem State.plan_unpasted (s : State σ μ ε ρ τ lim) (t : Instant) (ms : UInt32)
    (resume : Option ByteArray → Instant → Result (State σ μ ε ρ τ lim))
    (h : s.plan t = .ok (.poll ms resume)) (opened : s.program.isSome) : s.tickets = [] ∧ s.texts = [] := by
  obtain ⟨_,h⟩ := s.plan_poll t h
  unfold State.planned at h
  dsimp only at h
  split at h
  next e => cases h
  next e => simp [State.program,e] at opened
  next b out e =>
    simp only [State.running,bind,Except.bind,pure,Except.pure] at h
    repeat' split at h
    all_goals first
      | contradiction
      | (cases h; done)
      | (exact absurd rfl ((State.issue_waits _ _ _ _ h).1 _ _))
      | (have k := ready_texts _ _ _ _ _ h
         refine ⟨?_,k⟩
         cases work : s.work with
         | nil => simp [State.tickets,work]
         | cons w rest => cases w <;> simp_all)

/-- An open window does not wait for input while the shim has to be told an editor or a text waits. -/
theorem State.plan_quiet (s : State σ μ ε ρ τ lim) (t : Instant) (ms : UInt32)
    (resume : Option ByteArray → Instant → Result (State σ μ ε ρ τ lim))
    (h : s.plan t = .ok (.poll ms resume)) (opened : s.program.isSome) :
    s.ime.waiting = [] ∧ s.ime.wish = s.ime.told := by
  obtain ⟨_,h⟩ := s.plan_poll t h
  unfold State.planned at h
  dsimp only at h
  split at h
  next e => cases h
  next e => simp [State.program,e] at opened
  next b out e =>
    obtain ⟨_,_,_,_,_,k⟩ := (State.running_waits _ _ _ _ h).1 _ resume rfl
    exact k

/-- Whether an installation succeeds, and how many refusals it counts, does not depend on input methods or on
the shape of the pointer. -/
private theorem install_texts (s : State σ μ ε ρ τ lim) (x) :
    ∃ rest : Result (Bool × Nat), ∀ (i : Ime.State) (shape : Pointer.State) (st : Stats),
      (State.install {s with ime := i,pointer := shape,stats := st} x).map (fun n => (n.program,n.ime,n.stats.refused)) =
        rest.map fun r => (some x.1,i.follow x.1.runtime r.1,st.refused + r.2) := by
  simp only [State.install,bind,Except.bind,pure,Except.pure]
  repeat' split
  all_goals first
    | exact ⟨.error _,fun _ _ _ => rfl⟩
    | exact ⟨.ok (_,_),fun _ _ _ => rfl⟩

/-- A record with a text that is read during a wait. Unless the time of the window is over, the queue takes it
or refuses it. A refusal is counted, once, and whether the loop goes on does not depend on the record. -/
theorem State.plan_compose (s : State σ μ ε ρ τ lim) (t sample : Instant) (ms : UInt32)
    (resume : Option ByteArray → Instant → Result (State σ μ ε ρ τ lim))
    (h : s.plan t = .ok (.poll ms resume)) (opened : s.program.isSome)
    (over : s.expired (max (max s.now t) sample) = false) :
    ∃ rest : Result (Backend.State σ μ ε ρ lim × Bool × Nat), ∀ record, Ime.isText record = true →
      (resume (some record) sample).map (fun n => (n.program,n.ime,n.stats.refused)) =
      rest.map fun r => (some r.1,(s.ime.take lim record).1.follow r.1.runtime r.2.1,
        r.2.2 + (s.ime.take lim record).2.toList.length) := by
  obtain ⟨_,h⟩ := s.plan_poll t h
  unfold State.planned at h
  dsimp only at h
  split at h
  next e => cases h
  next e => simp [State.program,e] at opened
  next b out e =>
    obtain ⟨_,_,_,_,rfl,_⟩ := (State.running_waits _ _ _ _ h).1 _ resume rfl
    simp only [State.expired] at over
    cases stepped : Backend.step b (.clock (max (max s.now t) sample)) with
    | error e =>
      refine ⟨.error e,fun record text => ?_⟩
      simp only [State.wake,over,text,State.step,stepped,bind,Except.bind,Bool.false_eq_true,reduceIte]
      rfl
    | ok next =>
      obtain ⟨rest,k⟩ := install_texts {s with
        now := max (max s.now t) sample,probed := false,panelProbed := false,delivered := false,told := none
        preferReply := true} next
      refine ⟨rest.map fun r => (next.1,r.1,s.stats.refused + next.1.refused.length + r.2),fun record text => ?_⟩
      have k := k (s.ime.take lim record).1
        {s.pointer with away := Pointer.awayAfter s.pointer.away (some record)}
        ((s.stats.refuse (s.ime.take lim record).2.toList).refuse next.1.refused)
      simp only [State.wake,over,text,State.step,State.compose,stepped,bind,Except.bind,Bool.false_eq_true,
        reduceIte]
      refine k.trans ?_
      cases rest with
      | error _ => rfl
      | ok r => simp [Except.map,Stats.refuse]; omega

/-! ## The mouse pointer -/

/-- The shape that this action asks for, if it is the one for the mouse pointer. -/
def Action.shape? : Action μ ε ρ τ α → Option PointerShape
  | .pointer shape _ => some shape
  | _ => none

/-- No view of the window's program names a shape. Without a program there is no view. -/
def State.Plain (s : State σ μ ε ρ τ lim) : Prop :=
  ∀ b, s.program = some b → Pointer.Plain b.runtime

/-- The loop knows the shape that the runtime reported last. Before the first record there is no runtime, and
the shape is the arrow. This holds from the start on, `start_tracks`. -/
def State.Tracks (s : State σ μ ε ρ τ lim) : Prop :=
  (∀ b t r, s.launch b t = .ok r → r.1.Tells ∧ ∀ out, r.2.outputs = #[out] →
    r.1.runtime.host.route.Anchored ∧
    (r.1.runtime.closed = true ∨ r.1.runtime.pointed = out.pointer.getD .arrow) ∧
    (Pointer.Plain r.1.runtime → out.pointer.getD .arrow = .arrow)) ∧
  match s.phase with
  | .running (b,_) => b.Tells ∧ b.runtime.host.route.Anchored ∧
      (b.runtime.closed = true ∨ s.pointer.wish = b.runtime.pointed)
  | _ => s.pointer = {}

/-- A small change that has nothing to do with the program. After it the shim was asked last for `a`. -/
private def Near (a : PointerShape) (s n : State σ μ ε ρ τ lim) : Prop :=
  n.pointer.told = a ∧ n.pointer.wish = s.pointer.wish ∧ (s.Tracks → n.Tracks)

/-- What a turn does to what is known about the shape. After it the shim was asked last for `a`. -/
private def Goes (a : PointerShape) (s n : State σ μ ε ρ τ lim) : Prop :=
  n.pointer.told = a ∧ (s.Tracks → n.Tracks ∧ (n.Plain → s.pointer.wish = .arrow → n.pointer.wish = .arrow))

/-- The result, if there is one, does so. -/
private def Marked (a : PointerShape) (s : State σ μ ε ρ τ lim) (r : Result (State σ μ ε ρ τ lim)) : Prop :=
  ∀ n, r = .ok n → Goes a s n

private theorem marked_ok {a : PointerShape} (s n : State σ μ ε ρ τ lim) (h : Near a s n) :
    Marked a s (.ok n) := fun _ e => Except.ok.inj e ▸ ⟨h.1,fun t => ⟨h.2.2 t,fun _ w => h.2.1.trans w⟩⟩

private theorem marked_error {a : PointerShape} (s : State σ μ ε ρ τ lim) (e : Error) :
    Marked a s (.error e) := fun _ h => by cases h

/-- First a small change, then a step. -/
private theorem marked_after {a : PointerShape} {s n : State σ μ ε ρ τ lim}
    {r : Result (State σ μ ε ρ τ lim)} (h : Near a s n) (m : Marked n.pointer.told n r) : Marked a s r :=
  fun x e => ⟨(m x e).1.trans h.1,fun t =>
    have k := (m x e).2 (h.2.2 t); ⟨k.1,fun p w => k.2 p (h.2.1.trans w)⟩⟩

private theorem install_goes (s : State σ μ ε ρ τ lim)
    (x : Backend.State σ μ ε ρ lim × LeanGtk.Backend.Output μ ε)
    (good : s.Tracks → x.1.Tells ∧ ∀ out, x.2.outputs = #[out] → x.1.runtime.host.route.Anchored ∧
      (x.1.runtime.closed = true ∨ (s.pointer.follow out.pointer).wish = x.1.runtime.pointed) ∧
      (Pointer.Plain x.1.runtime → out.pointer.getD .arrow = .arrow)) :
    Marked s.pointer.told s (s.install x) := by
  intro n h
  simp only [State.install,bind,Except.bind,pure,Except.pure] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h
       refine ⟨rfl,fun t => ?_⟩
       have g := (good t).2 _ (Array.toList_inj.mp ‹x.2.outputs.toList = [_]›)
       refine ⟨⟨t.1,(good t).1,g.1,g.2.1⟩,fun p w => ?_⟩
       have q := g.2.2 (p _ rfl)
       change Option.getD _ s.pointer.wish = _
       rw [w]
       exact q)

/-- A turn of the running program. -/
private theorem marked_run (s : State σ μ ε ρ τ lim) (b : Backend.State σ μ ε ρ lim) (o)
    (e : s.phase = .running (b,o)) (x) (told : b.Tells → Backend.Told b.runtime x) :
    Marked s.pointer.told s (s.install x) := by
  refine install_goes s x fun t => ?_
  have k := t.2
  simp only [e] at k
  have f := told k.1
  refine ⟨f.1,fun out one => ?_⟩
  have g := f.2 out one
  have held := g.anchored k.2.1
  refine ⟨held,?_,g.plain held⟩
  rcases k.2.2 with c | c
  · exact .inl (g.over c)
  · exact g.kept.imp id fun g => by rw [g]; simp only [Pointer.State.follow,Win.Pointer.State.follow,c]

private theorem marked_step (s : State σ μ ε ρ τ lim) (b) (o) (e : s.phase = .running (b,o)) (input) :
    Marked s.pointer.told s (s.step b input) := by
  simp only [State.step,bind,Except.bind]
  split
  · exact marked_error _ _
  · rename_i h
    exact marked_after ⟨rfl,rfl,id⟩ (marked_run _ b o (by exact e) _ (Backend.step_told b input _ h))

private theorem marked_receiver (s : State σ μ ε ρ τ lim) (b) (o) (e : s.phase = .running (b,o)) (input) :
    Marked s.pointer.told s (State.step {s with staged := none,merged := false,told := reported input}
      (s.receiver b input) input) := by
  unfold State.receiver
  split
  · simp only [State.step,bind,Except.bind]
    split
    · exact marked_error _ _
    · rename_i h
      exact marked_after ⟨rfl,rfl,id⟩ (marked_run _ b o (by exact e) _ (b.interrupted_told input _ h))
  · exact marked_after ⟨rfl,rfl,id⟩ (marked_step _ b o (by exact e) _)

private theorem marked_geometry (s : State σ μ ε ρ τ lim) (d d') (e : s.phase = .geometry d') (bytes) (t) :
    Marked s.pointer.told s (s.geometry d bytes t) := by
  simp only [State.geometry,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw]
  repeat' split
  all_goals first
    | exact marked_error _ _
    | exact marked_ok _ _ ⟨rfl,rfl,id⟩
    | (rename_i h
       refine marked_after (n := {s with now := _}) ⟨rfl,rfl,id⟩ (install_goes _ _ fun t => ?_)
       have k := t.2
       have g := t.1 _ _ _ h
       simp only [e] at k
       refine ⟨g.1,fun out one => ?_⟩
       have g := g.2 out one
       refine ⟨g.1,g.2.1.imp id fun g => ?_,g.2.2⟩
       rw [g]; simp only [Pointer.State.follow,Win.Pointer.State.follow,k])

private theorem note_near (s n : State σ μ ε ρ τ lim) (r) (h : s.note r = some n) :
    Near s.pointer.told s n ∧ n.phase = s.phase := by
  simp only [State.note] at h
  split at h <;> cases h <;> exact ⟨⟨rfl,rfl,id⟩,rfl⟩

private theorem hear_near (s : State σ μ ε ρ τ lim) (r) :
    Near s.pointer.told s (s.hear r) ∧ (s.hear r).phase = s.phase := by
  unfold State.hear
  split <;> exact ⟨⟨rfl,rfl,id⟩,rfl⟩

/-- What a wait says about the window does not touch the shape. -/
private theorem away_tracks (s : State σ μ ε ρ τ lim) (b) (o) (e : s.phase = .running (b,o)) (away : Bool)
    (t : s.Tracks) : State.Tracks {s with pointer.away := away} := by
  refine ⟨t.1,?_⟩
  have k := t.2
  simp only [e] at k ⊢
  exact k

private theorem marked_wake (s : State σ μ ε ρ τ lim) (b) (o) (e : s.phase = .running (b,o)) (bytes) (t) :
    Marked s.pointer.told s (s.wake b bytes t) := by
  have heard := fun s : State σ μ ε ρ τ lim => hear_near s
  have away := away_tracks s b o e (Pointer.awayAfter s.pointer.away bytes)
  simp only [State.wake,bind,Except.bind,throw,throwThe,MonadExceptOf.throw]
  generalize State.hear (σ := σ) (μ := μ) (ε := ε) (ρ := ρ) (τ := τ) (lim := lim) = hear at heard ⊢
  repeat' split
  all_goals first
    | with_reducible exact marked_error _ _
    | (rename_i n h
       have k := note_near _ _ _ h
       exact marked_after (n := {n with preferReply := true})
         ⟨k.1.1,k.1.2.1,fun t => k.1.2.2 (away t)⟩ (marked_step _ b o (by exact k.2.trans e) _))
    | (refine marked_after ?_ (marked_step _ b o (by exact e) _)
       exact ⟨rfl,rfl,away⟩)
    | (refine marked_after ?_ (marked_step _ b o (by exact (heard _ _).2.trans e) _)
       exact ⟨(heard _ _).1.1,(heard _ _).1.2.1,fun t => (heard _ _).1.2.2 (away t)⟩)

private theorem wake_away (s n : State σ μ ε ρ τ lim) (b) (bytes) (t) (h : s.wake b bytes t = .ok n) :
    n.pointer.away = Pointer.awayAfter s.pointer.away bytes := by
  revert n
  have installed : ∀ (s n : State σ μ ε ρ τ lim) x, s.install x = .ok n → n.pointer.away = s.pointer.away := by
    intro s n x h
    simp only [State.install,bind,Except.bind,pure,Except.pure] at h
    repeat' split at h
    all_goals first
      | contradiction
      | (cases h; rfl)
  have stepped : ∀ (s : State σ μ ε ρ τ lim) input {a}, s.pointer.away = a →
      ∀ n, s.step b input = .ok n → n.pointer.away = a := by
    intro s input a e n h
    simp only [State.step,bind,Except.bind] at h
    split at h
    · contradiction
    · exact (installed _ _ _ h).trans e
  have heard : ∀ (s : State σ μ ε ρ τ lim) r, (s.hear r).pointer.away = s.pointer.away := by
    intro s r; unfold State.hear; split <;> rfl
  simp only [State.wake,bind,Except.bind,throw,throwThe,MonadExceptOf.throw]
  generalize State.hear (σ := σ) (μ := μ) (ε := ε) (ρ := ρ) (τ := τ) (lim := lim) = hear at heard ⊢
  repeat' split
  all_goals first
    | with_reducible exact fun _ h => by cases h
    | exact stepped _ _ rfl
    | (rename_i n h
       refine stepped _ _ ?_
       simp only [State.note] at h
       split at h <;> cases h <;> rfl)
    | exact stepped _ _ (heard _ _)

/-- What changes neither the program nor the shape. -/
private theorem marked_enqueue (s : State σ μ ε ρ τ lim) (msg) :
    Marked s.pointer.told s (s.enqueue msg) := by
  simp only [State.enqueue,bind,Except.bind,pure,Except.pure]
  split
  · exact marked_error _ _
  · exact marked_ok _ _ ⟨rfl,rfl,id⟩

private theorem marked_panel (s : State σ μ ε ρ τ lim) (notify) (bytes) :
    Marked s.pointer.told s (s.panelResult notify bytes) := by
  simp only [State.panelResult,bind,Except.bind,pure,Except.pure]
  repeat' split
  all_goals first
    | exact marked_error _ _
    | exact marked_ok _ _ ⟨rfl,rfl,id⟩
    | exact marked_after (n := {s with panels := _,stats := _}) ⟨rfl,rfl,id⟩ (marked_enqueue _ _)

private theorem marked_typed (s : State σ μ ε ρ τ lim) (b) (o) (e : s.phase = .running (b,o)) :
    Marked s.pointer.told s (s.typed b) := by
  simp only [State.typed,bind,Except.bind]
  repeat' split
  all_goals first
    | exact marked_error _ _
    | exact marked_ok _ _ ⟨rfl,rfl,id⟩
    | (rename_i h
       exact marked_after (n := {s with ime := _}) ⟨rfl,rfl,id⟩
         (marked_run _ b o (by exact e) _ (b.write_told _ _ h)))

private theorem marked_dropped (s : State σ μ ε ρ τ lim) (b) (o) (e : s.phase = .running (b,o)) (serial)
    (place) (reply) : Marked s.pointer.told s (s.dropped b serial place reply) := by
  simp only [State.dropped,bind,Except.bind]
  repeat' split
  all_goals first
    | exact marked_error _ _
    | exact marked_ok _ _ ⟨rfl,rfl,id⟩
    | (rename_i h
       exact marked_after (n := {s with notice := none}) ⟨rfl,rfl,id⟩
         (marked_run _ b o (by exact e) _ (b.deliver_told _ _ h)))

private theorem marked_opened (s : State σ μ ε ρ τ lim) (b) (serial) (reply) :
    Marked s.pointer.told s (.ok (s.opened b serial reply)) := by
  refine marked_ok _ _ ?_
  simp only [State.opened]
  split <;> exact ⟨rfl,rfl,id⟩

private theorem marked_call (s : State σ μ ε ρ τ lim) (request)
    (resume : ByteArray → Result (State σ μ ε ρ τ lim)) (h : ∀ bytes, Marked s.pointer.told s (resume bytes)) :
    (call (ε := ε) (ρ := ρ) (τ := τ) request resume).Every (Marked s.pointer.told s) := by
  intro bytes
  dsimp only
  split
  · exact marked_error _ _
  · exact h bytes

private theorem marked_attend (s : State σ μ ε ρ τ lim) (b) (o) (e : s.phase = .running (b,o)) (n) :
    (s.attend b n).Every (Marked s.pointer.told s) ∧ (s.attend b n).shape? = none := by
  cases n <;> simp only [State.attend]
  · split
    · exact ⟨marked_ok _ _ ⟨rfl,rfl,id⟩,rfl⟩
    · exact ⟨fun _ => marked_dropped s b o e _ _ _,rfl⟩
  · split
    · exact ⟨marked_ok _ _ ⟨rfl,rfl,id⟩,rfl⟩
    · exact ⟨fun _ => marked_opened s _ _ _,rfl⟩
  all_goals exact ⟨fun _ => marked_ok _ _ ⟨rfl,rfl,id⟩,rfl⟩

private theorem marked_issue (s : State σ μ ε ρ τ lim) (b) (r) (act) (h : s.issue b r = .ok act) :
    act.Every (Marked s.pointer.told s) ∧ act.shape? = none := by
  simp only [State.issue,State.refuse,bind,Except.bind,pure,Except.pure,throw,throwThe,
    MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h
       refine ⟨?_,rfl⟩
       first
         | exact marked_ok _ _ ⟨rfl,rfl,id⟩
         | exact marked_enqueue s _
         | exact marked_call _ _ _ fun _ =>
             marked_after (n := {s with panels := _,panelProbed := true}) ⟨rfl,rfl,id⟩ (marked_panel _ _ _)
         | (refine marked_call _ _ _ fun bytes => ?_
            repeat' split
            all_goals first
              | exact marked_error _ _
              | exact marked_ok _ _ ⟨rfl,rfl,id⟩
              | exact marked_after (n := {s with board := _}) ⟨rfl,rfl,id⟩ (marked_enqueue _ _)))

private theorem marked_job (s : State σ μ ε ρ τ lim) (jobs : Jobs.State Unit μ ρ τ lim)
    (cmd : Jobs.Command Unit μ ε) (f : Jobs.State Unit μ ρ τ lim → State σ μ ε ρ τ lim) (work)
    (same : ∀ j, Near s.pointer.told s (f j)) (h : jobs.issue cmd (fun j => .ok (f j)) = .ok work) :
    WorkEvery (Marked s.pointer.told s) work := by
  have good : ∀ j, Marked s.pointer.told s (.ok (f j)) := fun j => marked_ok _ _ (same j)
  simp only [Jobs.State.issue,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h
       first
         | exact good _
         | exact fun _ => good _
         | exact ⟨fun _ => good _,fun x e => by cases e; exact good _⟩)

private theorem marked_probe (s : State σ μ ε ρ τ lim) (jobs : Jobs.State Unit μ ρ τ lim)
    (f : Jobs.State Unit μ ρ τ lim → State σ μ ε ρ τ lim) (same : ∀ j, Near s.pointer.told s (f j)) :
    WorkEvery (ε := ε) (Marked s.pointer.told s) (jobs.probe fun j => .ok (f j)) := by
  intro r
  dsimp only [Id.run]
  repeat' split
  all_goals exact marked_ok _ _ (same _)

private theorem marked_ready (s : State σ μ ε ρ τ lim) (b) (out) (e : s.phase = .running (b,out)) (act)
    (h : s.ready b out = .ok act) : act.Every (Marked s.pointer.told s) ∧ act.shape? = none := by
  simp only [State.ready,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h
       first
         | exact marked_attend s b out e _
         | (refine ⟨?_,rfl⟩
            first
              | exact marked_receiver s b out e _
              | exact marked_after ⟨rfl,rfl,id⟩ (marked_step _ b out (by exact e) _)
              | exact marked_typed s b out e
              | exact marked_call _ _ _ fun _ =>
                  marked_after (n := {s with panelProbed := true}) ⟨rfl,rfl,id⟩ (marked_panel _ _ _)
              | exact marked_probe s s.jobs (fun j => {s with jobs := j,probed := true}) fun _ => ⟨rfl,rfl,id⟩
              | exact marked_wake s b out e _ _
              | exact fun _ _ => marked_wake s b out e _ _
              | exact marked_error _ _
              | exact marked_ok _ _ ⟨rfl,rfl,id⟩
              | exact marked_after (n := {s with pasted := _})
                  ⟨rfl,rfl,id⟩ (marked_run _ b out (by exact e) _ (b.paste_told _ _ _ (by assumption)))
              | exact marked_after (n := {s with replies := _,delivering := false,delivered := true})
                  ⟨rfl,rfl,id⟩ (marked_run _ b out (by exact e) _ (b.deliver_told _ _ (by assumption)))))

/-- Whatever the plan without late answers does, and however it goes on: the shim was asked last for the shape
of this action, if it has one, and the loop knows the shape of the runtime. -/
private theorem State.planned_goes (s : State σ μ ε ρ τ lim) (t : Instant)
    (act : Action μ ε ρ τ (Result (State σ μ ε ρ τ lim))) (h : s.planned t = .ok act) :
    act.Every (Marked (act.shape?.getD s.pointer.told) s) := by
  have after {s' : State σ μ ε ρ τ lim} {act : Action μ ε ρ τ (Result (State σ μ ε ρ τ lim))}
      (g : Near s.pointer.told s s')
      (m : act.Every (Marked s'.pointer.told s') ∧ act.shape? = none) :
      act.Every (Marked (act.shape?.getD s.pointer.told) s) := by
    rw [m.2]
    exact m.1.imp fun _ m => marked_after g m
  unfold State.planned at h
  dsimp only at h
  split at h
  next e =>
    cases h
    refine marked_ok _ _ ⟨rfl,rfl,fun k => ⟨k.1,?_⟩⟩
    have := k.2
    simp only [e] at this
    exact this
  next d e =>
    cases h
    exact fun _ _ => marked_after (n := {s with now := _}) ⟨rfl,rfl,id⟩ (marked_geometry _ _ d (by exact e) _ _)
  next b out e =>
    simp only [State.running,bind,Except.bind,pure,Except.pure] at h
    repeat' split at h
    all_goals first
      | contradiction
      | (cases h
         first
           | trivial
           | exact marked_ok _ _ ⟨rfl,rfl,id⟩
           | exact fun _ => marked_ok _ _ ⟨rfl,rfl,id⟩
           | exact marked_after ⟨rfl,rfl,id⟩ (marked_step _ b out (by exact e) _)
           | (intro answer; cases answer <;> exact marked_ok _ _ ⟨rfl,rfl,id⟩)
           | (intro bytes
              dsimp only
              repeat' split
              all_goals first | exact marked_ok _ _ ⟨rfl,rfl,id⟩ | exact marked_error _ _)
           | exact fun _ => marked_ok _ _ ⟨rfl,rfl,fun k => ⟨k.1,by
               have := k.2; simp only [e] at this ⊢; exact this⟩⟩)
      | (refine after ?_ (marked_issue _ _ _ _ h); exact ⟨rfl,rfl,id⟩)
      | (rename_i w; cases h
         exact marked_job s s.jobs _ (fun j => {s with now := max s.now t,work := _,jobs := j}) _
           (fun _ => ⟨rfl,rfl,id⟩) w)
      | exact after ⟨rfl,rfl,id⟩ (marked_ready {s with now := max s.now t} b out e act h)

/-- What one turn does to what is known about the shape: the shim was asked last for the shape of the action, if
it has one, and the loop still knows the shape of the runtime. While no view names a shape, it stays the arrow. -/
def State.Pointed (s : State σ μ ε ρ τ lim) (act : Action μ ε ρ τ (Result (State σ μ ε ρ τ lim)))
    (n : State σ μ ε ρ τ lim) : Prop :=
  n.pointer.told = act.shape?.getD s.pointer.told ∧
  (s.Tracks → n.Tracks ∧ (n.Plain → s.pointer.wish = .arrow → n.pointer.wish = .arrow))

/-- Every turn of the plan does so, whatever the host answers. -/
theorem State.plan_tracks (s : State σ μ ε ρ τ lim) (t : Instant)
    (act : Action μ ε ρ τ (Result (State σ μ ε ρ τ lim))) (h : s.plan t = .ok act) :
    act.Every fun r => ∀ n, r = .ok n → s.Pointed act n := by
  rcases s.plan_cases t h with h | ⟨_,_,p,⟨_,rfl⟩ | ⟨_,rfl⟩⟩
  · exact s.planned_goes t act h
  · intro reply n e
    dsimp only at e
    split at e <;> cases e <;> exact ⟨rfl,fun t => ⟨t,fun _ => id⟩⟩
  · have k := s.planned_goes t _ p
    exact k

/-- The same state with one more refusal, and its reason if it is the first. -/
def State.counted (s : State σ μ ε ρ τ lim) (reason : Error) : State σ μ ε ρ τ lim :=
  {s with stats := s.stats.refuse [reason]}

/-- A shape is asked for only if it is the one that was reported last, not the one that was asked for last, and
the window is neither minimized nor ending. A frame and the settings of the window go first. -/
theorem State.plan_shape (s : State σ μ ε ρ τ lim) (t : Instant) (shape : PointerShape)
    (resume : Bool → Result (State σ μ ε ρ τ lim)) (h : s.plan t = .ok (.pointer shape resume)) :
    shape = s.pointer.wish ∧ shape ≠ s.pointer.told ∧ s.pointer.away = false ∧ s.ending = false ∧
    s.program.isSome ∧ s.owed = none ∧ s.unset = none ∧
    ∃ n, n.pointer = s.pointer.asked shape ∧ n.stats = s.stats ∧ resume true = .ok n ∧
      resume false = .ok (n.counted (.unsupported "AppKit mouse pointer")) := by
  replace h := s.plan_only t h rfl
  unfold State.planned at h
  dsimp only at h
  split at h
  · cases h
  · cases h
  next b out e =>
    simp only [State.running,bind,Except.bind,pure,Except.pure] at h
    repeat' first
      | contradiction
      | (cases h; done)
      | (have k := (marked_issue _ _ _ _ h).2; cases k; done)
      | (have k := (marked_ready _ _ _ (by exact e) _ h).2; cases k; done)
      | split at h
    cases h
    rename_i no same _ _ _ _ _ _ ask
    obtain ⟨due,stays⟩ := Prod.mk.inj ask
    simp only [Pointer.State.due] at due
    split at due
    · cases due
    next shown =>
      simp only [Win.Pointer.State.due] at due
      split at due <;> cases due
      next differs =>
        refine ⟨rfl,differs,by simpa using shown,by simp only [State.ending,e]; exact stays,
          by simp [State.program,e],?_,?_,{s with now := max s.now t,pointer := s.pointer.asked s.pointer.wish},
          rfl,rfl,rfl,rfl⟩
        · simp only [State.owed,e]
          cases k : s.frame with
          | none => rfl
          | some f => exact (no f k).elim
        · simp only [State.unset,e]
          exact ite_eq_left (Decidable.not_not.mp same)

/-- An open window does not wait for input while a changed shape is to be handed over, unless it is minimized
or ends. A wait goes on with `Pointer.awayAfter` for what it read. -/
theorem State.plan_asked (s : State σ μ ε ρ τ lim) (t : Instant) (ms : UInt32)
    (resume : Option ByteArray → Instant → Result (State σ μ ε ρ τ lim))
    (h : s.plan t = .ok (.poll ms resume)) (opened : s.program.isSome) :
    (s.pointer.away = true ∨ s.ending = true ∨ s.pointer.told = s.pointer.wish) ∧
    ∀ record sample n, resume record sample = .ok n →
      n.pointer.away = Pointer.awayAfter s.pointer.away record := by
  obtain ⟨_,h⟩ := s.plan_poll t h
  unfold State.planned at h
  dsimp only at h
  split at h
  next => cases h
  next e => simp [State.program,e] at opened
  next b out e =>
    refine ⟨?_,?_⟩
    · have due : s.pointer.due = none ∨ (b.runtime.closed || b.runtime.closing || out.exit.isSome) = true := by
        cases due : s.pointer.due with
        | none => exact .inl rfl
        | some shape =>
          refine .inr ?_
          cases stays : (b.runtime.closed || b.runtime.closing || out.exit.isSome) with
          | true => rfl
          | false =>
            exfalso
            simp only [State.running,due,stays,pure,Except.pure] at h
            repeat' split at h
            all_goals first
              | (cases h; done)
              | simp_all
      rcases due with due | ends
      · simp only [Pointer.State.due,Win.Pointer.State.due] at due
        split at due
        · exact .inl ‹_›
        · split at due
          · exact .inr (.inr (Eq.symm ‹_›))
          · cases due
      · exact .inr (.inl (by simp only [State.ending,e]; exact ends))
    · obtain ⟨_,_,_,_,rfl,_⟩ := (State.running_waits _ _ _ _ h).1 _ resume rfl
      intro record sample n k
      have away := wake_away _ _ _ _ _ k
      exact away

/-- It starts with the arrow, and it knows the shape of the runtime from then on. -/
theorem start_tracks (p : Program σ μ ε ρ) (cfg : Config μ lim) (mode : Runtime.Mode μ)
    (services : Service.Config σ μ) (s : State σ μ ε ρ τ lim) (h : start p cfg mode services = .ok s) :
    s.pointer = {} ∧ s.Tracks := by
  simp only [start,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h; exact ⟨rfl,fun b t r ok => Backend.start_told p _ b mode t services r ok,rfl⟩)

/-- The shape of a running window, for a state that `State.Tracks`. -/
theorem State.Tracks.shape {s : State σ μ ε ρ τ lim} (h : s.Tracks) (b) (k : s.program = some b) :
    b.runtime.closed = true ∨ s.pointer.wish = b.runtime.pointed := by
  have g := h.2
  unfold State.program at k
  split at k
  next e => cases k; simp only [e] at g; exact g.2.2
  next => cases k

/-! ## Late answers -/

/-- A loop starts with nothing to ask. -/
theorem start_ear (p : Program σ μ ε ρ) (cfg : Config μ lim) (mode : Runtime.Mode μ)
    (services : Service.Config σ μ) (s : State σ μ ε ρ τ lim) (h : start p cfg mode services = .ok s) : s.ear = .asleep := by
  simp only [start, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h; rfl)

/-- The same moment, but one more effect waits for a late answer. -/
def State.owing (s : State σ μ ε ρ τ lim) (id : EffectId) : State σ μ ε ρ τ lim :=
  { s with jobs := s.jobs.answer () id .later }

private theorem State.ready_owing (s : State σ μ ε ρ τ lim) (id : EffectId) (b : Backend.State σ μ ε ρ lim)
    (out : Output μ ε) (ms : UInt32) (resume : Option ByteArray → Instant → Result (State σ μ ε ρ τ lim))
    (h : s.ready b out = .ok (.poll ms resume)) :
    ∃ again, (s.owing id).ready b out = .ok (.poll ms again) := by
  have running : (s.jobs.answer () id .later).running = s.jobs.running := rfl
  have pending : (s.jobs.answer () id .later).pending = s.jobs.pending := rfl
  simp only [State.owing,State.ready,bind,Except.bind,pure,Except.pure,running,pending] at h ⊢
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (rename_i n _
       cases n <;> simp only [State.attend] at h
       · split at h <;> cases h
       · split at h <;> cases h
       all_goals cases h
       done)
    | (cases h
       repeat' split
       all_goals first
         | exact ⟨_,rfl⟩
         | contradiction
         | (rename_i has; exact absurd has (‹∀ (msg : μ) (rest : List μ), ¬_ = msg :: rest› _ _))
         | (simp_all; done))

/-- It does not shorten the wait. -/
theorem State.planned_owing (s : State σ μ ε ρ τ lim) (id : EffectId) (t : Instant) (ms : UInt32)
    (resume : Option ByteArray → Instant → Result (State σ μ ε ρ τ lim))
    (h : s.planned t = .ok (.poll ms resume)) :
    ∃ again, (s.owing id).planned t = .ok (.poll ms again) := by
  unfold State.planned at *
  dsimp only [State.owing] at h ⊢
  split at h
  next => cases h
  next e => simp only [e]; cases h; exact ⟨_,rfl⟩
  next b out e =>
    simp only [e,State.running,bind,Except.bind,pure,Except.pure] at h ⊢
    repeat' split at h
    all_goals first
      | (cases h; done)
      | exact absurd rfl ((State.issue_waits _ _ _ _ h).1 _ _)
      | (have k := State.ready_owing _ id _ _ _ _ h
         repeat' split
         all_goals first
           | exact k
           | contradiction
           | (simp_all [State.unbounded]; done))

/-! ## Carrying out a turn -/

/-- Native bindings for the serialized worker. The readback budget is
exactly one submitted frame and is requested only in verification mode. -/
structure Ops (m : Type → Type) (μ ε ρ τ : Type) where
  now : m Instant
  openWindow : UInt32 → UInt32 → String → m Unit
  closeWindow : m Unit
  /-- Give the open window its title and bounds. -/
  configure : Settings → m Unit
  /-- Wait at most so many milliseconds for one record, and as long as it takes for the largest number. With
  `jobs.arrived`, another thread must be able to end this wait and the next one after it has handed over an
  answer. The result is then `none`, as after a wait that is over. With 0 it must not wait. The loop calls it so
  to see whether more input waits that merges with a record in hand (`State.read`). If such a call fails, the run
  ends with its error, as after any other wait. The record in hand is not delivered then, nor are those that still
  wait behind the error. -/
  next : UInt32 → m (Option ByteArray)
  present : UInt32 → UInt32 → ByteArray → m Unit
  readback : UInt32 → UInt32 → UInt32 → m ByteArray
  jobs : Jobs.Ops m μ ε ρ τ
  /-- Tell the shim whether the last place that it reported takes files, for the pointer. -/
  dragAnswer : Option (Bool → m Unit) := none
  /-- Ask for full screen, or to leave it, and do not wait for the change. A record of tag 19 reports it when
  it is over. False if a change is under way already or its record was not read yet: then this one was not
  asked for, and that record comes. -/
  fullScreen : Option (Bool → m Bool) := none
  /-- Tell the shim the number of the editor that an input method may write to, 0 for none, and the place of its
  caret in 1/64 point from the top left corner of the content. -/
  ime : Option (Win.Ime.Ask → m Unit) := none
  /-- Give the mouse pointer this shape while it is over the content, at once and from now on. A new window has
  the arrow. False if the call failed: the shape before stays, and the loop counts it. Without this call the
  pointer keeps the arrow and nothing is counted. -/
  pointer : Option (PointerShape → m Bool) := none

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

/-- What a wait brought. -/
structure Reading where
  /-- The record to deliver, if there is one. -/
  record : Option ByteArray := none
  /-- The first record behind it that did not merge, if one was read. -/
  ahead : Option ByteArray := none
  /-- How many records of the host the delivered one stands for. -/
  count : Nat := 1

/-- Take records into the held one for as long as they merge, at most so many. The second part is the record that
did not merge. Without one the host had no more, or the held record stands for as many as it may. -/
def readOn (lim : Limits) (next : m (Option ByteArray)) (h : Merge.Held) : Nat → m (Merge.Held × Option ByteArray)
  | 0 => return (h,none)
  | n+1 => do
    let some b ← next | return (h,none)
    match h.add? lim b with
    | some g => readOn lim next g n
    | none => return (h,some b)

/-- Whether records behind this one may merge with it. -/
def merges (lim : Limits) (record : ByteArray) : Bool := Merge.kind lim record != .other

/-- What a wait of the loop does. A record that was read ahead comes first, without a call of the host. Otherwise
the host may wait. If the record can merge, the host is asked for more with 0 ms, until a record does not merge,
there is none, or `lim.eventQueue` records are one. It never waits for more input. An error of the host ends the
turn, and the run with it, also if a record is in hand. That record is not delivered then. The
shim keeps a fault and gives it again, so the next wait would have ended the run too, unless the program had ended
by itself on that record. -/
def State.read (s : State σ μ ε ρ τ lim) (ops : Ops m μ ε ρ τ) (ms : UInt32) : m Reading := do
  let first ← match s.ahead with
    | some b => pure (some b)
    | none => ops.next ms
  let some b := first | return {}
  if s.mergeInput && merges lim b then
    let (held,ahead) ← readOn lim (ops.next 0) (.start b) (lim.eventQueue-1)
    return ⟨held.record,ahead,held.count⟩
  return {record := b}

/-- Note what a wait read beyond the record that was delivered. -/
def State.noted (s : State σ μ ε ρ τ lim) (got : Reading) : State σ μ ε ρ τ lim :=
  {s with
    ahead := got.ahead,merged := s.merged || 1 < got.count
    stats.merged := s.stats.merged + (got.count-1)}

/-- Interpret one turn. Return terminal statistics on the left or the
next scheduler state on the right. Native exceptions unwind to the host.
For opt-in services, use Service.send or Request.packet and enforce the response budget
(zero bytes for menu and appearance) at the native boundary. Without surface
operations every frame takes the image path. `poll` carries out a wait. -/
def performWith (poll : UInt32 → (Option ByteArray → Instant → Result (State σ μ ε ρ τ lim)) →
      m (Result (State σ μ ε ρ τ lim)))
    (ops : Ops m μ ε ρ τ) (s : State σ μ ε ρ τ lim)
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
      | .fullScreen on resume => match ops.fullScreen with
        | some ask => do pure (resume (some (← ask on)))
        | none => pure (resume none)
      | .ime ask resume => match ops.ime with
        | some tell => do tell ask; pure (resume true)
        | none => pure (resume false)
      | .pointer shape resume => match ops.pointer with
        | some ask => do pure (resume (← ask shape))
        | none => pure (resume true)
      | .configure settings next => do ops.configure (s.bounds settings); pure next
      | .present f resume => do
        let shown ← show' (lim := lim) ops surfaces f s.surfaces
        pure ((resume (← ops.now)).map (·.showed shown))
      | .readback f resume => do
        let raw ← ops.readback f.width f.height f.pixels.size.toUInt32
        pure (resume (s.surfaces.decode raw))
      | .poll ms resume => poll ms resume
    return Sum.inr <$> result

/-- Carry out a wait: read (`State.read`), go on with the record and a new sample of the clock, and note what was
read ahead and that there may be late answers. Reading ahead may have taken the wake-up for one. -/
def State.wait (s : State σ μ ε ρ τ lim) (ops : Ops m μ ε ρ τ) (ms : UInt32)
    (resume : Option ByteArray → Instant → Result (State σ μ ε ρ τ lim)) : m (Result (State σ μ ε ρ τ lim)) := do
  let got ← s.read ops ms
  let next := resume got.record (← ops.now)
  return next.map fun n => (n.noted got).woke ops.jobs.arrived.isSome

/-- One turn of the loop: `performWith`, with waits that merge the input as `State.read` says. -/
def perform (ops : Ops m μ ε ρ τ) (s : State σ μ ε ρ τ lim)
    (service : Option (Service.Request → m ByteArray) := none)
    (transfer : Option (Service.TransferCall → UInt32 → m ByteArray) := none)
    (accessibility : Option (UInt64 → Ax.Rows → m Unit) := none)
    (surfaces : Option (Surfaces.Ops m) := none) :
    m (Result (Sum Stats (State σ μ ε ρ τ lim))) :=
  performWith (s.wait ops) ops s service transfer accessibility surfaces

/-- The window gets the settings of a turn as `State.bounds` has them. -/
theorem perform_configure [LawfulMonad m] (ops : Ops m μ ε ρ τ) (s : State σ μ ε ρ τ lim) (t : Instant)
    (settings : Settings) (next : Result (State σ μ ε ρ τ lim)) (now : ops.now = pure t)
    (h : s.plan t = .ok (.configure settings next)) :
    perform ops s = do ops.configure (s.bounds settings); return Sum.inr <$> next := by
  simp [perform,performWith,now,h]

/-- A wait goes on with what was read, whatever the host does. -/
private theorem wait_ok {ω : Type} (ops : Ops (EStateM Error ω) μ ε ρ τ) (s : State σ μ ε ρ τ lim) (ms : UInt32)
    (resume : Option ByteArray → Instant → Result (State σ μ ε ρ τ lim)) (u v : ω)
    (r : Result (State σ μ ε ρ τ lim)) (h : s.wait ops ms resume u = .ok r v) :
    ∃ got sample w, s.read ops ms u = .ok got w ∧ ops.now w = .ok sample v ∧
      r = (resume got.record sample).map fun n => (n.noted got).woke ops.jobs.arrived.isSome := by
  simp only [State.wait,bind,EStateM.bind,pure,EStateM.pure] at h
  split at h
  next got w read =>
    split at h
    next sample x now => cases h; exact ⟨got,sample,w,read,now,rfl⟩
    next => contradiction
  next => contradiction

/-- What the host answers to application work leads to one of its ways. -/
private theorem perform_every {ω : Type} (P : α → Prop) (ops : Jobs.Ops (EStateM Error ω) μ ε ρ τ)
    (work : Jobs.Work Unit μ ε ρ τ α) (good : WorkEvery P work) (u v : ω) (r : α)
    (h : Jobs.perform ops work u = .ok r v) : P r := by
  cases work with
  | probe active resume =>
    suffices ∃ x, r = resume x by obtain ⟨x, e⟩ := this; exact e ▸ good x
    clear good
    induction active generalizing u with
    | nil => cases h; exact ⟨_, rfl⟩
    | cons a rest ih =>
      simp only [Jobs.perform, List.forIn_cons, bind_assoc] at h ih
      simp only [bind, EStateM.bind, pure] at h ih
      cases c : ops.check a.2 u with
      | error => simp only [c] at h; cases h
      | ok msg w =>
        cases msg with
        | some msg => simp only [c] at h; cases h; exact ⟨_, rfl⟩
        | none => simp only [c] at h; exact ih w h
  | arrived resume =>
    cases f : ops.arrived with
    | none => simp only [Jobs.perform, f] at h; cases h; exact good _
    | some fetch =>
      simp only [Jobs.perform, f, bind, EStateM.bind] at h
      split at h
      · cases h; exact good _
      · contradiction
  | effect payload resume =>
    rename_i late
    have ordinary : ((ops.effect payload).bind fun reply => EStateM.pure (resume reply)) u = .ok r v →
        P r := by
      intro h
      simp only [EStateM.bind, EStateM.pure] at h
      split at h
      · cases h; exact good.1 _
      · contradiction
    cases d : ops.defer with
    | none => simp only [Jobs.perform, d] at h; exact ordinary h
    | some handler => cases late with
      | none => simp only [Jobs.perform, d] at h; exact ordinary h
      | some x =>
        simp only [Jobs.perform, d, bind, EStateM.bind] at h
        split at h
        next answer _ _ => cases answer with
          | now => cases h; exact good.1 _
          | later => cases h; exact good.2 _ rfl
        next => contradiction
  | _ =>
    simp only [WorkEvery] at good
    simp only [Jobs.perform, bind, EStateM.bind, pure, EStateM.pure] at h
    repeat' split at h
    all_goals first
      | contradiction
      | (cases h
         first
           | exact good
           | exact good _)

/-- This action can go on with this state, whatever the host does. -/
def Action.Leads (act : Action μ ε ρ τ (Result (State σ μ ε ρ τ lim))) (n : State σ μ ε ρ τ lim) : Prop :=
  ∀ P : Result (State σ μ ε ρ τ lim) → Prop, act.Every P → P (.ok n)

/-- What `perform` still notes in the state after an action: after a wait what it read ahead and that there may be
late answers, and after a frame through which surface it went. -/
def State.Noted (s n : State σ μ ε ρ τ lim) : Prop :=
  n = s ∨ (∃ got asks, n = (s.noted got).woke asks) ∨ ∃ shown, n = s.showed shown

/-- One turn of the loop from `s` to `n`: an action of the plan at some time, one way in which it goes on, and
what is noted then. -/
def OneTurn (s n : State σ μ ε ρ τ lim) (act : Action μ ε ρ τ (Result (State σ μ ε ρ τ lim))) : Prop :=
  ∃ t next, s.plan t = .ok act ∧ act.Leads next ∧ next.Noted n

/-- What the driver runs is such a turn, whatever the host does. -/
theorem perform_planned {ω : Type} (ops : Ops (EStateM Error ω) μ ε ρ τ)
    (service : Option (Service.Request → EStateM Error ω ByteArray))
    (transfer : Option (Service.TransferCall → UInt32 → EStateM Error ω ByteArray))
    (accessibility : Option (UInt64 → Ax.Rows → EStateM Error ω Unit))
    (surfaces : Option (Surfaces.Ops (EStateM Error ω))) (s n : State σ μ ε ρ τ lim) (w v : ω)
    (h : (perform ops s service transfer accessibility surfaces).run w = .ok (.ok (.inr n)) v) :
    ∃ time u act mid, ops.now w = .ok time u ∧ s.plan time = .ok act ∧ act.Leads mid ∧ mid.Noted n := by
  have inner : ∀ r : Result (State σ μ ε ρ τ lim),
      (Sum.inr (α := Stats) <$> r) = .ok (.inr n) → r = .ok n := by
    intro r h
    cases r with
    | error => cases h
    | ok => cases h; rfl
  have mapped : ∀ (r : Result (State σ μ ε ρ τ lim)) (f : State σ μ ε ρ τ lim → State σ μ ε ρ τ lim),
      r.map f = .ok n → ∃ x, r = .ok x ∧ n = f x := by
    intro r f k
    cases r with
    | error => cases k
    | ok x => cases k; exact ⟨x,rfl,rfl⟩
  simp only [perform,performWith,bind,EStateM.bind,EStateM.run,pure] at h
  cases now : ops.now w with
  | error => simp only [now] at h; cases h
  | ok t u =>
    simp only [now] at h
    cases p : s.plan t with
    | error => simp only [p] at h; cases h
    | ok act =>
      simp only [p] at h
      suffices ∃ next, act.Leads next ∧ next.Noted n by
        obtain ⟨next,k⟩ := this; exact ⟨t,u,act,next,rfl,p,k⟩
      cases act
      case job =>
        simp only [EStateM.bind,EStateM.pure] at h
        split at h
        · rename_i r _ k
          exact ⟨n,fun P good => inner r (EStateM.Result.ok.inj h).1 ▸ perform_every P _ _ good _ _ r k,.inl rfl⟩
        · contradiction
      case poll =>
        simp only [EStateM.bind,EStateM.pure] at h
        split at h
        · rename_i r _ k
          obtain ⟨got,sample,_,_,_,rfl⟩ := wait_ok ops s _ _ _ _ r k
          obtain ⟨x,e,rfl⟩ := mapped _ _ (inner _ (EStateM.Result.ok.inj h).1)
          exact ⟨x,fun P good => e ▸ good _ _,.inr (.inl ⟨_,_,rfl⟩)⟩
        · contradiction
      case' dragAnswer => cases can : ops.dragAnswer <;> simp only [can] at h
      case' fullScreen => cases can : ops.fullScreen <;> simp only [can] at h
      case' ime => cases can : ops.ime <;> simp only [can] at h
      case' pointer => cases can : ops.pointer <;> simp only [can] at h
      all_goals repeat' first
        | split at h
        | simp only [EStateM.bind,EStateM.pure] at h
      all_goals first
        | contradiction
        | (cases h; done)
        | (have k := inner _ (EStateM.Result.ok.inj h).1
           first
             | exact ⟨n,fun P good => k ▸ good,.inl rfl⟩
             | exact ⟨n,fun P good => k ▸ good _,.inl rfl⟩
             | (obtain ⟨x,e,rfl⟩ := mapped _ _ k
                exact ⟨x,fun P good => e ▸ good _,.inr (.inr ⟨_,rfl⟩)⟩))

theorem perform_turn {ω : Type} (ops : Ops (EStateM Error ω) μ ε ρ τ)
    (service : Option (Service.Request → EStateM Error ω ByteArray))
    (transfer : Option (Service.TransferCall → UInt32 → EStateM Error ω ByteArray))
    (accessibility : Option (UInt64 → Ax.Rows → EStateM Error ω Unit))
    (surfaces : Option (Surfaces.Ops (EStateM Error ω))) (s n : State σ μ ε ρ τ lim) (w v : ω)
    (h : (perform ops s service transfer accessibility surfaces).run w = .ok (.ok (.inr n)) v) :
    ∃ act, OneTurn s n act := by
  obtain ⟨t,_,act,mid,_,plan,leads,noted⟩ :=
    perform_planned ops service transfer accessibility surfaces s n w v h
  exact ⟨act,t,mid,plan,leads,noted⟩

/-- On a host without late answers a turn leaves the loop unmarked, whatever the host does. -/
theorem perform_ear {ω : Type} (ops : Ops (EStateM Error ω) μ ε ρ τ)
    (service : Option (Service.Request → EStateM Error ω ByteArray))
    (transfer : Option (Service.TransferCall → UInt32 → EStateM Error ω ByteArray))
    (accessibility : Option (UInt64 → Ax.Rows → EStateM Error ω Unit))
    (surfaces : Option (Surfaces.Ops (EStateM Error ω))) (s n : State σ μ ε ρ τ lim) (w v : ω)
    (none_ : ops.jobs.arrived = none) (e : s.ear = .asleep)
    (h : (perform ops s service transfer accessibility surfaces).run w = .ok (.ok (.inr n)) v) :
    n.ear = .asleep := by
  have inner : ∀ r : Result (State σ μ ε ρ τ lim),
      (Sum.inr (α := Stats) <$> r) = .ok (.inr n) → r = .ok n := by
    intro r h
    cases r with
    | error => cases h
    | ok => cases h; rfl
  -- What is done to the next state on the way keeps the mark.
  have mapped : ∀ (r : Result (State σ μ ε ρ τ lim)) (f : State σ μ ε ρ τ lim → State σ μ ε ρ τ lim),
      (∀ x, (f x).ear = x.ear) → (∀ x, r = .ok x → x.ear = .asleep) → r.map f = .ok n → n.ear = .asleep := by
    intro r f same good k
    cases r with
    | error => cases k
    | ok x => cases k; rw [same]; exact good x rfl
  simp only [perform,performWith,bind,EStateM.bind,EStateM.run,pure] at h
  cases now : ops.now w with
  | error => simp only [now] at h; cases h
  | ok t u =>
    simp only [now,State.plan,e] at h
    cases p : s.planned t with
    | error => simp only [p] at h; cases h
    | ok act =>
      have good := s.planned_ear t act p
      rw [e] at good
      simp only [p] at h
      cases act <;> simp only [Action.Every] at good h
      case job =>
        simp only [EStateM.bind,EStateM.pure] at h
        split at h
        · rename_i r _ k
          exact perform_every _ _ _ good _ _ r k n (inner r (EStateM.Result.ok.inj h).1)
        · contradiction
      case poll =>
        simp only [EStateM.bind,EStateM.pure] at h
        split at h
        · rename_i r _ k
          obtain ⟨got,sample,_,_,_,rfl⟩ := wait_ok ops s _ _ _ _ r k
          refine mapped _ _ (fun _ => ?_) (good _ _) (inner _ (EStateM.Result.ok.inj h).1)
          rw [none_]; rfl
        · contradiction
      case' dragAnswer => cases can : ops.dragAnswer <;> simp only [can] at h
      case' fullScreen => cases can : ops.fullScreen <;> simp only [can] at h
      case' ime => cases can : ops.ime <;> simp only [can] at h
      case' pointer => cases can : ops.pointer <;> simp only [can] at h
      all_goals repeat' first
        | split at h
        | simp only [EStateM.bind,EStateM.pure] at h
      all_goals first
        | contradiction
        | (cases h; done)
        | (have k := inner _ (EStateM.Result.ok.inj h).1
           first
             | exact good _ k
             | exact good _ _ k
             | (refine mapped _ _ (fun _ => ?_) ?_ k
                · rfl
                · exact good _))

/-- One turn: the shim was asked last for the shape of the action, if it has one, and the loop still knows the
shape of the runtime. -/
theorem OneTurn.pointed {s n : State σ μ ε ρ τ lim} {act : Action μ ε ρ τ (Result (State σ μ ε ρ τ lim))}
    (h : OneTurn s n act) : s.Pointed act n := by
  obtain ⟨t,next,p,leads,same⟩ := h
  have k := leads _ (s.plan_tracks t act p) next rfl
  rcases same with rfl | ⟨_,_,rfl⟩ | ⟨_,rfl⟩ <;> exact k

/-- Only an action for the pointer uses the call for it. So on a host without it, or one where it fails, every
other turn is the same. -/
theorem perform_unpointed (ops : Ops m μ ε ρ τ) (ask : Option (PointerShape → m Bool)) (s : State σ μ ε ρ τ lim)
    (service : Option (Service.Request → m ByteArray))
    (transfer : Option (Service.TransferCall → UInt32 → m ByteArray))
    (accessibility : Option (UInt64 → Ax.Rows → m Unit)) (surfaces : Option (Surfaces.Ops m))
    (h : ∀ t shape resume, s.plan t ≠ .ok (.pointer shape resume)) :
    perform {ops with pointer := ask} s service transfer accessibility surfaces =
      perform ops s service transfer accessibility surfaces := by
  unfold perform performWith
  refine bind_congr fun t => ?_
  cases p : s.plan t with
  | error => rfl
  | ok act =>
    cases act
    case pointer shape resume => exact absurd p (h t shape resume)
    all_goals rfl

/-- On a host with late answers every wait marks the loop, whatever ended it. -/
theorem perform_waited {ω : Type} (ops : Ops (EStateM Error ω) μ ε ρ τ)
    (service : Option (Service.Request → EStateM Error ω ByteArray))
    (transfer : Option (Service.TransferCall → UInt32 → EStateM Error ω ByteArray))
    (accessibility : Option (UInt64 → Ax.Rows → EStateM Error ω Unit))
    (surfaces : Option (Surfaces.Ops (EStateM Error ω))) (s n : State σ μ ε ρ τ lim) (w u v : ω)
    (t : Instant) (ms : UInt32) (resume : Option ByteArray → Instant → Result (State σ μ ε ρ τ lim))
    (some_ : ops.jobs.arrived.isSome = true) (now : ops.now w = .ok t u) (p : s.plan t = .ok (.poll ms resume))
    (h : (perform ops s service transfer accessibility surfaces).run w = .ok (.ok (.inr n)) v) :
    n.ear = .woken := by
  simp only [perform,performWith,bind,EStateM.bind,EStateM.run,pure,EStateM.pure,now,p] at h
  split at h
  next r x k =>
    obtain ⟨got,sample,_,_,_,rfl⟩ := wait_ok ops s _ _ _ _ r k
    have k := (EStateM.Result.ok.inj h).1
    revert k
    generalize resume _ _ = r
    cases r <;> intro k <;> cases k
    rw [some_]; rfl
  next => contradiction

/-- A loop that was woken and would wait asks the host once. It is awake as long as there was an answer. -/
theorem perform_asked {ω : Type} (ops : Ops (EStateM Error ω) μ ε ρ τ)
    (service : Option (Service.Request → EStateM Error ω ByteArray))
    (transfer : Option (Service.TransferCall → UInt32 → EStateM Error ω ByteArray))
    (accessibility : Option (UInt64 → Ax.Rows → EStateM Error ω Unit))
    (surfaces : Option (Surfaces.Ops (EStateM Error ω))) (s : State σ μ ε ρ τ lim) (w u v : ω)
    (t : Instant) (ms : UInt32) (resume : Option ByteArray → Instant → Result (State σ μ ε ρ τ lim))
    (fetch : EStateM Error ω (Option (EffectId × Option ρ))) (reply : Option (EffectId × Option ρ))
    (some_ : ops.jobs.arrived = some fetch) (now : ops.now w = .ok t u) (woken : s.ear = .woken)
    (p : s.planned t = .ok (.poll ms resume)) (got : fetch u = .ok reply v) :
    ∃ n, (perform ops s service transfer accessibility surfaces).run w = .ok (.ok (.inr n)) v ∧
      n.ear = .asked reply.isSome := by
  simp only [perform,performWith,bind,EStateM.bind,EStateM.run,pure,EStateM.pure,now,State.plan,woken,p,Jobs.State.arrive,
    Jobs.perform,some_,got]
  cases reply <;> exact ⟨_,rfl,rfl⟩

/-! ## Input that was read ahead -/

/-- A wait that was not planned is of no account. -/
theorem performWith_congr (f g : UInt32 → (Option ByteArray → Instant → Result (State σ μ ε ρ τ lim)) →
      m (Result (State σ μ ε ρ τ lim))) (ops : Ops m μ ε ρ τ) (s : State σ μ ε ρ τ lim)
    (service : Option (Service.Request → m ByteArray))
    (transfer : Option (Service.TransferCall → UInt32 → m ByteArray))
    (accessibility : Option (UInt64 → Ax.Rows → m Unit)) (surfaces : Option (Surfaces.Ops m))
    (h : ∀ t ms resume, s.plan t = .ok (.poll ms resume) → f ms resume = g ms resume) :
    performWith f ops s service transfer accessibility surfaces =
      performWith g ops s service transfer accessibility surfaces := by
  unfold performWith
  refine bind_congr fun t => ?_
  cases p : s.plan t with
  | error => rfl
  | ok act =>
    cases act
    case poll ms resume => dsimp only; rw [h t ms resume p]
    all_goals rfl

/-- What a wait does without merging: one call of the host, one sample of the clock. -/
def State.waitOne (ops : Ops m μ ε ρ τ) (ms : UInt32)
    (resume : Option ByteArray → Instant → Result (State σ μ ε ρ τ lim)) : m (Result (State σ μ ε ρ τ lim)) := do
  let bytes ← ops.next ms
  let next := resume bytes (← ops.now)
  return next.map (·.woke ops.jobs.arrived.isSome)

private theorem noted_one (n : State σ μ ε ρ τ lim) (b : Option ByteArray) (e : n.ahead = none) :
    n.noted {record := b} = n := by
  cases n
  cases e
  simp [State.noted]

/-- Without merging, and with nothing read ahead, a planned wait is one call of the host. -/
theorem State.wait_one [LawfulMonad m] (ops : Ops m μ ε ρ τ) (s : State σ μ ε ρ τ lim) (off : s.mergeInput = false)
    (empty : s.ahead = none) (t : Instant) (ms : UInt32)
    (resume : Option ByteArray → Instant → Result (State σ μ ε ρ τ lim)) (p : s.plan t = .ok (.poll ms resume)) :
    s.wait ops ms resume = State.waitOne ops ms resume := by
  have same : ∀ bytes sample, ((resume bytes sample).map fun n =>
      (n.noted {record := bytes}).woke ops.jobs.arrived.isSome) =
        (resume bytes sample).map (·.woke ops.jobs.arrived.isSome) := by
    intro bytes sample
    cases e : resume bytes sample with
    | error => rfl
    | ok n =>
      have k := (s.plan_ahead t _ p bytes sample n e).2.1
      simp only [Except.map,noted_one n bytes (k.trans empty)]
  simp only [State.wait,State.waitOne,State.read,empty,bind_assoc]
  refine bind_congr fun bytes => ?_
  cases bytes with
  | none => simp only [pure_bind]; exact bind_congr fun t => congrArg pure (same none t)
  | some b =>
    simp only [off,Bool.false_and,Bool.false_eq_true,↓reduceIte,pure_bind]
    exact bind_congr fun t => congrArg pure (same (some b) t)

/-- A turn that is no wait keeps what was read ahead, whatever the host does. -/
theorem perform_ahead {ω : Type} (ops : Ops (EStateM Error ω) μ ε ρ τ)
    (service : Option (Service.Request → EStateM Error ω ByteArray))
    (transfer : Option (Service.TransferCall → UInt32 → EStateM Error ω ByteArray))
    (accessibility : Option (UInt64 → Ax.Rows → EStateM Error ω Unit))
    (surfaces : Option (Surfaces.Ops (EStateM Error ω))) (s n : State σ μ ε ρ τ lim) (w u v : ω) (t : Instant)
    (act : Action μ ε ρ τ (Result (State σ μ ε ρ τ lim))) (now : ops.now w = .ok t u) (p : s.plan t = .ok act)
    (other : ∀ ms resume, act ≠ .poll ms resume)
    (h : (perform ops s service transfer accessibility surfaces).run w = .ok (.ok (.inr n)) v) :
    n.mergeInput = s.mergeInput ∧ n.ahead = s.ahead ∧ n.stats.merged = s.stats.merged := by
  have inner : ∀ r : Result (State σ μ ε ρ τ lim),
      (Sum.inr (α := Stats) <$> r) = .ok (.inr n) → r = .ok n := by
    intro r h
    cases r with
    | error => cases h
    | ok => cases h; rfl
  have mapped : ∀ (r : Result (State σ μ ε ρ τ lim)) (f : State σ μ ε ρ τ lim → State σ μ ε ρ τ lim),
      (∀ x, (f x).mergeInput = x.mergeInput ∧ (f x).ahead = x.ahead ∧ (f x).stats.merged = x.stats.merged) →
      (∀ x, r = .ok x → x.mergeInput = s.mergeInput ∧ x.ahead = s.ahead ∧ x.stats.merged = s.stats.merged) →
      r.map f = .ok n →
      n.mergeInput = s.mergeInput ∧ n.ahead = s.ahead ∧ n.stats.merged = s.stats.merged := by
    intro r f same good k
    cases r with
    | error => cases k
    | ok x => cases k; rw [(same x).1,(same x).2.1,(same x).2.2]; exact good x rfl
  have good := s.plan_ahead t act p
  simp only [perform,performWith,bind,EStateM.bind,EStateM.run,pure,now,p] at h
  cases act <;> simp only [Action.Every] at good h
  case poll => exact absurd rfl (other _ _)
  case job =>
    simp only [EStateM.bind,EStateM.pure] at h
    split at h
    · rename_i r _ k
      exact perform_every _ _ _ good _ _ r k n (inner r (EStateM.Result.ok.inj h).1)
    · contradiction
  case' dragAnswer => cases can : ops.dragAnswer <;> simp only [can] at h
  case' fullScreen => cases can : ops.fullScreen <;> simp only [can] at h
  case' ime => cases can : ops.ime <;> simp only [can] at h
  case' pointer => cases can : ops.pointer <;> simp only [can] at h
  all_goals repeat' first
    | split at h
    | simp only [EStateM.bind,EStateM.pure] at h
  all_goals first
    | contradiction
    | (cases h; done)
    | (have k := inner _ (EStateM.Result.ok.inj h).1
       first
         | exact good _ k
         | exact good _ _ k
         | (refine mapped _ _ (fun _ => ?_) ?_ k
            · exact ⟨rfl,rfl,rfl⟩
            · exact good _))

/-- A wait reads by `State.read`, goes on with that record, and keeps what was read ahead of it. -/
theorem perform_read {ω : Type} (ops : Ops (EStateM Error ω) μ ε ρ τ)
    (service : Option (Service.Request → EStateM Error ω ByteArray))
    (transfer : Option (Service.TransferCall → UInt32 → EStateM Error ω ByteArray))
    (accessibility : Option (UInt64 → Ax.Rows → EStateM Error ω Unit))
    (surfaces : Option (Surfaces.Ops (EStateM Error ω))) (s n : State σ μ ε ρ τ lim) (w u v : ω) (t : Instant)
    (ms : UInt32) (resume : Option ByteArray → Instant → Result (State σ μ ε ρ τ lim)) (now : ops.now w = .ok t u)
    (p : s.plan t = .ok (.poll ms resume))
    (h : (perform ops s service transfer accessibility surfaces).run w = .ok (.ok (.inr n)) v) :
    ∃ got x sample next, s.read ops ms u = .ok got x ∧ ops.now x = .ok sample v ∧
      resume got.record sample = .ok next ∧ n.mergeInput = s.mergeInput ∧ n.ahead = got.ahead ∧
      n.stats.merged = s.stats.merged + (got.count-1) := by
  simp only [perform,performWith,bind,EStateM.bind,EStateM.run,pure,EStateM.pure,now,p] at h
  split at h
  next r _ k =>
    obtain ⟨got,sample,x,read,clock,rfl⟩ := wait_ok ops s _ _ _ _ r k
    obtain ⟨went,rfl⟩ := EStateM.Result.ok.inj h
    cases e : resume got.record sample with
    | error => rw [e] at went; cases went
    | ok next =>
      rw [e] at went
      cases went
      have good := s.plan_ahead t _ p _ _ next e
      exact ⟨got,x,sample,next,read,clock,e,good.1,rfl,congrArg (· + _) good.2.2⟩
  next => contradiction

/-- A loop starts with nothing read ahead. -/
theorem start_ahead (p : Program σ μ ε ρ) (cfg : Config μ lim) (mode : Runtime.Mode μ)
    (services : Service.Config σ μ) (s : State σ μ ε ρ τ lim) (h : start p cfg mode services = .ok s) :
    s.mergeInput = cfg.mergeInput ∧ s.ahead = none ∧ s.stats.merged = 0 := by
  simp only [start, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h; exact ⟨rfl,rfl,rfl⟩)

/-- What `readOn` has taken, whatever the host does: records that merge into the held one, one after the
other. -/
theorem readOn_taken {ω : Type} (next : EStateM Error ω (Option ByteArray)) (n : Nat) (h k : Merge.Held)
    (left : Option ByteArray) (u v : ω) (ok : readOn lim next h n u = .ok (k,left) v) :
    ∃ front : List ByteArray, front.foldlM (Merge.Held.add? lim) h = some k ∧ k.count = h.count + front.length := by
  induction n generalizing h u with
  | zero => cases ok; exact ⟨[],rfl,rfl⟩
  | succ n ih =>
    simp only [readOn,bind,EStateM.bind,pure] at ok
    split at ok
    next got w _ =>
      cases got with
      | none => cases ok; exact ⟨[],rfl,rfl⟩
      | some b =>
        cases e : h.add? lim b with
        | some g =>
          simp only [e] at ok
          obtain ⟨front,all,count⟩ := ih g w ok
          have one := (Merge.Held.add?_eq.1 e).2.2
          exact ⟨b :: front,by simp [List.foldlM_cons,e,all],by simp; omega⟩
        | none => simp only [e] at ok; cases ok; exact ⟨[],rfl,rfl⟩
    next => contradiction

/-- A record that was read ahead is what the next wait delivers, together with those behind it that merge into
it, whatever the host does. -/
theorem State.read_first {ω : Type} (ops : Ops (EStateM Error ω) μ ε ρ τ) (s : State σ μ ε ρ τ lim) (ms : UInt32)
    (b : ByteArray) (has : s.ahead = some b) (u v : ω) (got : Reading) (ok : s.read ops ms u = .ok got v) :
    ∃ (front : List ByteArray) (held : Merge.Held), front.foldlM (Merge.Held.add? lim) (Merge.Held.start b) = some held ∧
      got.record = some held.record ∧ got.count = 1 + front.length := by
  simp only [State.read,has,bind,EStateM.bind,pure,EStateM.pure] at ok
  split at ok
  · simp only [EStateM.bind] at ok
    split at ok
    next r _ read =>
      obtain ⟨held,left⟩ := r
      cases ok
      obtain ⟨front,all,count⟩ := readOn_taken _ _ _ _ _ _ _ read
      exact ⟨front,held,all,rfl,count⟩
    next => contradiction
  · cases ok; exact ⟨[],.start b,rfl,rfl,rfl⟩

/-- Run exactly once on normal return and failures, using the last
completed state. Never close a window whose open operation failed. -/
def cleanup [MonadFinally m] (ops : Ops m μ ε ρ τ) (s : State σ μ ε ρ τ lim) : m Unit := do
  try s.jobs.cleanup ops.jobs
  finally unless s.phase matches .opening .. do ops.closeWindow

/-! ## Submission history (review/PLAN.md §3c) -/

variable {s n tail : State σ μ ε ρ τ lim} {b : Backend.State σ μ ε ρ lim} {sample : Instant}
  {receipt : Commands.Receipt μ ε} {packet : Transfer.Packet} {cap : UInt32}
  {resume : ByteArray → Result (State σ μ ε ρ τ lim)}

/-- The queued transfers, in execution order, without intervening jobs. -/
def State.transfers (s : State σ μ ε ρ τ lim) : List (Commands.Receipt μ ε) :=
  s.work.filterMap Sum.getRight?

def State.pasteboard (s : State σ μ ε ρ τ lim) := s.board

def State.dialogs (s : State σ μ ε ρ τ lim) := s.panels

def State.session? (s : State σ μ ε ρ τ lim) :
    Option (Backend.State σ μ ε ρ lim × Output μ ε) :=
  match s.phase with
  | .running session => some session
  | _ => none

def transferable (r : Commands.Receipt μ ε) : Bool :=
  match r.request with
  | .privileged _ (.openDialog _) | .privileged _ (.clipboardWrite _)
  | .clipboardRead _ | .fieldPaste _ => true
  | _ => false

private theorem transfer_list (out : HostOutput μ ε) :
    (handoff out).filterMap Sum.getRight? = out.records.filter transferable := by
  unfold handoff
  rw [List.filterMap_append,List.filterMap_filterMap,List.filterMap_map]
  have cancel : ∀ l : List TaskId, l.filterMap ((Sum.getRight? :
      Sum (Jobs.Command Unit μ ε) (Commands.Receipt μ ε) → Option (Commands.Receipt μ ε)) ∘
      fun id => .inl (.cancel () id)) = [] := by
    intro l
    exact List.filterMap_eq_nil_iff.mpr (fun _ _ => rfl)
  rw [cancel,List.append_nil]
  rw [← List.filterMap_eq_filter]
  congr 1
  funext r
  obtain ⟨_,request⟩ := r
  cases request with
  | privileged _ op => cases op <;> rfl
  | _ => rfl

theorem State.install_transfers {out : Output μ ε} (ok : s.install (b,out) = .ok n) :
    n.session? = some (b,out) ∧ ∃ report, out.outputs = #[report] ∧
      n.transfers = report.records.filter transferable := by
  simp only [State.install,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; refine ⟨rfl,_,?_,transfer_list _⟩; apply Array.toList_inj.mp; assumption)

/-- The actual issue operation, including disabled services and refusal. -/
def State.dispatchTransfer (s : State σ μ ε ρ τ lim) (b : Backend.State σ μ ε ρ lim)
    (r : Commands.Receipt μ ε) : Result (Action μ ε ρ τ (Result (State σ μ ε ρ τ lim))) :=
  s.issue b r

/-- The selected receipt is at the head of all work. The scheduler
resamples time before popping it, leaving every other item in order. -/
def State.TransferTurn (s : State σ μ ε ρ τ lim) (sample : Instant)
    (b : Backend.State σ μ ε ρ lim) (r : Commands.Receipt μ ε)
    (tail : State σ μ ε ρ τ lim) : Prop :=
  s.program = some b ∧ s.work = .inr r :: tail.work ∧
  tail = {s with now := s.time sample,work := tail.work} ∧
  s.plan sample = tail.dispatchTransfer b r

private theorem ready_no_submit (out : Output μ ε)
    (h : s.ready b out = .ok (.transfer (.submit packet) cap resume)) : False := by
  simp only [State.ready,call,bind,Except.bind,pure,Except.pure] at h
  repeat' first | contradiction | (cases h; done) | split at h
  all_goals
    rename_i notice _
    cases notice <;> simp only [State.attend] at h
    all_goals first | (cases h; done) | (split at h <;> cases h)

private theorem running_submit (out : Output μ ε)
    (h : s.running b out = .ok (.transfer (.submit packet) cap resume)) :
    ∃ receipt rest, s.work = .inr receipt :: rest ∧
      State.issue {s with work := rest} b receipt = .ok (.transfer (.submit packet) cap resume) := by
  simp only [State.running,call,bind,Except.bind,pure,Except.pure] at h
  repeat' first
    | contradiction
    | (cases h; done)
    | exact absurd h (fun h => ready_no_submit _ h)
    | split at h
  all_goals exact ⟨_,_,by assumption,h⟩

theorem State.plan_submit
    (h : s.plan sample = .ok (.transfer (.submit packet) cap resume)) :
    ∃ b receipt tail, s.TransferTurn sample b receipt tail ∧
      tail.dispatchTransfer b receipt = .ok (.transfer (.submit packet) cap resume) := by
  have planned := s.plan_only sample h rfl
  unfold State.planned at planned
  dsimp only at planned
  split at planned
  · cases planned
  · cases planned
  next b out phase =>
    obtain ⟨r,rest,head,send⟩ := running_submit out planned
    exact ⟨b,r,{s with now := s.time sample,work := rest},
      ⟨by simp [State.program,phase],head,rfl,h.trans send.symm⟩,send⟩


theorem State.TransferTurn.head (turn : s.TransferTurn sample b receipt tail) :
    s.program = some b ∧ s.transfers = receipt :: tail.transfers ∧
    tail.program = s.program ∧ tail.session? = s.session? ∧
    tail.pasteboard = s.pasteboard ∧ tail.dialogs = s.dialogs ∧ tail.now = s.time sample := by
  obtain ⟨active,work,same,_⟩ := turn
  refine ⟨active,?_,?_⟩
  · unfold State.transfers
    rw [work]
    rfl
  rw [same]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem State.TransferTurn.selected (turn : s.TransferTurn sample b receipt tail) :
    s.plan sample = tail.dispatchTransfer b receipt := turn.2.2.2

/-- A successful submission calls the matched dispatch method using the
backend and sampled time of this very turn. -/
theorem State.TransferTurn.dispatched (turn : s.TransferTurn sample b receipt tail)
    (h : s.plan sample = .ok (.transfer (.submit packet) cap resume)) :
    cap = (Service.TransferCall.submit packet).budget lim ∧
    (∀ bytes, cap.toNat < bytes.size → resume bytes = .error (.protocol "AppKit" "oversized transfer reply")) ∧
    ∃ c, b.transferClock (s.time sample) = .ok c ∧
      ((b.services.panel.isSome = true ∧ ∃ next, s.dialogs.dispatch c receipt = .ok (next,packet)) ∨
       (b.services.pasteboard = true ∧ ∃ next, s.pasteboard.dispatch c receipt = .ok (next,packet))) := by
  obtain ⟨_,_,_,_,board,panels,time⟩ := turn.head
  rw [turn.selected] at h
  rw [← time,← board,← panels]
  simp only [dispatchTransfer,State.issue,State.refuse,call,bind,Except.bind,pure,Except.pure,
    throw,throwThe,MonadExceptOf.throw] at h
  repeat' first | contradiction | (cases h; done) | split at h
  all_goals
    cases h
    refine ⟨rfl,fun bytes size => ite_eq_left size,_,by assumption,?_⟩
    first
    | (apply Or.inl
       refine ⟨Option.isSome_iff_exists.mpr ⟨_,by assumption⟩,_,by assumption⟩)
    | (apply Or.inr
       refine ⟨?_,_,by assumption⟩
       simp_all)


/-- Whether transfer processing was reached, independently of the
receipt's outcome. This includes an expired receipt, a closing window
and a missing service. All higher-priority work has already yielded. -/
def State.transferReady (s : State σ μ ε ρ τ lim) (sample : Instant)
    (b : Backend.State σ μ ε ρ lim) (out : Output μ ε) : Prop :=
  s.session? = some (b,out) ∧ s.verify = none ∧ s.frame = none ∧ s.wanted = s.settings ∧
  s.unbounded = false ∧ s.screen.late (s.time sample) = false ∧
  (s.screen.due = none ∨ (b.runtime.closed || b.runtime.closing || out.exit.isSome) = true) ∧
  s.ime.wish = s.ime.told ∧
  (s.pointer.due = none ∨ (b.runtime.closed || b.runtime.closing || out.exit.isSome) = true) ∧
  s.requests = [] ∧ s.accessibility = none

set_option maxHeartbeats 1000000 in
theorem State.transfer_turn {out : Output μ ε} {rest}
    (ready : s.transferReady sample b out) (head : s.work = .inr receipt :: rest) :
    ∃ tail, s.TransferTurn sample b receipt tail := by
  obtain ⟨phase,verify,frame,settings,bounds,time,screen,ime,pointer,requests,ax⟩ := ready
  have running : s.phase = .running (b,out) := by
    unfold State.session? at phase
    split at phase <;> try contradiction
    cases phase
    assumption
  let tail := {s with now := s.time sample,work := rest}
  refine ⟨tail,by simp [State.program,running],head,rfl,?_⟩
  have planned : s.planned sample = tail.issue b receipt := by
    unfold State.time at time
    unfold State.unbounded at bounds
    unfold tail State.time
    rcases screen with clear | clear <;> rcases pointer with free | free <;>
      simp only [State.planned,running,State.running,verify,frame,settings,ne_eq,not_true_eq_false,
        State.unbounded,bounds,time,clear,free,ime,requests,ax,head,Bool.false_eq_true,↓reduceIte]
    all_goals cases s.screen.due <;> cases s.pointer.due <;> rfl
  have no_wait : ∀ ms resume, tail.issue b receipt ≠ .ok (.poll ms resume) := by
    intro ms resume eq
    simp only [State.issue,State.refuse,call,bind,Except.bind,pure,Except.pure] at eq
    repeat' first | contradiction | (cases eq; done) | split at eq
  unfold State.plan State.dispatchTransfer
  rw [planned]
  cases s.ear
  · rfl
  all_goals
    dsimp only
    split
    · rename_i ms resume eq
      exact False.elim (no_wait ms resume eq)
    · rfl

/-- A successful transfer continuation consumes the selected receipt
and keeps the rest of the queue and the installed backend. -/
def Retained (tail : State σ μ ε ρ τ lim) (result : Result (State σ μ ε ρ τ lim)) : Prop :=
  ∀ n, result = .ok n → n.session? = tail.session? ∧ n.transfers = tail.transfers

private theorem kept_enqueue (s : State σ μ ε ρ τ lim) (msg : μ) : Retained s (s.enqueue msg) := by
  intro n ok
  simp only [State.enqueue,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · contradiction
  cases ok
  exact ⟨rfl,rfl⟩

private theorem kept_panel (s : State σ μ ε ρ τ lim) (notify) (bytes) :
    Retained s (s.panelResult notify bytes) := by
  simp only [State.panelResult,bind,Except.bind,pure,Except.pure]
  repeat' split
  all_goals first
    | exact fun _ e => by contradiction
    | exact fun _ e => by cases e; exact ⟨rfl,rfl⟩
    | exact kept_enqueue {s with panels := _,stats := _} _

private theorem kept_call (s : State σ μ ε ρ τ lim) (request)
    (f : ByteArray → Result (State σ μ ε ρ τ lim)) (h : ∀ bytes, Retained s (f bytes)) :
    (call request f).Every (Retained s) := by
  intro bytes
  dsimp only
  split
  · exact fun _ e => by contradiction
  exact h bytes

private theorem retained_issue {act : Action μ ε ρ τ (Result (State σ μ ε ρ τ lim))}
    (h : tail.issue b receipt = .ok act) : act.Every (Retained tail) := by
  simp only [State.issue,State.refuse,bind,Except.bind,pure,Except.pure,
    throw,throwThe,MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h
       first
         | exact fun _ e => by cases e; exact ⟨rfl,rfl⟩
         | exact kept_enqueue tail _
         | exact kept_call tail _ _ fun _ => kept_panel {tail with panels := _,panelProbed := true} _ _
         | (refine kept_call tail _ _ fun bytes => ?_
            repeat' split
            all_goals first
              | exact fun _ e => by contradiction
              | exact fun _ e => by cases e; exact ⟨rfl,rfl⟩
              | exact kept_enqueue {tail with board := _} _))


theorem State.TransferTurn.kept {act : Action μ ε ρ τ (Result (State σ μ ε ρ τ lim))}
    (turn : s.TransferTurn sample b receipt tail) (h : s.plan sample = .ok act) :
    act.Every (Retained tail) := by
  rw [turn.selected] at h
  exact retained_issue h

def State.nextTransfer? (s : State σ μ ε ρ τ lim) : Option (Commands.Receipt μ ε) :=
  s.work.head?.bind Sum.getRight?

theorem State.transfer_ready {out : Output μ ε}
    (ready : s.transferReady sample b out) (head : s.nextTransfer? = some receipt) :
    ∃ tail, s.TransferTurn sample b receipt tail := by
  unfold State.nextTransfer? at head
  cases work : s.work with
  | nil => rw [work] at head; contradiction
  | cons x rest =>
    rw [work] at head
    cases x with
    | inl => contradiction
    | inr r =>
      change some r = some receipt at head
      cases head
      exact State.transfer_turn ready work

theorem State.TransferTurn.closing (turn : s.TransferTurn sample b receipt tail)
    (closed : (b.runtime.closed || b.runtime.closing) = true) :
    s.plan sample = .ok (.advance (.ok tail)) := by
  rw [turn.selected]
  simp only [dispatchTransfer,issue,closed,↓reduceIte]
  rfl

theorem State.TransferTurn.clock_error {err : Error} (turn : s.TransferTurn sample b receipt tail)
    (open_ : (b.runtime.closed || b.runtime.closing) = false)
    (failure : b.transferClock (s.time sample) = .error err) :
    s.plan sample = .error err := by
  rw [turn.selected]
  rw [← turn.head.2.2.2.2.2.2] at failure
  simp only [dispatchTransfer,issue,open_,Bool.false_eq_true,↓reduceIte,bind,Except.bind,failure]

theorem State.TransferTurn.copy_refused {token : UserActivation} {text : String}
    {clock : Transfer.Clock lim} (turn : s.TransferTurn sample b receipt tail)
    (open_ : (b.runtime.closed || b.runtime.closing) = false)
    (read : b.transferClock (s.time sample) = .ok clock)
    (req : receipt.request = .privileged token (.clipboardWrite text))
    (denied : b.services.pasteboard = false ∨ clock.ledger.deadline? lim token = none) :
    s.plan sample = .ok (.advance (.ok (tail.counted
      (if b.services.pasteboard then Cmd.denied else .unsupported "AppKit pasteboard")))) := by
  rw [turn.selected]
  rw [← turn.head.2.2.2.2.2.2] at read
  cases enabled : b.services.pasteboard with
  | false =>
    simp only [dispatchTransfer,issue,open_,Bool.false_eq_true,↓reduceIte,bind,Except.bind,read,
      req,enabled,refuse]
    rfl
  | true =>
    have expired := denied.resolve_left (by simp [enabled])
    simp only [dispatchTransfer,issue,open_,Bool.false_eq_true,↓reduceIte,bind,Except.bind,read,
      req,enabled,expired,Option.isNone_none,refuse]
    rfl

theorem State.TransferTurn.panel_refused {token : UserActivation} {d : DialogRequest}
    {clock : Transfer.Clock lim} (turn : s.TransferTurn sample b receipt tail)
    (open_ : (b.runtime.closed || b.runtime.closing) = false)
    (read : b.transferClock (s.time sample) = .ok clock)
    (req : receipt.request = .privileged token (.openDialog d))
    (denied : b.services.panel = none ∨ tail.dialogs.pending.isSome = true ∨
      clock.ledger.deadline? lim token = none) :
    (b.services.panel = none ∧
      s.plan sample = .ok (.advance (.ok (tail.counted (.unsupported "AppKit panels"))))) ∨
    ∃ notify next, b.services.panel = some notify ∧ s.plan sample = .ok (.advance next) ∧
      ∀ n, next = .ok n → n.queued = tail.queued ++ [notify (.failed d)] := by
  rw [turn.selected]
  rw [← turn.head.2.2.2.2.2.2] at read
  simp only [dispatchTransfer,issue,open_,Bool.false_eq_true,↓reduceIte,bind,Except.bind,read,req]
  cases enabled : b.services.panel with
  | none => exact .inl ⟨rfl,rfl⟩
  | some notify =>
    have refused : (tail.panels.pending.isSome || (clock.ledger.deadline? lim token).isNone) = true :=
      by simpa [dialogs,enabled] using denied
    simp only [refused,↓reduceIte,pure,Except.pure]
    refine .inr ⟨notify,_,rfl,rfl,?_⟩
    intro n ok
    simp only [enqueue,bind,Except.bind,pure,Except.pure] at ok
    split at ok
    · contradiction
    cases ok
    rfl


/-! Every actual callback, including late job answers, leaves an ordered suffix
of the installed transfers or installs the next backend report. -/

def State.launching (s : State σ μ ε ρ τ lim) := s.launch

inductive Progress (b : Backend.State σ μ ε ρ lim) (out : Output μ ε)
    (work : List (Commands.Receipt μ ε)) : State σ μ ε ρ τ lim → Prop where
  | same {next} (session : next.session? = some (b,out)) (rest : next.transfers = work) : Progress b out work next
  | consume {next r} (session : next.session? = some (b,out)) (head : work = r :: next.transfers) :
      Progress b out work next
  | turn {next base receiver result} (empty : work = []) (change : receiver = b ∨ receiver = b.interrupted)
      (cmd : Backend.Call μ ρ) (called : cmd.perform receiver = .ok result)
      (install : State.install base result = .ok next) : Progress b out work next

private def Advanced (b : Backend.State σ μ ε ρ lim) (out : Output μ ε)
    (work : List (Commands.Receipt μ ε)) (result : Result (State σ μ ε ρ τ lim)) : Prop :=
  ∀ n, result = .ok n → Progress b out work n

variable {out : Output μ ε} {work : List (Commands.Receipt μ ε)}

private theorem adv_ok (n : State σ μ ε ρ τ lim) (e : n.phase = .running (b,out))
    (eq : n.transfers = work) : Advanced b out work (.ok n) := by
  intro next h
  cases h
  exact .same (by simp [State.session?,e]) eq

private theorem adv_err (err : Error) : Advanced (τ := τ) b out work (.error err) :=
  fun _ e => by contradiction

private theorem adv_step (a : State σ μ ε ρ τ lim) (receiver) (input)
    (empty : work = []) (change : receiver = b ∨ receiver = b.interrupted) :
    Advanced b out work (a.step receiver input) := by
  intro n h
  simp only [State.step,bind,Except.bind] at h
  split at h
  · contradiction
  exact .turn empty change (.step input) (by assumption) h

private theorem adv_wake (s : State σ μ ε ρ τ lim) (b) (bytes) (t) (empty : work = []) :
    Advanced b out work (s.wake b bytes t) := by
  simp only [State.wake,bind,Except.bind,throw,throwThe,MonadExceptOf.throw]
  repeat' split
  all_goals first
    | with_reducible exact adv_err _
    | exact adv_step _ _ _ empty (.inl rfl)

private theorem adv_typed (s : State σ μ ε ρ τ lim) (e : s.phase = .running (b,out))
    (empty : s.transfers = []) : Advanced b out s.transfers (s.typed b) := by
  simp only [State.typed,bind,Except.bind]
  split
  · exact adv_ok _ e rfl
  next ime text _ =>
    split
    · exact adv_err _
    exact fun _ h => .turn empty (.inl rfl) (.write text) (by assumption) h

private theorem adv_attend (s : State σ μ ε ρ τ lim) (e : s.phase = .running (b,out))
    (empty : s.transfers = []) (notice) : (s.attend b notice).Every (Advanced b out s.transfers) := by
  cases notice <;> simp only [State.attend]
  repeat' split
  all_goals first
    | exact adv_ok _ e rfl
    | exact fun _ => adv_ok _ e rfl
    | (intro reply
       simp only [State.dropped,State.opened,bind,Except.bind]
       repeat' split
       all_goals first
         | exact adv_ok _ e rfl
         | exact adv_err _
         | (rename_i msg _ _ _ _
            exact fun _ h => .turn empty (.inl rfl) (.deliver msg) (by assumption) h))


private theorem adv_deliver (a : State σ μ ε ρ τ lim) (msg) {result} (empty : work = [])
    (h : b.deliver msg = .ok result) : Advanced b out work (a.install result) :=
  fun _ next => .turn empty (.inl rfl) (.deliver msg) h next

private theorem adv_paste (a : State σ μ ε ρ τ lim) (ticket text) {result} (empty : work = [])
    (h : b.paste ticket text = .ok result) : Advanced b out work (a.install result) :=
  fun _ next => .turn empty (.inl rfl) (.paste ticket text) h next

private theorem adv_probe (s : State σ μ ε ρ τ lim) (e : s.phase = .running (b,out)) :
    WorkEvery (ε := ε) (Advanced b out s.transfers)
      (s.jobs.probe fun j => .ok {s with jobs := j,probed := true}) := by
  intro r
  dsimp only [Id.run]
  repeat' split
  all_goals exact adv_ok _ e rfl

private theorem adv_panel (s : State σ μ ε ρ τ lim) (e : s.phase = .running (b,out)) (notify) :
    (call (.pollPanel s.panels.serial) (State.panelResult {s with panelProbed := true} notify)).Every
      (Advanced b out s.transfers) := by
  refine Action.Every.imp ?_ (kept_call _ _ _ fun _ => kept_panel {s with panelProbed := true} notify _)
  intro _ h n next
  exact .same ((h n next).1.trans (show s.session? = _ by simp [State.session?,e])) (h n next).2

private theorem adv_ready (s : State σ μ ε ρ τ lim) (e : s.phase = .running (b,out))
    (empty : s.transfers = []) (act) (h : s.ready b out = .ok act) :
    act.Every (Advanced b out s.transfers) := by
  simp only [State.ready,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h
       first
         | exact adv_attend s e empty _
         | exact adv_step _ _ _ empty (.inl rfl)
         | exact adv_step _ _ _ empty (by unfold State.receiver; split <;> simp)
         | exact adv_typed s e empty
         | exact adv_panel s e _
         | exact adv_probe s e
         | exact adv_wake s b _ _ empty
         | exact fun _ _ => adv_wake s b _ _ empty
         | exact adv_err _
         | exact adv_ok _ e rfl
         | (rename_i ok; exact adv_paste _ _ _ empty ok)
         | (rename_i ok; exact adv_deliver _ _ empty ok))


private theorem adv_job (s : State σ μ ε ρ τ lim) (e : s.phase = .running (b,out)) (cmd rest)
    (head : s.work = .inl cmd :: rest) (job)
    (h : s.jobs.issue cmd (fun j => .ok {s with jobs := j,work := rest}) = .ok job) :
    WorkEvery (Advanced b out s.transfers) job := by
  have good : ∀ j, Advanced (τ := τ) b out s.transfers (.ok {s with jobs := j,work := rest}) :=
    fun _ => adv_ok _ e (by unfold State.transfers; rw [head]; rfl)
  simp only [Jobs.State.issue,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h
       first
         | exact good _
         | exact fun _ => good _
         | exact ⟨fun _ => good _,fun x e => by cases e; exact good _⟩)

private theorem drained (s : State σ μ ε ρ τ lim)
    (a : ∀ r rest, s.work ≠ .inr r :: rest) (j : ∀ c rest, s.work ≠ .inl c :: rest) :
    s.transfers = [] := by
  unfold State.transfers
  cases eq : s.work with
  | nil => rfl
  | cons x rest =>
    cases x
    · exact False.elim (j _ _ eq)
    · exact False.elim (a _ _ eq)

private theorem adv_issue (s : State σ μ ε ρ τ lim) (e : s.phase = .running (b,out)) (r rest)
    (head : s.work = .inr r :: rest) (act) (h : State.issue {s with work := rest} b r = .ok act) :
    act.Every (Advanced b out s.transfers) := by
  refine Action.Every.imp ?_ (retained_issue h)
  intro _ kept n ok
  obtain ⟨same,remaining⟩ := kept n ok
  refine .consume (r := r) (same.trans (show s.session? = _ by simp [State.session?,e])) ?_
  rw [remaining]
  unfold State.transfers
  rw [head]
  rfl

private theorem adv_running (s : State σ μ ε ρ τ lim) (e : s.phase = .running (b,out))
    (act) (h : s.running b out = .ok act) : act.Every (Advanced b out s.transfers) := by
  simp only [State.running,bind,Except.bind,pure,Except.pure] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h
       first
         | trivial
         | exact adv_ok _ e rfl
         | exact fun _ => adv_ok _ e rfl
         | exact adv_step _ _ _ (drained s (by assumption) (by assumption)) (.inl rfl)
         | (intro answer; cases answer <;> exact adv_ok _ e rfl)
         | (intro bytes
            dsimp only
            repeat' split
            all_goals first | exact adv_ok _ e rfl | exact adv_err _))
    | (refine adv_issue s e _ _ ?_ _ h; assumption)
    | (rename_i w; cases h; refine adv_job s e _ _ ?_ _ w; assumption)
    | exact adv_ready s e (drained s (by assumption) (by assumption)) act h


inductive Movement (s : State σ μ ε ρ τ lim) : State σ μ ε ρ τ lim → Prop where
  | stay {next} (same : next.session? = s.session?) (order : next.transfers = s.transfers)
      (binding : next.launching = s.launching) : Movement s next
  | launch {next base bytes time result} (opening : s.session? = none)
      (ok : s.launching bytes time = .ok result) (installed : State.install base result = .ok next) :
      Movement s next
  | active {next backend report} (running : s.session? = some (backend,report))
      (progress : Progress backend report s.transfers next) : Movement s next

theorem start_launch {p : Program σ μ ε ρ} {cfg : Config μ lim} {mode services}
    (ok : start p cfg mode services = .ok s) :
    s.session? = none ∧ s.transfers = [] ∧
    s.launching = fun bytes time => Backend.start p cfg.backend bytes mode time services := by
  simp only [start,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; exact ⟨rfl,rfl,rfl⟩)

private theorem planned_movement {act : Turn σ μ ε ρ τ lim}
    (h : s.planned sample = .ok act) : act.Every fun r => ∀ n, r = .ok n → Movement s n := by
  unfold State.planned at h
  dsimp only at h
  split at h
  next e =>
    cases h
    intro n ok
    cases ok
    exact .stay (by simp [State.session?,e]) rfl rfl
  next deadline e =>
    cases h
    intro bytes t n ok
    simp only [State.geometry,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
    repeat' split at ok
    all_goals first
      | contradiction
      | (cases ok; exact .stay rfl rfl rfl)
      | (rename_i launched; exact .launch (by simp [State.session?,e]) launched ok)
  next backend report e =>
    refine Action.Every.imp ?_ (adv_running {s with now := max s.now sample}
      (b := backend) (out := report) e act h)
    exact fun _ advanced n ok => .active (by simp [State.session?,e]) (advanced n ok)

theorem State.plan_movement {act : Action μ ε ρ τ (Result (State σ μ ε ρ τ lim))}
    (h : s.plan sample = .ok act) : act.Every fun r => ∀ n, r = .ok n → Movement s n := by
  rcases s.plan_cases sample h with h | ⟨_,_,p,⟨_,rfl⟩ | ⟨_,rfl⟩⟩
  · exact planned_movement h
  · intro reply n e
    dsimp only at e
    split at e <;> cases e <;> exact .stay rfl rfl rfl
  · have poll := planned_movement p
    exact poll

theorem State.Noted.same (h : s.Noted n) :
    n.session? = s.session? ∧ n.transfers = s.transfers ∧ n.launching = s.launching := by
  rcases h with rfl | ⟨_,_,rfl⟩ | ⟨_,rfl⟩ <;> exact ⟨rfl,rfl,rfl⟩

theorem OneTurn.movement {act : Action μ ε ρ τ (Result (State σ μ ε ρ τ lim))}
    (h : OneTurn s n act) : ∃ mid, Movement s mid ∧ mid.Noted n := by
  obtain ⟨_,mid,plan,leads,notes⟩ := h
  exact ⟨mid,leads _ (State.plan_movement plan) mid rfl,notes⟩


/-- Even after an error, queued transfers cannot select a transfer callback
during cleanup. Only job cleanup and closing the window use the host. -/
theorem cleanup_only [MonadFinally m] (ops other : Ops m μ ε ρ τ)
    (jobs : ops.jobs = other.jobs) (close : ops.closeWindow = other.closeWindow) :
    cleanup ops s = cleanup other s := by
  unfold cleanup
  rw [jobs,close]

namespace Observation

/-! Instrument the transfer binding for one real turn, using auxiliary
state only in proofs. A host exception retains the arguments of the call. -/

structure Attempt where
  request : Service.TransferCall
  budget : UInt32

structure Driver (ω μ ε ρ τ : Type) where
  ops : Ops (EStateM Error ω) μ ε ρ τ
  service : Option (Service.Request → EStateM Error ω ByteArray)
  transfer : Option (Service.TransferCall → UInt32 → EStateM Error ω ByteArray)
  accessibility : Option (UInt64 → Ax.Rows → EStateM Error ω Unit)
  surfaces : Option (Surfaces.Ops (EStateM Error ω))

variable {ω α κ : Type}

/-- Attach the observation to either outcome, including a host error. -/
def attach (tag : Option Attempt) :
    EStateM.Result Error ω α → EStateM.Result Error (ω × Option Attempt) α
  | .ok value world => .ok value (world,tag)
  | .error e world => .error e (world,tag)

private def lift (m : EStateM Error ω α) : EStateM Error (ω × Option Attempt) α :=
  fun w => attach w.2 (m w.1)

private def liftJobs (jobs : Jobs.Ops (EStateM Error ω) μ ε ρ τ) :
    Jobs.Ops (EStateM Error (ω × Option Attempt)) μ ε ρ τ where
  effect e := lift (jobs.effect e)
  launch j := lift (jobs.launch j)
  check t := lift (jobs.check t)
  cancel t := lift (jobs.cancel t)
  defer := jobs.defer.map fun f id e => lift (f id e)
  arrived := jobs.arrived.map lift
private theorem jobs_lift (jobs : Jobs.Ops (EStateM Error ω) μ ε ρ τ)
    (work : Jobs.Work κ μ ε ρ τ α) (w : ω) (tag : Option Attempt) :
    Jobs.perform (liftJobs jobs) work (w,tag) = attach tag (Jobs.perform jobs work w) := by
  cases work with
  | probe active resume =>
    induction active generalizing w with
    | nil => rfl
    | cons a rest ih =>
      simp only [Jobs.perform,List.forIn_cons,bind,EStateM.bind,liftJobs,lift] at ih ⊢
      cases c : jobs.check a.2 w with
      | error => rfl
      | ok msg w' =>
        cases msg with
        | some => rfl
        | none => exact ih w'
  | arrived resume =>
    cases h : jobs.arrived with
    | none => simp [Jobs.perform,liftJobs,h]; rfl
    | some f => simp only [Jobs.perform,liftJobs,h,Option.map,bind,EStateM.bind,lift]; cases f w <;> rfl
  | effect e resume =>
    rename_i late
    cases h : jobs.defer <;> cases late <;>
      simp only [Jobs.perform,liftJobs,h,Option.map,bind,EStateM.bind,lift]
    all_goals first | (cases jobs.effect e w <;> rfl) | skip
    rename_i f x
    cases f x.1 e w with
    | error => rfl
    | ok a => cases a <;> rfl
  | launch j => simp only [Jobs.perform,liftJobs,bind,EStateM.bind,lift]; cases jobs.launch j.run w <;> rfl
  | cancel h => simp only [Jobs.perform,liftJobs,bind,EStateM.bind,lift]; cases jobs.cancel h w <;> rfl
  | ready => rfl

private def auxiliary (ops : Ops (EStateM Error ω) μ ε ρ τ) :
    Ops (EStateM Error (ω × Option Attempt)) μ ε ρ τ where
  now := lift ops.now
  openWindow x y title := lift (ops.openWindow x y title)
  configure settings := lift (ops.configure settings)
  closeWindow := lift ops.closeWindow
  next ms := lift (ops.next ms)
  present x y data := lift (ops.present x y data)
  readback x y size := lift (ops.readback x y size)
  jobs := liftJobs ops.jobs
  pointer := ops.pointer.map fun f a => lift (f a)
  dragAnswer := ops.dragAnswer.map fun f a => lift (f a)
  fullScreen := ops.fullScreen.map fun f a => lift (f a)
  ime := ops.ime.map fun f a => lift (f a)

private def layers (ops : Surfaces.Ops (EStateM Error ω)) :
    Surfaces.Ops (EStateM Error (ω × Option Attempt)) where
  inUse := lift ops.inUse
  create n x y := lift (ops.create n x y)
  write n y b := lift (ops.write n y b)
  assign n := lift (ops.assign n)
  clear := lift ops.clear

private theorem lift_bind {β : Type} (a : EStateM Error ω α) (k : α → EStateM Error ω β) :
    lift (a >>= k) = (lift a >>= fun x => lift (k x)) := by
  funext w
  simp only [lift,bind,EStateM.bind]
  cases a w.1 <;> rfl

private theorem lift_pure (a : α) : lift (pure a : EStateM Error ω α) = pure a := rfl

private theorem lift_if (p : Prop) [Decidable p] (a b : EStateM Error ω α) :
    lift (if p then a else b) = if p then lift a else lift b := by split <;> rfl

open Surfaces in
private theorem lift_upload (ops : Surfaces.Ops (EStateM Error ω)) (slot s areas) :
    lift (upload ops slot s areas) = upload (layers ops) slot s areas := by
  induction areas with
  | nil => rfl
  | cons _ _ ih => simp only [upload,lift_bind,lift_if,lift_pure,ih,layers]

private theorem bind_eq {β : Type} {a b : EStateM Error ω α} {k l : α → EStateM Error ω β}
    (eq : a = b) (next : ∀ x, k x = l x) : (a >>= k) = (b >>= l) := by rw [eq,funext next]

open Surfaces in
private theorem lift_reserve (ops : Surfaces.Ops (EStateM Error ω)) (p) :
    lift (reserve ops p) = reserve (layers ops) p := by
  simp only [reserve,lift_bind,lift_if,lift_pure,layers]
  split <;> refine bind_eq rfl ?_ <;> intro busy <;> split <;> simp only [lift_bind,lift_if,lift_pure]


open Surfaces in
private theorem lift_present (ops : Surfaces.Ops (EStateM Error ω))
    (image : UInt32 → UInt32 → ByteArray → EStateM Error ω Unit) (p s d) :
    lift (present lim ops image p s d) =
      present lim (layers ops) (fun x y b => lift (image x y b)) p s d := by
  have resize_ok : lift (resize ops p s.w s.h) = resize (layers ops) p s.w s.h := by
    simp only [resize,lift_if,lift_bind,lift_pure,layers]
  simp only [present,lift_bind,resize_ok,lift_reserve]
  refine bind_eq rfl ?_
  intro pool
  refine bind_eq rfl ?_
  intro result
  split <;> simp only [lift_bind,lift_if,lift_upload,lift_pure,layers]

private theorem lift_show (ops : Ops (EStateM Error ω) μ ε ρ τ)
    (surfaces : Option (Surfaces.Ops (EStateM Error ω))) (f p) :
    lift (show' (lim := lim) ops surfaces f p) = show' (lim := lim) (auxiliary ops) (surfaces.map layers) f p := by
  cases surfaces <;> simp only [show',Option.map]
  all_goals repeat' split
  all_goals simp only [lift_bind,lift_pure,lift_present,auxiliary]

private theorem lift_on (next : EStateM Error ω (Option ByteArray)) (held count) :
    lift (readOn lim next held count) = readOn lim (lift next) held count := by
  induction count generalizing held with
  | zero => rfl
  | succ _ ih =>
    simp only [readOn,lift_bind]
    refine bind_eq rfl ?_
    intro answer
    cases answer
    · rfl
    rename_i b
    dsimp only
    cases held.add? lim b <;> first | exact ih _ | rfl

private theorem lift_read (s : State σ μ ε ρ τ lim) (ops : Ops (EStateM Error ω) μ ε ρ τ) (ms) :
    lift (s.read ops ms) = s.read (auxiliary ops) ms := by
  cases eq : s.ahead <;> simp only [State.read,eq,lift_bind,lift_pure,auxiliary]
  all_goals refine bind_eq rfl ?_
  all_goals intro answer; cases answer <;> first | rfl | simp only [lift_if,lift_bind,lift_on,lift_pure]


private theorem lift_wait (s : State σ μ ε ρ τ lim) (ops : Ops (EStateM Error ω) μ ε ρ τ) (ms resume) :
    lift (s.wait ops ms resume) = s.wait (auxiliary ops) ms resume := by
  have same : (liftJobs ops.jobs).arrived.isSome = ops.jobs.arrived.isSome := by simp [liftJobs]
  simp only [State.wait,lift_bind,lift_pure,lift_read,auxiliary,same]

def Driver.observe (d : Driver ω μ ε ρ τ) : Driver (ω × Option Attempt) μ ε ρ τ where
  ops := auxiliary d.ops
  service := d.service.map fun f req => lift (f req)
  transfer := d.transfer.map fun f req cap w => attach (some ⟨req,cap⟩) (f req cap w.1)
  accessibility := d.accessibility.map fun f rev rows => lift (f rev rows)
  surfaces := d.surfaces.map layers

def Driver.perform (d : Driver ω μ ε ρ τ) (s : State σ μ ε ρ τ lim) :=
  Loop.perform d.ops s d.service d.transfer d.accessibility d.surfaces

def selected : Action μ ε ρ τ α → Option Attempt
  | .transfer request budget _ => some ⟨request,budget⟩
  | .files serial budget _ | .opened serial budget _ => some ⟨.files serial,budget⟩
  | _ => none

def Driver.expected (d : Driver ω μ ε ρ τ) (s : State σ μ ε ρ τ lim) (w : ω) : Option Attempt :=
  match d.ops.now w with
  | .error .. => none
  | .ok time _ => match s.plan time with
    | .ok action => d.transfer.bind fun _ => selected action
    | .error .. => none

/-- The instrumented turn agrees exactly with the uninstrumented one,
including the returned world on exceptions. -/
theorem Driver.perform_observe (d : Driver ω μ ε ρ τ) (s : State σ μ ε ρ τ lim) (w : ω) :
    d.observe.perform s (w,none) = attach (d.expected s w) (d.perform s w) := by
  have now : (auxiliary d.ops).now (w,none) = attach none (d.ops.now w) := rfl
  simp only [Driver.perform,Loop.perform,performWith,Driver.expected,Driver.observe,bind,EStateM.bind,now]
  cases h : d.ops.now w with
  | error => rfl
  | ok t u =>
    simp only [attach]
    cases chosen : s.plan t with
    | error => rfl
    | ok action =>
      cases action <;> simp only [EStateM.bind,pure,EStateM.pure,selected]
      case transfer req cap resume =>
        cases d.transfer with
        | none => rfl
        | some f =>
          simp only [Option.map,Option.bind,EStateM.bind]
          cases f req cap u <;> rfl
      case files serial cap resume | opened serial cap resume =>
        cases d.transfer with
        | none => rfl
        | some f =>
          simp only [Option.map,Option.bind,EStateM.bind]
          cases f (.files serial) cap u <;> rfl
      all_goals rw [show (d.transfer.bind fun _ => (none : Option Attempt)) = none by cases d.transfer <;> rfl]
      case poll ms resume =>
        rw [← lift_wait]
        simp only [lift]
        cases s.wait d.ops ms resume u <;> rfl
      case present f resume =>
        rw [← lift_show]
        simp only [lift,auxiliary]
        cases show' (lim := lim) d.ops d.surfaces f s.surfaces u with
        | error => rfl
        | ok _ v => simp only [attach]; cases d.ops.now v <;> rfl
      all_goals try simp only [auxiliary,lift]
      case job work =>
        rw [jobs_lift]
        cases Jobs.perform d.ops.jobs work u <;> rfl
      case openWindow x y title _ => cases d.ops.openWindow x y title u <;> rfl
      case configure settings _ => cases d.ops.configure (s.bounds settings) u <;> rfl
      case readback f _ => cases d.ops.readback f.width f.height f.pixels.size.toUInt32 u <;> rfl
      case service req _ =>
        cases d.service with
        | none => rfl
        | some send => simp only [Option.map,EStateM.bind,lift]; cases send req u <;> rfl
      case accessibility publication _ =>
        cases d.accessibility with
        | none => rfl
        | some f => simp only [Option.map,EStateM.bind,lift]; cases f publication.revision publication.rows u <;> rfl
      case pointer a _ =>
        cases d.ops.pointer with
        | none => rfl
        | some f => simp only [Option.map,EStateM.bind,lift]; cases f a u <;> rfl
      case dragAnswer a _ =>
        cases d.ops.dragAnswer with
        | none => rfl
        | some f => simp only [Option.map,EStateM.bind,lift]; cases f a u <;> rfl
      case fullScreen a _ =>
        cases d.ops.fullScreen with
        | none => rfl
        | some f => simp only [Option.map,EStateM.bind,lift]; cases f a u <;> rfl
      case ime a _ =>
        cases d.ops.ime with
        | none => rfl
        | some f => simp only [Option.map,EStateM.bind,lift]; cases f a u <;> rfl
      all_goals rfl

end Observation


def PanelReply (pending : Panels.State lim) (queued : List μ) (notify : Panels.Completion → μ)
    (bytes : ByteArray) (n : State σ μ ε ρ τ lim) : Prop :=
  (n.dialogs = pending ∧ n.queued = queued) ∨
  ∃ d answer reply, pending.pending = some d ∧
    Transfer.decode lim bytes = .ok reply ∧ reply.op = .panel d.mode ∧ reply.serial = pending.serial ∧
    pending.receive bytes = .ok (n.dialogs,some answer) ∧
    n.queued = queued ++ [notify answer] ∧ n.dialogs.pending = none ∧ n.dialogs.serial = pending.serial

private theorem receive_matching {pending next : Panels.State lim} {bytes answer}
    (ok : pending.receive bytes = .ok (next,some answer)) :
    ∃ d reply, pending.pending = some d ∧
      Transfer.decode lim bytes = .ok reply ∧ reply.op = .panel d.mode ∧ reply.serial = pending.serial ∧
      next.pending = none ∧ next.serial = pending.serial := by
  simp only [Panels.State.receive,bind,Except.bind,pure,Except.pure] at ok
  repeat' first | contradiction | (cases ok; done) | split at ok
  all_goals
    cases ok
    refine ⟨_,_,by assumption,by assumption,?_,?_,rfl,rfl⟩ <;> simp_all

private theorem panel_reply {bytes notify} (h : s.panelResult notify bytes = .ok n) :
    PanelReply s.dialogs s.queued notify bytes n := by
  simp only [State.panelResult,bind,Except.bind,pure,Except.pure] at h
  repeat' first | contradiction | split at h
  all_goals first | (cases h; exact .inl ⟨rfl,rfl⟩) | skip
  rename_i panels received _ answer found
  obtain ⟨panels,result⟩ := panels
  dsimp only at found
  subst result
  obtain ⟨_,_,waiting,read,mode,serial,clear,same⟩ := receive_matching received
  simp only [State.enqueue,bind,Except.bind,pure,Except.pure] at h
  split at h
  · contradiction
  cases h
  exact .inr ⟨_,_,_,waiting,read,mode,serial,received,rfl,clear,same⟩

def CheckedCall (s : State σ μ ε ρ τ lim) (req : Service.TransferCall) (cap : UInt32)
    (resume : ByteArray → Result (State σ μ ε ρ τ lim)) : Prop :=
  cap = req.budget lim ∧
  (∀ bytes, cap.toNat < bytes.size → resume bytes = .error (.protocol "AppKit" "oversized transfer reply")) ∧
  match req with
  | .submit _ => True
  | .files _ => False
  | .pollPanel serial => serial = s.dialogs.serial ∧ s.dialogs.pending.isSome ∧
      ∃ notify, ∀ bytes n, resume bytes = .ok n → PanelReply s.dialogs s.queued notify bytes n
  | .revoke packet =>
      ∃ d, s.dialogs.pending = some d ∧ packet = Transfer.revoke (.panel d.mode) s.dialogs.serial ∧
        ∀ bytes n, resume bytes = .ok n →
          n.dialogs.pending = none ∧ n.dialogs.serial = s.dialogs.serial ∧ n.queued = []

private theorem checked_issue {req : Service.TransferCall} {other : State σ μ ε ρ τ lim}
    (h : s.issue b receipt = .ok (.transfer req cap resume)) : CheckedCall other req cap resume := by
  simp only [State.issue,State.refuse,call,bind,Except.bind,pure,Except.pure] at h
  repeat' first | contradiction | (cases h; done) | split at h
  all_goals cases h; exact ⟨rfl,fun _ big => ite_eq_left big,trivial⟩

private theorem checked_ready {req : Service.TransferCall} {out : Output μ ε}
    (h : s.ready b out = .ok (.transfer req cap resume)) : CheckedCall s req cap resume := by
  simp only [State.ready,call,bind,Except.bind,pure,Except.pure] at h
  repeat' first | contradiction | (cases h; done) | split at h
  all_goals first
    | (rename_i notice _; cases notice <;> simp only [State.attend] at h
       all_goals first | (cases h; done) | (split at h <;> cases h))
    | (cases h
       rename_i notify _
       refine ⟨rfl,fun _ big => ite_eq_left big,rfl,?_,notify,?_⟩
       · unfold State.dialogs; simp_all
       intro bytes n ok
       dsimp only at ok
       split at ok
       · contradiction
       exact panel_reply (s := {s with panelProbed := true}) ok)

private theorem checked_running {req : Service.TransferCall} {out : Output μ ε}
    (h : s.running b out = .ok (.transfer req cap resume)) : CheckedCall s req cap resume := by
  simp only [State.running,call,bind,Except.bind,pure,Except.pure] at h
  repeat' first
    | contradiction
    | (cases h; done)
    | exact checked_ready h
    | exact checked_issue h
    | split at h
  cases h
  refine ⟨rfl,fun bytes big => ite_eq_left big,?_⟩
  unfold State.dialogs
  cases pending : s.panels.pending <;> simp [Panels.State.cancel,pending] at *
  all_goals
    rename_i matched
    refine ⟨matched.1.symm,?_⟩
    intro bytes n ok
    split at ok
    · contradiction
    cases ok
    exact ⟨rfl,rfl,rfl⟩

theorem State.plan_checked {req : Service.TransferCall}
    (h : s.plan sample = .ok (.transfer req cap resume)) :
    CheckedCall s req cap resume := by
  replace h := s.plan_only sample h rfl
  unfold State.planned at h
  dsimp only at h
  split at h
  · cases h
  · cases h
  · exact checked_running (s := {s with now := s.time sample}) h

/-- An immediate panel reply either leaves this exact dialog pending or
settles its serial. Both cases use the same handler as later polls. -/
theorem State.TransferTurn.panel_response {token : UserActivation} {d : DialogRequest}
    (turn : s.TransferTurn sample b receipt tail)
    (request : receipt.request = .privileged token (.openDialog d))
    (plan : s.plan sample = .ok (.transfer (.submit packet) cap resume)) :
    ∃ clock pending notify, b.services.panel = some notify ∧ b.transferClock (s.time sample) = .ok clock ∧
      s.dialogs.dispatch clock receipt = .ok (pending,packet) ∧
      ∀ bytes n, resume bytes = .ok n → PanelReply pending s.queued notify bytes n := by
  obtain ⟨_,_,_,_,_,panels,time⟩ := turn.head
  have messages : tail.queued = s.queued := by rw [turn.2.2.1]; rfl
  rw [turn.selected] at plan
  rw [← panels,← time,← messages]
  simp only [dispatchTransfer,issue,request,refuse,call,bind,Except.bind,pure,Except.pure] at plan
  repeat' first | contradiction | (cases plan; done) | split at plan
  cases plan
  refine ⟨_,_,_,by assumption,by assumption,by assumption,?_⟩
  intro bytes n ok
  dsimp only at ok
  split at ok
  · contradiction
  exact panel_reply (s := {tail with panels := _,panelProbed := true}) ok

namespace Dialog

/-- A turn unrelated to the panel service. -/
def Other : Action μ ε ρ τ α → Prop
  | .transfer (.submit packet) _ _ => ∀ mode, packet.op ≠ .panel mode
  | .transfer .. => False
  | _ => True

private def Unchanged (p : Panels.State lim) (result : Result (State σ μ ε ρ τ lim)) : Prop :=
  ∀ n, result = .ok n → n.dialogs = p

private theorem kept (s : State σ μ ε ρ τ lim) : Unchanged s.dialogs (.ok s) :=
  fun _ e => by cases e; rfl

private theorem failed (p : Panels.State lim) (e : Error) : Unchanged (σ := σ) (μ := μ)
    (ε := ε) (ρ := ρ) (τ := τ) p (.error e) := fun _ h => by contradiction

private theorem installed (s : State σ μ ε ρ τ lim) (session) :
    Unchanged s.dialogs (s.install session) := by
  intro n ok
  simp only [State.install,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; rfl)

private theorem stepped (s : State σ μ ε ρ τ lim) (b input) :
    Unchanged s.dialogs (s.step b input) := by
  simp only [State.step,bind,Except.bind]
  split
  · exact failed _ _
  · exact installed _ _

private theorem note (s n : State σ μ ε ρ τ lim) (r) (h : s.note r = some n) :
    n.dialogs = s.dialogs := by
  simp only [State.note] at h
  split at h <;> cases h <;> rfl

private theorem hear (s : State σ μ ε ρ τ lim) (r) : (s.hear r).dialogs = s.dialogs := by
  unfold State.hear
  split <;> rfl

private theorem wake (s : State σ μ ε ρ τ lim) (b bytes t) : Unchanged s.dialogs (s.wake b bytes t) := by
  have heard := fun s : State σ μ ε ρ τ lim => hear s
  simp only [State.wake,bind,Except.bind,throw,throwThe,MonadExceptOf.throw]
  generalize State.hear (σ := σ) (μ := μ) (ε := ε) (ρ := ρ) (τ := τ) (lim := lim) = f at heard ⊢
  repeat' split
  all_goals first
    | with_reducible exact failed _ _
    | exact stepped _ _ _
    | (intro n ok
       refine (stepped _ _ _ n ok).trans ?_
       first | exact heard _ _ | (rename_i _ h; have eq := note _ _ _ h; exact eq))

private theorem queued (s : State σ μ ε ρ τ lim) (msg) : Unchanged s.dialogs (s.enqueue msg) := by
  simp only [State.enqueue,bind,Except.bind,pure,Except.pure]
  split
  · exact failed _ _
  · exact kept _

private theorem panel {pending : Panels.State lim} {clock : Transfer.Clock lim}
    {token : UserActivation} {d : DialogRequest}
    (req : receipt.request = .privileged token (.openDialog d))
    (selected : s.panels.dispatch clock receipt = .ok (pending,packet)) :
    packet.op = .panel d.mode := by
  simp only [Panels.State.dispatch,req,bind,Except.bind,pure,Except.pure] at selected
  repeat' first | contradiction | split at selected
  cases selected
  rename_i sent
  obtain ⟨_,_,sub⟩ := Transfer.submit_checked sent
  cases sub with
  | panel _ _ _ h _ _ _ op => rw [req] at h; cases h; exact op
  | write _ _ _ h => rw [req] at h; cases h
  | read h => rw [req] at h; simp at h

private theorem issue (s : State σ μ ε ρ τ lim) (b r act) (h : s.issue b r = .ok act)
    (other : Other act) : act.Every (Unchanged s.dialogs) := by
  simp only [State.issue,State.refuse,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h
       first
         | exact kept _
         | exact queued _ _
         | (rename_i chosen
            exact False.elim (other _ (panel (s := s) (by assumption) chosen)))
         | (intro bytes
            dsimp only [call]
            repeat' split
            all_goals first | exact failed _ _ | exact kept _ | exact queued _ _))

private theorem attend (s : State σ μ ε ρ τ lim) (b n) :
    (s.attend b n).Every (Unchanged s.dialogs) := by
  cases n <;> simp only [State.attend]
  repeat' split
  all_goals first
    | exact kept _
    | exact fun _ => kept _
    | (intro reply
       simp only [State.dropped,State.opened,bind,Except.bind]
       repeat' split
       all_goals first | exact kept _ | exact failed _ _ | exact installed _ _)

private theorem typed (s : State σ μ ε ρ τ lim) (b) :
    Unchanged s.dialogs (s.typed b) := by
  simp only [State.typed,bind,Except.bind]
  repeat' split
  all_goals first | exact kept _ | exact failed _ _ | exact installed _ _

private theorem probe (s : State σ μ ε ρ τ lim) :
    WorkEvery (ε := ε) (Unchanged s.dialogs)
      (s.jobs.probe fun j => .ok {s with jobs := j,probed := true}) := by
  intro r
  dsimp only [Id.run]
  repeat' split
  all_goals exact kept _

private theorem ready (s : State σ μ ε ρ τ lim) (b out act) (h : s.ready b out = .ok act)
    (other : Other act) : act.Every (Unchanged s.dialogs) := by
  simp only [State.ready,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h
       first
         | exact False.elim other
         | exact attend s b _
         | exact stepped _ _ _
         | exact installed _ _
         | exact typed s b
         | exact probe s
         | exact wake s b _ _
         | exact fun _ _ => wake s b _ _
         | exact failed _ _
         | exact kept _)


private theorem job (s : State σ μ ε ρ τ lim) (jobs : Jobs.State Unit μ ρ τ lim)
    (cmd : Jobs.Command Unit μ ε) (f : Jobs.State Unit μ ρ τ lim → State σ μ ε ρ τ lim)
    (same : ∀ j, (f j).dialogs = s.dialogs) (work) (h : jobs.issue cmd (fun j => .ok (f j)) = .ok work) :
    WorkEvery (Unchanged s.dialogs) work := by
  have good : ∀ j, Unchanged s.dialogs (.ok (f j)) := fun j => by rw [← same j]; exact kept _
  simp only [Jobs.State.issue,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h
       first
         | exact good _
         | exact fun _ => good _
         | exact ⟨fun _ => good _,fun x e => by cases e; exact good _⟩)

private theorem running (s : State σ μ ε ρ τ lim) (b out act) (h : s.running b out = .ok act)
    (other : Other act) : act.Every (Unchanged s.dialogs) := by
  simp only [State.running,bind,Except.bind,pure,Except.pure] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h
       first
         | trivial
         | exact False.elim other
         | exact kept _
         | exact fun _ => kept _
         | exact stepped _ _ _
         | (intro answer; cases answer <;> exact kept _)
         | (intro bytes
            dsimp only
            repeat' split
            all_goals first | exact kept _ | exact failed _ _))
    | (have issued := issue _ b _ _ h other; exact issued)
    | (rename_i w; cases h; exact job s s.jobs _ (fun j => {s with work := _,jobs := j}) (fun _ => rfl) _ w)
    | exact ready s b out act h other

private theorem planned {act : Turn σ μ ε ρ τ lim} (h : s.planned sample = .ok act)
    (other : Other act) : act.Every (Unchanged s.dialogs) := by
  unfold State.planned at h
  dsimp only at h
  split at h
  · cases h
    exact kept _
  · cases h
    intro bytes t
    simp only [State.geometry,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw]
    repeat' split
    all_goals first | exact kept _ | exact failed _ _ | exact installed _ _
  · exact running {s with now := max s.now sample} _ _ _ h other

theorem unrelated {act : Action μ ε ρ τ (Result (State σ μ ε ρ τ lim))} {mid}
    (plan : s.plan sample = .ok act) (leads : act.Leads mid) (noted : mid.Noted n)
    (other : Other act) : n.dialogs = s.dialogs := by
  have same : act.Every (Unchanged s.dialogs) := by
    rcases s.plan_cases sample plan with h | ⟨_,_,p,⟨_,rfl⟩ | ⟨_,rfl⟩⟩
    · exact planned h other
    · intro reply
      dsimp only
      split <;> exact kept _
    · have poll := planned p trivial
      exact poll
  have base := leads _ same mid rfl
  rcases noted with rfl | ⟨_,_,rfl⟩ | ⟨_,rfl⟩ <;> exact base

theorem initial {p : Program σ μ ε ρ} {cfg : Config μ lim} {mode services}
    (ok : start p cfg mode services = .ok s) : s.dialogs = Panels.State.empty lim := by
  simp only [start,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; rfl)

end Dialog

/-! ## What becomes of a record and of an answer of the pasteboard (docs/readers-mac.md, B-1, B-6) -/

/-- What an answer that ended the wait does to the rest of the loop: a pasted text becomes a message at the end
of the queue, if the queue has room. A text for a field waits for the editor. A refusal is counted if the user
pasted into a field, and has no other effect. The slot is the one that the answer left. -/
def State.settled (s : State σ μ ε ρ τ lim) (board : Pasteboard.State μ lim) (r : Commands.Receipt μ ε) :
    Pasteboard.Completion μ → Result (State σ μ ε ρ τ lim)
  | .pasted msg => State.enqueue {s with board} msg
  | .field ticket text => .ok {s with board,pasted := s.pasted ++ [(ticket,text)]}
  | .failed => if r.request.ticket?.isNone then .ok {s with board}
      else .ok {s with board,stats := s.stats.refuse [noText]}
  | .copied | .cancelled => .ok {s with board}

private theorem panel_op {p : Panels.State lim × Transfer.Packet} {clock : Transfer.Clock lim} {q : Panels.State lim}
    (ok : q.dispatch clock receipt = .ok p) : ∃ mode, p.2.op = .panel mode := by
  obtain ⟨token,d,req,_⟩ := Panels.State.dispatch_types (next := p.1) (p := p.2) ok
  have sent : ∃ x, Transfer.submit clock x receipt = .ok p.2 := by
    simp only [Panels.State.dispatch,bind,Except.bind,pure,Except.pure] at ok
    repeat' first | contradiction | split at ok
    all_goals cases ok; exact ⟨_,by assumption⟩
  obtain ⟨_,sent⟩ := sent
  cases (Transfer.submit_checked sent).2.2 with
  | read kind => rcases kind with ⟨_,e⟩ | ⟨_,e⟩ <;> rw [req] at e <;> cases e
  | write _ _ _ e => rw [req] at e; cases e
  | panel _ _ _ _ _ _ _ op => exact ⟨_,op⟩

/-- The continuation of a pasteboard call, by what the slot says to the answer. Nothing else is looked at. -/
theorem State.TransferTurn.answered {cap : UInt32} {resume : ByteArray → Result (State σ μ ε ρ τ lim)}
    (turn : s.TransferTurn sample b receipt tail) (h : s.plan sample = .ok (.transfer (.submit packet) cap resume))
    (plain : ∀ mode, packet.op ≠ .panel mode) :
    ∃ clock waiting, b.services.pasteboard = true ∧ b.transferClock (s.time sample) = .ok clock ∧
      s.pasteboard.dispatch clock receipt = .ok (waiting,packet) ∧ ∀ bytes, resume bytes =
        if bytes.size > cap.toNat then .error (.protocol "AppKit" "oversized transfer reply")
        else match waiting.receive bytes with
          | .error e => .error e
          | .ok (_,none) => .error (.protocol "AppKit" "missing pasteboard reply")
          | .ok (done,some result) => tail.settled done receipt result := by
  obtain ⟨_,_,_,_,board,_,time⟩ := turn.head
  rw [turn.selected] at h
  rw [← time,← board]
  simp only [dispatchTransfer,State.issue,State.refuse,call,bind,Except.bind,pure,Except.pure,
    throw,throwThe,MonadExceptOf.throw] at h
  repeat' first | contradiction | (cases h; done) | split at h
  all_goals cases h
  all_goals first
    | (obtain ⟨_,op⟩ := panel_op ‹tail.panels.dispatch _ receipt = _›
       exact absurd op (plain _))
    | (have sent := ‹tail.board.dispatch _ receipt = _›
       refine ⟨_,_,by simp_all,by assumption,sent,fun bytes => ?_⟩
       dsimp only
       split
       · rfl
       · cases got : Pasteboard.State.receive _ bytes with
         | error e => rfl
         | ok x =>
           obtain ⟨done,result⟩ := x
           cases result with
           | none => rfl
           | some result => cases result <;> simp_all [State.settled])

private theorem enqueue_room (s : State σ μ ε ρ τ lim) (msg : μ) :
    (s.replies.length < lim.eventQueue ∧ s.replies.length < Limits.default.eventQueue →
      s.enqueue msg = .ok {s with replies := s.replies ++ [msg]}) ∧
    (¬ (s.replies.length < lim.eventQueue ∧ s.replies.length < Limits.default.eventQueue) →
      ∃ e, s.enqueue msg = .error e) := by
  have fits : Transfer.check lim .eventQueue (s.replies.length + 1) = .ok () ↔
      s.replies.length < lim.eventQueue ∧ s.replies.length < Limits.default.eventQueue := Transfer.check_ok
  simp only [State.enqueue,bind,Except.bind,pure,Except.pure]
  refine ⟨fun room => by rw [fits.2 room],fun full => ?_⟩
  cases h : Transfer.check lim .eventQueue (s.replies.length + 1) with
  | error e => exact ⟨e,rfl⟩
  | ok _ => exact absurd (fits.1 h) full

/-- What `State.settled` does, seen from outside. Only a message for a full queue of replies is an error. -/
theorem State.settled_effect (s : State σ μ ε ρ τ lim) (board : Pasteboard.State μ lim)
    (r : Commands.Receipt μ ε) (result : Pasteboard.Completion μ) :
    (∀ n, s.settled board r result = .ok n → n.pasteboard = board ∧ n.session? = s.session? ∧
      n.transfers = s.transfers ∧
      n.queued = s.queued ++ (match result with | .pasted msg => [msg] | _ => []) ∧
      n.texts = s.texts ++ (match result with | .field ticket text => [(ticket,text)] | _ => []) ∧
      n.stats = match result,r.request.ticket? with | .failed,some _ => s.stats.refuse [noText] | _,_ => s.stats) ∧
    ((∃ e, s.settled board r result = .error e) ↔ (∃ msg, result = .pasted msg) ∧
      ¬ (s.queued.length < lim.eventQueue ∧ s.queued.length < Limits.default.eventQueue)) := by
  have fine : ∀ n : State σ μ ε ρ τ lim, (∃ e, (Except.ok n : Result (State σ μ ε ρ τ lim)) = .error e) ↔ False :=
    fun _ => ⟨fun ⟨_,e⟩ => by contradiction,False.elim⟩
  cases result with
  | pasted msg =>
    obtain ⟨room,full⟩ := enqueue_room {s with board} msg
    by_cases k : s.replies.length < lim.eventQueue ∧ s.replies.length < Limits.default.eventQueue
    · rw [State.settled,room k,fine]
      refine ⟨fun n e => ?_,iff_of_false id (fun h => h.2 k)⟩
      cases e
      exact ⟨rfl,rfl,rfl,rfl,(List.append_nil _).symm,rfl⟩
    · obtain ⟨e,bad⟩ := full k
      rw [State.settled,bad]
      exact ⟨fun _ h => by contradiction,iff_of_true ⟨e,rfl⟩ ⟨⟨msg,rfl⟩,k⟩⟩
  | failed =>
    rw [State.settled]
    cases t : r.request.ticket? <;> simp only [Option.isNone_none,Option.isNone_some,↓reduceIte,Bool.false_eq_true]
    all_goals
      rw [fine]
      refine ⟨fun n e => ?_,iff_of_false id (fun h => by obtain ⟨⟨_,h⟩,_⟩ := h; contradiction)⟩
      cases e
      exact ⟨rfl,rfl,rfl,(List.append_nil _).symm,(List.append_nil _).symm,rfl⟩
  | _ =>
    rw [State.settled,fine]
    refine ⟨fun n e => ?_,iff_of_false id (fun h => by obtain ⟨⟨_,h⟩,_⟩ := h; contradiction)⟩
    cases e
    first
    | exact ⟨rfl,rfl,rfl,(List.append_nil _).symm,(List.append_nil _).symm,rfl⟩
    | exact ⟨rfl,rfl,rfl,(List.append_nil _).symm,rfl,rfl⟩

/-- An open window with the pasteboard service makes the call for every command that the slot takes. -/
theorem State.TransferTurn.asks {clock : Transfer.Clock lim} {waiting : Pasteboard.State μ lim}
    (turn : s.TransferTurn sample b receipt tail) (on : b.services.pasteboard = true)
    (open_ : (b.runtime.closed || b.runtime.closing) = false)
    (read : b.transferClock (s.time sample) = .ok clock)
    (alive : ∀ token op, receipt.request = .privileged token op → (clock.ledger.deadline? lim token).isSome = true)
    (sent : s.pasteboard.dispatch clock receipt = .ok (waiting,packet)) :
    ∃ resume, s.plan sample =
      .ok (.transfer (.submit packet) ((Service.TransferCall.submit packet).budget lim) resume) := by
  obtain ⟨_,_,_,_,board,_,time⟩ := turn.head
  rw [← time] at read
  rw [← board] at sent
  replace sent : tail.board.dispatch clock receipt = .ok (waiting,packet) := sent
  rw [turn.selected]
  simp only [dispatchTransfer,State.issue,open_,read,on,Bool.false_eq_true,↓reduceIte,bind,Except.bind]
  have submit := (Pasteboard.State.dispatch_submit sent).1
  split
  next token d req =>
    simp [Pasteboard.State.dispatch,Clipboard.accepted,req,bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at sent
    repeat' split at sent
    all_goals contradiction
  next token text req =>
    have alive := alive token _ req
    simp only [req,sent,Option.isNone_eq_false_iff.2 alive,Bool.false_eq_true,↓reduceIte,call,pure,Except.pure]
    exact ⟨_,rfl⟩
  next req =>
    simp only [req,sent,call,pure,Except.pure]
    exact ⟨_,rfl⟩
  next req =>
    simp only [req,sent,call,pure,Except.pure]
    exact ⟨_,rfl⟩
  next dialog copy paste field =>
    cases (Transfer.submit_checked submit).2.2 with
    | read kind =>
      rcases kind with ⟨_,e⟩ | ⟨_,e⟩
      · exact (paste _ e).elim
      · exact (field _ e).elim
    | write _ _ _ e => exact (copy _ _ e).elim
    | panel token d _ e => exact (dialog _ _ e).elim

/-- The record that was read and that the window did not get yet. -/
def State.staging (s : State σ μ ε ρ τ lim) : Option ByteArray :=
  match s.staged with
  | some (.display record) => some record
  | _ => none

/-- Nothing comes before the record that was read: the window is open, its frame, settings and services are done,
no transfer or application work waits, no text for a field, and its time is not over. -/
def State.listens (s : State σ μ ε ρ τ lim) (sample : Instant) (b : Backend.State σ μ ε ρ lim)
    (out : Output μ ε) : Prop :=
  s.transferReady sample b out ∧ s.work = [] ∧
    (b.runtime.closed || b.runtime.closing || out.exit.isSome) = false ∧ out.more = false ∧
    s.expired (s.time sample) = false ∧ s.texts = []

private theorem install_ok (s t : State σ μ ε ρ τ lim) (x) (wanted : s.wanted = t.wanted) (asks : s.asks = t.asks) :
    (s.install x).isOk = (t.install x).isOk := by
  simp only [State.install,wanted,asks,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw]
  repeat' split
  all_goals first | rfl | simp_all

private theorem step_ok (s t : State σ μ ε ρ τ lim) (b) (input) (wanted : s.wanted = t.wanted)
    (asks : s.asks = t.asks) : (s.step b input).isOk = (t.step b input).isOk := by
  simp only [State.step,bind,Except.bind]
  cases Backend.step b input with
  | error e => rfl
  | ok r => exact install_ok _ _ _ wanted asks

private theorem wake_record (s : State σ μ ε ρ τ lim) (b : Backend.State σ μ ε ρ lim) (record : ByteArray)
    (t : Instant) (live : ¬ s.stopAt.any (· ≤ max s.now t) = true) (text : Ime.isText record = false) :
    let right := record.size ≤ Service.inputLimit lim b.services.accessibility ∧
      (record.size = 128 ∨ (b.services.accessibility = true ∧ Service.isAction record = true))
    (¬ right → s.wake b (some record) t = .error (.protocol "AppKit" "wrong native event length")) ∧
    (right → (record.size = 128 → Files.notice? lim record = .ok none) →
      (∀ n, s.wake b (some record) t = .ok n → n.staged = some (.display record)) ∧
      (s.wake b (some record) t).isOk = (s.wake b none t).isOk) := by
  intro right
  have gate : (record.size > Service.inputLimit lim b.services.accessibility ||
      (record.size != 128 && !(b.services.accessibility && Service.isAction record))) = !decide right := by
    simp only [right]
    generalize Service.inputLimit lim b.services.accessibility = most
    by_cases one : record.size = 128 <;> by_cases two : record.size ≤ most <;>
      cases b.services.accessibility <;> cases Service.isAction record <;> simp_all <;> omega
  refine ⟨fun wrong => ?_,fun fits plain => ?_⟩
  · simp only [State.wake,live,text,gate,decide_eq_false wrong,bind,Except.bind,↓reduceIte,Bool.false_eq_true,
      Bool.not_false,throw,throwThe,MonadExceptOf.throw]
  · have kept : ∃ x : State σ μ ε ρ τ lim, s.wake b (some record) t = x.step b (.clock (max s.now t)) ∧
        x.staged = some (.display record) ∧ x.wanted = s.wanted ∧ x.asks = s.asks := by
      have heard : ∀ x : State σ μ ε ρ τ lim, (x.hear record).wanted = x.wanted ∧ (x.hear record).asks = x.asks := by
        intro x
        unfold State.hear
        split <;> exact ⟨rfl,rfl⟩
      by_cases size : record.size = 128
      · have quiet : ∀ x : State σ μ ε ρ τ lim, x.note record = none := fun x => by
          simp only [State.note,plain size]
        simp only [State.wake,live,text,gate,decide_eq_true fits,↓reduceIte,Bool.false_eq_true,Bool.not_true]
        simp only [size,quiet,↓reduceIte]
        exact ⟨_,rfl,rfl,(heard _).1,(heard _).2⟩
      · simp only [State.wake,live,text,gate,decide_eq_true fits,size,↓reduceIte,Bool.false_eq_true,Bool.not_true]
        exact ⟨_,rfl,rfl,(heard _).1,(heard _).2⟩
    have idle : ∃ x : State σ μ ε ρ τ lim, s.wake b none t = x.step b (.clock (max s.now t)) ∧
        x.wanted = s.wanted ∧ x.asks = s.asks := by
      simp only [State.wake,live,↓reduceIte,Bool.false_eq_true]
      split <;> exact ⟨_,rfl,rfl,rfl⟩
    obtain ⟨x,run,staged,wanted,asks⟩ := kept
    obtain ⟨y,rest,wanted',asks'⟩ := idle
    rw [run,rest]
    refine ⟨fun n ok => ?_,step_ok _ _ _ _ (wanted.trans wanted'.symm) (asks.trans asks'.symm)⟩
    simp only [State.step,bind,Except.bind] at ok
    split at ok
    · contradiction
    · exact (install_staged _ _ _ ok).trans staged

/-- A record that a wait brings. If it has a wrong length, that is the error of the turn. Otherwise it is kept for
the window as it is, and the turn goes on exactly if it had gone on without a record. A record of another
length than 128 bytes is right only for a window with assistive technology, with the tag of an action and
within the limit. -/
theorem State.plan_record (s : State σ μ ε ρ τ lim) (t sample : Instant) (ms : UInt32)
    (resume : Option ByteArray → Instant → Result (State σ μ ε ρ τ lim)) (record : ByteArray)
    (h : s.plan t = .ok (.poll ms resume)) (running : s.program = some b)
    (live : s.expired (max (s.time t) sample) = false) (text : Ime.isText record = false) :
    let right := record.size ≤ Service.inputLimit lim b.services.accessibility ∧
      (record.size = 128 ∨ (b.services.accessibility = true ∧ Service.isAction record = true))
    (¬ right → resume (some record) sample = .error (.protocol "AppKit" "wrong native event length")) ∧
    (right → (record.size = 128 → Files.notice? lim record = .ok none) →
      (∀ n, resume (some record) sample = .ok n → n.staging = some record) ∧
      (resume (some record) sample).isOk = (resume none sample).isOk) := by
  obtain ⟨_,h⟩ := s.plan_poll t h
  unfold State.planned at h
  dsimp only at h
  split at h
  next e => cases h
  next e => simp [State.program,e] at running
  next b' out e =>
    have same : b' = b := by simpa [State.program,e] using running
    subst same
    obtain ⟨_,_,_,_,rfl,_⟩ := (State.running_waits _ _ _ _ h).1 _ resume rfl
    obtain ⟨wrong,right⟩ := wake_record {s with now := max s.now t} b' record sample
      (fun over => absurd (live.symm.trans over) (by decide)) text
    refine ⟨wrong,fun fits plain => ⟨fun n ok => ?_,(right fits plain).2⟩⟩
    simp only [State.staging,(right fits plain).1 n ok]

/-- The turn that gives the record to the window. An error of the window is the error of the turn, so nothing is
kept. If the turn goes on, the window took the record in this one step, and its refusals are counted. -/
theorem State.listens.delivers {out : Output μ ε} {record : ByteArray} (ready : s.listens sample b out)
    (staged : s.staging = some record) :
    ∃ next, s.plan sample = .ok (.advance next) ∧
      ∃ receiver, (receiver = b ∨
          ((s.merged = true ∨ b.late (.display record) = true) ∧ receiver = b.interrupted)) ∧
        (∀ e, Backend.step receiver (.display record) = .error e → next = .error e) ∧
        ∀ n, next = .ok n → ∃ r, Backend.step receiver (.display record) = .ok r ∧ n.session? = some r ∧
          n.staging = none ∧ s.stats.refused + r.1.refused.length ≤ n.stats.refused := by
  obtain ⟨⟨phase,verify,frame,settings,bounds,time,screen,ime,pointer,requests,ax⟩,work,ends,more,live,texts⟩ := ready
  have running : s.phase = .running (b,out) := by
    unfold State.session? at phase
    split at phase <;> try contradiction
    cases phase
    assumption
  have has : s.staged = some (.display record) := by
    unfold State.staging at staged
    split at staged <;> cases staged
    assumption
  have ends' := ends
  simp only [Bool.or_eq_false_iff] at ends'
  obtain ⟨⟨closed,closing⟩,exit_⟩ := ends'
  have exit_ : out.exit = none := by cases h : out.exit <;> simp_all
  have clear : s.screen.due = none := by simpa [ends] using screen
  have free : s.pointer.due = none := by simpa [ends] using pointer
  let turn := State.step {s with
    now := s.time sample,staged := none,merged := false,told := reported (μ := μ) (ρ := ρ) (.display record)}
    (s.receiver b (.display record)) (.display record)
  have planned : s.planned sample = .ok (.advance turn) := by
    unfold State.time at time
    unfold State.unbounded at bounds
    unfold State.expired State.time at live
    unfold turn State.time
    simp only [State.planned,running,State.running,verify,frame,settings,ne_eq,not_true_eq_false,
      State.unbounded,bounds,time,clear,free,ime,requests,ax,work,closed,closing,exit_,more,State.ready,has,
      show s.pasted = [] from texts,Bool.false_eq_true,↓reduceIte,Bool.or_self,Option.isSome_none]
    split
    · next over => exact absurd over (Bool.not_eq_true _ ▸ live)
    · rfl
  refine ⟨turn,s.plan_same sample planned rfl,s.receiver b (.display record),?_,fun e bad => ?_,fun n ok => ?_⟩
  · unfold State.receiver
    split
    · next h => exact .inr ⟨(Bool.or_eq_true_iff.1 h).imp_left fun h => (Bool.and_eq_true_iff.1 h).1,rfl⟩
    · exact .inl rfl
  · simp only [turn,State.step,bad,bind,Except.bind]
  · simp only [turn,State.step,bind,Except.bind] at ok
    split at ok
    · contradiction
    next r took =>
      refine ⟨r,took,(State.install_transfers (b := r.1) (out := r.2) ok).1,?_,?_⟩
      · simp only [State.staging,install_staged _ _ _ ok]
      · simp only [State.install,bind,Except.bind,pure,Except.pure] at ok
        repeat' split at ok
        all_goals first
          | contradiction
          | (cases ok
             simp only [Stats.refuse]
             omega)

/-! ## The clock reading before input, and merged input (Plan.md §4.6 H-8) -/

/-- The time of the loop. -/
def State.instant (s : State σ μ ε ρ τ lim) : Instant := s.now

/-- No clock reading waits in the loop. It goes to the backend at once. -/
def State.Prompt (s : State σ μ ε ρ τ lim) : Prop := ∀ now, s.staged ≠ some (.clock now)

/-- The record that waits stays, and it does not lose the note that it stands for several. -/
def State.Holds (s n : State σ μ ε ρ τ lim) : Prop :=
  n.staging = s.staging ∧ (s.merged = true → n.merged = true)

/-- What one turn of the loop does to the backend, to the time and to the record that waits. -/
inductive Timing (s n : State σ μ ε ρ τ lim) : Prop where
  /-- No call. -/
  | still : n.session? = s.session? → n.launching = s.launching → s.Holds n → Timing s n
  /-- The first record opens the runtime. It has the geometry. -/
  | launch {bytes session} : s.session? = none → s.launching bytes n.instant = .ok session →
      n.session? = some session → n.staging = s.staging → Timing s n
  /-- A call that gives the backend neither the time nor a record. -/
  | other {b o session} (call : Backend.Call μ ρ) : s.session? = some (b,o) → call.perform b = .ok session →
      n.session? = some session → (∀ now, call ≠ .step (.clock now)) →
      (∀ record, call ≠ .step (.display record)) → (∀ raw, call ≠ .give raw) → s.Holds n → Timing s n
  /-- The answer of a task or an effect that waited in the place of a record. -/
  | reply {b o session} (input : HostInput μ ρ) : s.session? = some (b,o) → s.staging = none →
      Backend.step (if s.merged then b.interrupted else b) input = .ok session → n.session? = some session →
      (∀ now, input ≠ .clock now) → (∀ record, input ≠ .display record) → n.staging = none → Timing s n
  /-- The time of `Config.stopAfter` is over. The window closes, and a record that waited is dropped. -/
  | close {b o session} : s.session? = some (b,o) →
      Backend.step b (.native (.window .closed)) = .ok session → n.session? = some session →
      n.staging = none → Timing s n
  /-- The backend gets the time of the loop. No record waited. -/
  | clock {b o session} : s.session? = some (b,o) → s.staging = none →
      Backend.step b (.clock n.instant) = .ok session → n.session? = some session → Timing s n
  /-- The backend gets the record that waited. If it stands for several, or if it is a press that was made too
  early, the rest on a secure action starts anew before it. A report about full screen never does. -/
  | display {b o record session} : s.session? = some (b,o) → s.staging = some record →
      Backend.step (if (s.merged && (Service.fullScreen? record).isNone) || b.late (.display record) then
        b.interrupted else b) (.display record) = .ok session →
      n.session? = some session → n.staging = none → Timing s n

namespace Clocked

variable {s n : State σ μ ε ρ τ lim} {t : Instant} {b : Backend.State σ μ ε ρ lim} {o : Output μ ε}

private def Timed (s : State σ μ ε ρ τ lim) (r : Result (State σ μ ε ρ τ lim)) : Prop :=
  s.Prompt → ∀ n, r = .ok n → n.Prompt ∧ s.now ≤ n.now ∧ Timing s n

private theorem failed (s : State σ μ ε ρ τ lim) (e : Error) : Timed s (.error e) :=
  fun _ _ h => by cases h

/-- A turn that leaves the installed state and what waits. -/
private theorem still (session : n.session? = s.session?) (launch : n.launch = s.launch)
    (staged : n.staged = s.staged) (merged : n.merged = s.merged) (later : s.now ≤ n.now) : Timed s (.ok n) := by
  intro prompt x eq
  cases eq
  exact ⟨by unfold State.Prompt; rw [staged]; exact prompt,later,
    .still session launch ⟨by unfold State.staging; rw [staged],fun h => merged.trans h⟩⟩

private theorem installs {base : State σ μ ε ρ τ lim} {session : Session σ μ ε ρ lim}
    (ok : base.install session = .ok n) :
    n.session? = some session ∧ n.staged = base.staged ∧ n.now = base.now ∧ n.merged = base.merged := by
  simp only [State.install,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; exact ⟨rfl,rfl,rfl,rfl⟩)

private theorem phased (phase : s.phase = .running (b,o)) : s.session? = some (b,o) := by
  simp [State.session?,phase]

/-- Any call that is no reading and no record. -/
private theorem budget (base : State σ μ ε ρ τ lim) (phase : s.phase = .running (b,o))
    (later : s.now ≤ base.now) (staged : base.staged = s.staged) (merged : base.merged = s.merged)
    (call : Backend.Call μ ρ) {session : Session σ μ ε ρ lim} (ok : call.perform b = .ok session)
    (time : ∀ now, call ≠ .step (.clock now)) (record : ∀ bytes, call ≠ .step (.display bytes))
    (direct : ∀ raw, call ≠ .give raw := by intro _ no; cases no) :
    Timed s (base.install session) := by
  intro prompt n installed
  obtain ⟨found,same,now,note⟩ := installs installed
  refine ⟨by unfold State.Prompt; rw [same,staged]; exact prompt,by rw [now]; exact later,
    .other call (phased phase) ok found time record direct ⟨?_,fun h => (note.trans merged).trans h⟩⟩
  unfold State.staging
  rw [same,staged]

private theorem step (base : State σ μ ε ρ τ lim) (phase : s.phase = .running (b,o))
    (later : s.now ≤ base.now) (staged : base.staged = s.staged) (merged : base.merged = s.merged)
    (input : HostInput μ ρ) (time : ∀ now, input ≠ .clock now) (record : ∀ bytes, input ≠ .display bytes) :
    Timed s (base.step b input) := by
  simp only [State.step,bind,Except.bind]
  split
  · exact failed _ _
  rename_i ok
  refine budget _ phase ?_ ?_ ?_ (.step input) ok (fun now eq => time now (Backend.Call.step.inj eq))
    fun bytes eq => record bytes (Backend.Call.step.inj eq)
  · exact later
  · exact staged
  · exact merged

private theorem close (base : State σ μ ε ρ τ lim) (phase : s.phase = .running (b,o))
    (later : s.now ≤ base.now) (staged : base.staged = none) :
    Timed s (base.step b (.native (.window .closed))) := by
  simp only [State.step,bind,Except.bind]
  split
  · exact failed _ _
  rename_i ok
  intro prompt n installed
  obtain ⟨found,same,now,_⟩ := installs installed
  exact ⟨by unfold State.Prompt; rw [same,staged]; exact fun _ no => (by cases no),by rw [now]; exact later,
    .close (phased phase) ok found (by unfold State.staging; rw [same,staged])⟩

private theorem free (h : s.staged = none) : s.staging = none := by unfold State.staging; rw [h]

/-- The clock reading. Whatever the loop stages with it is no other reading. -/
private theorem clock (base : State σ μ ε ρ τ lim) (phase : s.phase = .running (b,o)) {time : Instant}
    (now : base.now = time) (later : s.now ≤ time) (none_ : s.staged = none) (staged : s.Prompt → base.Prompt) :
    Timed s (base.step b (.clock time)) := by
  subst now
  simp only [State.step,bind,Except.bind]
  split
  · exact failed _ _
  rename_i ok
  intro prompt n installed
  obtain ⟨found,same,now,_⟩ := installs installed
  refine ⟨by unfold State.Prompt; rw [same]; exact staged prompt,by rw [now]; exact later,
    .clock (phased phase) (free none_) (by unfold State.instant; rw [now]; exact ok) found⟩

/-- The input that waited. -/
private theorem waited (base : State σ μ ε ρ τ lim) (phase : s.phase = .running (b,o))
    (later : s.now ≤ base.now) (none_ : base.staged = none) {input : HostInput μ ρ} (was : s.staged = some input) : Timed s (base.step (s.receiver b input) input) := by
  simp only [State.step,bind,Except.bind]
  split
  · exact failed _ _
  rename_i ok
  intro prompt n installed
  obtain ⟨found,same,now,_⟩ := installs installed
  have empty : n.staging = none := free (same.trans none_)
  refine ⟨by unfold State.Prompt; rw [same,none_]; exact fun _ no => (by cases no),by rw [now]; exact later,?_⟩
  by_cases record : ∃ bytes, input = .display bytes
  · obtain ⟨bytes,rfl⟩ := record
    exact .display (phased phase) (by unfold State.staging; rw [was]) ok found empty
  have plain : reported input = none := by
    unfold reported
    split
    · exact (record ⟨_,rfl⟩).elim
    · rfl
  refine .reply input (phased phase) ?_ ?_ found (fun now eq => prompt now (eq ▸ was))
    (fun bytes eq => record ⟨bytes,eq⟩) empty
  · unfold State.staging
    rw [was]
    split
    · rename_i eq; exact (record ⟨_,Option.some.inj eq⟩).elim
    · rfl
  · unfold State.receiver at ok
    have calm : b.late input = false := b.late_plain fun bytes eq => record ⟨bytes,eq⟩
    simpa only [plain,calm,Option.isNone_none,Bool.and_true,Bool.or_false] using ok

private theorem replies (r : Jobs.Reply Unit μ ρ) (now : Instant) : r.single ≠ .clock now := by
  cases r with
  | task => exact fun no => by cases no
  | effect _ _ r => cases r <;> exact fun no => by cases no

private theorem noted {record : ByteArray} (h : s.note record = some n) : n.staged = s.staged ∧ n.now = s.now := by
  unfold State.note at h
  split at h <;> cases h <;> exact ⟨rfl,rfl⟩

private theorem heard (s : State σ μ ε ρ τ lim) (record : ByteArray) : (s.hear record).now = s.now := by
  unfold State.hear
  split <;> rfl

private theorem wake (base : State σ μ ε ρ τ lim) (phase : s.phase = .running (b,o))
    (sample : Instant) (later : s.now ≤ max base.now sample) (none_ : s.staged = none)
    (staged : base.staged = none) (bytes) : Timed s (base.wake b bytes sample) := by
  have prompt {x : State σ μ ε ρ τ lim} (h : x.staged = none) : s.Prompt → x.Prompt := fun _ _ no => by
    rw [h] at no; cases no
  simp only [State.wake,bind,Except.bind,throw,throwThe,MonadExceptOf.throw]
  repeat' split
  all_goals first
    | exact failed _ _
    | exact close _ phase later staged
    | (rename_i note
       have same := noted note
       exact clock _ phase same.2 later none_ (prompt (same.1.trans staged)))
    | exact clock _ phase rfl later none_ (prompt staged)
    | exact clock _ phase (heard _ _) later none_ fun _ _ no => (by cases no)
    | exact clock _ phase rfl later none_ fun _ _ no => replies _ _ (Option.some.inj no)

private theorem geometry (d) (phase : s.phase = .geometry d) (bytes sample) :
    Timed s (State.geometry {s with now := max s.now t} d bytes sample) := by
  have later : s.now ≤ max (max s.now t) sample := Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_left ..)
  simp only [State.geometry,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw]
  repeat' split
  all_goals first
    | exact failed _ _
    | exact still rfl rfl rfl rfl later
    | (rename_i h
       intro prompt next ok
       obtain ⟨found,same,now,_⟩ := installs ok
       exact ⟨by unfold State.Prompt; rw [same]; exact prompt,by rw [now]; exact later,
         .launch (by simp [State.session?,phase]) (by unfold State.instant; rw [now]; exact h) found
           (by unfold State.staging; rw [same])⟩)

private theorem dropped (phase : s.phase = .running (b,o)) (serial place bytes) :
    Timed s (State.dropped {s with now := max s.now t} b serial place bytes) := by
  simp only [State.dropped,bind,Except.bind]
  repeat' split
  all_goals first
    | exact failed _ _
    | exact still rfl rfl rfl rfl (Nat.le_max_left ..)
    | (rename_i ok
       refine budget _ phase ?_ ?_ ?_ (.deliver _) ok ?_ ?_
       · exact Nat.le_max_left ..
       · rfl
       · rfl
       · exact fun _ no => (by cases no)
       · exact fun _ no => (by cases no))

private theorem opened (s : State σ μ ε ρ τ lim) (b : Backend.State σ μ ε ρ lim) (serial reply) :
    Timed s (.ok (State.opened {s with now := max s.now t} b serial reply)) := by
  simp only [State.opened]
  repeat' split
  all_goals exact still rfl rfl rfl rfl (Nat.le_max_left ..)

private theorem answered (s : State σ μ ε ρ τ lim) (answer) :
    Timed s (.ok (State.answered {s with now := max s.now t} answer)) := by
  cases answer <;> exact still rfl rfl rfl rfl (Nat.le_max_left ..)

private theorem typed (phase : s.phase = .running (b,o)) :
    Timed s (State.typed {s with now := max s.now t} b) := by
  simp only [State.typed,bind,Except.bind]
  repeat' split
  all_goals first
    | exact failed _ _
    | exact still rfl rfl rfl rfl (Nat.le_max_left ..)
    | (rename_i ok
       refine budget _ phase ?_ ?_ ?_ (.write _) ok ?_ ?_
       · exact Nat.le_max_left ..
       · rfl
       · rfl
       · exact fun _ no => (by cases no)
       · exact fun _ no => (by cases no))

/-- A turn that only takes over an answer of a service, for a state that differs in nothing named here. -/
private structure Alike (s x : State σ μ ε ρ τ lim) : Prop where
  phase : x.phase = s.phase
  launch : x.launch = s.launch
  staged : x.staged = s.staged
  merged : x.merged = s.merged
  later : s.now ≤ x.now

private theorem Alike.timed (h : Alike s n) : Timed s (.ok n) :=
  still (by unfold State.session?; rw [h.phase]) h.launch h.staged h.merged h.later

private theorem enqueue {x : State σ μ ε ρ τ lim} (h : Alike s x) (msg) : Timed s (x.enqueue msg) := by
  simp only [State.enqueue,bind,Except.bind,pure,Except.pure]
  split
  · exact failed _ _
  · exact Alike.timed ⟨h.1,h.2,h.3,h.4,h.5⟩

private theorem panelResult {x : State σ μ ε ρ τ lim} (h : Alike s x) (notify bytes) :
    Timed s (x.panelResult notify bytes) := by
  simp only [State.panelResult,bind,Except.bind,pure,Except.pure]
  repeat' split
  all_goals first
    | exact failed _ _
    | exact h.timed
    | (refine enqueue ?_ _
       exact ⟨h.1,h.2,h.3,h.4,h.5⟩)

private theorem called {request} {resume : ByteArray → Result (State σ μ ε ρ τ lim)}
    (h : ∀ bytes, Timed s (resume bytes)) :
    (call request resume : Turn σ μ ε ρ τ lim).Every (Timed s) := by
  intro bytes
  dsimp only
  split
  · exact failed _ _
  · exact h bytes

private theorem issue {x : State σ μ ε ρ τ lim} (h : Alike s x) (r : Commands.Receipt μ ε)
    {act : Turn σ μ ε ρ τ lim} (ok : x.issue b r = .ok act) : act.Every (Timed s) := by
  simp only [State.issue,State.refuse,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok
       first
         | exact h.timed
         | (refine Alike.timed ?_
            exact ⟨h.1,h.2,h.3,h.4,h.5⟩)
         | exact enqueue h _
         | (refine called fun _ => panelResult ?_ _ _
            exact ⟨h.1,h.2,h.3,h.4,h.5⟩)
         | (refine called fun bytes => ?_
            repeat' split
            all_goals first
              | exact failed _ _
              | (refine enqueue ?_ _
                 exact ⟨h.1,h.2,h.3,h.4,h.5⟩)
              | (refine Alike.timed ?_
                 exact ⟨h.1,h.2,h.3,h.4,h.5⟩)))

private theorem job {cmd : Jobs.Command Unit μ ε} {rest} {work : Jobs.Work Unit μ ε ρ τ (Result (State σ μ ε ρ τ lim))}
    (ok : s.jobs.issue cmd (fun j => .ok {s with now := max s.now t,work := rest,jobs := j}) =
      .ok work) : (Action.job work : Turn σ μ ε ρ τ lim).Every (Timed s) := by
  have good (j : Jobs.State Unit μ ρ τ lim) :
      Timed s (.ok {s with now := max s.now t,work := rest,jobs := j}) :=
    still rfl rfl rfl rfl (Nat.le_max_left ..)
  simp only [Jobs.State.issue,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok
       first
         | exact good _
         | exact fun _ => good _
         | exact ⟨fun _ => good _, fun x e => by cases e; exact good _⟩)

private theorem empty {x : Option (HostInput μ ρ)} (h : ∀ i, x = some i → False) : x = none := by
  cases x with
  | none => rfl
  | some i => exact (h i rfl).elim

private theorem probe (s : State σ μ ε ρ τ lim) (t : Instant) :
    (Action.job (s.jobs.probe (ε := ε) fun j => (.ok {s with now := max s.now t,jobs := j,probed := true} :
      Result (State σ μ ε ρ τ lim))) : Turn σ μ ε ρ τ lim).Every (Timed s) := by
  intro r
  dsimp only [Id.run]
  repeat' split
  all_goals exact still rfl rfl rfl rfl (Nat.le_max_left ..)

private theorem attend (phase : s.phase = .running (b,o)) (n : Files.Notice) :
    (State.attend {s with now := max s.now t} b n).Every (Timed s) := by
  have later : s.now ≤ max s.now t := Nat.le_max_left ..
  cases n <;> simp only [State.attend]
  · split
    · exact still rfl rfl rfl rfl later
    · exact fun _ => dropped (t := t) phase _ _ _
  · split
    · exact still rfl rfl rfl rfl later
    · exact fun _ => opened (t := t) s b _ _
  all_goals
    intro told
    cases told <;> exact still rfl rfl rfl rfl later

private theorem ready (phase : s.phase = .running (b,o)) {act : Turn σ μ ε ρ τ lim}
    (h : State.ready {s with now := max s.now t} b o = .ok act) : act.Every (Timed s) := by
  have later : s.now ≤ max s.now t := Nat.le_max_left ..
  simp only [State.ready,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h
       first
         | exact close _ phase later rfl
         | exact still rfl rfl rfl rfl later
         | exact failed _ _
         | (rename_i ok
            refine budget _ phase ?_ ?_ ?_ (.paste _ _) ok ?_ ?_
            · exact later
            · rfl
            · rfl
            · exact fun _ no => (by cases no)
            · exact fun _ no => (by cases no))
         | (rename_i was; exact waited _ phase later rfl was)
         | exact typed (t := t) phase
         | exact attend (t := t) phase _
         | (refine clock _ phase ?_ ?_ (empty ?_) ?_
            · rfl
            · exact later
            · assumption
            · exact id)
         | (rename_i ok
            refine budget _ phase ?_ ?_ ?_ (.deliver _) ok ?_ ?_
            · exact later
            · rfl
            · rfl
            · exact fun _ no => (by cases no)
            · exact fun _ no => (by cases no))
         | (refine called fun _ => panelResult ?_ _ _
            exact ⟨rfl,rfl,rfl,rfl,later⟩)
         | exact probe s t
         | (have none_ : s.staged = none := empty (by assumption)
            refine wake _ phase _ ?_ none_ ?_ _
            · exact Nat.le_trans later (Nat.le_max_left ..)
            · exact none_)
         | (have none_ : s.staged = none := empty (by assumption)
            refine fun _ _ => wake _ phase _ ?_ none_ ?_ _
            · exact Nat.le_trans later (Nat.le_max_left ..)
            · exact none_))

private theorem running (phase : s.phase = .running (b,o)) {act : Turn σ μ ε ρ τ lim}
    (h : State.running {s with now := max s.now t} b o = .ok act) : act.Every (Timed s) := by
  have later : s.now ≤ max s.now t := Nat.le_max_left ..
  simp only [State.running,bind,Except.bind,pure,Except.pure] at h
  repeat' split at h
  all_goals first
    | contradiction
    | exact ready (t := t) phase h
    | (refine issue ?_ _ h
       exact ⟨rfl,rfl,rfl,rfl,later⟩)
    | (rename_i ran; cases h; exact job (t := t) ran)
    | (cases h
       first
         | trivial
         | exact still rfl rfl rfl rfl later
         | exact fun _ => still rfl rfl rfl rfl (Nat.le_trans later (Nat.le_max_left ..))
         | exact fun _ => still rfl rfl rfl rfl later
         | exact fun _ => answered (t := t) s _
         | (intro bytes
            dsimp only
            repeat' split
            all_goals first | exact failed _ _ | exact still rfl rfl rfl rfl later)
         | exact called fun _ => still rfl rfl rfl rfl later
         | (refine step _ phase ?_ ?_ ?_ _ ?_ ?_
            · exact later
            · rfl
            · rfl
            · exact fun _ no => (by cases no)
            · exact fun _ no => (by cases no)))

private theorem planned (s : State σ μ ε ρ τ lim) (t : Instant) (act : Turn σ μ ε ρ τ lim)
    (h : s.planned t = .ok act) : act.Every (Timed s) := by
  unfold State.planned at h
  dsimp only at h
  split at h
  next e =>
    cases h
    exact still (by simp [State.session?,e]) rfl rfl rfl (Nat.le_max_left ..)
  next d e =>
    cases h
    exact fun _ _ => geometry (t := t) d e _ _
  next b out e => exact running (t := t) e h

/-- Every way in which a planned action can go on. The backend gets a record only after a clock reading that
was made when the record came. The time of the loop does not go back. -/
theorem plan (s : State σ μ ε ρ τ lim) (t : Instant)
    (act : Action μ ε ρ τ (Result (State σ μ ε ρ τ lim))) (h : s.plan t = .ok act) (prompt : s.Prompt) :
    act.Every fun result => ∀ n, result = .ok n → n.Prompt ∧ s.instant ≤ n.instant ∧ Timing s n := by
  suffices act.Every (Timed s) from Action.Every.imp (fun r x => x prompt) this
  rcases s.plan_cases t h with h | ⟨_,_,p,⟨_,rfl⟩ | ⟨_,rfl⟩⟩
  · exact planned s t act h
  · intro reply
    dsimp only
    split <;> exact still rfl rfl rfl rfl (Nat.le_refl _)
  · have follows := planned s t _ p
    exact follows

/-- What a turn notes at its end changes none of this. -/
private theorem noting {m : State σ μ ε ρ τ lim} (h : Timing s m) (session : n.session? = m.session?)
    (launch : n.launching = m.launching) (time : n.instant = m.instant) (staging : n.staging = m.staging)
    (merged : m.merged = true → n.merged = true) : Timing s n := by
  have holds (k : s.Holds m) : s.Holds n := ⟨staging.trans k.1,fun h => merged (k.2 h)⟩
  cases h with
  | still a b c => exact .still (session.trans a) (launch.trans b) (holds c)
  | launch a b c d => exact .launch a (by rw [time]; exact b) (session.trans c) (staging.trans d)
  | other call a b c d e g f => exact .other call a b (session.trans c) d e g (holds f)
  | reply input a b c d e f g => exact .reply input a b c (session.trans d) e f (staging.trans g)
  | close a b c d => exact .close a b (session.trans c) (staging.trans d)
  | clock a b c d => exact .clock a b (by rw [time]; exact c) (session.trans d)
  | display a b c d e => exact .display a b c (session.trans d) (staging.trans e)

/-- The same for a turn of the production loop, with what it notes at the end. -/
theorem turn {act : Action μ ε ρ τ (Result (State σ μ ε ρ τ lim))} (h : OneTurn s n act) (prompt : s.Prompt) :
    n.Prompt ∧ s.instant ≤ n.instant ∧ Timing s n := by
  obtain ⟨time,mid,scheduled,leads,note⟩ := h
  obtain ⟨clean,later,did⟩ := leads _ (plan s time act scheduled prompt) mid rfl
  rcases note with rfl | ⟨got,asks,rfl⟩ | ⟨_,rfl⟩
  · exact ⟨clean,later,did⟩
  · refine ⟨clean,later,noting did rfl rfl rfl rfl fun h => ?_⟩
    show (mid.merged || _) = true
    rw [h]
    rfl
  · exact ⟨clean,later,noting did rfl rfl rfl rfl id⟩

/-- The loop starts without a record and without a waiting clock reading. -/
theorem start {p : Program σ μ ε ρ} {cfg : Config μ lim} {mode : Runtime.Mode μ} {services}
    (ok : Loop.start p cfg mode services = .ok s) : s.Prompt ∧ s.staging = none := by
  simp only [Loop.start,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; exact ⟨fun _ no => (by cases no),rfl⟩)

/-- A record that comes from a wait of the loop waits for its turn, and the backend gets a clock reading that is
not older than the time that was read after the record had come. -/
theorem arrival {ms : UInt32} {resume} {record : ByteArray} {now : Instant}
    (ok : s.plan t = .ok (.poll ms resume)) (made : resume (some record) now = .ok n)
    (free_ : s.staging = none) (kept : n.staging = some record) :
    now ≤ n.instant ∧ ∃ b o session, s.session? = some (b,o) ∧
      Backend.step b (.clock n.instant) = .ok session ∧ n.session? = some session := by
  have full : n.staging ≠ none := fun no => Option.some_ne_none _ (kept.symm.trans no)
  obtain ⟨_,ok⟩ := s.plan_poll t ok
  unfold State.planned at ok
  dsimp only at ok
  split at ok
  · cases ok
  · rename_i d e
    cases ok
    have did := geometry (t := t) d e (some record) now
    simp only [State.geometry,bind,Except.bind] at made
    split at made
    · contradiction
    refine (full ?_).elim
    have same := (installs made).2.1
    unfold State.staging at free_ ⊢
    rw [same]
    exact free_
  · rename_i b o phase
    obtain ⟨none_,_,_,_,rfl,_⟩ := (State.running_waits _ _ _ _ ok).1 _ resume rfl
    have none_ : s.staged = none := none_
    have prompt : State.Prompt {s with now := now} := fun _ no => by
      have no : s.staged = _ := no
      rw [none_] at no
      cases no
    obtain ⟨_,le,did⟩ := wake (s := {s with now := now}) {s with now := max s.now t} phase now
      (Nat.le_max_right ..) none_ none_ _ prompt n made
    have empty : State.staging {s with now := now} = none := free none_
    refine ⟨le,?_⟩
    cases did with
    | still _ _ same => exact absurd (same.1.trans empty) full
    | launch absent => simp [State.session?,phase] at absent
    | other _ _ _ _ _ _ _ same => exact absurd (same.1.trans empty) full
    | reply _ _ _ _ _ _ _ gone | close _ _ _ gone | display _ _ _ _ gone => exact absurd gone full
    | clock found _ call next => exact ⟨_,_,_,found,call,next⟩

end Clocked

/-- Before the window has its size, a record that a wait brings opens the runtime. -/
theorem State.first_record {s n : State σ μ ε ρ τ lim} {t sample : Instant} {ms : UInt32} {resume}
    {record : ByteArray} (h : s.plan t = .ok (.poll ms resume)) (absent : s.session? = none)
    (went : resume (some record) sample = .ok n) : ∃ time session, s.launching record time = .ok session := by
  obtain ⟨_,h⟩ := s.plan_poll t h
  unfold State.planned at h
  dsimp only at h
  split at h
  · cases h
  · cases h
    simp only [State.geometry,bind,Except.bind] at went
    split at went
    · contradiction
    · rename_i ok; exact ⟨_,_,ok⟩
  · rename_i phase
    simp [State.session?,phase] at absent

/-- What a wait of the production loop notes. The record that it goes on with is the one that was read, and if
that one stands for several, the loop notes it. -/
theorem perform_merged {ω : Type} (ops : Ops (EStateM Error ω) μ ε ρ τ)
    (service : Option (Service.Request → EStateM Error ω ByteArray))
    (transfer : Option (Service.TransferCall → UInt32 → EStateM Error ω ByteArray))
    (accessibility : Option (UInt64 → Ax.Rows → EStateM Error ω Unit))
    (surfaces : Option (Surfaces.Ops (EStateM Error ω))) (s n : State σ μ ε ρ τ lim) (w u v : ω) (t : Instant)
    (ms : UInt32) (resume : Option ByteArray → Instant → Result (State σ μ ε ρ τ lim)) (now : ops.now w = .ok t u)
    (p : s.plan t = .ok (.poll ms resume))
    (h : (perform ops s service transfer accessibility surfaces).run w = .ok (.ok (.inr n)) v) :
    ∃ got x sample next, s.read ops ms u = .ok got x ∧ ops.now x = .ok sample v ∧
      resume got.record sample = .ok next ∧ n.session? = next.session? ∧ n.instant = next.instant ∧
      n.staging = next.staging ∧ (1 < got.count → n.merged = true) := by
  simp only [perform,performWith,bind,EStateM.bind,EStateM.run,pure,EStateM.pure,now,p] at h
  split at h
  next r _ k =>
    obtain ⟨got,sample,x,read,clock,rfl⟩ := wait_ok ops s _ _ _ _ r k
    obtain ⟨went,rfl⟩ := EStateM.Result.ok.inj h
    cases e : resume got.record sample with
    | error => rw [e] at went; cases went
    | ok next =>
      rw [e] at went
      cases went
      refine ⟨got,x,sample,next,read,clock,e,rfl,rfl,rfl,fun more => ?_⟩
      show (next.merged || decide (1 < got.count)) = true
      rw [decide_eq_true more,Bool.or_true]
  next => contradiction

/-- What a wait delivers for several records is what `Merge` made of them, whatever the host does. -/
theorem State.read_several {ω : Type} (ops : Ops (EStateM Error ω) μ ε ρ τ) (s : State σ μ ε ρ τ lim)
    (ms : UInt32) (u v : ω) (got : Reading) (ok : s.read ops ms u = .ok got v) (more : 1 < got.count) :
    ∃ (first : ByteArray) (front : List ByteArray) (held : Merge.Held),
      front.foldlM (Merge.Held.add? lim) (Merge.Held.start first) = some held ∧ got.record = some held.record ∧
      got.count = 1 + front.length := by
  have go : ∀ (first : Option ByteArray) (x : ω), (do
      let some b := first | return {}
      if s.mergeInput && merges lim b then
        let (held,ahead) ← readOn lim (ops.next 0) (.start b) (lim.eventQueue-1)
        return ⟨held.record,ahead,held.count⟩
      return {record := b} : EStateM Error ω Reading) x = .ok got v →
      ∃ (first : ByteArray) (front : List ByteArray) (held : Merge.Held),
        front.foldlM (Merge.Held.add? lim) (Merge.Held.start first) = some held ∧ got.record = some held.record ∧
        got.count = 1 + front.length := by
    intro first x ok
    cases first with
    | none => cases ok; exact absurd more (Nat.lt_irrefl 1)
    | some b =>
      dsimp only at ok
      split at ok
      · simp only [bind,EStateM.bind,pure,EStateM.pure] at ok
        split at ok
        next r _ read =>
          obtain ⟨held,left⟩ := r
          cases ok
          obtain ⟨front,all,count⟩ := readOn_taken _ _ _ _ _ _ _ read
          exact ⟨b,front,held,all,rfl,count⟩
        next => contradiction
      · cases ok; exact absurd more (Nat.lt_irrefl 1)
  unfold State.read at ok
  cases a : s.ahead with
  | some b => rw [a] at ok; exact go (some b) u ok
  | none =>
    rw [a] at ok
    simp only [bind,EStateM.bind] at ok
    split at ok
    next first x _ => exact go first x ok
    next => contradiction

end LeanGtk.Mac.Loop
