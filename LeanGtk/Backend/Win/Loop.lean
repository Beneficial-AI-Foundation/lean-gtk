import LeanGtk.Backend.LateQueue
import LeanGtk.Backend.Win.Appearance
import LeanGtk.Backend.Win.Backend
import LeanGtk.Backend.Win.Dialog
import LeanGtk.Backend.Win.Ime
import LeanGtk.Backend.Win.Uia

/-! # Single-window Win32 host scheduling (Plan.md §3.4, §4.10 B-9, §4.11 C-1; docs/windows.md)

The shim runs the window on a thread of its own. The client, an ordinary Lean thread, starts once
and repeats `perform` until it returns a terminal result. It stores every completed state in a
reference and reads it back for `cleanup` in a finally block, also on exceptions.

`State.plan` chooses one operation, and `perform` carries it out on abstract operations. A frame
is shown before anything else happens, then the window gets the title, limits and full screen of the
view in that frame, then application work is started, then input is read.
While a task runs, a wait lasts at most two milliseconds. The first record must be the geometry
and has ten seconds to come. Copies and pastes are made in the order of the commands, each in one
operation; the message of a paste comes when the runtime has nothing else to do. The text of a paste
that a text field asked for is no message: it goes to the router of the window with the ticket of the
request, before the next input, see `State.Pastes`. A record of a file
drop waits until everything before it is done; then the names are fetched. A file dialog is started
in the order of the commands, and its end is a record too. A program that follows the settings of
Windows gets them before its first frame. An input
method is on only for an editor that is not secret, see `Ime.lean`. The tree for screen
readers is given out from the first question on, see `Uia.lean`. A changed shape of the mouse pointer
is handed over after the frame that it belongs to, see `Pointer.lean`. Commands for other services are
counted as refused. Adapted from `Mac/Loop.lean`.

**Late answers** (`Backend/Jobs.lean`). A host with `Ops.jobs.arrived` ends the wait of `Ops.next` from
another thread after it has put an answer where `arrived` finds it. The loop does not learn why a
wait ended, so it asks after every one, when nothing else is left to do, and blocks again only after
the answer that there is none (`State.ear`). `State.planned` is the plan without regard to late
answers, and for a host without them it is the plan (`Spec/Correctness/WinLate.lean`).
-/

namespace LeanGtk.Win.Loop
open LeanGtk.Backend

variable {σ μ ε ρ τ α : Type} {lim : Limits}

/-- How to run a window. Durations are nanoseconds. -/
structure Config (μ : Type) (lim : Limits) where
  /-- Fonts, background and the other settings of the runtime. -/
  backend : Backend.Config μ lim
  /-- Size of the content, in logical pixels, for a window without `WindowOptions.initial`. -/
  size : Size := ⟨640, 480⟩
  /-- Close the window this many nanoseconds after the first frame. `none` runs until the program
  ends. -/
  stopAfter : Option Duration := none
  /-- Read every frame back and compare it with what was drawn. A difference ends the run with an
  error. For tests. -/
  checkFrames : Bool := false
  /-- The message for the end of a file dialog. Without it, `Cmd.openDialog` is counted as refused. -/
  dialog : Option (Mac.Panels.Completion → μ) := none
  /-- Follow the user's settings for dark programs, contrast, animations and text size, also when they
  change. They replace the ones in `backend.env`, and `Sub.appearance` tells the program. Without it
  the program looks the same for every user. -/
  appearance : Bool := false

/-- A picture and the part of it that is new since the one shown before. -/
structure Frame where
  /-- The whole picture. -/
  image : Surface
  /-- Covers every pixel that changed. -/
  damage : IRect

/-- The rows that the shim gets: whole ones that contain the damage. -/
def Frame.band (f : Frame) : Wayland.Shm.Area := Mac.Surfaces.band f.image.w f.image.h f.damage

/-- The first of these rows. -/
def Frame.row (f : Frame) : Nat := f.band.y0

/-- Their pixels in the order blue, green, red, alpha. Empty without any damage. -/
def Frame.rows (f : Frame) : ByteArray := Mac.Surfaces.rows f.image f.band

/-- All pixels of the picture in that order. -/
def Frame.whole (f : Frame) : ByteArray := Surface.rectBytes .bgra f.image f.image.bounds

/-- What a run did. It says nothing about when the picture reached the screen. -/
structure Stats where
  /-- Number of frames shown. -/
  frames : Nat := 0
  /-- Frames that were read back and found equal. Zero without `Config.checkFrames`. -/
  checked : Nat := 0
  /-- The exit code. 0 is a normal end. -/
  code : UInt32 := 0
  /-- Commands that were refused, or that this driver cannot carry out. They do not end the run. -/
  refused : Nat := 0
  /-- Why the first of them was. -/
  refusal : Option Error := none
  /-- Halves of characters that never got their partner. -/
  dropped : Nat := 0
  /-- Why screen readers had no tree, the first time that it could not be made. -/
  treeless : Option Error := none
  deriving Repr, DecidableEq

/-- Count refused commands and keep the first reason. -/
def Stats.refuse (s : Stats) (reasons : List Error) : Stats :=
  { s with refused := s.refused + reasons.length, refusal := s.refusal <|> reasons.head? }

/-- What a view asks of its window besides the picture. Sizes are of the content, in logical pixels;
the shim knows the density. -/
structure Settings where
  /-- Text of the title bar. -/
  title : String
  /-- Smallest width and height. Zero sets no bound. -/
  least : UInt32 × UInt32 := (0, 0)
  /-- Largest width and height. Zero sets no bound. -/
  most : UInt32 × UInt32 := (0, 0)
  /-- Cover the monitor, without a frame and without the bounds. -/
  full : Bool := false
  deriving DecidableEq, Repr

/-- Read them off a scene, after checking them. -/
def Settings.of (lim : Limits) (scene : Scene μ) : Result Settings := do
  if scene.title.utf8ByteSize > 4096 || scene.title.contains (Char.ofNat 0) then
    throw (.invalidArgument "invalid Win32 title")
  lim.check .paragraphBytes scene.title.utf8ByteSize
  scene.options.validate lim .one
  let sides := fun (s : Option Size) => match s with
    | none => ((0, 0) : UInt32 × UInt32)
    | some s => ((Scale.one.edge s.w).toNat.toUInt32, (Scale.one.edge s.h).toNat.toUInt32)
  return ⟨scene.title, sides scene.options.minimum, sides scene.options.maximum, scene.options.fullScreen⟩

/-- A next step, with what follows from its answer. -/
inductive Action (μ ε ρ τ α : Type) where
  /-- Open the window with a content of this size in logical pixels. -/
  | openWindow (width height : UInt32) (title : String) (next : α)
  /-- Give the window its title, bounds and full screen. -/
  | configure (settings : Settings) (next : α)
  /-- Wait at most this many nanoseconds for a record. `forever` has no end. -/
  | poll (ns : UInt64) (resume : Option ByteArray → Instant → α)
  /-- Show a frame and take the time after it. -/
  | present (frame : Frame) (resume : Instant → α)
  /-- Read back what the window holds. -/
  | readback (frame : Frame) (resume : ByteArray → α)
  /-- Start, ask or cancel application work. -/
  | job (work : Jobs.Work Unit μ ε ρ τ α)
  /-- Put UTF-16 on the clipboard, unless this moment has passed. The answer says whether it is
  there. -/
  | copy (units : ByteArray) (deadline : UInt64) (resume : Bool → α)
  /-- Read UTF-16 from the clipboard. If there is more than this many bytes, the answer has two
  bytes more. It is `none` if there is no text. -/
  | paste (most : Nat) (resume : Option ByteArray → α)
  /-- Fetch the names of this drop. The answer is `none` if there are too many or a later drop took
  their place. -/
  | files (serial : UInt32) (resume : Option ByteArray → α)
  /-- Show a dialog with this number and return at once, unless this moment has passed. -/
  | dialog (serial : UInt32) (request : DialogRequest) (deadline : UInt64) (next : α)
  /-- Fetch the path that the user chose. -/
  | chosen (resume : Option ByteArray → α)
  /-- Ask for the settings of the user, and for a record of every change from now on. -/
  | follow (resume : ByteArray → α)
  /-- Give the mouse pointer this shape over the content. The answer is false if the system refused, and
  true also for a host that has no such call. -/
  | pointer (shape : PointerShape) (resume : Bool → α)
  /-- Turn the input method on for an editor with this number, or off, and say where its caret is. -/
  | ime (ask : Ime.Ask) (next : α)
  /-- Give the shim this tree for screen readers in the place of the last one. -/
  | publish (tree : Mac.Ax.Publication) (next : α)
  /-- Fetch the oldest request for an action. The answer is `none` if there are no more. -/
  | request (resume : Option ByteArray → α)
  /-- A pure step. -/
  | advance (next : α)
  /-- The end. -/
  | done (stats : Stats)

private abbrev Session (σ μ ε ρ : Type) (lim : Limits) :=
  Backend.State σ μ ε ρ lim × LeanGtk.Backend.Output μ ε

private inductive Phase (σ μ ε ρ : Type) (lim : Limits) where
  | opening (width height : UInt32) (title : String)
  | geometry (deadline : Instant)
  | running (session : Session σ μ ε ρ lim)

/-- The state of the scheduler. The only native input that it keeps is one record. -/
structure State (σ μ ε ρ τ : Type) (lim : Limits) where
  private mk ::
  private launch : Option Appearance → ByteArray → Instant → Result (Session σ μ ε ρ lim)
  private phase : Phase σ μ ε ρ lim
  /-- What the view of a model asks of the window. -/
  asks : σ → Result Settings
  /-- What the window was given last. -/
  settings : Settings
  private wanted : Settings
  private now : Instant := 0
  private stopAfter : Option Duration
  private stopAt : Option Instant := none
  private checkFrames : Bool
  private frame : Option Frame := none
  private verify : Option Frame := none
  private work : List (Sum (Jobs.Command Unit μ ε) (Commands.Receipt μ ε)) := []
  private replies : List μ := []
  -- Texts of the clipboard for the text field that asked, with their tickets.
  private pasted : List (Nat × String) := []
  private delivering : Bool := false
  private delivered : Bool := false
  /-- A finished file drop whose names are not fetched yet. -/
  dropping : Option Drop.Notice := none
  private notify : Option (Mac.Panels.Completion → μ)
  private serial : UInt32 := 0
  /-- The dialog that is shown, with its number. -/
  asked : Option (UInt32 × DialogRequest) := none
  /-- The user chose, and the path is not fetched yet. -/
  answered : Bool := false
  /-- The program follows the settings of the user. -/
  follows : Bool := false
  /-- What they were when the window opened. -/
  look : Option Appearance := none
  /-- The shape of the mouse pointer. -/
  pointer : Pointer.State := {}
  /-- Input methods. -/
  ime : Ime.State := {}
  /-- Screen readers. -/
  uia : Uia.State lim := {}
  private jobs : Jobs.State Unit μ ρ τ lim := {}
  private staged : Option (HostInput μ ρ) := none
  private probed : Bool := false
  private preferReply : Bool := false
  /-- Whether the host is to be asked for a late answer before the next wait. -/
  ear : LateEar := .asleep
  /-- What the run did so far. -/
  stats : Stats := {}

/-- True from the moment when the window has been opened. -/
def State.opened (s : State σ μ ε ρ τ lim) : Bool :=
  match s.phase with
  | .opening .. => false
  | _ => true

/-- The frame that was drawn and is not shown yet. -/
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

/-- Check the program's only window before anything native happens. -/
def start (p : Program σ μ ε ρ) (cfg : Config μ lim) (mode : Runtime.Mode μ := .ordinary) :
    Result (State σ μ ε ρ τ lim) := do
  let scene := p.scene p.init.1
  if !scene.additional.isEmpty then throw (.unsupported "Win32 requires a single window")
  let _ ← Settings.of lim scene
  lim.check .displayReply 136
  let size ← scene.options.openingSize cfg.size lim
  let w := (Scale.one.edge size.w).toNat
  let h := (Scale.one.edge size.h).toNat
  Limits.default.check .side (max w h)
  return {
    launch := fun look b t =>
      let env := (look.map (·.install cfg.backend.env)).getD cfg.backend.env
      Backend.start p { cfg.backend with env } b mode t
    phase := .opening w.toUInt32 h.toUInt32 scene.title
    asks := fun m => Settings.of lim (p.scene m)
    settings := { title := scene.title }, wanted := { title := scene.title }
    stopAfter := cfg.stopAfter, checkFrames := cfg.checkFrames, notify := cfg.dialog
    follows := cfg.appearance }

/-- The wait that has no end. -/
@[noinline] def forever : UInt64 := 0xffffffffffffffff

/-- The longest wait with an end, some 146 years. -/
@[noinline] def longest : Nat := 2 ^ 62

/-- How long to wait. Nothing is rounded here; the shim rounds up to the unit of its timer. -/
def timeout (now : Instant) (deadline : Option Instant) : UInt64 :=
  match deadline with
  | none => forever
  | some t => (min longest (t - now)).toUInt64

private def checkedFrame (op : PresentOp) (damage : IRect) : Result Frame := do
  let w := op.rect.x1.toNat
  let h := op.rect.y1.toNat
  Limits.default.check .side (max w h)
  if size : op.bytes.size = 4 * w * h then
    if op.rect.x0 != 0 || op.rect.y0 != 0 || w == 0 || h == 0 || op.format != .rgba then
      throw (.protocol "Win32" "expected a complete RGBA surface")
    return ⟨⟨w, h, op.bytes, size⟩, damage⟩
  else throw (.protocol "Win32" "expected a complete RGBA surface")

private def submission (present : Array PresentOp) (damage : IRect) : Result (Option Frame) :=
  match present.toList with
  | [] => .ok none
  | [op] => some <$> checkedFrame op damage
  | _ => .error (.protocol "Win32" "multiple frames per budget")

/-- Why this driver does not carry out an accepted command. Text that is dragged inside the
window is the runtime's own work. -/
def declined (r : Commands.Receipt μ ε) : Option Error :=
  match r.request with
  | .announce _ | .privileged _ (.openURI _) | .privileged _ (.notify _)
  | .privileged _ (.removeNotification _) => some (.unsupported "Win32 desktop services")
  | _ => none

/-- The commands that the loop carries out itself, one at a time: copies, pastes, also those that a text
field asked for, and dialogs. -/
def serviced : Commands.Request μ ε → Bool
  | .privileged _ (.clipboardWrite _) | .clipboardRead _ | .fieldPaste _
  | .privileged _ (.openDialog _) => true
  | _ => false

-- Application work and these commands in order, then the cancellations.
private def handoff (out : HostOutput μ ε) :
    List (Sum (Jobs.Command Unit μ ε) (Commands.Receipt μ ε)) :=
  (out.records.filterMap fun r => match r.request with
    | .app id e => some (.inl (.effect () id e))
    | .task id job => some (.inl (.launch () id job))
    | .privileged _ (.clipboardWrite _) | .clipboardRead _ | .fieldPaste _
    | .privileged _ (.openDialog _) => some (.inr r)
    | _ => none) ++ out.cancelTasks.map fun id => .inl (.cancel () id)

/-- Take over the result of one backend step: its frame, its work and its diagnostics. The first
error that is not the refusal of a command ends the loop. Refused commands are only counted. -/
def State.install (s : State σ μ ε ρ τ lim)
    (session : Backend.State σ μ ε ρ lim × LeanGtk.Backend.Output μ ε) :
    Result (State σ μ ε ρ τ lim) := do
  let [out] := session.2.outputs.toList | throw (.protocol "Win32" "expected one runtime budget")
  if let e :: _ := out.failures then throw e
  let frame ← submission out.present session.1.damage
  let wanted ← if out.published then s.asks session.1.runtime.model else .ok s.wanted
  let (uia, broken) ← s.uia.follow session.1.runtime out.published
  let stats := s.stats.refuse (out.refusals ++ out.records.filterMap declined)
  return { s with
    phase := .running session, frame, wanted, work := handoff out, pointer := s.pointer.follow out.pointer
    ime := s.ime.follow session.1.runtime out.published, uia
    stats := { stats with dropped := session.1.dropped, treeless := stats.treeless <|> broken } }

private def State.step (s : State σ μ ε ρ τ lim) (b : Backend.State σ μ ε ρ lim)
    (input : HostInput μ ρ) : Result (State σ μ ε ρ τ lim) := do
  s.install (← Backend.step b input)

private def State.reply (s : State σ μ ε ρ τ lim) (answer : Mac.Panels.Completion) :
    State σ μ ε ρ τ lim :=
  { s with replies := s.replies ++ (s.notify.map (· answer)).toList }

/-- The dialog with this number has ended. -/
private def State.ended (s : State σ μ ε ρ τ lim) (serial : UInt32) (outcome : Dialog.Outcome) :
    Result (State σ μ ε ρ τ lim) := do
  let some (expected, d) := s.asked | throw (.protocol "Win32" "no dialog was shown")
  if expected != serial then throw (.protocol "Win32" "another dialog was shown")
  match outcome with
  | .chosen => return { s with answered := true }
  | .cancelled => return { s with asked := none }.reply (.cancelled d)
  | .failed => return { s with asked := none }.reply (.failed d)

private def State.geometry (s : State σ μ ε ρ τ lim) (deadline : Instant)
    (bytes : Option ByteArray) (sample : Instant) : Result (State σ μ ε ρ τ lim) := do
  let now := max s.now sample
  let some b := bytes | do
    if now ≥ deadline then throw (.protocol "Win32" "initial geometry timed out")
    return { s with now }
  -- The first frame has the settings already. The message about them follows it.
  State.install { s with now, staged := s.look.map .appearance } (← s.launch s.look b now)

private def State.looked (s : State σ μ ε ρ τ lim) (bytes : ByteArray) :
    Result (State σ μ ε ρ τ lim) := do
  let some a ← Appearance.notice? bytes | throw (.protocol "Win32" "no settings of the user")
  return { s with look := some a }

private def State.wake (s : State σ μ ε ρ τ lim) (b : Backend.State σ μ ε ρ lim)
    (bytes : Option ByteArray) (sample : Instant) : Result (State σ μ ε ρ τ lim) := do
  let now := max s.now sample
  let s := { s with now, probed := false, delivering := false, delivered := false }
  if s.stopAt.any (· ≤ now) then
    return ← State.step { s with stopAt := none } b (.native (.window .closed))
  if let some record := bytes then
    if record.size != 136 then throw (.protocol "Win32" "wrong native event length")
    if let some drop ← Drop.notice? record then
      return ← State.step { s with dropping := some drop, preferReply := true } b (.clock now)
    if let some (serial, outcome) ← Dialog.notice? record then
      return ← State.step { (← s.ended serial outcome) with preferReply := true } b (.clock now)
    if let some a ← Appearance.notice? record then
      if !s.follows then throw (.protocol "Win32" "unsolicited settings of the user")
      return ← State.step { s with staged := some (.appearance a), preferReply := true } b (.clock now)
    if let some piece ← Ime.notice? record then
      let (ime, refused) ← s.ime.take lim piece
      return ← State.step { s with ime, stats := s.stats.refuse refused.toList, preferReply := true }
        b (.clock now)
    if let some n ← Uia.notice? record then
      return ← State.step { s with uia := s.uia.take n, preferReply := true } b (.clock now)
    return ← State.step { s with staged := some (.display record), preferReply := true } b
      (.clock now)
  if let some (reply, jobs) := s.jobs.pop then
    return ← State.step { s with jobs, staged := some reply.single, preferReply := false } b
      (.clock now)
  s.step b (.clock now)

/-- One more refusal, with its reason if it is the first. -/
def State.refuse (s : State σ μ ε ρ τ lim) (reason : Error) : State σ μ ε ρ τ lim :=
  { s with stats := s.stats.refuse [reason] }

/-- Carry out an accepted copy, paste or dialog. Whatever stands in the way is counted as a refusal
and does not end the run; a dialog also gets its answer, that it failed. A program that is closing
does none of them. -/
private def State.issue (s : State σ μ ε ρ τ lim) (b : Backend.State σ μ ε ρ lim)
    (r : Commands.Receipt μ ε) : Action μ ε ρ τ (Result (State σ μ ε ρ τ lim)) :=
  if b.runtime.closed || b.runtime.closing then .advance (.ok s)
  else match r.request with
    | .privileged act (.clipboardWrite value) =>
      match (do Clipboard.prepare (← b.permission s.now) r act value) with
      | .error e => .advance (.ok (s.refuse e))
      | .ok (units, deadline) => .copy units deadline fun done =>
        .ok (if done then s else s.refuse (.unsupported "clipboard in use"))
    | .clipboardRead k => .paste (Clipboard.most lim) fun
      | none => .ok s
      | some bytes => match Clipboard.paste lim bytes with
        | .error e => .ok (s.refuse e)
        | .ok value => .ok { s with replies := s.replies ++ [k value] }
    | .fieldPaste ticket => .paste (Clipboard.most lim) fun
      | none => .ok s
      | some bytes => match Clipboard.paste lim bytes with
        -- Not the error itself: it has the size of the text.
        | .error _ => .ok (s.refuse LeanGtk.Clipboard.noText)
        | .ok value => .ok { s with pasted := s.pasted ++ [(ticket, value)] }
    | .privileged act (.openDialog d) =>
      if s.notify.isNone then .advance (.ok (s.refuse (.unsupported "Win32 file dialogs")))
      else if s.asked.isSome then
        .advance (.ok ((s.refuse (.unsupported "a second file dialog")).reply (.failed d)))
      else match (do Dialog.prepare (← b.permission s.now) r act d) with
      | .error e => .advance (.ok ((s.refuse e).reply (.failed d)))
      | .ok deadline =>
        .dialog (Dialog.following s.serial) d deadline (.ok { s with
          serial := Dialog.following s.serial, asked := some (Dialog.following s.serial, d) })
    | _ => .advance (.ok s)

/-- The messages for the program that wait or that a dialog will still bring. -/
def State.load (s : State σ μ ε ρ τ lim) : Nat := s.replies.length + if s.asked.isSome then 1 else 0

/-- Whether this request can bring the program a message. -/
def answering : Commands.Request μ ε → Bool
  | .clipboardRead _ | .privileged _ (.openDialog _) => true
  | _ => false

/-- Before the first request in this work, if it can bring a message, there must be a place for one more behind
`waiting` messages and a dialog that is `shown`. A program that asks for more than one at every answer comes to
this error. One that is closing gets no message, so its end is not held up. -/
private def room (lim : Limits) (work : List (Sum (Jobs.Command Unit μ ε) (Commands.Receipt μ ε)))
    (waiting : Nat) (shown : Bool) (b : Backend.State σ μ ε ρ lim) : Result Unit :=
  match work with
  | .inr r :: _ =>
    if answering r.request && !(b.runtime.closed || b.runtime.closing) then
      lim.check .eventQueue (waiting + (if shown then 1 else 0) + 1)
    else .ok ()
  | _ => .ok ()

/-- Take over the path of the dialog. -/
private def State.picked (s : State σ μ ε ρ τ lim) (d : DialogRequest) (bytes : Option ByteArray) :
    State σ μ ε ρ τ lim :=
  let s := { s with asked := none, answered := false }
  match bytes with
  | none => (s.refuse (.protocol "Win32" "no path of a dialog")).reply (.failed d)
  | some bytes => match Dialog.selection lim d bytes with
    | .error e => (s.refuse e).reply (.failed d)
    | .ok grant => s.reply (.selected grant)

private def State.dropped (s : State σ μ ε ρ τ lim) (b : Backend.State σ μ ε ρ lim)
    (drop : Drop.Notice) (bytes : Option ByteArray) : Result (State σ μ ε ρ τ lim) := do
  let s := { s with dropping := none }
  if b.runtime.closed || b.runtime.closing then return s
  let some bytes := bytes | return s.refuse (.unsupported "file drop is gone or too large")
  match Drop.files lim bytes with
  | .error e => return s.refuse e
  | .ok files =>
    let some msg := Drop.message b drop files | return s
    s.install (← b.deliver msg)

/-- Carry out a request of a screen reader. One that cannot be carried out is counted as refused. -/
private def State.requested (s : State σ μ ε ρ τ lim) (b : Backend.State σ μ ε ρ lim)
    (bytes : Option ByteArray) : Result (State σ μ ε ρ τ lim) := do
  let some bytes := bytes | return { s with uia.waiting := false }
  match s.uia.action b.runtime bytes with
  | .error e => return s.refuse e
  | .ok none => return s
  | .ok (some d) => s.install (← Uia.act b d)

private def State.running (s : State σ μ ε ρ τ lim) (b : Backend.State σ μ ε ρ lim)
    (out : Output μ ε) : Result (Action μ ε ρ τ (Result (State σ μ ε ρ τ lim))) := do
  let now := s.now
  if let some f := s.verify then
    return .readback f fun bytes =>
      if bytes == f.whole then .ok { s with verify := none, stats.checked := s.stats.checked + 1 }
      else .error (.protocol "Win32" "the window holds another picture")
  if let some f := s.frame then
    return .present f fun t =>
      let t := max now t
      let stopAt := if s.stats.frames == 0 then s.stopAfter.map (t + ·) else s.stopAt
      .ok { s with
        now := t, stopAt, frame := none, stats.frames := s.stats.frames + 1
        verify := if s.checkFrames then some f else none }
  if s.wanted ≠ s.settings then
    return .configure s.wanted (.ok { s with settings := s.wanted })
  if let some shape := s.pointer.due then
    return .pointer shape fun done => .ok { s with
      pointer.told := shape
      stats := if done then s.stats else s.stats.refuse [.unsupported "Win32 mouse pointer"] }
  if s.ime.wish ≠ s.ime.told then
    let ask := s.ime.ask b.runtime
    return .ime ask (.ok { s with ime.wish := ask, ime.told := ask })
  if let some tree := s.uia.due then
    return .publish tree (.ok { s with uia.publication := none })
  room lim s.work s.replies.length s.asked.isSome b
  if let .inr r :: rest := s.work then return State.issue { s with work := rest } b r
  if let .inl cmd :: rest := s.work then
    return .job (← s.jobs.issue cmd fun jobs => .ok { s with work := rest, jobs })
  if let some code := out.exit then
    return .done { s.stats with
      code, refused := s.stats.refused + s.jobs.refused, refusal := s.stats.refusal <|> s.jobs.refusal }
  if out.more then return .advance (s.step b .pump)
  if s.stopAt.any (· ≤ now) then
    return .advance (State.step { s with staged := none, stopAt := none } b
      (.native (.window .closed)))
  -- The text field gets the text before the next input. A window that is ending drops it.
  if let (ticket, text) :: rest := s.pasted then
    if b.runtime.closed || b.runtime.closing then return .advance (.ok { s with pasted := [] })
    return .advance (State.step { s with pasted := rest } b (.pasted ticket text))
  if let some (owner, text) := s.ime.typed then
    let s := { s with ime.typed := none }
    return .advance (match Ime.deliver b owner text with
      | some written => do s.install (← written)
      | none => .ok s)
  if let some input := s.staged then
    return .advance (State.step { s with staged := none } b input)
  if let some drop := s.dropping then
    return .files drop.serial fun bytes => s.dropped b drop bytes
  if s.uia.waiting then return .request fun bytes => s.requested b bytes
  if let some (_, d) := (if s.answered then s.asked else none) then
    return .chosen fun bytes => .ok (s.picked d bytes)
  -- Give the paste the time of now. Native input comes between two pastes.
  if let msg :: rest := (if s.delivered then [] else s.replies) then
    if !s.delivering then
      return .advance (State.step { s with delivering := true } b (.clock now))
    return .advance do
      State.install { s with replies := rest, delivering := false, delivered := true }
        (← b.deliver msg)
  if !s.probed && s.jobs.running then
    return .job (s.jobs.probe fun jobs => .ok { s with jobs, probed := true })
  -- Under load, answers and native records take turns.
  if s.preferReply && s.jobs.pending then return .advance (s.wake b none now)
  let job := if s.jobs.running then some (now + 2000000) else none
  let deadline := [out.wakeAt, s.stopAt, job].reduceOption.min?
  return .poll (if s.jobs.pending || !s.replies.isEmpty then 0 else timeout now deadline) (s.wake b)

@[noinline] private def geometryTimeout : Duration := 10000000000

/-- The plan without regard to late answers. -/
def State.planned (state : State σ μ ε ρ τ lim) (sample : Instant) :
    Result (Action μ ε ρ τ (Result (State σ μ ε ρ τ lim))) := do
  let now := max state.now sample
  let s := { state with now }
  match s.phase with
  | .opening w h title =>
    return .openWindow w h title (.ok { s with phase := .geometry (now + geometryTimeout) })
  | .geometry deadline =>
    if s.follows && s.look.isNone then return .follow s.looked
    return .poll (timeout now (some deadline)) (s.geometry deadline)
  | .running (b, out) => s.running b out

/-- Choose one checked action. The caller must use its continuation once, after the action. A
wake-up without a reason only samples the time again. Where the loop would wait, it first asks for a
late answer if it was woken, and does not block while there may be more. -/
def State.plan (state : State σ μ ε ρ τ lim) (sample : Instant) :
    Result (Action μ ε ρ τ (Result (State σ μ ε ρ τ lim))) :=
  match state.ear with
  | .asleep => state.planned sample
  | .woken => match state.planned sample with
    | .ok (.poll ..) => .ok (.job (state.jobs.arrive fun jobs more =>
        .ok { state with jobs, ear := .asked more }))
    | other => other
  | .more => match state.planned sample with
    | .ok (.poll _ resume) => .ok (.poll 0 resume)
    | other => other

/-- Neither a wait nor application work, so late answers have no part in it. -/
def Action.apart : Action μ ε ρ τ α → Bool
  | .poll .. | .job _ => false
  | _ => true

/-- After a wait: ask for late answers, if the host has them. -/
def State.hear (s : State σ μ ε ρ τ lim) (asks : Bool) : State σ μ ε ρ τ lim :=
  { s with ear := s.ear.heard asks }

/-- What has nothing to do with late answers is planned as without them. -/
theorem State.plan_same (s : State σ μ ε ρ τ lim) (t : Instant)
    {act : Action μ ε ρ τ (Result (State σ μ ε ρ τ lim))} (h : s.planned t = .ok act)
    (a : act.apart = true) : s.plan t = .ok act := by
  unfold State.plan
  cases s.ear with
  | asleep => exact h
  | woken | more => simp only [h]; cases act <;> first | rfl | cases a

/-- Late answers add one action, the question for them, and turn a wait into one that does not block. -/
theorem State.plan_from (s : State σ μ ε ρ τ lim) (t : Instant)
    {act : Action μ ε ρ τ (Result (State σ μ ε ρ τ lim))} (h : s.plan t = .ok act) :
    s.planned t = .ok act ∨ ∃ ns resume, s.planned t = .ok (.poll ns resume) ∧
      ((s.ear = .woken ∧ ∃ work, act = .job work) ∨ (s.ear = .more ∧ act = .poll 0 resume)) := by
  unfold State.plan at h
  cases e : s.ear with
  | asleep => rw [e] at h; exact .inl h
  | woken =>
    rw [e] at h
    simp only at h
    split at h
    next ns resume p => exact .inr ⟨ns, resume, p, .inl ⟨rfl, _, (Except.ok.inj h).symm⟩⟩
    next => exact .inl h
  | more =>
    rw [e] at h
    simp only at h
    split at h
    next ns resume p => exact .inr ⟨ns, resume, p, .inr ⟨rfl, (Except.ok.inj h).symm⟩⟩
    next => exact .inl h

/-- And the other way round. -/
theorem State.plan_only (s : State σ μ ε ρ τ lim) (t : Instant)
    {act : Action μ ε ρ τ (Result (State σ μ ε ρ τ lim))} (h : s.plan t = .ok act)
    (a : act.apart = true) : s.planned t = .ok act := by
  rcases s.plan_from t h with h | ⟨_, _, _, ⟨_, w, e⟩ | ⟨_, e⟩⟩
  · exact h
  · subst e; cases a
  · subst e; cases a

/-- While a frame waits, the next action shows it, after the frame before it was compared. -/
theorem State.plan_owed (s : State σ μ ε ρ τ lim) (t : Instant) (f : Frame)
    (h : s.owed = some f) :
    (∀ g, s.unchecked = some g → ∃ resume, s.plan t = .ok (.readback g resume) ∧
      ∀ bytes n, resume bytes = .ok n → bytes = g.whole ∧ n.owed = some f ∧ n.unchecked = none) ∧
    (s.unchecked = none → ∃ resume, s.plan t = .ok (.present f resume) ∧
      ∀ t', ∃ n, resume t' = .ok n ∧ n.owed = none ∧ n.stats.frames = s.stats.frames + 1) := by
  unfold State.owed at h
  split at h
  next session e =>
    constructor
    · intro g u
      simp only [State.unchecked, e] at u
      refine ⟨_, s.plan_same t (by simp only [State.planned, State.running, e, u]; rfl) rfl, ?_⟩
      intro bytes n ok
      split at ok
      next same =>
        cases ok
        exact ⟨by simpa using same, by simp [State.owed, h], by simp [State.unchecked]⟩
      next => contradiction
    · intro u
      simp only [State.unchecked, e] at u
      refine ⟨_, s.plan_same t (by simp only [State.planned, State.running, e, u, h]; rfl) rfl, ?_⟩
      intro t'
      exact ⟨_, rfl, by simp [State.owed], rfl⟩
  next => contradiction

/-- A comparison that waits is made next. -/
theorem State.plan_unchecked (s : State σ μ ε ρ τ lim) (t : Instant) (g : Frame)
    (u : s.unchecked = some g) : ∃ resume, s.plan t = .ok (.readback g resume) := by
  unfold State.unchecked at u
  split at u
  next e => exact ⟨_, s.plan_same t (by simp only [State.planned, State.running, e, u]; rfl) rfl⟩
  next => contradiction

/-- The end comes only when nothing is left to show or to compare. -/
theorem State.plan_done (s : State σ μ ε ρ τ lim) (t : Instant) (stats : Stats)
    (h : s.plan t = .ok (.done stats)) : s.owed = none ∧ s.unchecked = none := by
  cases o : s.owed with
  | some f =>
    have k := s.plan_owed t f o
    cases u : s.unchecked with
    | some g => obtain ⟨_, e, _⟩ := k.1 g u; rw [h] at e; cases e
    | none => obtain ⟨_, e, _⟩ := k.2 u; rw [h] at e; cases e
  | none =>
    refine ⟨rfl, ?_⟩
    cases u : s.unchecked with
    | none => rfl
    | some g =>
      unfold State.unchecked at u
      split at u
      next e =>
        obtain ⟨_, k⟩ := s.plan_unchecked t g (by simp only [State.unchecked, e, u])
        rw [k] at h
        cases h
      next => contradiction

/-- With no frame waiting, the window is given what it lacks before anything else. -/
theorem State.plan_unset (s : State σ μ ε ρ τ lim) (t : Instant) (w : Settings)
    (h : s.unset = some w) (o : s.owed = none) (u : s.unchecked = none) :
    ∃ n, s.plan t = .ok (.configure w (.ok n)) ∧ n.unset = none ∧ n.settings = w := by
  unfold State.unset at h
  split at h
  next session e =>
    simp only [State.owed, State.unchecked, e] at o u
    split at h
    next => contradiction
    next ne =>
      cases h
      exact ⟨_, s.plan_same t (by
        simp only [State.planned, State.running, e, o, u, ne_eq, ne, not_false_eq_true, ↓reduceIte]
        rfl) rfl, by simp [State.unset], rfl⟩
  next => contradiction

/-- Taking over a budget that published a view asks for what this view wants. -/
theorem State.install_asks (s n : State σ μ ε ρ τ lim) (b : Backend.State σ μ ε ρ lim)
    (o : LeanGtk.Backend.Output μ ε) (out : HostOutput μ ε) (one : o.outputs = #[out])
    (h : s.install (b, o) = .ok n) :
    n.asks = s.asks ∧ n.settings = s.settings ∧ (out.published = true →
      ∃ w, s.asks b.runtime.model = .ok w ∧ n.unset = if w = s.settings then none else some w) := by
  have single : o.outputs.toList = [out] := by rw [one]
  simp only [State.install, single, bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h
       refine ⟨rfl, rfl, fun p => ?_⟩
       simp_all [State.unset])

/-- The copies, pastes and dialogs that wait, in order. -/
def State.transfers (s : State σ μ ε ρ τ lim) : List (Commands.Receipt μ ε) :=
  s.work.filterMap fun | .inr r => some r | .inl _ => none

/-- The latest time that the loop has seen. -/
def State.time (s : State σ μ ε ρ τ lim) : Instant := s.now

/-- The runtime behind the window, once it runs. -/
def State.backend? (s : State σ μ ε ρ τ lim) : Option (Backend.State σ μ ε ρ lim) :=
  match s.phase with
  | .running (b, _) => some b
  | _ => none

/-- The messages that wait for the program, in order: what was pasted and how dialogs ended. -/
def State.answers (s : State σ μ ε ρ τ lim) : List μ := s.replies

/-- How the end of a dialog becomes a message, if the program wants to know it. -/
def State.tells (s : State σ μ ε ρ τ lim) : Option (Mac.Panels.Completion → μ) := s.notify

/-- Taking over a budget queues exactly its accepted copies, pastes and dialogs. -/
theorem State.install_transfers (s n : State σ μ ε ρ τ lim) (b : Backend.State σ μ ε ρ lim)
    (o : LeanGtk.Backend.Output μ ε) (out : HostOutput μ ε) (one : o.outputs = #[out])
    (h : s.install (b, o) = .ok n) :
    n.transfers = out.records.filter fun r => serviced r.request := by
  have single : o.outputs.toList = [out] := by rw [one]
  have queued : (handoff out).filterMap (fun | .inr r => some r | .inl _ => none) =
      out.records.filter fun r => serviced r.request := by
    have none' : (out.cancelTasks.map fun id => (.inl (.cancel () id) :
        Sum (Jobs.Command Unit μ ε) (Commands.Receipt μ ε))).filterMap
          (fun | .inr r => some r | .inl _ => none) = [] := by
      rw [List.filterMap_map]; exact List.filterMap_eq_nil_iff.mpr fun _ _ => rfl
    rw [handoff, List.filterMap_append, none', List.append_nil, List.filterMap_filterMap,
      ← List.filterMap_eq_filter]
    congr 1
    funext r
    cases e : r.request with
    | privileged act op => cases op <;> simp [e, serviced, Option.guard]
    | _ => simp [e, serviced, Option.guard]
  simp only [State.install, single, bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h; exact queued)

/-- Presentation and configuration work is done. The very next job,
including jobs that do not transfer data, is the indicated receipt.
The continuation starts from the scheduler with just this job removed. If the job can bring the program a message,
there is a place for it (`room`). Otherwise the turn is an error and no transfer. -/
def State.TransferTurn (s : State σ μ ε ρ τ lim) (t : Instant)
    (b : Backend.State σ μ ε ρ lim) (r : Commands.Receipt μ ε) (tail : State σ μ ε ρ τ lim) : Prop :=
  ∃ out rest, s.phase = .running (b,out) ∧ s.verify = none ∧ s.frame = none ∧
    s.wanted = s.settings ∧ s.pointer.due = none ∧ s.ime.wish = s.ime.told ∧
    s.uia.due = none ∧ s.work = .inr r :: rest ∧
    room lim s.work s.replies.length s.asked.isSome b = .ok () ∧
    tail = {s with now := max s.now t, work := rest}

/-- Invert the actual plan up to the private transfer routine. -/
theorem State.plan_issuing (s : State σ μ ε ρ τ lim) (t : Instant)
    (act : Action μ ε ρ τ (Result (State σ μ ε ρ τ lim))) (h : s.plan t = .ok act)
    (kind : (∃ u d k, act = .copy u d k) ∨ (∃ m k, act = .paste m k) ∨
      ∃ n d l k, act = .dialog n d l k) :
    ∃ b r tail, s.TransferTurn t b r tail ∧ act = State.issue tail b r := by
  replace h := s.plan_only t h
    (by rcases kind with ⟨_, _, _, e⟩ | ⟨_, _, e⟩ | ⟨_, _, _, _, e⟩ <;> rw [e] <;> rfl)
  unfold State.planned at h
  dsimp only at h
  split at h
  next => cases h; rcases kind with ⟨_, _, _, e⟩ | ⟨_, _, e⟩ | ⟨_, _, _, _, e⟩ <;> cases e
  next => split at h <;> cases h <;> rcases kind with ⟨_, _, _, e⟩ | ⟨_, _, e⟩ | ⟨_, _, _, _, e⟩ <;> cases e
  next b out e =>
    simp only [State.running, bind, Except.bind, pure, Except.pure] at h
    repeat' split at h
    all_goals first
      | contradiction
      | (cases h; rcases kind with ⟨_, _, _, e⟩ | ⟨_, _, e⟩ | ⟨_, _, _, _, e⟩ <;> cases e)
      | (rename_i w
         cases h
         refine ⟨b, _, _, ⟨out, _, e, ?_, ?_, ?_, ?_, ?_, ?_, w, (by assumption), rfl⟩, rfl⟩
         all_goals first | exact Option.eq_none_iff_forall_not_mem.mpr (by assumption) | exact Classical.byContradiction (by assumption))

/-- The queue projection drops exactly one receipt, and uses the monotone
time and the dialog state in force at the start of this turn. -/
theorem State.TransferTurn.fields {s tail : State σ μ ε ρ τ lim} {t : Instant}
    {b : Backend.State σ μ ε ρ lim} {r : Commands.Receipt μ ε} (turn : s.TransferTurn t b r tail) :
    s.backend? = some b ∧ tail.backend? = some b ∧ s.transfers = r :: tail.transfers ∧
    tail.time = max s.time t ∧ tail.asked = s.asked ∧ tail.tells = s.tells ∧
    tail.answers = s.answers ∧ tail.stats = s.stats := by
  obtain ⟨_,_,phase,_,_,_,_,_,_,work,_,rfl⟩ := turn
  exact ⟨by simp [State.backend?,phase],by simp [State.backend?,phase],
    by simp only [State.transfers,work]; rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- A copy, paste or dialog is made only for the first command that waits. -/
theorem State.plan_transfer (s : State σ μ ε ρ τ lim) (t : Instant) :
    (∀ units deadline resume, s.plan t = .ok (.copy units deadline resume) →
      ∃ b r rest c act value, s.backend? = some b ∧ s.transfers = r :: rest ∧
        r.request = .privileged act (.clipboardWrite value) ∧ b.permission (max s.now t) = .ok c ∧
        Clipboard.prepare c r act value = .ok (units, deadline)) ∧
    (∀ most resume, s.plan t = .ok (.paste most resume) →
      ∃ r rest, s.transfers = r :: rest ∧ most = Clipboard.most lim ∧
        ((∃ k, r.request = .clipboardRead k) ∨ ∃ ticket, r.request = .fieldPaste ticket)) ∧
    (∀ serial d deadline next, s.plan t = .ok (.dialog serial d deadline next) →
      ∃ b r rest c act, s.backend? = some b ∧ s.transfers = r :: rest ∧
        r.request = .privileged act (.openDialog d) ∧ b.permission (max s.now t) = .ok c ∧
        Dialog.prepare c r act d = .ok deadline ∧ s.asked = none) := by
  have key : ∀ act, s.plan t = .ok act →
      ((∃ u d k, act = .copy u d k) ∨ (∃ m k, act = .paste m k) ∨ ∃ n d l k, act = .dialog n d l k) →
      ∃ b r rest, s.backend? = some b ∧ s.transfers = r :: rest ∧
        ∃ s' : State σ μ ε ρ τ lim, act = State.issue s' b r ∧ s'.now = max s.now t ∧ s'.asked = s.asked := by
    intro act h kind
    obtain ⟨b,r,tail,turn,eq⟩ := s.plan_issuing t act h kind
    obtain ⟨hb,_,queue,now,same,_⟩ := turn.fields
    exact ⟨b,r,_,hb,queue,tail,eq,now,same⟩
  refine ⟨?_, ?_, ?_⟩
  · intro units deadline resume h
    obtain ⟨b, r, rest, hb, hr, s', e, now, _⟩ := key _ h (.inl ⟨_, _, _, rfl⟩)
    simp only [State.issue, bind, Except.bind] at e
    repeat' split at e
    all_goals first
      | contradiction
      | (rename_i act value q _ _ _ p
         split at p <;> try contradiction
         rename_i c found
         cases e
         exact ⟨b, r, rest, c, act, value, hb, hr, q, now ▸ found, p⟩)
  · intro most resume h
    obtain ⟨b, r, rest, hb, hr, s', e, now, _⟩ := key _ h (.inr (.inl ⟨_, _, rfl⟩))
    simp only [State.issue, bind, Except.bind] at e
    repeat' split at e
    all_goals first
      | contradiction
      | (rename_i k q; cases e; first
          | exact ⟨r, rest, hr, rfl, .inl ⟨k, q⟩⟩
          | exact ⟨r, rest, hr, rfl, .inr ⟨k, q⟩⟩)
  · intro serial d deadline next h
    obtain ⟨b, r, rest, hb, hr, s', e, now, same⟩ := key _ h (.inr (.inr ⟨_, _, _, _, rfl⟩))
    simp only [State.issue, bind, Except.bind] at e
    repeat' split at e
    all_goals first
      | contradiction
      | (rename_i act _ q _ free _ _ p
         split at p <;> try contradiction
         rename_i c found
         cases e
         exact ⟨b, r, rest, c, act, hb, hr, q, now ▸ found, p, by simpa [same] using free⟩)

/-- A read of the clipboard serves the first receipt that waits, and only that one. If it is a paste of a field, a
text that the limits permit is kept with the ticket of this receipt. -/
theorem State.plan_paste {s : State σ μ ε ρ τ lim} {t : Instant} {most : Nat}
    {resume : Option ByteArray → Result (State σ μ ε ρ τ lim)} (plan : s.plan t = .ok (.paste most resume)) :
    ∃ b r tail, s.TransferTurn t b r tail ∧ s.transfers = r :: tail.transfers ∧
      ((∃ k, r.request = .clipboardRead k) ∨ ∃ ticket, r.request = .fieldPaste ticket ∧
        ∀ bytes value, Clipboard.paste lim bytes = .ok value →
          resume (some bytes) = .ok {tail with pasted := tail.pasted ++ [(ticket,value)]}) := by
  obtain ⟨b,r,tail,turn,eq⟩ := s.plan_issuing t _ plan (.inr (.inl ⟨_,_,rfl⟩))
  refine ⟨b,r,tail,turn,turn.fields.2.2.1,?_⟩
  simp only [State.issue,bind,Except.bind] at eq
  repeat' split at eq
  all_goals first
    | contradiction
    | (rename_i k is; cases eq; exact .inl ⟨k,is⟩)
    | (rename_i ticket is
       cases eq
       exact .inr ⟨ticket,is,fun bytes value ok => by dsimp only; rw [ok]⟩)

private theorem picked_ends (s : State σ μ ε ρ τ lim) (d : DialogRequest) (bytes : Option ByteArray) :
    ∃ answer, (s.picked d bytes).asked = none ∧
      (s.picked d bytes).answers = s.answers ++ (s.tells.map (· answer)).toList ∧
      ((∃ b g, bytes = some b ∧ Dialog.selection lim d b = .ok g ∧ answer = .selected g ∧
          (s.picked d bytes).stats.refused = s.stats.refused) ∨
        ((∀ b g, bytes = some b → Dialog.selection lim d b ≠ .ok g) ∧ answer = .failed d ∧
          (s.picked d bytes).stats.refused = s.stats.refused + 1)) := by
  cases bytes with
  | none => exact ⟨.failed d, rfl, rfl, .inr ⟨nofun, rfl, rfl⟩⟩
  | some b =>
    cases e : Dialog.selection lim d b with
    | error _ =>
      refine ⟨.failed d, ?_, ?_, .inr ⟨?_, rfl, ?_⟩⟩
      · simp only [State.picked, e]; rfl
      · simp only [State.picked, e]; rfl
      · intro b' g eq; cases eq; rw [e]; nofun
      · simp only [State.picked, e]; rfl
    | ok g =>
      refine ⟨.selected g, ?_, ?_, .inl ⟨b, g, rfl, e, rfl, ?_⟩⟩ <;> simp only [State.picked, e] <;> rfl

/-- A path is fetched only for the dialog that is shown. Whatever comes, this ends the dialog with one
message and never the run: the grant of `Dialog.selection`, or `.failed` and one more refusal. -/
theorem State.plan_chosen (s : State σ μ ε ρ τ lim) (t : Instant)
    (resume : Option ByteArray → Result (State σ μ ε ρ τ lim)) (h : s.plan t = .ok (.chosen resume)) :
    ∃ serial d, s.asked = some (serial, d) ∧ ∀ bytes, ∃ n answer, resume bytes = .ok n ∧
      n.asked = none ∧ n.answers = s.answers ++ (s.tells.map (· answer)).toList ∧
      ((∃ b g, bytes = some b ∧ Dialog.selection lim d b = .ok g ∧ answer = .selected g ∧
          n.stats.refused = s.stats.refused) ∨
        ((∀ b g, bytes = some b → Dialog.selection lim d b ≠ .ok g) ∧ answer = .failed d ∧
          n.stats.refused = s.stats.refused + 1)) := by
  replace h := s.plan_only t h rfl
  unfold State.planned at h
  dsimp only at h
  split at h
  next => cases h
  next => split at h <;> cases h
  next b out e =>
    simp only [State.running, bind, Except.bind, pure, Except.pure] at h
    repeat' split at h
    all_goals first
      | contradiction
      | (cases h; done)
      | (rename_i o
         cases h
         split at o <;> try contradiction
         refine ⟨_, _, o, fun bytes => ?_⟩
         obtain ⟨answer, all⟩ := picked_ends { s with now := max s.now t } _ bytes
         exact ⟨_, answer, rfl, all⟩)
      | (simp only [State.issue] at h
         repeat' split at h
         all_goals cases h)

/-- A program that follows the user's settings waits for its first record only after it has them. The
answer that gives them is a record that `Appearance.notice?` accepts. -/
theorem State.plan_look (s : State σ μ ε ρ τ lim) (t : Instant) (h : s.backend? = none)
    (f : s.follows = true) (k : s.look = none) :
    (∀ ns resume, s.plan t ≠ .ok (.poll ns resume)) ∧
    ∀ resume, s.plan t = .ok (.follow resume) → ∀ bytes n, resume bytes = .ok n →
      ∃ a, Appearance.notice? bytes = .ok (some a) ∧ n.look = some a := by
  unfold State.backend? at h
  split at h
  next => contradiction
  next no =>
    cases e : s.phase with
    | running x => exact absurd e (no _ _)
    | opening w h title =>
      constructor
      · intro ns resume p
        rcases s.plan_from t p with p | ⟨_, _, p, _⟩ <;> simp only [State.planned, e] at p <;> cases p
      · intro resume p
        replace p := s.plan_only t p rfl
        simp only [State.planned, e] at p; cases p
    | geometry d =>
      constructor
      · intro ns resume p
        rcases s.plan_from t p with p | ⟨_, _, p, _⟩ <;>
          simp [State.planned, e, f, k, pure, Except.pure] at p
      · intro resume p bytes n ok
        replace p := s.plan_only t p rfl
        simp only [State.planned, e, f, k, Option.isNone_none, Bool.and_self, ↓reduceIte, pure, Except.pure,
          Except.ok.injEq, Action.follow.injEq] at p
        subst p
        simp only [State.looked, bind, Except.bind, pure, Except.pure] at ok
        repeat' split at ok
        all_goals first
          | contradiction
          | (rename_i a q; cases ok; exact ⟨_, q, rfl⟩)
          | (rename_i q a r; cases ok; cases r; exact ⟨_, q, rfl⟩)

/-- An input method is turned on only while the focus is in an editor that it may write to. -/
theorem State.plan_ime (s : State σ μ ε ρ τ lim) (t : Instant) (ask : Ime.Ask)
    (next : Result (State σ μ ε ρ τ lim)) (h : s.plan t = .ok (.ime ask next)) (on : ask ≠ {}) :
    ∃ b, s.backend? = some b ∧ ∃ x, Ime.focused b.runtime = some x ∧ s.ime.editor = some x.2 := by
  have issued : ∀ (s' : State σ μ ε ρ τ lim) b r, State.issue s' b r ≠ .ime ask next := by
    intro s' b r e
    simp only [State.issue, bind, Except.bind] at e
    repeat' split at e
    all_goals cases e
  replace h := s.plan_only t h rfl
  unfold State.planned at h
  dsimp only at h
  split at h
  next => cases h
  next => split at h <;> cases h
  next b out e =>
    simp only [State.running, bind, Except.bind, pure, Except.pure] at h
    repeat' split at h
    all_goals first
      | contradiction
      | (cases h
         refine ⟨b, by simp [State.backend?, e], ?_⟩
         simp only [Ime.State.ask] at on
         split at on
         next f => split at on <;> first | exact ⟨_, f, by assumption⟩ | exact absurd rfl on
         next => exact absurd rfl on)
      | (cases h; done)
      | exact absurd (Except.ok.inj h) (issued _ _ _)

/-- The shim gets a tree only after a program has asked for one. -/
theorem State.plan_publish (s : State σ μ ε ρ τ lim) (t : Instant) (tree : Mac.Ax.Publication)
    (next : Result (State σ μ ε ρ τ lim)) (h : s.plan t = .ok (.publish tree next)) :
    s.uia.wanted = true ∧ s.uia.publication = some tree := by
  have issued : ∀ (s' : State σ μ ε ρ τ lim) b r, State.issue s' b r ≠ .publish tree next := by
    intro s' b r e
    simp only [State.issue, bind, Except.bind] at e
    repeat' split at e
    all_goals cases e
  replace h := s.plan_only t h rfl
  unfold State.planned at h
  dsimp only at h
  split at h
  next => cases h
  next => split at h <;> cases h
  next b out e =>
    simp only [State.running, bind, Except.bind, pure, Except.pure] at h
    repeat' split at h
    all_goals first
      | contradiction
      | (rename_i due; cases h; unfold Uia.State.due at due; split at due <;> simp_all; done)
      | (cases h; done)
      | exact absurd (Except.ok.inj h) (issued _ _ _)

/-! ## Only a wait marks the loop -/

/-- Every way in which this work can go on. -/
def _root_.LeanGtk.Backend.Jobs.Work.Every {κ : Type} (P : α → Prop) : Jobs.Work κ μ ε ρ τ α → Prop
  | .ready next | .cancel _ next => P next
  | .effect (late := late) _ resume => (∀ r, P (resume r)) ∧ ∀ x, late = some x → P (x.2 ())
  | .launch _ resume => ∀ handle, P (resume handle)
  | .probe _ resume => ∀ r, P (resume r)
  | .arrived resume => ∀ r, P (resume r)

/-- Every way in which this action can go on. -/
def Action.Every (P : α → Prop) : Action μ ε ρ τ α → Prop
  | .openWindow _ _ _ next | .configure _ next | .dialog _ _ _ next | .ime _ next
  | .publish _ next | .advance next => P next
  | .poll _ resume => ∀ bytes t, P (resume bytes t)
  | .present _ resume => ∀ t, P (resume t)
  | .readback _ resume | .follow resume => ∀ bytes, P (resume bytes)
  | .job work => work.Every P
  | .copy _ _ resume | .pointer _ resume => ∀ done, P (resume done)
  | .paste _ resume | .files _ resume | .chosen resume | .request resume => ∀ bytes, P (resume bytes)
  | .done _ => True

/-- The shape that this action asks for, if it is the one for the mouse pointer. -/
def Action.shape? : Action μ ε ρ τ α → Option PointerShape
  | .pointer shape _ => some shape
  | _ => none

/-- The loop knows the shape that the runtime reported last. Before the first record there is no
runtime, and the shape is the arrow. This holds from the start on, `start_tracks`. -/
def State.Tracks (s : State σ μ ε ρ τ lim) : Prop :=
  (∀ look b t r, s.launch look b t = .ok r → r.1.Tells ∧ ∀ out, r.2.outputs = #[out] →
    r.1.runtime.closed = true ∨ r.1.runtime.pointed = out.pointer.getD .arrow) ∧
  match s.phase with
  | .running (b, _) => b.Tells ∧ (b.runtime.closed = true ∨ s.pointer.wish = b.runtime.pointed)
  | _ => s.pointer = {}

/-- What a turn leaves alone: the mark for late answers, and what is known about the shape. After it the
shim was asked last for `a`. -/
private def Goes (a : PointerShape) (s n : State σ μ ε ρ τ lim) : Prop :=
  n.ear = s.ear ∧ n.pointer.told = a ∧ (s.Tracks → n.Tracks)

/-- The result, if there is one, does so. -/
private def Marked (a : PointerShape) (s : State σ μ ε ρ τ lim) (r : Result (State σ μ ε ρ τ lim)) :
    Prop := ∀ n, r = .ok n → Goes a s n

private theorem marked_ok {a : PointerShape} (s n : State σ μ ε ρ τ lim) (h : Goes a s n) :
    Marked a s (.ok n) := fun _ e => Except.ok.inj e ▸ h

private theorem marked_error {a : PointerShape} (s : State σ μ ε ρ τ lim) (e : Error) :
    Marked a s (.error e) := fun _ h => by cases h

/-- First a small change, then a step. -/
private theorem marked_after {a : PointerShape} {s n : State σ μ ε ρ τ lim}
    {r : Result (State σ μ ε ρ τ lim)} (h : Goes a s n) (m : Marked n.pointer.told n r) : Marked a s r :=
  fun x e => ⟨(m x e).1.trans h.1, (m x e).2.1.trans h.2.1, fun t => (m x e).2.2 (h.2.2 t)⟩

private theorem install_goes (s : State σ μ ε ρ τ lim)
    (x : Backend.State σ μ ε ρ lim × LeanGtk.Backend.Output μ ε)
    (good : s.Tracks → x.1.Tells ∧ ∀ out, x.2.outputs = #[out] →
      x.1.runtime.closed = true ∨ (s.pointer.follow out.pointer).wish = x.1.runtime.pointed) :
    Marked s.pointer.told s (s.install x) := by
  intro n h
  simp only [State.install, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h
       refine ⟨rfl, rfl, fun t => ⟨t.1, (good t).1, (good t).2 _ ?_⟩⟩
       exact Array.toList_inj.mp ‹x.2.outputs.toList = [_]›)

/-- A turn of the running program. -/
private theorem marked_run (s : State σ μ ε ρ τ lim) (b : Backend.State σ μ ε ρ lim) (o)
    (e : s.phase = .running (b, o)) (x) (told : b.Tells → Backend.Told b.runtime x) :
    Marked s.pointer.told s (s.install x) := by
  refine install_goes s x fun t => ?_
  have k := t.2
  simp only [e] at k
  have f := told k.1
  refine ⟨f.1, fun out one => ?_⟩
  have g := f.2 out one
  rcases k.2 with c | c
  · exact .inl (g.over c)
  · exact g.kept.imp id fun g => by rw [g]; simp only [Pointer.State.follow, c]

private theorem marked_step (s : State σ μ ε ρ τ lim) (b) (o) (e : s.phase = .running (b, o)) (input) :
    Marked s.pointer.told s (s.step b input) := by
  simp only [State.step, bind, Except.bind]
  split
  · exact marked_error _ _
  · rename_i h
    exact marked_run s b o e _ (Backend.step_told b input _ h)

private theorem marked_ended (s : State σ μ ε ρ τ lim) (serial) (o) (n : State σ μ ε ρ τ lim)
    (h : s.ended serial o = .ok n) : Goes s.pointer.told s n ∧ n.phase = s.phase := by
  simp only [State.ended, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h; exact ⟨⟨rfl, rfl, id⟩, rfl⟩)

private theorem marked_geometry (s : State σ μ ε ρ τ lim) (d d') (e : s.phase = .geometry d') (bytes) (t) :
    Marked s.pointer.told s (s.geometry d bytes t) := by
  simp only [State.geometry, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
  repeat' split
  all_goals first
    | exact marked_error _ _
    | exact marked_ok _ _ ⟨rfl, rfl, id⟩
    | (rename_i h
       refine marked_after (n := { s with now := _, staged := _ }) ⟨rfl, rfl, id⟩ (install_goes _ _ fun t => ?_)
       have k := t.2
       have g := t.1 _ _ _ _ h
       simp only [e] at k
       refine ⟨g.1, fun out one => (g.2 out one).imp id fun g => ?_⟩
       rw [g]; simp only [Pointer.State.follow, k])

private theorem marked_looked (s : State σ μ ε ρ τ lim) (bytes) :
    Marked s.pointer.told s (s.looked bytes) := by
  simp only [State.looked, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
  repeat' split
  all_goals first
    | exact marked_error _ _
    | exact marked_ok _ _ ⟨rfl, rfl, id⟩

private theorem marked_wake (s : State σ μ ε ρ τ lim) (b) (o) (e : s.phase = .running (b, o)) (bytes) (t) :
    Marked s.pointer.told s (s.wake b bytes t) := by
  simp only [State.wake, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  repeat' split
  all_goals first
    | exact marked_error _ _
    | exact marked_after ⟨rfl, rfl, id⟩ (marked_step _ b o (by exact e) _)
    | (rename_i n _
       have same := marked_ended _ _ _ n ‹State.ended _ _ _ = Except.ok n›
       exact marked_after (n := { n with preferReply := true }) ⟨same.1.1, same.1.2.1, same.1.2.2⟩
         (marked_step _ b o (by exact same.2.trans e) _))

private theorem marked_dropped (s : State σ μ ε ρ τ lim) (b) (o) (e : s.phase = .running (b, o)) (d) (bytes) :
    Marked s.pointer.told s (s.dropped b d bytes) := by
  simp only [State.dropped, bind, Except.bind, pure, Except.pure]
  repeat' split
  all_goals first
    | exact marked_error _ _
    | exact marked_ok _ _ ⟨rfl, rfl, id⟩
    | (rename_i h
       exact marked_after (n := { s with dropping := none }) ⟨rfl, rfl, id⟩
         (marked_run _ b o (by exact e) _ (b.deliver_told _ _ h)))

private theorem act_told (b : Backend.State σ μ ε ρ lim) (d : Mac.Ax.Delivery μ) (x)
    (h : Uia.act b d = .ok x) (t : b.Tells) : Backend.Told b.runtime x := by
  cases d with
  | message pending => exact b.resume_told pending x h t
  | focus id => exact b.focus_told id x h t

private theorem marked_requested (s : State σ μ ε ρ τ lim) (b) (o) (e : s.phase = .running (b, o)) (bytes) :
    Marked s.pointer.told s (s.requested b bytes) := by
  simp only [State.requested, bind, Except.bind, pure, Except.pure]
  repeat' split
  all_goals first
    | exact marked_error _ _
    | exact marked_ok _ _ ⟨rfl, rfl, id⟩
    | (rename_i h; exact marked_run s b o e _ (act_told b _ _ h))

private theorem marked_picked (s : State σ μ ε ρ τ lim) (d) (bytes) :
    Marked s.pointer.told s (.ok (s.picked d bytes)) := by
  intro n h
  cases h
  simp only [State.picked]
  repeat' split
  all_goals exact ⟨rfl, rfl, id⟩

private theorem written_told (b : Backend.State σ μ ε ρ lim) (owner) (text) (x)
    (h : Ime.deliver b owner text = some (.ok x)) (t : b.Tells) : Backend.Told b.runtime x := by
  unfold Ime.deliver at h
  split at h
  · exact b.write_told text x (Option.some.inj h) t
  · cases h

private theorem marked_issue (s : State σ μ ε ρ τ lim) (b) (r) :
    (s.issue b r).Every (Marked s.pointer.told s) ∧ (s.issue b r).shape? = none := by
  simp only [State.issue]
  repeat' split
  all_goals refine ⟨?_, rfl⟩
  all_goals simp only [Action.Every]
  all_goals first
    | exact marked_ok _ _ ⟨rfl, rfl, id⟩
    | (intro x; repeat' split
       all_goals exact marked_ok _ _ ⟨rfl, rfl, id⟩)

/-- Whatever the plan without late answers does, and however it goes on: the mark stays, the shim was
asked last for the shape of this action, if it has one, and the loop knows the shape of the runtime. -/
private theorem State.planned_goes (s : State σ μ ε ρ τ lim) (t : Instant)
    (act : Action μ ε ρ τ (Result (State σ μ ε ρ τ lim))) (h : s.planned t = .ok act) :
    act.Every (Marked (act.shape?.getD s.pointer.told) s) := by
  have after {a} {s' : State σ μ ε ρ τ lim} {act : Action μ ε ρ τ (Result (State σ μ ε ρ τ lim))}
      (g : Goes a s s') (m : act.Every (Marked s'.pointer.told s')) : act.Every (Marked a s) := by
    cases act <;> simp only [Action.Every] at m ⊢
    case job work =>
      cases work <;> simp only [Jobs.Work.Every] at m ⊢
      case effect => exact ⟨fun r => marked_after g (m.1 r), fun x e => marked_after g (m.2 x e)⟩
      all_goals first | exact marked_after g m | exact fun x => marked_after g (m x)
    all_goals first
      | exact marked_after g m
      | exact fun x => marked_after g (m x)
      | exact fun x y => marked_after g (m x y)
  have job : ∀ (s' : State σ μ ε ρ τ lim) (cmd : Jobs.Command Unit μ ε)
      (f : Jobs.State Unit μ ρ τ lim → State σ μ ε ρ τ lim)
      (work : Jobs.Work Unit μ ε ρ τ (Result (State σ μ ε ρ τ lim))),
      (∀ j, Goes s.pointer.told s (f j)) → s'.jobs.issue cmd (fun j => .ok (f j)) = .ok work →
      work.Every (Marked s.pointer.told s) := by
    intro s' cmd f work same h
    have good : ∀ j, Marked s.pointer.told s (.ok (f j)) := fun j => marked_ok _ _ (same j)
    simp only [Jobs.State.issue, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
    repeat' split at h
    all_goals first
      | contradiction
      | (cases h
         first
           | exact good _
           | exact fun _ => good _
           | exact ⟨fun _ => good _, fun x e => by cases e; exact good _⟩)
  have probed : ∀ (j : Jobs.State Unit μ ρ τ lim) (f : Jobs.State Unit μ ρ τ lim → State σ μ ε ρ τ lim),
      (∀ j, Goes s.pointer.told s (f j)) →
      (j.probe (ε := ε) fun j => (.ok (f j) : Result (State σ μ ε ρ τ lim))).Every (Marked s.pointer.told s) := by
    intro j f same r
    dsimp only [Id.run]
    repeat' split
    all_goals exact marked_ok _ _ (same _)
  unfold State.planned at h
  dsimp only at h
  split at h
  next e =>
    cases h
    refine marked_ok _ _ ⟨rfl, rfl, fun k => ⟨k.1, ?_⟩⟩
    have := k.2
    simp only [e] at this
    exact this
  next d e =>
    split at h <;> cases h
    · exact fun _ => marked_after (n := { s with now := _ }) ⟨rfl, rfl, id⟩ (marked_looked _ _)
    · exact fun _ _ => marked_after (n := { s with now := _ }) ⟨rfl, rfl, id⟩ (marked_geometry _ _ d (by exact e) _ _)
  next b out e =>
    simp only [State.running, bind, Except.bind, pure, Except.pure] at h
    repeat' split at h
    all_goals first
      | contradiction
      | (cases h
         first
           | trivial
           | exact marked_ok _ _ ⟨rfl, rfl, id⟩
           | exact fun _ => marked_ok _ _ ⟨rfl, rfl, id⟩
           | exact marked_after ⟨rfl, rfl, id⟩ (marked_step _ b out (by exact e) _)
           | exact marked_error _ _
           | exact marked_after ⟨rfl, rfl, id⟩
               (marked_run _ b out (by exact e) _ (written_told b _ _ _ (by assumption)))
           | exact marked_after ⟨rfl, rfl, id⟩
               (marked_run _ b out (by exact e) _ (b.deliver_told _ _ (by assumption)))
           | (simp only [Action.Every]; intro bytes
              split <;> first | exact marked_ok _ _ ⟨rfl, rfl, id⟩ | exact marked_error _ _)
           | exact probed s.jobs (fun j => { s with now := max s.now t, jobs := j, probed := true })
               fun _ => ⟨rfl, rfl, id⟩
           | (rw [(marked_issue _ _ _).2]
              exact after ⟨rfl, rfl, id⟩ (marked_issue { s with now := _, work := _ } _ _).1)
           | exact fun _ => marked_ok _ _ ⟨rfl, rfl, fun k => ⟨k.1, by
               have := k.2; simp only [e] at this ⊢; exact this⟩⟩
           | exact fun _ => marked_after ⟨rfl, rfl, id⟩ (marked_dropped _ b out (by exact e) _ _)
           | exact fun _ => marked_after ⟨rfl, rfl, id⟩ (marked_requested _ b out (by exact e) _)
           | exact fun _ => marked_after (n := { s with now := _ }) ⟨rfl, rfl, id⟩ (marked_picked _ _ _)
           | exact fun _ _ => marked_after ⟨rfl, rfl, id⟩ (marked_wake _ b out (by exact e) _ _)
           | exact marked_after ⟨rfl, rfl, id⟩ (marked_wake _ b out (by exact e) _ _))
      | (rename_i w; cases h
         exact job s _ (fun j => { s with now := max s.now t, work := _, jobs := j }) _ (fun _ => ⟨rfl, rfl, id⟩) w)

/-- A property that holds for every way in which an action can go on may be weakened. -/
private theorem Action.Every.imp {P Q : α → Prop} (f : ∀ a, P a → Q a) {act : Action μ ε ρ τ α}
    (h : act.Every P) : act.Every Q := by
  cases act <;> simp only [Action.Every] at h ⊢
  case job work =>
    cases work <;> simp only [Jobs.Work.Every] at h ⊢
    case effect => exact ⟨fun r => f _ (h.1 r), fun x e => f _ (h.2 x e)⟩
    all_goals first | exact f _ h | exact fun x => f _ (h x)
  all_goals first
    | exact f _ h
    | exact fun x => f _ (h x)
    | exact fun x y => f _ (h x y)

/-- Whatever the plan without late answers does, and however it goes on, the mark stays. -/
theorem State.planned_ear (s : State σ μ ε ρ τ lim) (t : Instant)
    (act : Action μ ε ρ τ (Result (State σ μ ε ρ τ lim))) (h : s.planned t = .ok act) :
    act.Every fun r => ∀ n, r = .ok n → n.ear = s.ear :=
  (s.planned_goes t act h).imp fun _ m n e => (m n e).1

/-- The same for the plan of the loop, but the mark may change: whatever an action does, the shim was
asked last for its shape, if it has one, and the loop knows the shape of the runtime. -/
theorem State.plan_tracks (s : State σ μ ε ρ τ lim) (t : Instant)
    (act : Action μ ε ρ τ (Result (State σ μ ε ρ τ lim))) (h : s.plan t = .ok act) :
    act.Every fun r => ∀ n, r = .ok n →
      n.pointer.told = act.shape?.getD s.pointer.told ∧ (s.Tracks → n.Tracks) := by
  have plain : s.planned t = .ok act → _ := fun h =>
    (s.planned_goes t act h).imp fun _ m n e => (m n e).2
  unfold State.plan at h
  split at h
  · exact plain h
  · split at h
    · cases h
      intro r n e
      cases r <;> cases e <;> exact ⟨rfl, id⟩
    · exact plain h
  · split at h
    · rename_i p
      cases h
      exact (s.planned_goes t _ p).imp fun _ m n e => (m n e).2
    · exact plain h

/-- A shape is asked for only if it is not the one that was asked for last, and only the shape that was
reported last. A frame and the settings of the window go first. -/
theorem State.plan_shape (s : State σ μ ε ρ τ lim) (t : Instant) (shape : PointerShape)
    (resume : Bool → Result (State σ μ ε ρ τ lim)) (h : s.plan t = .ok (.pointer shape resume)) :
    shape = s.pointer.wish ∧ shape ≠ s.pointer.told ∧ (∃ b, s.backend? = some b) ∧
    ∃ n, resume true = .ok n ∧ n.stats = s.stats ∧ n.pointer.due = none ∧
      resume false = .ok (n.refuse (.unsupported "Win32 mouse pointer")) := by
  have issued : ∀ (s' : State σ μ ε ρ τ lim) b r, State.issue s' b r ≠ .pointer shape resume := by
    intro s' b r e
    have := (marked_issue s' b r).2
    rw [e] at this
    cases this
  replace h := s.plan_only t h rfl
  unfold State.planned at h
  dsimp only at h
  split at h
  next => cases h
  next => split at h <;> cases h
  next b out e =>
    simp only [State.running, bind, Except.bind, pure, Except.pure] at h
    repeat' split at h
    all_goals first
      | contradiction
      | (rename_i due
         cases h
         simp only [Pointer.State.due] at due
         split at due <;> cases due
         rename_i ne
         exact ⟨rfl, ne, ⟨b, by simp [State.backend?, e]⟩, _, rfl, rfl, by simp [Pointer.State.due], rfl⟩)
      | (cases h; done)
      | exact absurd (Except.ok.inj h) (issued _ _ _)

/-- A changed shape is handed over once the frame is shown and the window has its settings. -/
theorem State.plan_due (s : State σ μ ε ρ τ lim) (t : Instant) (shape : PointerShape)
    (h : s.pointer.due = some shape) (b) (k : s.backend? = some b) (o : s.owed = none)
    (u : s.unchecked = none) (w : s.unset = none) : ∃ resume, s.plan t = .ok (.pointer shape resume) := by
  unfold State.backend? at k
  split at k
  next b out e =>
    simp only [State.owed, State.unchecked, State.unset, e] at o u w
    split at w
    next same =>
      exact ⟨_, s.plan_same t (by
        simp only [State.planned, State.running, e, o, u, ne_eq, same, not_true_eq_false, ↓reduceIte, h]
        rfl) rfl⟩
    next => contradiction
  next => contradiction

/-- So the loop neither waits nor ends before that. -/
theorem State.plan_asked (s : State σ μ ε ρ τ lim) (t : Instant) (b) (k : s.backend? = some b)
    (h : (∃ ns resume, s.plan t = .ok (.poll ns resume)) ∨ ∃ stats, s.plan t = .ok (.done stats)) :
    s.pointer.told = s.pointer.wish := by
  cases due : s.pointer.due with
  | none =>
    simp only [Pointer.State.due] at due
    split at due
    · exact Eq.symm ‹_›
    · cases due
  | some shape =>
    exfalso
    have other : ∃ act, s.plan t = .ok act ∧ (∀ ns resume, act ≠ .poll ns resume) ∧
        ∀ stats, act ≠ .done stats := by
      cases u : s.unchecked with
      | some g => obtain ⟨_, e⟩ := s.plan_unchecked t g u; exact ⟨_, e, nofun, nofun⟩
      | none => cases o : s.owed with
        | some f => obtain ⟨_, e, _⟩ := (s.plan_owed t f o).2 u; exact ⟨_, e, nofun, nofun⟩
        | none => cases w : s.unset with
          | some w' => obtain ⟨_, e, _⟩ := s.plan_unset t w' w o u; exact ⟨_, e, nofun, nofun⟩
          | none => obtain ⟨_, e⟩ := s.plan_due t shape due b k o u w; exact ⟨_, e, nofun, nofun⟩
    obtain ⟨act, e, wait, stop⟩ := other
    rcases h with ⟨ns, resume, h⟩ | ⟨stats, h⟩ <;> rw [e] at h
    · exact wait _ _ (Except.ok.inj h)
    · exact stop _ (Except.ok.inj h)

/-- The shape of a running window, for a state that `State.Tracks`. -/
theorem State.Tracks.shape {s : State σ μ ε ρ τ lim} (h : s.Tracks) (b) (k : s.backend? = some b) :
    b.runtime.closed = true ∨ s.pointer.wish = b.runtime.pointed := by
  have g := h.2
  unfold State.backend? at k
  split at k
  next e => cases k; simp only [e] at g; exact g.2
  next => cases k

/-- The same moment, but one more effect waits for a late answer. -/
def State.owing (s : State σ μ ε ρ τ lim) (id : EffectId) : State σ μ ε ρ τ lim :=
  { s with jobs := s.jobs.answer () id .later }

/-- It does not shorten the wait. -/
theorem State.planned_owing (s : State σ μ ε ρ τ lim) (id : EffectId) (t : Instant) (ns : UInt64)
    (resume : Option ByteArray → Instant → Result (State σ μ ε ρ τ lim))
    (h : s.planned t = .ok (.poll ns resume)) :
    ∃ again, (s.owing id).planned t = .ok (.poll ns again) := by
  have issued : ∀ (s' : State σ μ ε ρ τ lim) b r, State.issue s' b r ≠ .poll ns resume := by
    intro s' b r e
    simp only [State.issue, bind, Except.bind] at e
    repeat' split at e
    all_goals cases e
  have running : (s.jobs.answer () id .later).running = s.jobs.running := rfl
  have pending : (s.jobs.answer () id .later).pending = s.jobs.pending := rfl
  unfold State.planned State.owing at *
  dsimp only at h ⊢
  split at h
  next => cases h
  next e =>
    split at h
    · cases h
    · rename_i c; simp only [e, c]; cases h; exact ⟨_, rfl⟩
  next b out e =>
    simp only [e, State.running, bind, Except.bind, pure, Except.pure, running, pending] at h ⊢
    repeat' split at h
    all_goals first
      | (cases h; done)
      | exact absurd (Except.ok.inj h) (issued _ _ _)
      | (cases h
         repeat' split
         all_goals first
           | exact ⟨_, rfl⟩
           | contradiction
           | (simp_all; done))

/-- A loop starts with nothing to ask. -/
theorem start_ear (p : Program σ μ ε ρ) (cfg : Config μ lim) (mode : Runtime.Mode μ)
    (s : State σ μ ε ρ τ lim) (h : start p cfg mode = .ok s) : s.ear = .asleep := by
  simp only [start, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h; rfl)

/-- It starts with the arrow, and it knows the shape of the runtime from then on. -/
theorem start_tracks (p : Program σ μ ε ρ) (cfg : Config μ lim) (mode : Runtime.Mode μ)
    (s : State σ μ ε ρ τ lim) (h : start p cfg mode = .ok s) : s.pointer = {} ∧ s.Tracks := by
  simp only [start, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h; exact ⟨rfl, fun _ b t r ok => Backend.start_told p _ b mode t r ok, rfl⟩)

/-! ## Pastes into a text field -/

/-- Texts that were read from the clipboard for a text field and that the router does not have yet, each
with its ticket. -/
def State.texts (s : State σ μ ε ρ τ lim) : List (Nat × String) := s.pasted

/-- The tickets of all pastes for a text field that an input left as work, in order. -/
def State.tickets (s : State σ μ ε ρ τ lim) : List Nat := s.transfers.filterMap (·.request.ticket?)

/-- The ticket of the paste whose turn it is, if the next work that an input left is one for a text field. -/
def State.pasting? (s : State σ μ ε ρ τ lim) : Option Nat :=
  match s.work with
  | .inr r :: _ => r.request.ticket?
  | _ => none

/-- The window runs and its end has begun. -/
def State.ending (s : State σ μ ε ρ τ lim) : Bool :=
  s.backend?.any fun b => b.runtime.closed || b.runtime.closing

/-- What one turn may do to the texts for a text field: nothing; put the text of one finished read at the
end, with the ticket of the paste whose turn it was; give the first text to the router of the window and take
it off; or drop them because the window is ending. No message comes from any of it. -/
def State.Pastes (s : State σ μ ε ρ τ lim) (act : Action μ ε ρ τ (Result (State σ μ ε ρ τ lim)))
    (n : State σ μ ε ρ τ lim) : Prop :=
  n.texts = s.texts ∨
  (∃ ticket most resume bytes text, s.pasting? = some ticket ∧ act = .paste most resume ∧
    resume (some bytes) = .ok n ∧ Clipboard.paste lim bytes = .ok text ∧
    n.texts = s.texts ++ [(ticket, text)] ∧ n.answers = s.answers) ∨
  (∃ ticket text rest b out, s.texts = (ticket, text) :: rest ∧ n.texts = rest ∧ s.backend? = some b ∧
    Backend.step b (.pasted ticket text) = .ok out ∧ n.backend? = some out.1 ∧ n.answers = s.answers) ∨
  (s.ending = true ∧ n.texts = [])

/-- The result, if there is one, has these texts. -/
private def Still (s : State σ μ ε ρ τ lim) (r : Result (State σ μ ε ρ τ lim)) : Prop :=
  ∀ n, r = .ok n → n.pasted = s.pasted

private theorem still_of {s : State σ μ ε ρ τ lim} (t : State σ μ ε ρ τ lim) (h : t.pasted = s.pasted) :
    Still s (.ok t) := fun _ e => by cases e; exact h

private theorem still_error (s : State σ μ ε ρ τ lim) (e : Error) : Still s (.error e) :=
  fun _ h => by cases h

/-- Taking over a budget changes neither the messages that wait nor the texts for the field. -/
private theorem install_keeps (s n : State σ μ ε ρ τ lim) (x) (h : s.install x = .ok n) :
    n.pasted = s.pasted ∧ n.replies = s.replies ∧ n.backend? = some x.1 := by
  simp only [State.install, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h; exact ⟨rfl, rfl, rfl⟩)

private theorem install_still {s : State σ μ ε ρ τ lim} (t : State σ μ ε ρ τ lim) (h : t.pasted = s.pasted)
    (x) : Still s (t.install x) := fun n e => (install_keeps t n x e).1.trans h

private theorem step_still {s : State σ μ ε ρ τ lim} (t : State σ μ ε ρ τ lim) (h : t.pasted = s.pasted)
    (b) (input) : Still s (t.step b input) := by
  simp only [State.step, bind, Except.bind]
  split
  · exact still_error _ _
  · exact install_still _ h _

private theorem ended_still (s : State σ μ ε ρ τ lim) (serial) (o) (n : State σ μ ε ρ τ lim)
    (h : s.ended serial o = .ok n) : n.pasted = s.pasted := by
  simp only [State.ended, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h; rfl)

private theorem wake_still (s : State σ μ ε ρ τ lim) (b) (bytes) (t) : Still s (s.wake b bytes t) := by
  simp only [State.wake, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  repeat' split
  all_goals first
    | with_reducible exact still_error _ _
    | exact step_still _ rfl _ _
    | (rename_i n _
       have same := ended_still _ _ _ n ‹State.ended _ _ _ = Except.ok n›
       exact step_still _ (by exact same) _ _)

private theorem geometry_still (s : State σ μ ε ρ τ lim) (d) (bytes) (t) : Still s (s.geometry d bytes t) := by
  simp only [State.geometry, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
  repeat' split
  all_goals first
    | exact still_error _ _
    | exact still_of _ rfl
    | exact install_still _ rfl _

private theorem looked_still (s : State σ μ ε ρ τ lim) (bytes) : Still s (s.looked bytes) := by
  simp only [State.looked, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
  repeat' split
  all_goals first
    | exact still_error _ _
    | exact still_of _ rfl

private theorem dropped_still (s : State σ μ ε ρ τ lim) (b) (d) (bytes) : Still s (s.dropped b d bytes) := by
  simp only [State.dropped, bind, Except.bind, pure, Except.pure]
  repeat' split
  all_goals first
    | exact still_error _ _
    | exact still_of _ rfl
    | exact install_still _ rfl _

private theorem requested_still (s : State σ μ ε ρ τ lim) (b) (bytes) : Still s (s.requested b bytes) := by
  simp only [State.requested, bind, Except.bind, pure, Except.pure]
  repeat' split
  all_goals first
    | exact still_error _ _
    | exact still_of _ rfl
    | exact install_still _ rfl _

private theorem picked_still (s : State σ μ ε ρ τ lim) (d) (bytes) : (s.picked d bytes).pasted = s.pasted := by
  simp only [State.picked]
  repeat' split
  all_goals rfl

/-- What holds for every way a turn goes on. -/
private def Handled (s : State σ μ ε ρ τ lim) (act : Action μ ε ρ τ (Result (State σ μ ε ρ τ lim))) : Prop :=
  act.Every fun r => ∀ n, r = .ok n → s.Pastes act n

private theorem handled {s : State σ μ ε ρ τ lim} {act : Action μ ε ρ τ (Result (State σ μ ε ρ τ lim))}
    (a : act.Every (Still s)) : Handled s act := a.imp fun _ g n e => .inl (g n e)

private theorem handled_issue (s t : State σ μ ε ρ τ lim) (b) (r) (a : t.pasted = s.pasted)
    (q : t.replies = s.replies) (turn : s.pasting? = r.request.ticket?) : Handled s (t.issue b r) := by
  simp only [State.issue]
  repeat' split
  all_goals first
    | exact handled (still_of _ a)
    | (refine handled fun done => ?_
       dsimp only
       split <;> exact still_of _ a)
    | (rename_i ticket asked
       intro bytes n e
       cases bytes with
       | none => cases e; exact .inl a
       | some bytes =>
         dsimp only at e
         cases p : Clipboard.paste lim bytes with
         | error => rw [p] at e; cases e; exact .inl a
         | ok text =>
           have same := e
           rw [p] at e
           cases e
           first
             | exact .inl a
             | exact .inr (.inl ⟨ticket, _, _, bytes, text, by rw [turn, asked]; rfl, rfl, same, p,
                 by simp [State.texts, a], q⟩))

private theorem State.planned_pastes (s : State σ μ ε ρ τ lim) (t : Instant)
    (act : Action μ ε ρ τ (Result (State σ μ ε ρ τ lim))) (h : s.planned t = .ok act) : Handled s act := by
  have job : ∀ (cmd : Jobs.Command Unit μ ε) (f : Jobs.State Unit μ ρ τ lim → State σ μ ε ρ τ lim)
      (work : Jobs.Work Unit μ ε ρ τ (Result (State σ μ ε ρ τ lim))),
      (∀ j, (f j).pasted = s.pasted) → s.jobs.issue cmd (fun j => .ok (f j)) = .ok work →
      work.Every (Still s) := by
    intro cmd f work same h
    have good : ∀ j, Still s (.ok (f j)) := fun j => still_of _ (same j)
    simp only [Jobs.State.issue, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
    repeat' split at h
    all_goals first
      | contradiction
      | (cases h
         first
           | exact good _
           | exact fun _ => good _
           | exact ⟨fun _ => good _, fun x e => by cases e; exact good _⟩)
  unfold State.planned at h
  dsimp only at h
  split at h
  next => cases h; exact handled (still_of _ rfl)
  next =>
    split at h <;> cases h
    · exact handled (s := s) fun _ => looked_still { s with now := _ } _
    · exact handled (s := s) fun _ _ => geometry_still { s with now := _ } _ _ _
  next b out e =>
    have at_ : s.backend? = some b := by simp [State.backend?, e]
    simp only [State.running, bind, Except.bind, pure, Except.pure] at h
    repeat' split at h
    all_goals first
      | contradiction
      | (cases h
         first
           | trivial
           | (rename_i over
              intro n e'
              cases e'
              exact .inr (.inr (.inr ⟨by simp only [State.ending, at_]; exact over, rfl⟩)))
           | (rename_i ticket text rest q _
              intro n e'
              simp only [State.step, bind, Except.bind] at e'
              split at e'
              · cases e'
              · rename_i x stepped
                have k := install_keeps _ n _ e'
                exact .inr (.inr (.inl ⟨ticket, text, rest, b, x, q, k.1, at_, stepped, k.2.2, k.2.1⟩)))
           | exact handled (still_of _ rfl)
           | exact handled (still_error _ _)
           | exact handled fun _ => still_of _ rfl
           | exact handled (step_still _ rfl _ _)
           | exact handled (install_still _ rfl _)
           | (refine handled fun bytes => ?_
              dsimp only
              split <;> first | exact still_of _ rfl | exact still_error _ _)
           | (refine handled fun r => ?_
              dsimp only [Id.run]
              repeat' split
              all_goals exact still_of _ rfl)
           | exact handled fun _ => dropped_still { s with now := _ } _ _ _
           | exact handled fun _ => requested_still { s with now := _ } _ _
           | exact handled fun _ => still_of _ (picked_still { s with now := _ } _ _)
           | exact handled fun _ _ => wake_still { s with now := _ } _ _ _
           | exact handled (wake_still { s with now := _ } _ _ _)
           | (rename_i w; exact handled_issue s _ _ _ rfl rfl (by simp only [State.pasting?, w])))
      | (rename_i w; cases h
         exact handled (job _ (fun j => { s with now := max s.now t, work := _, jobs := j }) _ (fun _ => rfl) w))

/-- One turn does to the texts for a text field what `State.Pastes` says, whatever the host answers. -/
theorem State.plan_pastes (s : State σ μ ε ρ τ lim) (t : Instant)
    (act : Action μ ε ρ τ (Result (State σ μ ε ρ τ lim))) (h : s.plan t = .ok act) :
    act.Every fun r => ∀ n, r = .ok n → s.Pastes act n := by
  rcases s.plan_from t h with h | ⟨ns, resume, p, ⟨e, _⟩ | ⟨_, rfl⟩⟩
  · exact s.planned_pastes t act h
  · unfold State.plan at h
    simp only [e, p] at h
    cases h
    intro r n e
    cases r <;> cases e <;> exact .inl rfl
  · intro bytes t n e
    refine (s.planned_pastes _ _ p bytes t n e).imp id (Or.imp ?_ id)
    rintro ⟨_, _, _, _, _, _, x, _⟩
    cases x

private theorem issue_read (s : State σ μ ε ρ τ lim) (b) (r) (most) (resume) (ticket : Nat)
    (h : s.issue b r = .paste most resume) (turn : r.request.ticket? = some ticket) :
    most = Clipboard.most lim ∧ ∀ bytes, ∃ n, resume bytes = .ok n ∧ n.phase = s.phase ∧
      n.replies = s.replies ∧ n.work = s.work ∧
      match bytes.map (Clipboard.paste lim) with
      | some (.ok text) => n.texts = s.texts ++ [(ticket, text)] ∧ n.stats = s.stats
      | some (.error _) => n.texts = s.texts ∧ n.stats = s.stats.refuse [LeanGtk.Clipboard.noText]
      | none => n.texts = s.texts ∧ n.stats = s.stats := by
  simp only [State.issue] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h; done)
    | (rename_i asked
       rw [asked] at turn
       cases turn
       done)
    | (rename_i asked
       rw [asked] at turn
       cases turn
       cases h
       refine ⟨rfl, fun bytes => ?_⟩
       cases bytes with
       | none => exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩
       | some bytes =>
         simp only [Option.map_some]
         cases Clipboard.paste lim bytes <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩)

/-- The read for a text field is over with its answer, whatever that is. A text within the limits waits for
the router with the ticket of the request. A refused one is counted, and no text leaves no trace. -/
theorem State.plan_read (s : State σ μ ε ρ τ lim) (t : Instant) (most : Nat)
    (resume : Option ByteArray → Result (State σ μ ε ρ τ lim)) (ticket : Nat)
    (h : s.plan t = .ok (.paste most resume)) (turn : s.pasting? = some ticket) :
    most = Clipboard.most lim ∧ ∀ bytes, ∃ n, resume bytes = .ok n ∧ n.backend? = s.backend? ∧
      n.answers = s.answers ∧ s.tickets = ticket :: n.tickets ∧
      match bytes.map (Clipboard.paste lim) with
      | some (.ok text) => n.texts = s.texts ++ [(ticket, text)] ∧ n.stats = s.stats
      | some (.error _) => n.texts = s.texts ∧ n.stats = s.stats.refuse [LeanGtk.Clipboard.noText]
      | none => n.texts = s.texts ∧ n.stats = s.stats := by
  replace h := s.plan_only t h rfl
  unfold State.planned at h
  dsimp only at h
  split at h
  next => cases h
  next => split at h <;> cases h
  next b out e =>
    simp only [State.running, bind, Except.bind, pure, Except.pure] at h
    repeat' split at h
    all_goals first
      | contradiction
      | (cases h; done)
      | (rename_i r rest w
         have asked : r.request.ticket? = some ticket := by simpa only [State.pasting?, w] using turn
         obtain ⟨m, all⟩ := issue_read _ _ _ _ _ ticket (Except.ok.inj h) asked
         refine ⟨m, fun bytes => ?_⟩
         obtain ⟨n, ok, phase, replies, work, texts⟩ := all bytes
         refine ⟨n, ok, by simp only [State.backend?, phase], replies, ?_, texts⟩
         simp only [State.tickets, State.transfers, w, work, List.filterMap_cons, asked])

/-- A loop starts with no paste. -/
theorem start_texts (p : Program σ μ ε ρ) (cfg : Config μ lim) (mode : Runtime.Mode μ)
    (s : State σ μ ε ρ τ lim) (h : start p cfg mode = .ok s) : s.tickets = [] ∧ s.texts = [] := by
  simp only [start, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h; exact ⟨rfl, rfl⟩)

/-- Taking over an input leaves the pastes that the router asked for in it, in order. -/
theorem State.install_tickets (s n : State σ μ ε ρ τ lim) (b : Backend.State σ μ ε ρ lim)
    (o : LeanGtk.Backend.Output μ ε) (out : HostOutput μ ε) (one : o.outputs = #[out])
    (h : s.install (b, o) = .ok n) : n.tickets = out.records.filterMap (·.request.ticket?) := by
  rw [State.tickets, s.install_transfers n b o out one h, List.filterMap_filter]
  congr 1
  funext r
  cases e : r.request with
  | privileged _ op => cases op <;> simp [serviced, Commands.Request.ticket?]
  | _ => simp [serviced, Commands.Request.ticket?]

/-- An open window does not wait for input while the clipboard is still to be read for a text field, or
while the router does not have a text that was read. -/
theorem State.plan_unpasted (s : State σ μ ε ρ τ lim) (t : Instant) (ns : UInt64)
    (resume : Option ByteArray → Instant → Result (State σ μ ε ρ τ lim))
    (h : s.plan t = .ok (.poll ns resume)) (opened : s.backend?.isSome) : s.tickets = [] ∧ s.texts = [] := by
  have waits : ∃ ns, s.planned t = .ok (.poll ns resume) := by
    rcases s.plan_from t h with h | ⟨_, _, p, ⟨_, _, e⟩ | ⟨_, e⟩⟩
    · exact ⟨_, h⟩
    · cases e
    · cases e; exact ⟨_, p⟩
  obtain ⟨ns, h⟩ := waits
  have issued : ∀ (s' : State σ μ ε ρ τ lim) b r, State.issue s' b r ≠ .poll ns resume := by
    intro s' b r e
    simp only [State.issue, bind, Except.bind] at e
    repeat' split at e
    all_goals cases e
  unfold State.planned at h
  dsimp only at h
  split at h
  next => cases h
  next e => simp [State.backend?, e] at opened
  next b out e =>
    simp only [State.running, bind, Except.bind, pure, Except.pure] at h
    repeat' split at h
    all_goals first
      | contradiction
      | (cases h; done)
      | exact absurd (Except.ok.inj h) (issued _ _ _)
      | (refine ⟨?_, ?_⟩
         · cases work : s.work with
           | nil => simp [State.tickets, State.transfers, work]
           | cons w rest => cases w <;> simp_all
         · cases texts : s.pasted with
           | nil => exact texts
           | cons one rest => obtain ⟨ticket, text⟩ := one; simp_all)

/-- The native operations. Every one is called from the client only, one at a time. -/
structure Ops (m : Type → Type) (μ ε ρ τ : Type) where
  /-- Monotone time in nanoseconds. -/
  now : m Instant
  /-- Open the window with a content of this size in logical pixels. -/
  openWindow : UInt32 → UInt32 → String → m Unit
  /-- Give the open window its title, bounds and full screen. -/
  configure : Settings → m Unit
  /-- Destroy the window and end its thread. -/
  closeWindow : m Unit
  /-- Wait at most so many nanoseconds for one record. `forever` waits without a timer. With
  `jobs.arrived`, another thread must be able to end this wait and the next one after it has handed over
  an answer. The answer is then `none`, as after a wait that is over. -/
  next : UInt64 → m (Option ByteArray)
  /-- Width and height of the picture, the first row, and whole rows from there, perhaps none. The
  rows outside keep what they had, unless the size is new; then all rows are given. -/
  present : UInt32 → UInt32 → UInt32 → ByteArray → m Unit
  /-- The picture that the window holds, of this width and height. -/
  readback : UInt32 → UInt32 → m ByteArray
  /-- Put this UTF-16 on the clipboard, unless the time is past the deadline, also after waiting for
  the clipboard. False if it is not there. -/
  copy : ByteArray → UInt64 → m Bool
  /-- The clipboard's UTF-16 up to the first zero, at most two bytes more than the bound. -/
  paste : Nat → m (Option ByteArray)
  /-- The names of the drop with this number, each with a zero at its end. -/
  files : UInt32 → m (Option ByteArray)
  /-- Show a dialog with this number for this request, unless the time is past the deadline. It
  returns at once; a record tells the end. -/
  dialog : UInt32 → DialogRequest → UInt64 → m Unit
  /-- The path that the user chose last, once. -/
  chosen : m (Option ByteArray)
  /-- The user's settings as a record, and from now on a record for every change. -/
  appearance : m ByteArray
  /-- Which editor an input method writes to, if any, and the place of its caret. -/
  ime : Ime.Ask → m Unit
  /-- Replace the tree for screen readers: its number, and its views from the root down. -/
  publish : UInt64 → Mac.Ax.Rows → m Unit
  /-- The oldest request for an action, once. -/
  request : m (Option ByteArray)
  /-- Tasks and application effects. -/
  jobs : Jobs.Ops m μ ε ρ τ
  /-- Give the mouse pointer this shape while it is over the content, at once and from now on. A new
  window has the arrow. False if the system refused; the shape before stays, and the loop counts it.
  Without this call the pointer keeps the arrow and nothing is counted. -/
  pointer : Option (PointerShape → m Bool) := none

variable {m : Type → Type} [Monad m]

/-- Carry out one turn. The statistics are on the left at the end, the next state on the right.
Native exceptions go to the host. -/
def perform (ops : Ops m μ ε ρ τ) (s : State σ μ ε ρ τ lim) :
    m (Result (Sum Stats (State σ μ ε ρ τ lim))) := do
  match s.plan (← ops.now) with
  | .error e => return .error e
  | .ok action =>
    let result ← match action with
      | .done stats => return .ok (.inl stats)
      | .advance next => pure next
      | .job work => Jobs.perform ops.jobs work
      | .copy units deadline resume => do pure (resume (← ops.copy units deadline))
      | .files serial resume => do pure (resume (← ops.files serial))
      | .dialog serial d deadline next => do ops.dialog serial d deadline; pure next
      | .chosen resume => do pure (resume (← ops.chosen))
      | .follow resume => do pure (resume (← ops.appearance))
      | .pointer shape resume => match ops.pointer with
        | some ask => do pure (resume (← ask shape))
        | none => pure (resume true)
      | .ime ask next => do ops.ime ask; pure next
      | .publish tree next => do ops.publish tree.revision tree.rows; pure next
      | .request resume => do pure (resume (← ops.request))
      | .paste most resume => do pure (resume (← ops.paste most))
      | .openWindow w h title next => do ops.openWindow w h title; pure next
      | .configure settings next => do ops.configure settings; pure next
      | .present f resume => do
        ops.present f.image.w.toUInt32 f.image.h.toUInt32 f.row.toUInt32 f.rows
        pure (resume (← ops.now))
      | .readback f resume => do
        pure (resume (← ops.readback f.image.w.toUInt32 f.image.h.toUInt32))
      | .poll ns resume => do
        let bytes ← ops.next ns
        let next := resume bytes (← ops.now)
        pure (next.map (·.hear ops.jobs.arrived.isSome))
    return Sum.inr <$> result

/-- What the host answers to application work leads to one of its ways. -/
private theorem perform_every {ω : Type} (P : α → Prop) (ops : Jobs.Ops (EStateM Error ω) μ ε ρ τ)
    (work : Jobs.Work Unit μ ε ρ τ α) (good : work.Every P) (u v : ω) (r : α)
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
    simp only [Jobs.Work.Every] at good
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

/-- One turn of the loop from `s` to `n`: an action of the plan at some time and one way in which it goes
on. After a wait the loop may also note that it has to ask for late answers. -/
def Turn (s n : State σ μ ε ρ τ lim) (act : Action μ ε ρ τ (Result (State σ μ ε ρ τ lim))) : Prop :=
  ∃ t next, s.plan t = .ok act ∧ act.Leads next ∧ (n = next ∨ ∃ asks, n = next.hear asks)

/-- What the driver runs is such a turn, whatever the host does. Without late answers nothing is noted. -/
theorem perform_turn {ω : Type} (ops : Ops (EStateM Error ω) μ ε ρ τ) (s n : State σ μ ε ρ τ lim)
    (w v : ω) (h : (perform ops s).run w = .ok (.ok (.inr n)) v) :
    ∃ t act next, s.plan t = .ok act ∧ act.Leads next ∧
      (n = next ∨ n = next.hear ops.jobs.arrived.isSome) := by
  have inner : ∀ r : Result (State σ μ ε ρ τ lim),
      (Sum.inr (α := Stats) <$> r) = .ok (.inr n) → r = .ok n := by
    intro r h
    cases r with
    | error => cases h
    | ok => cases h; rfl
  simp only [perform, bind, EStateM.bind, EStateM.run, pure] at h
  cases now : ops.now w with
  | error => simp only [now] at h; cases h
  | ok t u =>
    simp only [now] at h
    cases p : s.plan t with
    | error => simp only [p] at h; cases h
    | ok act =>
      simp only [p] at h
      suffices ∃ next, act.Leads next ∧ (n = next ∨ n = next.hear ops.jobs.arrived.isSome) by
        obtain ⟨next, k⟩ := this; exact ⟨t, act, next, p, k⟩
      cases act
      case job =>
        simp only [EStateM.bind, EStateM.pure] at h
        split at h
        · rename_i r _ k
          exact ⟨n, fun P good => inner r (EStateM.Result.ok.inj h).1 ▸ perform_every P _ _ good _ _ r k, .inl rfl⟩
        · contradiction
      case done => cases h
      case pointer shape resume =>
        cases call : ops.pointer with
        | none =>
          simp only [call, EStateM.bind, EStateM.pure] at h
          exact ⟨n, fun P good => inner _ (EStateM.Result.ok.inj h).1 ▸ good _, .inl rfl⟩
        | some ask =>
          simp only [call, EStateM.bind, EStateM.pure] at h
          split at h
          · exact ⟨n, fun P good => inner _ (EStateM.Result.ok.inj h).1 ▸ good _, .inl rfl⟩
          · contradiction
      case poll ns resume =>
        simp only [EStateM.bind, EStateM.pure] at h
        split at h
        · split at h
          · rename_i bytes _ _ _ now' _ _
            have k := inner _ (EStateM.Result.ok.inj h).1
            cases f : resume bytes now' with
            | error => rw [f] at k; cases k
            | ok next => rw [f] at k; cases k; exact ⟨next, fun P good => f ▸ good _ _, .inr rfl⟩
          · contradiction
        · contradiction
      all_goals simp only [EStateM.bind, EStateM.pure] at h
      all_goals repeat' split at h
      all_goals first
        | contradiction
        | (have k := inner _ (EStateM.Result.ok.inj h).1
           first
             | exact ⟨n, fun P good => k ▸ good, .inl rfl⟩
             | exact ⟨n, fun P good => k ▸ good _, .inl rfl⟩)

/-- On a host without late answers a turn leaves the loop unmarked, whatever the host does. -/
theorem perform_ear {ω : Type} (ops : Ops (EStateM Error ω) μ ε ρ τ) (s n : State σ μ ε ρ τ lim)
    (w v : ω) (none : ops.jobs.arrived = none) (e : s.ear = .asleep)
    (h : (perform ops s).run w = .ok (.ok (.inr n)) v) : n.ear = .asleep := by
  obtain ⟨t, act, next, p, leads, same⟩ := perform_turn ops s n w v h
  simp only [State.plan, e] at p
  have k := (leads _ (s.planned_ear t act p) next rfl).trans e
  rcases same with rfl | rfl
  · exact k
  · simp only [State.hear, none, k]; rfl

/-- One turn: the shim was asked last for the shape of the action, if it has one, and the loop still
knows the shape of the runtime. -/
theorem Turn.tracks {s n : State σ μ ε ρ τ lim} {act : Action μ ε ρ τ (Result (State σ μ ε ρ τ lim))}
    (h : Turn s n act) : n.pointer.told = act.shape?.getD s.pointer.told ∧ (s.Tracks → n.Tracks) := by
  obtain ⟨t, next, p, leads, same⟩ := h
  have k := leads _ (s.plan_tracks t act p) next rfl
  rcases same with rfl | ⟨_, rfl⟩
  · exact k
  · exact k

/-- Only an action for the pointer uses the call for it. So on a host without it, or one where it fails,
every other turn is the same. -/
theorem perform_unpointed (ops : Ops m μ ε ρ τ) (call : Option (PointerShape → m Bool)) (s : State σ μ ε ρ τ lim)
    (h : ∀ t shape resume, s.plan t ≠ .ok (.pointer shape resume)) :
    perform { ops with pointer := call } s = perform ops s := by
  unfold perform
  refine bind_congr fun t => ?_
  cases p : s.plan t with
  | error => rfl
  | ok act =>
    cases act
    case pointer shape resume => exact absurd p (h t shape resume)
    all_goals rfl

/-- Run exactly once at the end, also after a failure, on the last completed state. A window that
did not open is not closed. -/
def cleanup [MonadFinally m] (ops : Ops m μ ε ρ τ) (s : State σ μ ε ρ τ lim) : m Unit := do
  try s.jobs.cleanup ops.jobs
  finally if s.opened then ops.closeWindow

/-- `cleanup` in terms of its two parts. -/
theorem cleanup_eq [MonadFinally m] (ops : Ops m μ ε ρ τ) (s : State σ μ ε ρ τ lim) :
    ∃ jobs : Jobs.State Unit μ ρ τ lim, cleanup ops s =
      (tryFinally (jobs.cleanup ops.jobs) (if s.opened then ops.closeWindow else pure ())) :=
  ⟨s.jobs, rfl⟩

/-! ## Decisions at the head of the work queue (review/PLAN.md §3c) -/

namespace State.TransferTurn

variable {s tail : State σ μ ε ρ τ lim} {t : Instant} {b : Backend.State σ μ ε ρ lim}
  {r : Commands.Receipt μ ε} {token : UserActivation} {value : String} {d : DialogRequest}

/-- The late-answer wrapper does not change a transfer or refusal. -/
theorem plan (turn : s.TransferTurn t b r tail) : s.plan t = .ok (tail.issue b r) := by
  apply s.plan_same
  · obtain ⟨out,rest,phase,verify,frame,settings,pointer,ime,uia,work,place,rfl⟩ := turn
    rw [work] at place
    simp only [State.planned,phase,State.running,verify,frame,settings,pointer,ime,uia,work,place,
      ne_eq,not_true_eq_false,ite_false]
    rfl
  · unfold State.issue
    repeat' split
    all_goals rfl

/-- Closed and closing runtimes never dispatch the queued command. -/
theorem inactive (turn : s.TransferTurn t b r tail)
    (closed : (b.runtime.closed || b.runtime.closing) = true) :
    s.plan t = .ok (.advance (.ok tail)) := by
  rw [turn.plan]
  simp only [State.issue,closed,ite_true]

/-- Copy uses the current permission check once. Every preparation error
advances with a refusal. A failed native copy is also counted exactly once. -/
theorem copy (turn : s.TransferTurn t b r tail)
    (active : (b.runtime.closed || b.runtime.closing) = false)
    (request : r.request = .privileged token (.clipboardWrite value)) :
    s.plan t = .ok (match (do Clipboard.prepare (← b.permission (max s.time t)) r token value) with
      | .error e => .advance (.ok (tail.refuse e))
      | .ok (units,deadline) => .copy units deadline fun done =>
        .ok (if done then tail else tail.refuse (.unsupported "clipboard in use"))) := by
  have time : tail.now = max s.time t := turn.fields.2.2.2.1
  rw [turn.plan]
  simp only [State.issue,active,request,time,Bool.false_eq_true,ite_false]

/-- The dialog serial chosen on the next successful submission. -/
def nextSerial (s : State σ μ ε ρ τ lim) : UInt32 := Dialog.following s.serial

/-- Dialog refusals, including lack of a handler and overlap with an open
dialog. With a handler, a refused request is explicitly answered. -/
theorem dialog (turn : s.TransferTurn t b r tail)
    (active : (b.runtime.closed || b.runtime.closing) = false)
    (request : r.request = .privileged token (.openDialog d)) :
    s.plan t = .ok (
      if s.tells.isNone then .advance (.ok (tail.refuse (.unsupported "Win32 file dialogs")))
      else if s.asked.isSome then
        .advance (.ok ((tail.refuse (.unsupported "a second file dialog")).reply (.failed d)))
      else match (do Dialog.prepare (← b.permission (max s.time t)) r token d) with
      | .error e => .advance (.ok ((tail.refuse e).reply (.failed d)))
      | .ok deadline =>
        .dialog (nextSerial s) d deadline (.ok {tail with
          serial := nextSerial s, asked := some (nextSerial s,d) })) := by
  rw [turn.plan]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,rfl⟩ := turn
  simp only [State.issue,active,request,Bool.false_eq_true,ite_false]
  rfl

/-- Dialog refusals that have a registered callback append exactly one
failure answer and leave the old outstanding serial alone. -/
theorem refused_dialog (turn : s.TransferTurn t b r tail)
    (active : (b.runtime.closed || b.runtime.closing) = false)
    (request : r.request = .privileged token (.openDialog d))
    (notify : s.tells.isSome = true)
    (deny : s.asked.isSome = true ∨
      ∃ e, (do Dialog.prepare (← b.permission (max s.time t)) r token d) = .error e) :
    ∃ n, s.plan t = .ok (.advance (.ok n)) ∧ n.backend? = some b ∧
      n.transfers = tail.transfers ∧ n.stats.refused = s.stats.refused + 1 ∧
      n.asked = s.asked ∧ n.answers = s.answers ++ (s.tells.map (· (.failed d))).toList := by
  obtain ⟨_,backend,_,_,asked,tells,answers,stats⟩ := turn.fields
  rw [turn.dialog active request]
  have none_ : s.tells.isNone = false := by simpa using notify
  rw [none_]
  cases busy : s.asked.isSome with
  | true =>
    exact ⟨_,rfl,backend,rfl,congrArg (fun st => st.refused + 1) stats,asked,
      by change tail.answers ++ (tail.tells.map (· (.failed d))).toList = _; rw [answers,tells]⟩
  | false =>
    rcases deny with bad | ⟨e,failed⟩
    · rw [busy] at bad; contradiction
    rw [failed]
    exact ⟨_,rfl,backend,rfl,congrArg (fun st => st.refused + 1) stats,asked,
      by change tail.answers ++ (tail.tells.map (· (.failed d))).toList = _; rw [answers,tells]⟩

/-- Successful dispatch registers this exact number and dialog and
removes just this receipt, with no speculative answer. -/
theorem opened (turn : s.TransferTurn t b r tail) {serial : UInt32} {deadline : UInt64}
    {next : Result (State σ μ ε ρ τ lim)}
    (plan : s.plan t = .ok (.dialog serial d deadline next))
    (request : r.request = .privileged token (.openDialog d)) :
    s.tells.isSome = true ∧ s.asked = none ∧ serial = nextSerial s ∧
    ∃ n, next = .ok n ∧ n.asked = some (serial,d) ∧
      n.backend? = some b ∧ n.transfers = tail.transfers ∧ n.answers = s.answers := by
  obtain ⟨_,backend,_,_,_,_,answers,_⟩ := turn.fields
  cases active : (b.runtime.closed || b.runtime.closing) with
  | true => rw [turn.inactive active] at plan; cases plan
  | false =>
    rw [turn.dialog active request] at plan
    split at plan
    · cases plan
    rename_i notify
    split at plan
    · cases plan
    rename_i free
    split at plan
    · cases plan
    cases plan
    exact ⟨by cases h : s.tells <;> simp [h] at notify ⊢,by simpa using free,rfl,_,rfl,rfl,backend,rfl,answers⟩

end State.TransferTurn

/-- The scheduler sees the exact installed runtime. -/
theorem State.install_backend {s n : State σ μ ε ρ τ lim}
    {b : Backend.State σ μ ε ρ lim} {o : Output μ ε} (ok : s.install (b,o) = .ok n) :
    n.backend? = some b := by
  simp only [State.install,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; rfl)

/-! ## Scheduler projection to backend calls (review/PLAN.md §3c) -/

/-- The exact installed backend state and its single visible report. -/
def State.session? (s : State σ μ ε ρ τ lim) :
    Option (Backend.State σ μ ε ρ lim × Output μ ε) :=
  match s.phase with
  | .running session => some session
  | _ => none

namespace Transfer
open Backend.History

variable {s n tail : State σ μ ε ρ τ lim} {p : Program σ μ ε ρ}
  {cfg : Config μ lim} {mode : Runtime.Mode μ} {t : Instant}
  {b : Backend.State σ μ ε ρ lim} {o : Output μ ε}

/-- The initial appearance is applied to the environment before launch. -/
def config (cfg : Config μ lim) (look : Option Appearance) : Backend.Config μ lim :=
  {cfg.backend with env := (look.map (·.install cfg.backend.env)).getD cfg.backend.env}

/-- Before any backend exists, the only available launcher is the one
installed by the program. There is no outgoing work. -/
structure Waiting (p : Program σ μ ε ρ) (cfg : Config μ lim) (mode : Runtime.Mode μ)
    (s : State σ μ ε ρ τ lim) : Prop where
  absent : s.session? = none
  empty : s.transfers = []
  launch : ∀ look bytes epoch, s.launch look bytes epoch =
    Backend.start p (config cfg look) bytes mode epoch

/-- Successful initialization binds the program and its precise mode. -/
theorem Waiting.start (ok : Loop.start p cfg mode = .ok s) : Waiting p cfg mode s := by
  simp only [Loop.start,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; exact ⟨rfl,rfl,fun _ _ _ => rfl⟩)

/-- The scheduler may update presentation, diagnostics, pending replies
or jobs while keeping the same backend, launcher and transfer queue. -/
structure Same (s n : State σ μ ε ρ τ lim) : Prop where
  session : n.session? = s.session?
  transfers : n.transfers = s.transfers
  launch : n.launch = s.launch

/-- Session equality entails equality of the public backend view. -/
theorem session_backend (s : State σ μ ε ρ τ lim) :
    s.backend? = s.session?.map Prod.fst := by
  unfold State.session? State.backend?
  cases s.phase <;> rfl

/-- Callbacks before launch cannot introduce a different program. -/
theorem Waiting.keep (prior : Waiting p cfg mode s) (same : Same s n) :
    Waiting p cfg mode n :=
  ⟨same.session.trans prior.absent,same.transfers.trans prior.empty,
    fun look bytes epoch => by rw [same.launch]; exact prior.launch look bytes epoch⟩

/-- The report and state are installed together. -/
theorem install_session {session : Backend.State σ μ ε ρ lim × Output μ ε}
    (ok : s.install session = .ok n) : n.session? = some session := by
  simp only [State.install,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; rfl)

/-- Every successful scheduler callback keeps the projection, removes
the selected receipt, or installs the result of one actual backend call.
A running backend is advanced only when no transfer remains. -/
inductive Change (s : State σ μ ε ρ τ lim) : State σ μ ε ρ τ lim → Prop where
  | keep {n : _} : Same s n → Change s n
  | consume {n tail t b r : _} : s.TransferTurn t b r tail → Same tail n → Change s n
  | launch {n base bytes epoch session : _} :
      s.session? = none → s.launch s.look bytes epoch = .ok session →
      State.install base session = .ok n → Change s n
  | advance {n base b o op session : _} :
      s.session? = some (b,o) → s.transfers = [] → Operation.run b op = .ok session →
      State.install base session = .ok n → Change s n

/-- Successful launches are the configured program applied to the
observed appearance, first geometry record and sampled epoch. -/
theorem Waiting.launched (prior : Waiting p cfg mode s)
    {bytes : ByteArray} {epoch : Instant} {session : Backend.State σ μ ε ρ lim × Output μ ε}
    (ok : s.launch s.look bytes epoch = .ok session) :
    Backend.start p (config cfg s.look) bytes mode epoch = .ok session :=
  (prior.launch _ _ _).symm.trans ok

private def Follows (s : State σ μ ε ρ τ lim) (result : Result (State σ μ ε ρ τ lim)) : Prop :=
  ∀ n, result = .ok n → Change s n

private theorem unchanged (same : Same s n) : Follows s (.ok n) := by
  intro next eq
  cases eq
  exact .keep same

private theorem failed (s : State σ μ ε ρ τ lim) (e : Error) : Follows s (.error e) :=
  fun _ h => by cases h

private theorem budget (base : State σ μ ε ρ τ lim) (phase : s.phase = .running (b,o))
    (empty : s.transfers = []) (op : Operation μ ρ) {session : Session σ μ ε ρ lim}
    (ok : op.run b = .ok session) : Follows s (base.install session) :=
  fun _ installed => .advance (o := o) (by simp [State.session?,phase]) empty ok installed

private theorem step (base : State σ μ ε ρ τ lim) (phase : s.phase = .running (b,o))
    (empty : s.transfers = []) (input : HostInput μ ρ) : Follows s (base.step b input) := by
  simp only [State.step,bind,Except.bind]
  split
  · exact failed _ _
  rename_i ok
  exact budget _ phase empty (.step input) ok

private theorem wake (base : State σ μ ε ρ τ lim) (phase : s.phase = .running (b,o))
    (empty : s.transfers = []) (bytes sample) : Follows s (base.wake b bytes sample) := by
  simp only [State.wake,bind,Except.bind,throw,throwThe,MonadExceptOf.throw]
  repeat' split
  all_goals first | exact failed _ _ | exact step _ phase empty _

private theorem geometry (d) (phase : s.phase = .geometry d) (bytes sample) :
    Follows s (State.geometry {s with now := max s.now t} d bytes sample) := by
  simp only [State.geometry,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw]
  repeat' split
  all_goals first
    | exact failed _ _
    | exact unchanged ⟨rfl,rfl,rfl⟩
    | (rename_i h
       intro next ok
       exact .launch (by simp [State.session?,phase]) h ok)

private theorem dropped (phase : s.phase = .running (b,o)) (empty : s.transfers = []) (d bytes) :
    Follows s (State.dropped {s with now := max s.now t} b d bytes) := by
  simp only [State.dropped,bind,Except.bind,pure,Except.pure]
  repeat' split
  all_goals first
    | exact failed _ _
    | exact unchanged ⟨rfl,rfl,rfl⟩
    | (rename_i ok; exact budget _ phase empty (.deliver _) ok)

private theorem requested (phase : s.phase = .running (b,o)) (empty : s.transfers = []) (bytes) :
    Follows s (State.requested {s with now := max s.now t} b bytes) := by
  simp only [State.requested,bind,Except.bind,pure,Except.pure]
  repeat' split
  all_goals first
    | exact failed _ _
    | exact unchanged ⟨rfl,rfl,rfl⟩
    | (rename_i delivery _ _ _ ok
       cases delivery with
       | message pending => exact budget _ phase empty (.resume pending) ok
       | focus id => exact budget _ phase empty (.focus id) ok)

private theorem issue {r : Commands.Receipt μ ε} (turn : s.TransferTurn t b r tail) :
    (tail.issue b r).Every (Follows s) := by
  simp only [State.issue]
  repeat' split
  all_goals simp only [Action.Every]
  all_goals first
    | (intro n ok; cases ok; exact .consume turn ⟨rfl,rfl,rfl⟩)
    | (intro x; repeat' split
       all_goals intro n ok; cases ok; exact .consume turn ⟨rfl,rfl,rfl⟩)

private theorem idle
    (right : ∀ r rest, s.work = .inr r :: rest → False)
    (left : ∀ cmd rest, s.work = .inl cmd :: rest → False) : s.transfers = [] := by
  unfold State.transfers
  cases h : s.work with
  | nil => rfl
  | cons head rest =>
    cases head with
    | inl => exact (left _ _ h).elim
    | inr => exact (right _ _ h).elim

private theorem touched (phase : s.phase = .running (b,o)) (empty : s.transfers = [])
    (base : State σ μ ε ρ τ lim) {owner text x}
    (ok : Ime.deliver b owner text = some (.ok x)) : Follows s (base.install x) := by
  unfold Ime.deliver at ok
  split at ok
  · exact budget base phase empty (.write text) (Option.some.inj ok)
  cases ok

private theorem job {cmd : Jobs.Command Unit μ ε} {rest}
    (head : s.work = .inl cmd :: rest) {work : Jobs.Work Unit μ ε ρ τ (Result (State σ μ ε ρ τ lim))}
    (ok : s.jobs.issue cmd (fun j => .ok {s with now := max s.now t,work := rest,jobs := j}) =
      .ok work) : work.Every (Follows s) := by
  have good (j : Jobs.State Unit μ ρ τ lim) :
      Follows s (.ok {s with now := max s.now t,work := rest,jobs := j}) :=
    unchanged ⟨rfl,by simp only [State.transfers,head]; rfl,rfl⟩
  simp only [Jobs.State.issue,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok
       first
         | exact good _
         | exact fun _ => good _
         | exact ⟨fun _ => good _, fun x e => by cases e; exact good _⟩)

private theorem probe (s : State σ μ ε ρ τ lim) (t : Instant) :
    (s.jobs.probe (ε := ε) fun j => (.ok {s with now := max s.now t,jobs := j,probed := true} :
      Result (State σ μ ε ρ τ lim))).Every (Follows s) := by
  intro r
  dsimp only [Id.run]
  repeat' split
  all_goals exact unchanged ⟨rfl,rfl,rfl⟩

private theorem picked (s : State σ μ ε ρ τ lim) (t d bytes) :
    Follows s (.ok (State.picked {s with now := max s.now t} d bytes)) := by
  simp only [State.picked]
  repeat' split
  all_goals exact unchanged ⟨rfl,rfl,rfl⟩

private theorem planned (s : State σ μ ε ρ τ lim) (t : Instant)
    (act : Action μ ε ρ τ (Result (State σ μ ε ρ τ lim))) (h : s.planned t = .ok act) :
    act.Every (Follows s) := by
  unfold State.planned at h
  dsimp only at h
  split at h
  next e =>
    cases h
    exact unchanged ⟨by simp [State.session?,e],rfl,rfl⟩
  next d e =>
    split at h <;> cases h
    · intro bytes
      simp only [State.looked,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw]
      repeat' split
      all_goals first | exact failed _ _ | exact unchanged ⟨rfl,rfl,rfl⟩
    · exact fun _ _ => geometry (t := t) d e _ _
  next b out e =>
    simp only [State.running,bind,Except.bind,pure,Except.pure] at h
    repeat' split at h
    all_goals first
      | contradiction
      | (cases h
         first
           | trivial
           | exact unchanged ⟨rfl,rfl,rfl⟩
           | exact fun _ => unchanged ⟨rfl,rfl,rfl⟩
           | exact step _ e (idle (by assumption) (by assumption)) _
           | exact failed _ _
           | (rename_i owner text _ _ _ written
              exact touched e (idle (by assumption) (by assumption)) _ written)
           | (rename_i msg rest _ _ _ _ ran
              exact budget _ e (idle (by assumption) (by assumption)) (.deliver msg) ran)
           | (simp only [Action.Every]; intro bytes
              split <;> first | exact unchanged ⟨rfl,rfl,rfl⟩ | exact failed _ _)
           | exact probe s t
           | (rename_i w
              refine issue (t := t) (s := s) ⟨out,_,e,?_,?_,?_,?_,?_,?_,w,(by assumption),rfl⟩
              all_goals first | exact Option.eq_none_iff_forall_not_mem.mpr (by assumption) | exact Classical.byContradiction (by assumption))
           | exact fun _ => dropped (t := t) e (idle (by assumption) (by assumption)) _ _
           | exact fun _ => requested (t := t) e (idle (by assumption) (by assumption)) _
           | exact fun _ => picked s t _ _
           | exact fun _ _ => wake _ e (idle (by assumption) (by assumption)) _ _
           | exact wake _ e (idle (by assumption) (by assumption)) _ _)
      | (rename_i w _ _ ran; cases h; exact job (t := t) w ran)

/-- A late answer changes the job state. It does not replace the
installed backend, insert a transfer or discard the current queue. -/
theorem plan (s : State σ μ ε ρ τ lim) (t : Instant)
    (act : Action μ ε ρ τ (Result (State σ μ ε ρ τ lim))) (h : s.plan t = .ok act) :
    act.Every fun result => ∀ n, result = .ok n → Change s n := by
  unfold State.plan at h
  split at h
  · exact planned s t act h
  · split at h
    · cases h
      intro r n eq
      cases r <;> cases eq <;> exact .keep ⟨rfl,rfl,rfl⟩
    · exact planned s t act h
  · split at h
    · rename_i poll
      cases h
      have follows := planned s t _ poll
      exact follows
    · exact planned s t act h

/-- Recover a checked transition even if the driver marked a late
answer after the action returned. -/
theorem turn {act : Action μ ε ρ τ (Result (State σ μ ε ρ τ lim))}
    (h : Turn s n act) : ∃ next, Change s next ∧ Same next n := by
  obtain ⟨time,next,scheduled,leads,eq⟩ := h
  refine ⟨next,leads _ (plan s time act scheduled) next rfl,?_⟩
  rcases eq with rfl | ⟨_,rfl⟩ <;> exact ⟨rfl,rfl,rfl⟩

/-- A selected receipt comes from the installed backend. Removing it
updates the queue and leaves the same session in place. -/
theorem transfer_session {r : Commands.Receipt μ ε} (turn : s.TransferTurn t b r tail) :
    (∃ out, s.session? = some (b,out)) ∧ tail.session? = s.session? := by
  obtain ⟨o,_,phase,_,_,_,_,_,_,_,_,rfl⟩ := turn
  exact ⟨⟨o,by simp [State.session?,phase]⟩,rfl⟩

end Transfer

/-! ## The clock reading before input (Plan.md §4.6 H-8) -/

/-- The record of the window that waits for its turn. The backend has got its clock reading already. -/
def State.reading (s : State σ μ ε ρ τ lim) : Option ByteArray :=
  match s.staged with
  | some (.display record) => some record
  | _ => none

/-- No clock reading waits in the loop. It goes to the backend at once. -/
def State.Prompt (s : State σ μ ε ρ τ lim) : Prop := ∀ now, s.staged ≠ some (.clock now)

/-- What one turn of the loop does to the backend, to the time and to the record that waits. -/
inductive Timing (s n : State σ μ ε ρ τ lim) : Prop where
  /-- No call. -/
  | still : n.session? = s.session? → n.launch = s.launch → n.reading = s.reading → Timing s n
  /-- The first record opens the runtime. It has the geometry. -/
  | launch {bytes session} : s.session? = none → s.launch s.look bytes n.time = .ok session →
      n.session? = some session → n.reading = none → Timing s n
  /-- A call that gives the backend neither the time nor a record. -/
  | other {b o op session} : s.session? = some (b,o) → Backend.History.Operation.run b op = .ok session →
      n.session? = some session → (∀ now, op ≠ .step (.clock now)) → (∀ record, op ≠ .step (.display record)) →
      (n.reading = s.reading ∨ n.reading = none) → Timing s n
  /-- The backend gets the time of the loop. -/
  | clock {b o session} : s.session? = some (b,o) → Backend.step b (.clock n.time) = .ok session →
      n.session? = some session → Timing s n
  /-- The backend gets the record that waited. -/
  | display {b o record session} : s.session? = some (b,o) → s.reading = some record →
      Backend.step b (.display record) = .ok session → n.session? = some session → n.reading = none → Timing s n

/-- The first record will open the backend of this program with these settings. -/
def State.Launches (p : Program σ μ ε ρ) (cfg : Config μ lim) (mode : Runtime.Mode μ)
    (s : State σ μ ε ρ τ lim) : Prop :=
  ∀ look bytes epoch, s.launch look bytes epoch = Backend.start p (Transfer.config cfg look) bytes mode epoch

/-- A loop that waits for its window does. -/
theorem Transfer.Waiting.launches {p : Program σ μ ε ρ} {cfg : Config μ lim} {mode : Runtime.Mode μ}
    {s : State σ μ ε ρ τ lim} (h : Waiting p cfg mode s) : s.Launches p cfg mode := h.launch

/-- It stays so until then. -/
theorem State.Launches.keep {p : Program σ μ ε ρ} {cfg : Config μ lim} {mode : Runtime.Mode μ}
    {s n : State σ μ ε ρ τ lim} (h : s.Launches p cfg mode) (same : n.launch = s.launch) :
    n.Launches p cfg mode := fun a b c => by rw [same]; exact h a b c

/-- What the first record gives. -/
theorem State.Launches.start {p : Program σ μ ε ρ} {cfg : Config μ lim} {mode : Runtime.Mode μ}
    {s : State σ μ ε ρ τ lim} (h : s.Launches p cfg mode) {look bytes epoch} {session}
    (ok : s.launch look bytes epoch = .ok session) :
    Backend.start p (Transfer.config cfg look) bytes mode epoch = .ok session :=
  (h _ _ _).symm.trans ok

namespace Clocked
open Backend.History

variable {s n : State σ μ ε ρ τ lim} {t : Instant} {b : Backend.State σ μ ε ρ lim} {o : Output μ ε}

private def Timed (s : State σ μ ε ρ τ lim) (r : Result (State σ μ ε ρ τ lim)) : Prop :=
  s.Prompt → ∀ n, r = .ok n → n.Prompt ∧ s.now ≤ n.now ∧ Timing s n

private theorem failed (s : State σ μ ε ρ τ lim) (e : Error) : Timed s (.error e) :=
  fun _ _ h => by cases h

/-- A turn that leaves the installed state and what waits. -/
private theorem still (session : n.session? = s.session?) (launch : n.launch = s.launch)
    (staged : n.staged = s.staged) (later : s.now ≤ n.now) : Timed s (.ok n) := by
  intro prompt x eq
  cases eq
  exact ⟨by unfold State.Prompt; rw [staged]; exact prompt,later,
    .still session launch (by unfold State.reading; rw [staged])⟩

private theorem installs {base : State σ μ ε ρ τ lim} {session : Session σ μ ε ρ lim}
    (ok : base.install session = .ok n) :
    n.session? = some session ∧ n.staged = base.staged ∧ n.now = base.now := by
  simp only [State.install,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; exact ⟨rfl,rfl,rfl⟩)

/-- Any call that is no reading and no record. -/
private theorem budget (base : State σ μ ε ρ τ lim) (phase : s.phase = .running (b,o))
    (later : s.now ≤ base.now) (staged : base.staged = s.staged ∨ base.staged = none)
    (op : Operation μ ρ) {session : Session σ μ ε ρ lim} (ok : op.run b = .ok session)
    (time : ∀ now, op ≠ .step (.clock now)) (record : ∀ bytes, op ≠ .step (.display bytes)) :
    Timed s (base.install session) := by
  intro prompt n installed
  obtain ⟨found,same,now⟩ := installs installed
  refine ⟨?_,by rw [now]; exact later,
    .other (o := o) (by simp [State.session?,phase]) ok found time record ?_⟩
  · unfold State.Prompt
    rw [same]
    rcases staged with h | h <;> rw [h]
    · exact prompt
    · exact fun _ no => by cases no
  · unfold State.reading
    rw [same]
    rcases staged with h | h <;> rw [h]
    · exact .inl rfl
    · exact .inr rfl

private theorem step (base : State σ μ ε ρ τ lim) (phase : s.phase = .running (b,o))
    (later : s.now ≤ base.now) (staged : base.staged = s.staged ∨ base.staged = none)
    (input : HostInput μ ρ) (time : ∀ now, input ≠ .clock now) (record : ∀ bytes, input ≠ .display bytes) :
    Timed s (base.step b input) := by
  simp only [State.step,bind,Except.bind]
  split
  · exact failed _ _
  rename_i ok
  exact budget _ phase later staged (.step input) ok (fun now eq => time now (Operation.step.inj eq))
    fun bytes eq => record bytes (Operation.step.inj eq)

/-- The clock reading. Whatever the loop stages with it is no other reading. -/
private theorem clock (base : State σ μ ε ρ τ lim) (phase : s.phase = .running (b,o)) {time : Instant}
    (now : base.now = time) (later : s.now ≤ time) (staged : s.Prompt → base.Prompt) :
    Timed s (base.step b (.clock time)) := by
  subst now
  simp only [State.step,bind,Except.bind]
  split
  · exact failed _ _
  rename_i ok
  intro prompt n installed
  obtain ⟨found,same,now⟩ := installs installed
  refine ⟨by unfold State.Prompt; rw [same]; exact staged prompt,by rw [now]; exact later,
    .clock (b := b) (o := o) (by simp [State.session?,phase]) (by unfold State.time; rw [now]; exact ok) found⟩

/-- The input that waited. -/
private theorem waited (base : State σ μ ε ρ τ lim) (phase : s.phase = .running (b,o))
    (later : s.now ≤ base.now) (none_ : base.staged = none) {input : HostInput μ ρ}
    (was : s.staged = some input) : Timed s (base.step b input) := by
  cases input with
  | display record =>
    simp only [State.step,bind,Except.bind]
    split
    · exact failed _ _
    rename_i ok
    intro prompt n installed
    obtain ⟨found,same,now⟩ := installs installed
    refine ⟨by unfold State.Prompt; rw [same,none_]; exact fun _ no => (by cases no),by rw [now]; exact later,
      .display (b := b) (o := o) (record := record) (by simp [State.session?,phase])
        (by unfold State.reading; rw [was]) ok found (by unfold State.reading; rw [same,none_])⟩
  | clock now => exact fun prompt => absurd was (prompt now)
  | _ => exact step base phase later (.inr none_) _ (fun _ no => (by cases no)) (fun _ no => (by cases no))

private theorem ended {serial : UInt32} {outcome : Dialog.Outcome} (ok : s.ended serial outcome = .ok n) :
    n.staged = s.staged ∧ n.now = s.now := by
  simp only [State.ended,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; exact ⟨rfl,rfl⟩)

private theorem replies (r : Jobs.Reply Unit μ ρ) (now : Instant) : r.single ≠ .clock now := by
  cases r with
  | task => exact fun no => by cases no
  | effect _ _ r => cases r <;> exact fun no => by cases no

private theorem wake (base : State σ μ ε ρ τ lim) (phase : s.phase = .running (b,o))
    (sample : Instant) (later : s.now ≤ max base.now sample) (staged : base.staged = s.staged) (bytes) :
    Timed s (base.wake b bytes sample) := by
  have prompt : s.Prompt → base.Prompt := fun h => by unfold State.Prompt; rw [staged]; exact h
  simp only [State.wake,bind,Except.bind,throw,throwThe,MonadExceptOf.throw]
  repeat' split
  all_goals first
    | exact failed _ _
    | exact clock _ phase rfl later prompt
    | exact clock _ phase rfl later fun _ _ no => (by cases no)
    | exact clock _ phase rfl later fun _ _ no => replies _ _ (Option.some.inj no)
    | (have same := ended ‹State.ended _ _ _ = .ok _›
       refine clock _ phase same.2 later fun h => ?_
       unfold State.Prompt
       rw [show State.staged _ = _ from same.1]
       exact prompt h)
    | (refine step _ phase ?_ (.inl ?_) _ ?_ ?_
       · exact later
       · exact staged
       · exact fun _ no => (by cases no)
       · exact fun _ no => (by cases no))

private theorem geometry (d) (phase : s.phase = .geometry d) (bytes sample) :
    Timed s (State.geometry {s with now := max s.now t} d bytes sample) := by
  have later : s.now ≤ max (max s.now t) sample := Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_left ..)
  simp only [State.geometry,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw]
  repeat' split
  all_goals first
    | exact failed _ _
    | exact still rfl rfl rfl later
    | (rename_i h
       intro _ next ok
       obtain ⟨found,same,now⟩ := installs ok
       have none_ : ∀ i : HostInput μ ρ, next.staged = some i → ∃ a, i = .appearance a := by
         intro i eq
         rw [same] at eq
         obtain ⟨a,_,rfl⟩ := Option.map_eq_some_iff.mp eq
         exact ⟨a,rfl⟩
       refine ⟨fun _ eq => ?_,by rw [now]; exact later,
         .launch (by simp [State.session?,phase]) (by unfold State.time; rw [now]; exact h) found ?_⟩
       · obtain ⟨_,no⟩ := none_ _ eq; cases no
       · unfold State.reading
         split
         · rename_i eq; obtain ⟨_,no⟩ := none_ _ eq; cases no
         · rfl)

private theorem dropped (phase : s.phase = .running (b,o)) (d bytes) :
    Timed s (State.dropped {s with now := max s.now t} b d bytes) := by
  simp only [State.dropped,bind,Except.bind,pure,Except.pure]
  repeat' split
  all_goals first
    | exact failed _ _
    | exact still rfl rfl rfl (Nat.le_max_left ..)
    | (rename_i ok
       refine budget _ phase ?_ (.inl ?_) (.deliver _) ok ?_ ?_
       · exact Nat.le_max_left ..
       · rfl
       · exact fun _ no => (by cases no)
       · exact fun _ no => (by cases no))

private theorem requested (phase : s.phase = .running (b,o)) (bytes) :
    Timed s (State.requested {s with now := max s.now t} b bytes) := by
  simp only [State.requested,bind,Except.bind,pure,Except.pure]
  repeat' split
  all_goals first
    | exact failed _ _
    | exact still rfl rfl rfl (Nat.le_max_left ..)
    | (rename_i delivery _ _ _ ok
       cases delivery with
       | message pending =>
         refine budget _ phase ?_ (.inl ?_) (.resume pending) ok ?_ ?_
         · exact Nat.le_max_left ..
         · rfl
         · exact fun _ no => (by cases no)
         · exact fun _ no => (by cases no)
       | focus id =>
         refine budget _ phase ?_ (.inl ?_) (.focus id) ok ?_ ?_
         · exact Nat.le_max_left ..
         · rfl
         · exact fun _ no => (by cases no)
         · exact fun _ no => (by cases no))

private theorem issue (r : Commands.Receipt μ ε) {tail : State σ μ ε ρ τ lim}
    (session : tail.session? = s.session?) (launch : tail.launch = s.launch) (staged : tail.staged = s.staged)
    (later : s.now ≤ tail.now) : (tail.issue b r).Every (Timed s) := by
  simp only [State.issue]
  repeat' split
  all_goals simp only [Action.Every]
  all_goals first
    | exact still session launch staged later
    | (intro x; repeat' split
       all_goals exact still session launch staged later)

private theorem touched (phase : s.phase = .running (b,o)) (base : State σ μ ε ρ τ lim)
    (later : s.now ≤ base.now) (staged : base.staged = s.staged) {owner text x}
    (ok : Ime.deliver b owner text = some (.ok x)) : Timed s (base.install x) := by
  unfold Ime.deliver at ok
  split at ok
  · exact budget base phase later (.inl staged) (.write text) (Option.some.inj ok) (fun _ no => by cases no)
      (fun _ no => by cases no)
  cases ok

private theorem job {cmd : Jobs.Command Unit μ ε} {rest} {work : Jobs.Work Unit μ ε ρ τ (Result (State σ μ ε ρ τ lim))}
    (ok : s.jobs.issue cmd (fun j => .ok {s with now := max s.now t,work := rest,jobs := j}) =
      .ok work) : work.Every (Timed s) := by
  have good (j : Jobs.State Unit μ ρ τ lim) :
      Timed s (.ok {s with now := max s.now t,work := rest,jobs := j}) :=
    still rfl rfl rfl (Nat.le_max_left ..)
  simp only [Jobs.State.issue,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok
       first
         | exact good _
         | exact fun _ => good _
         | exact ⟨fun _ => good _, fun x e => by cases e; exact good _⟩)

private theorem probe (s : State σ μ ε ρ τ lim) (t : Instant) :
    (s.jobs.probe (ε := ε) fun j => (.ok {s with now := max s.now t,jobs := j,probed := true} :
      Result (State σ μ ε ρ τ lim))).Every (Timed s) := by
  intro r
  dsimp only [Id.run]
  repeat' split
  all_goals exact still rfl rfl rfl (Nat.le_max_left ..)

private theorem picked (s : State σ μ ε ρ τ lim) (t d bytes) :
    Timed s (.ok (State.picked {s with now := max s.now t} d bytes)) := by
  simp only [State.picked]
  repeat' split
  all_goals exact still rfl rfl rfl (Nat.le_max_left ..)

private theorem planned (s : State σ μ ε ρ τ lim) (t : Instant)
    (act : Action μ ε ρ τ (Result (State σ μ ε ρ τ lim))) (h : s.planned t = .ok act) :
    act.Every (Timed s) := by
  have later : s.now ≤ max s.now t := Nat.le_max_left ..
  unfold State.planned at h
  dsimp only at h
  split at h
  next e =>
    cases h
    exact still (by simp [State.session?,e]) rfl rfl later
  next d e =>
    split at h <;> cases h
    · intro bytes
      simp only [State.looked,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw]
      repeat' split
      all_goals first | exact failed _ _ | exact still rfl rfl rfl later
    · exact fun _ _ => geometry (t := t) d e _ _
  next b out e =>
    simp only [State.running,bind,Except.bind,pure,Except.pure] at h
    repeat' split at h
    all_goals first
      | contradiction
      | (cases h
         first
           | trivial
           | exact still rfl rfl rfl later
           | exact fun _ => still rfl rfl rfl (Nat.le_trans later (Nat.le_max_left ..))
           | exact fun _ => still rfl rfl rfl later
           | (rename_i was; exact waited _ e later rfl was)
           | exact clock _ e rfl later id
           | (refine step _ e ?_ (.inl ?_) _ ?_ ?_
              · exact later
              · rfl
              · exact fun _ no => (by cases no)
              · exact fun _ no => (by cases no))
           | (refine step _ e ?_ (.inr ?_) _ ?_ ?_
              · exact later
              · rfl
              · exact fun _ no => (by cases no)
              · exact fun _ no => (by cases no))
           | exact failed _ _
           | (rename_i owner text _ _ _ written
              refine touched e _ ?_ ?_ written
              · exact later
              · rfl)
           | (rename_i msg rest _ _ _ _ ran
              refine budget _ e ?_ (.inl ?_) (.deliver msg) ran ?_ ?_
              · exact later
              · rfl
              · exact fun _ no => (by cases no)
              · exact fun _ no => (by cases no))
           | (simp only [Action.Every]; intro bytes
              split <;> first | exact still rfl rfl rfl later | exact failed _ _)
           | exact probe s t
           | exact issue _ rfl rfl rfl later
           | exact fun _ => dropped (t := t) e _ _
           | exact fun _ => requested (t := t) e _
           | exact fun _ => picked s t _ _
           | (refine fun _ _ => wake _ e _ ?_ ?_ _
              · exact Nat.le_trans later (Nat.le_max_left ..)
              · rfl)
           | (refine wake _ e _ ?_ ?_ _
              · exact Nat.le_trans later (Nat.le_max_left ..)
              · rfl))
      | (rename_i w _ _ ran; cases h; exact job (t := t) ran)

/-- Every way in which a planned action can go on. The backend gets a record only after a clock reading that
was made when the record came. The time of the loop does not go back. -/
theorem plan (s : State σ μ ε ρ τ lim) (t : Instant)
    (act : Action μ ε ρ τ (Result (State σ μ ε ρ τ lim))) (h : s.plan t = .ok act) (prompt : s.Prompt) :
    act.Every fun result => ∀ n, result = .ok n → n.Prompt ∧ s.time ≤ n.time ∧ Timing s n := by
  suffices act.Every (Timed s) from Action.Every.imp (fun r x => x prompt) this
  unfold State.plan at h
  split at h
  · exact planned s t act h
  · split at h
    · cases h
      intro r
      cases r <;> exact still rfl rfl rfl (Nat.le_refl _)
    · exact planned s t act h
  · split at h
    · rename_i poll
      cases h
      have follows := planned s t _ poll
      exact follows
    · exact planned s t act h

/-- The same for a turn of the production loop. -/
theorem turn {act : Action μ ε ρ τ (Result (State σ μ ε ρ τ lim))} (h : Turn s n act) (prompt : s.Prompt) :
    n.Prompt ∧ s.time ≤ n.time ∧ Timing s n := by
  obtain ⟨time,next,scheduled,leads,eq⟩ := h
  have all := leads _ (plan s time act scheduled prompt) next rfl
  rcases eq with rfl | ⟨_,rfl⟩
  · exact all
  obtain ⟨a,b,c⟩ := all
  refine ⟨a,b,?_⟩
  cases c with
  | still x y z => exact .still x y z
  | launch x y z w => exact .launch x y z w
  | other x y z u v w => exact .other x y z u v w
  | clock x y z => exact .clock x y z
  | display x y z u v => exact .display x y z u v

/-- The loop starts without a record and without a waiting clock reading. -/
theorem start {p : Program σ μ ε ρ} {cfg : Config μ lim} {mode : Runtime.Mode μ}
    (ok : Loop.start p cfg mode = .ok s) : s.Prompt ∧ s.reading = none := by
  simp only [Loop.start,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; exact ⟨fun _ no => (by cases no),rfl⟩)

private theorem polled {ns : UInt64} {resume} (ok : s.planned t = .ok (.poll ns resume)) :
    (∃ d, s.phase = .geometry d ∧ resume = State.geometry {s with now := max s.now t} d) ∨
    ∃ b o, s.phase = .running (b,o) ∧ resume = State.wake {s with now := max s.now t} b := by
  unfold State.planned at ok
  dsimp only at ok
  split at ok
  · cases ok
  · rename_i d e
    split at ok <;> cases ok
    exact .inl ⟨d,e,rfl⟩
  · rename_i b out e
    refine .inr ⟨b,out,e,?_⟩
    simp only [State.running,bind,Except.bind,State.issue] at ok
    repeat' split at ok
    all_goals first
      | contradiction
      | (cases ok; rfl)
      | (have ok := Except.ok.inj ok
         repeat' split at ok
         all_goals cases ok)

/-- A record that comes from a wait of the loop waits for its turn, and the backend gets a clock reading that is
not older than the time that was read after the record had come. -/
theorem arrival {ns : UInt64} {resume} {record : ByteArray} {now : Instant}
    (ok : s.plan t = .ok (.poll ns resume)) (made : resume (some record) now = .ok n)
    (prompt : s.Prompt) (free : s.reading = none) (kept : n.reading = some record) :
    now ≤ n.time ∧ ∃ b o session, s.session? = some (b,o) ∧ Backend.step b (.clock n.time) = .ok session ∧
      n.session? = some session := by
  have full : n.reading ≠ none := fun no => Option.some_ne_none _ (kept.symm.trans no)
  have ⟨ms,ok⟩ : ∃ ms, s.planned t = .ok (.poll ms resume) := by
    rcases s.plan_from t ok with same | ⟨_,_,planned,⟨_,_,no⟩ | ⟨_,eq⟩⟩
    · exact ⟨_,same⟩
    · cases no
    · cases eq; exact ⟨_,planned⟩
  have only {x : State σ μ ε ρ τ lim} (free : x.reading = none) (turn : Timing x n) :
      (x.session? = none ∧ n.reading = none) ∨ ∃ b o session, x.session? = some (b,o) ∧
        Backend.step b (.clock n.time) = .ok session ∧ n.session? = some session := by
    cases turn with
    | still _ _ same => exact absurd (same.trans free) full
    | launch absent _ _ none => exact .inl ⟨absent,none⟩
    | other _ _ _ _ _ same => exact absurd (same.elim (·.trans free) id) full
    | clock found call next => exact .inr ⟨_,_,_,found,call,next⟩
    | display _ _ _ _ none => exact absurd none full
  rcases polled ok with ⟨d,phase,rfl⟩ | ⟨b,o,phase,rfl⟩
  · rcases only free (geometry (t := t) d phase _ _ prompt n made).2.2 with ⟨_,none⟩ | ⟨_,_,_,found,_⟩
    · exact absurd none full
    · simp [State.session?,phase] at found
  · obtain ⟨_,le,turn⟩ := wake (s := {s with now := now}) {s with now := max s.now t} phase now
      (Nat.le_max_right ..) rfl _ prompt n made
    rcases only (x := {s with now := now}) free turn with ⟨none,_⟩ | found
    · simp [State.session?,phase] at none
    · exact ⟨le,found⟩

end Clocked
/-! ## The messages that wait (Plan.md §4.1 S-7, review/PLAN.md §7b)

A read of the clipboard gives its message at once, and the end of a dialog gives one too. The loop checks for a
place before it starts either. A dialog on the screen keeps its place until it ends. -/

namespace Messages

variable {s n : State σ μ ε ρ τ lim} {t : Instant} {b : Backend.State σ μ ε ρ lim}

/-- A turn leaves no more messages than the limit, if there were no more before it. -/
private def Fits (s : State σ μ ε ρ τ lim) (r : Result (State σ μ ε ρ τ lim)) : Prop :=
  s.load ≤ lim.eventQueue → ∀ n, r = .ok n → n.load ≤ lim.eventQueue

private theorem failed (s : State σ μ ε ρ τ lim) (e : Error) : Fits s (.error e) := fun _ _ h => by cases h

private theorem less (h : n.load ≤ s.load) : Fits s (.ok n) :=
  fun small _ e => by cases e; exact Nat.le_trans h small

private theorem same (h : n.load = s.load) : Fits s (.ok n) := less (Nat.le_of_eq h)

private theorem install (base : State σ μ ε ρ τ lim) (h : base.load ≤ s.load) (x) : Fits s (base.install x) := by
  intro small n ok
  have eq : n.load = base.load := by
    simp only [State.install,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
    repeat' split at ok
    all_goals first | contradiction | (cases ok; rfl)
  exact eq ▸ Nat.le_trans h small

private theorem step (base : State σ μ ε ρ τ lim) (h : base.load ≤ s.load) (b) (input) :
    Fits s (base.step b input) := by
  simp only [State.step,bind,Except.bind]
  split
  · exact failed _ _
  · exact install _ (by exact h) _

private theorem answered (base : State σ μ ε ρ τ lim) (answer) :
    (base.reply answer).load ≤ base.load + 1 := by
  have more : (base.reply answer).replies.length ≤ base.replies.length + 1 := by
    simp only [State.reply,List.length_append]
    cases base.notify <;> simp
  exact Nat.le_trans (Nat.add_le_add_right more _) (Nat.le_of_eq (Nat.add_right_comm ..))

private theorem ended {serial : UInt32} {outcome : Dialog.Outcome} (ok : s.ended serial outcome = .ok n) :
    n.load ≤ s.load := by
  simp only [State.ended,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok
       first
         | exact Nat.le_refl _
         | (rename_i asked _ _
            refine Nat.le_trans (answered _ _) ?_
            simp [State.load,asked]))

private theorem picked (s : State σ μ ε ρ τ lim) (d bytes) (asked : s.asked.isSome = true) :
    (s.picked d bytes).load ≤ s.load := by
  simp only [State.picked]
  repeat' split
  all_goals
    refine Nat.le_trans (answered _ _) ?_
    simp [State.load,State.refuse,asked]

private theorem wake (base : State σ μ ε ρ τ lim) (h : base.load ≤ s.load) (b bytes sample) :
    Fits s (base.wake b bytes sample) := by
  simp only [State.wake,bind,Except.bind,throw,throwThe,MonadExceptOf.throw]
  repeat' split
  all_goals first
    | exact failed _ _
    | exact step _ (by exact h) _ _
    | (rename_i ok
       have le := ended ok
       exact step _ (by exact Nat.le_trans le h) _ _)

private theorem issue {r : Commands.Receipt μ ε} {rest}
    (room : Loop.room lim s.work s.replies.length s.asked.isSome b = .ok ()) (work : s.work = .inr r :: rest)
    (tail : State σ μ ε ρ τ lim) (h : tail.load = s.load) :
    (tail.issue b r).Every (Fits s) := by
  have more : answering r.request = true → (b.runtime.closed || b.runtime.closing) = false →
      s.load + 1 ≤ lim.eventQueue := by
    intro asks live
    simp only [Loop.room,work,asks,live,Bool.not_false,Bool.and_self,ite_true] at room
    exact (Limits.check_eq_ok_iff ..).mp room
  have one {n : State σ μ ε ρ τ lim} (asks : answering r.request = true)
      (live : (b.runtime.closed || b.runtime.closing) = false) (le : n.load ≤ s.load + 1) : Fits s (.ok n) :=
    fun _ _ e => by cases e; exact Nat.le_trans le (more asks live)
  simp only [State.issue]
  split
  · exact same h
  rename_i open_
  have live : (b.runtime.closed || b.runtime.closing) = false := by simpa using open_
  have read {k} (is : r.request = .clipboardRead k) : answering r.request = true := by rw [is]; rfl
  have asked {act d} (is : r.request = .privileged act (.openDialog d)) : answering r.request = true := by
    rw [is]; rfl
  repeat' split
  all_goals simp only [Action.Every]
  all_goals first
    | exact same h
    | (intro x
       repeat' split
       all_goals first
         | exact same h
         | (refine one (read (by assumption)) live ?_
            simp only [State.load,List.length_append,List.length_singleton] at h ⊢
            omega))
    | (refine one (asked (by assumption)) live (Nat.le_trans (answered _ _) ?_)
       exact Nat.le_of_eq (congrArg (· + 1) h))
    | (refine one (asked (by assumption)) live ?_
       simp only [State.load,Option.isSome_some,ite_true] at h ⊢
       omega)

private theorem job {cmd : Jobs.Command Unit μ ε} {work : Jobs.Work Unit μ ε ρ τ (Result (State σ μ ε ρ τ lim))}
    (f : Jobs.State Unit μ ρ τ lim → State σ μ ε ρ τ lim) (keeps : ∀ j, (f j).load = s.load)
    (ok : s.jobs.issue cmd (fun j => .ok (f j)) = .ok work) : work.Every (Fits s) := by
  have good (j : Jobs.State Unit μ ρ τ lim) : Fits s (.ok (f j)) := same (keeps j)
  simp only [Jobs.State.issue,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok
       first
         | exact good _
         | exact fun _ => good _
         | exact ⟨fun _ => good _, fun x e => by cases e; exact good _⟩)

private theorem geometry (base : State σ μ ε ρ τ lim) (h : base.load ≤ s.load) (d bytes sample) :
    Fits s (base.geometry d bytes sample) := by
  simp only [State.geometry,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw]
  repeat' split
  all_goals first | exact failed _ _ | exact less h | exact install _ (by exact h) _

private theorem dropped (base : State σ μ ε ρ τ lim) (h : base.load ≤ s.load) (b d bytes) :
    Fits s (base.dropped b d bytes) := by
  simp only [State.dropped,bind,Except.bind,pure,Except.pure]
  repeat' split
  all_goals first | exact failed _ _ | exact less h | exact install _ (by exact h) _

private theorem requested (base : State σ μ ε ρ τ lim) (h : base.load ≤ s.load) (b bytes) :
    Fits s (base.requested b bytes) := by
  simp only [State.requested,bind,Except.bind,pure,Except.pure]
  repeat' split
  all_goals first | exact failed _ _ | exact less h | exact install _ (by exact h) _

private theorem planned (s : State σ μ ε ρ τ lim) (t : Instant)
    (act : Action μ ε ρ τ (Result (State σ μ ε ρ τ lim))) (h : s.planned t = .ok act) :
    act.Every (Fits s) := by
  unfold State.planned at h
  dsimp only at h
  split at h
  next => cases h; exact same rfl
  next d _ =>
    split at h <;> cases h
    · intro bytes
      simp only [State.looked,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw]
      repeat' split
      all_goals first | exact failed _ _ | exact same rfl
    · exact fun _ _ => geometry _ (by exact Nat.le_refl _) _ _ _
  next b out e =>
    simp only [State.running,bind,Except.bind,pure,Except.pure] at h
    repeat' split at h
    all_goals first
      | contradiction
      | (cases h
         first
           | trivial
           | exact same rfl
           | exact fun _ => same rfl
           | exact failed _ _
           | exact step _ (by exact Nat.le_refl _) _ _
           | exact install _ (by exact Nat.le_refl _) _
           | (rename_i msg rest queue _ _ _ _
              refine install _ ?_ _
              split at queue
              · cases queue
              · simp only [State.load,queue,List.length_cons]; omega)
           | (simp only [Action.Every]; intro bytes
              split <;> first | exact same rfl | exact failed _ _)
           | (intro r
              dsimp only [Id.run]
              repeat' split
              all_goals exact same rfl)
           | (rename_i room _ _ _ w
              exact issue (s := s) room w _ rfl)
           | exact fun _ => dropped _ (by exact Nat.le_refl _) _ _ _
           | exact fun _ => requested _ (by exact Nat.le_refl _) _ _
           | (rename_i found
              refine fun bytes => less (Nat.le_trans (picked _ _ bytes ?_) (Nat.le_refl _))
              split at found
              · show s.asked.isSome = true
                rw [found]; rfl
              · cases found)
           | exact fun _ _ => wake _ (by exact Nat.le_refl _) _ _ _
           | exact wake _ (by exact Nat.le_refl _) _ _ _)
      | (rename_i ran; cases h; exact job (s := s)
          (fun j => {s with now := max s.now t,work := _,jobs := j}) (fun _ => rfl) ran)

/-- One turn keeps the limit, whatever the host answers. -/
theorem plan (s : State σ μ ε ρ τ lim) (t : Instant)
    (act : Action μ ε ρ τ (Result (State σ μ ε ρ τ lim))) (h : s.plan t = .ok act)
    (small : s.load ≤ lim.eventQueue) : act.Every fun r => ∀ n, r = .ok n → n.load ≤ lim.eventQueue := by
  suffices act.Every (Fits s) from this.imp fun _ f => f small
  unfold State.plan at h
  split at h
  · exact planned s t act h
  · split at h
    · cases h
      intro r _ n eq
      cases r <;> cases eq <;> exact small
    · exact planned s t act h
  · split at h
    · rename_i poll
      cases h
      have fits := planned s t _ poll
      exact fits
    · exact planned s t act h

/-- The same with the mark after a wait. -/
theorem turn {act : Action μ ε ρ τ (Result (State σ μ ε ρ τ lim))} (h : Turn s n act)
    (small : s.load ≤ lim.eventQueue) : n.load ≤ lim.eventQueue := by
  obtain ⟨time,next,scheduled,leads,eq⟩ := h
  have le := leads _ (plan s time act scheduled small) next rfl
  rcases eq with rfl | ⟨_,rfl⟩ <;> exact le

/-- A loop starts with no message. -/
theorem start {p : Program σ μ ε ρ} {cfg : Config μ lim} {mode : Runtime.Mode μ}
    (ok : Loop.start p cfg mode = .ok s) : s.load = 0 := by
  simp only [Loop.start,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; rfl)

end Messages

end LeanGtk.Win.Loop
