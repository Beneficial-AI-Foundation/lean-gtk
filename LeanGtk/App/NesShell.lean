import LeanGtk.App.Audio
import LeanGtk.App.Fs
import LeanGtk.App.GameLoop
import LeanGtk.View.DragDrop
import LeanGtk.App.Program
import LeanGtk.Audio.Pcm
import LeanGtk.Event.KeyState
import LeanGtk.Widgets.PixelView

/-! # Lantern Bay, a mock emulator client (Plan.md §1.4 R-NES-1–5/7, §5.8, §5.10)

A tiny original scene exercises the indexed framebuffer, controller and sound API.
No ROM or audio device is required. A and D steer the skiff, Space changes
its signal lamp, M mutes the sound. The controller defaults use X11 physical codes.

**Sound.** Each simulated tick makes the frames that belong to it: a short tune, and a
steady tone while the lamp signals. `soundFrames` counts from the first tick with one
division, so no rounding error builds up, and `sampleAt` depends only on the position and
the lamp. How the display groups the ticks therefore cannot change the sound.

**What the shell does to the stream.** The chooser stops the simulation, so it also pauses
the stream. A new session drops what the old one had queued. Muting sets the gain and leaves
the simulation and the queue alone. Quitting stops the stream without playing the rest.

**Overflow.** One callback runs at most four ticks, about 67 ms of sound, so a late callback
cannot flood the queue of 250 ms. It can fill up only slowly, when the simulation runs faster
than the sound device. The policy is then `flush`, as in nes-lean: one audible gap, after
which the sound is close to the picture again. The two other policies would keep a full
queue, a quarter of a second behind the picture, and lose frames on every write.
-/

namespace LeanGtk.NesShell

/-- Backend-specific physical controls, independent of the active layout. -/
structure Pad where
  left : UInt32 := 38
  right : UInt32 := 40
  signal : UInt32 := 65
  mute : UInt32 := 58

-- Cache the tick numerator in nanoseconds as a closed Nat.
@[noinline] private def tickNumerator : Nat := 2500 * 1000000000

/-- One model tick represents exactly 2500/150247 seconds. -/
def tickTime (n : Nat) : Instant := (n * tickNumerator + 150246) / 150247

/-- Convert absolute time to billionths of a tick. Feeding this value to
the one-Hz accumulator avoids rounding every frame to a whole nanosecond. -/
def advance (clock : GameLoop.Clock) (info : FrameInfo) : GameLoop.Batch :=
  clock.advance {hz := 1,cap := 4} ⟨info.time * 150247 / 2500,0⟩

/-- Minimal simulation state. -/
structure Core where
  tick : Nat := 0
  x : Nat := 100
  signal : Bool := false
  deriving DecidableEq, Repr

/-- Opaque 64-entry lookup table. Entries 0–15 are the sky and 16–31 are water. -/
def palette : Array Rgba := (Array.range 64).map fun i =>
  if i < 16 then .ofRgb (18+i*12).toUInt8 (23+i*6).toUInt8 (61+i*4).toUInt8
  else if i < 32 then .ofRgb 9 (38+(i-16)*4).toUInt8 (74+(i-16)*5).toUInt8
  else match i with
    | 32 => .ofRgb 255 228 156
    | 33 => .ofRgb 255 132 81
    | 34 => .ofRgb 18 21 52
    | 35 => .ofRgb 250 244 211
    | 36 => .ofRgb 80 223 210
    | _ => .ofRgb 255 185 105

private def pixel (c : Core) (x y : Nat) : UInt8 := Id.run do
  let dx := (Int.ofNat x - 59).natAbs
  let dy := (Int.ofNat y - 53).natAbs
  if dx*dx + dy*dy ≤ 196 then return 32
  let mast := (Int.ofNat x - Int.ofNat c.x).natAbs
  let line := 192 + c.tick / 15 % 2
  if mast ≤ 15 && line ≤ y && y < line+6 && mast + (y-line) ≤ 16 then return 34
  if mast ≤ 1 && y+24 ≥ line && y < line then return 34
  if mast ≤ 3 && y+27 ≥ line && y+22 ≤ line then return if c.signal then 36 else 33
  if x > c.x+1 && mast ≤ 12 && y+3 ≤ line && y+19 ≥ line+mast then return 35
  let tower := (Int.ofNat x - 201).natAbs
  if y ≥ 140 && y ≤ 157 && tower + y-140 ≤ 45 then return 34
  if y ≥ 83 && y < 140 && tower ≤ 5+(y-83)/10 then return if y/10%2 == 0 then 35 else 33
  if y ≥ 72 && y ≤ 83 && tower ≤ 6 then return 32
  if y ≥ 62 && y ≤ 72 && tower ≤ y-62 then return 34
  if y < 154 then
    if y < 95 && (x*137+y*251)%937 == 0 then return 35
    return (y/10).toUInt8
  if (x + 13*y + c.tick)%41 < 7 && y%4 == 0 then return if tower < 14 then 32 else 36
  return (16 + (239-y)/6).toUInt8

/-- Pack one 6-bit palette index per byte in row-major order. -/
def framebuffer (c : Core) : ByteArray :=
  Buf.build (256*240) fun i => pixel c (i%256) (i/256)

/-- The only effects of the shell are sound requests. -/
inductive Fx where
  | audio (r : Audio.Request)

/-- One block of samples for the shell's stream: signed 16-bit mono at 44 100 Hz. -/
@[match_pattern] def Fx.pcm (samples : ByteArray) : Fx := .audio (.write 0 samples)

/-- The sound request in an effect. -/
def Fx.request? : Fx → Option Audio.Request
  | .audio r => some r

/-- The bytes of sound an effect carries. Headless runs use it in place of a device. -/
def consume : Fx → Nat
  | .audio (.write _ samples) => samples.size
  | _ => 0

/-- The stream of the shell. The module doc says why its overflow policy is `flush`. -/
def speaker : Audio.Player Fx where
  effect := .audio
  spec := {rate := 44100,channels := .mono,format := .s16le}
  cfg := {overflow := .flush}

/-- The sound frames that belong to the first `ticks` ticks: 44 100 for each second of
150247/2500 ticks, rounded down once. -/
def soundFrames (ticks : Nat) : Nat := ticks * 44100 * 2500 / 150247

/-- A tick has 733 or 734 frames. -/
theorem soundFrames_succ (n : Nat) :
    soundFrames n + 733 ≤ soundFrames (n+1) ∧ soundFrames (n+1) ≤ soundFrames n + 734 := by
  unfold soundFrames; omega

-- Periods of the notes in sound frames. Zero is a rest.
private def tune : Array Nat :=
  #[200,0,168,150,134,0,150,168,225,0,178,150,134,0,112,134]

/-- The sample at a position counted from the start of the session. A note of a quarter of a
second is a triangle wave that starts and ends in silence. The lamp adds a square wave of
441 Hz. The sum stays far inside the 16-bit range. -/
def sampleAt (signal : Bool) (i : Nat) : Int :=
  let t := i % 11025
  let period := tune[i / 11025 % 16]?.getD 0
  let phase := i % period
  let wave : Int := 4 * min phase (period-phase) - period
  let note := wave * (min (4*t) (11025-t) : Nat) * 4000 / ((period * 11025 : Nat) : Int)
  let lamp := if !signal then 0 else if i % 100 < 50 then 2500 else -2500
  note + lamp

private def pcm (start stop : Nat) (signal : Bool) : ByteArray :=
  let offset := soundFrames start
  (Audio.Pcm.ofFn speaker.spec (soundFrames stop - offset) fun i _ =>
    sampleAt signal (offset+i)).bytes

/-- Controller, timing diagnostics and the latest packed frame. -/
structure Model where
  core : Core
  frame : ByteArray
  clock : GameLoop.Clock := {}
  keys : KeyState .default := .empty
  lastEdge : Option KeyEvent := none
  dropped : Nat := 0
  error : Option Error := none
  dialog : Option FileChooser.State := none
  nextDialog : Nat := 0
  opened : Option Grant := none
  drops : Array FileDrop.Grant := #[]
  muted : Bool := false
  sound : Option Audio.Status := none

/-- Create a new session from a core without capturing it in a subscription. -/
def initial (core : Core) : Model := {core,frame := framebuffer core}

/-- Only the raw edge handler toggles the lamp. Held direction is polled at each tick. -/
inductive Msg where
  | frame (info : FrameInfo)
  | key (event : KeyEvent)
  | window (event : WindowEvent)
  | gesture (event : Event) (token : UserActivation)
  | choose (input : FileChooser.Input)
  | dropped (files : Array FileDrop.Grant)
  | sound (status : Audio.Status)

private def move (pad : Pad) (keys : KeyState .default) (c : Core) : Core :=
  let left := keys.pressed pad.left
  let right := keys.pressed pad.right
  let x := if left == right then c.x else if left then max 16 (c.x-2) else min 239 (c.x+2)
  {c with tick := c.tick+1,x}

private def sample := "Signal.lantern"

private def choose (m : Model) (out : FileChooser.Output) : Model :=
  match out with
  | .active state _ => {m with dialog := some state}
  | .finished none => {m with dialog := none}
  | .finished (some grant) =>
    if grant.path != FileChooser.child "/Samples" sample then {m with dialog := none}
    else {initial {x := 164,signal := true} with
      opened := some grant,nextDialog := m.nextDialog,muted := m.muted,sound := m.sound}

private def openSample (m : Model) (token : UserActivation) : Model × List (Cmd Msg Fx) :=
  let req : DialogRequest := {id := m.nextDialog,mode := .openFile,title := "Open mock session"}
  match FileChooser.start req "/Samples" with
  | .error e => ({m with error := some e},[])
  | .ok (.active s (some (.list ticket))) =>
    let entries := #[FileChooser.Entry.mk sample .file]
    let loaded := FileChooser.step s (.reply ticket (some entries))
    let dialog := choose {m with nextDialog := m.nextDialog+1,keys := .empty,clock := {}} loaded
    (dialog,[.openDialog token req])
  | .ok _ => ({m with error := some (.invalidArgument "missing sample request")},[])

-- Stop the sound at once: nobody waits for the end of a tune to leave.
private def quit : List (Cmd Msg Fx) := [speaker.stop (drain := false),.quit]

private def step (pad : Pad) (msg : Msg) (m : Model) : Model × List (Cmd Msg Fx) :=
  match msg with
  | .window event =>
    ({m with keys := m.keys.window event},if event == .closeRequested then quit else [])
  | .gesture ⟨.key k,false⟩ token =>
    if !m.dialog.isSome && k.down && !k.repeat && k.composition == .plain &&
        (k.logical == .function 2 || (k.modifiers.control && k.logical == .character 'o'))
    then openSample m token else (m,[])
  | .gesture .. => (m,[])
  | .choose input =>
    match m.dialog with
    | some state => (choose m (FileChooser.step state input),[])
    | none => (m,[])
  | .dropped files =>
    if m.dialog.isSome || files.isEmpty then (m,[]) else
      -- A mock cartridge changes the starting scene. Keep the grants in
      -- source order without interpreting their names or opening any path.
      ({initial {x := 44} with
        drops := files,nextDialog := m.nextDialog,muted := m.muted,sound := m.sound},[])
  | .key key =>
    if let some s := m.dialog then
      if !key.down || key.repeat then (m,[]) else
      let action := match key.logical with
        | .escape => some FileChooser.Action.cancel
        | .enter => some (if s.name.isEmpty then .select sample else .confirm s.name)
        | _ => none
      match action with
      | none => (m,[])
      | some a => (choose m (FileChooser.step s (.user s.ticket a)),[])
    else if key.down && key.logical == .escape then (m,quit)
    else match m.keys.update key with
    | .error err => ({m with error := some err},[])
    | .ok (keys,edge) =>
      let toggle := edge.physical == pad.signal && edge.down && !edge.repeat
      let core := if toggle then {m.core with signal := !m.core.signal} else m.core
      if edge.physical == pad.mute && edge.down && !edge.repeat then
        let muted := !m.muted
        ({m with keys,core,lastEdge := some edge,muted},[speaker.volume (if muted then 0 else 100)])
      else ({m with keys,core,lastEdge := some edge},[])
  | .sound status => ({m with sound := some status},[])
  | .frame info =>
    if m.dialog.isSome then (m,[]) else
    let batch := advance m.clock info
    let m := {m with clock := batch.clock,dropped := m.dropped + batch.dropped}
    if batch.steps == 0 then (m,[]) else
      let core := batch.run (move pad m.keys) m.core
      ({m with core,frame := framebuffer core},
        [speaker.write (pcm m.core.tick core.tick core.signal)])

/-- Advance the mock core, producing one PCM block per nonempty catch-up batch. The stream
follows the simulation: a new session (its tick went back) drops the sound of the old one,
and the stream is paused exactly while the chooser is open. -/
def update (pad : Pad) (msg : Msg) (m : Model) : Model × List (Cmd Msg Fx) :=
  -- Read these first and let go of the old model (R-NES-4).
  let tick := m.core.tick
  let held := m.dialog.isSome
  let (m,cmds) := step pad msg m
  let hold := m.dialog.isSome
  let flush := if m.core.tick < tick then [speaker.flush] else []
  let pause := if hold == held then [] else [speaker.pause hold]
  (m,flush ++ pause ++ cmds)

/-- Window status never includes untrusted filenames. -/
def title (m : Model) : String :=
  if let some dialog := m.dialog then
    if dialog.name.isEmpty then "Lantern Bay - Open" else "Lantern Bay - Selected"
  else if m.opened.isSome then "Lantern Bay - Signal"
  else if !m.drops.isEmpty then s!"Lantern Bay - Dropped {m.drops.size}"
  else if m.muted then "Lantern Bay - Muted"
  else "Lantern Bay"

/-- F2 or Ctrl+O opens the in-memory sample chooser. Enter selects and
confirms. Escape cancels a chooser or quits the running mock session. -/
def program (pad : Pad := {}) : Program Model Msg Fx Audio.Status where
  init := (initial {},[speaker.start])
  update := update pad
  scene m := Window (title m) (match m.dialog with
    | some s => s.view Msg.choose 62
    | none => (PixelView (.indexed m.frame palette 256 240)
        .integerNearest (label := some "Lantern Bay. A and D steer, Space signals. M mutes. F2 opens."))
        |>.onDropFiles Msg.dropped)
  subscriptions m := if m.dialog.isSome then [.rawKeys .key,.windowEvents .window]
    else .activated Msg.gesture :: GameLoop.subscriptions .frame .key .window
  onEffect := Audio.reply .sound

end LeanGtk.NesShell
