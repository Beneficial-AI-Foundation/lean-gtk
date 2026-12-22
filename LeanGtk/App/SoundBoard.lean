import LeanGtk.App.Audio
import LeanGtk.App.Program
import LeanGtk.Audio.Time
import LeanGtk.Audio.Voices
import LeanGtk.View.Builder
import LeanGtk.View.ForEach
import LeanGtk.Widgets.Button
import LeanGtk.Widgets.Icon
import LeanGtk.Widgets.Slider

/-! # A sound board (Plan.md §5.10, §4.15 M-4, M-5, M-10)

Eight pads, each a named sound that is computed here with integers: no recording and no file.
A pad is pressed with the mouse, with its key 1 to 8, with Tab and Space, or by assistive
technology. A pad that loops is switched on and off. Escape stops everything.

**One stream, many voices.** The clips play in a pool of at most `voiceLimit` voices
(`Audio.Voices`), which is mixed here into one stream. The stream is open only while the pool
is not empty: the first press opens it, and the update that renders the last frame of the last
voice also stops it, so that the session plays what is queued and closes it. A press after that
opens the next stream, with a new id, and is heard at once beside the rest of the old one. A
pad stays lit until its sound was heard, not only rendered (`Playing.ends`).

**When to render.** While something plays, the program subscribes to frames. Each frame asks
the session for its `Status`, and the answer says how many frames are queued. The program then
renders what is missing to `ahead` frames. So the device sets the pace: nothing drifts however
long a loop runs, and after a late frame the queue is full again at once. An answer counts only
if it knows every frame written so far (`accepted = written`); older ones would make the
program write twice. With nothing playing there is no frame subscription and no open stream
(`idle_sleeps`), and the window sleeps.

**Latency.** The runtime hands over the effects of an update after it has painted the window,
and any visible change repaints the whole window, which takes 0.15 to 0.7 s (it depends on the load). Two things
follow.

* A press changes what is heard at once and what is shown (`Shown`) on a later frame. So the
  first sound does not wait for the paint, only for the server to open the stream.
* The queue has to last through a paint, or every press would tear a hole into the sounds that
  play. The program knows when the window is about to change: it first fills the queue to
  `paintAheadTime` (600 ms), and lets the window change on a frame after the answer to that
  write (`Model.filled`), at most every `paintEvery`. It has to wait for the answer: the
  runtime hands over one effect at a time, and a paint can come before each of them.
* Otherwise it keeps `aheadTime` (300 ms), which is there for the paints that it does not see
  coming: the pointer over a pad, the focus, the slider. Several of them in a row, as in a
  click with the mouse, can still outlast the queue on a busy machine. Then there is a gap.

A sound that joins others is mixed behind what is written already, so it comes 0.3 s later, and
up to 0.6 s if the window is changing. When a pad can be repainted alone, both numbers can go
down to about 60 ms.

**A full pool** refuses a voice. The program then stops the sound that started first, but a
loop only if there is nothing else, and says so.

**A loop that is switched off** plays its pass to the end (at most half a second after what is queued), where its
wave is at rest. So there is no click. Pressed again before that, it goes on.

**Without sound.** If the session gives a reason why it is silent, the status line shows it and
the board goes on, because the session keeps the time of a silent stream. With `muted` the
program makes no sound request at all. Then, and if the session refuses the stream, the time
of the frames moves the voices on (`Audio.FrameClock`, no rounding error).
-/

namespace LeanGtk.SoundBoard
open LeanGtk.Audio (Voices VoiceId FrameClock Status)

/-! ## Sounds -/

/-- The pads, in the order of their keys. -/
inductive Pad where
  | kick | snare | hat | bell | chord | chirp | drone | tick
  deriving DecidableEq, Repr, Inhabited

/-- All pads: keys 1 to 8. -/
def Pad.all : Array Pad := #[.kick,.snare,.hat,.bell,.chord,.chirp,.drone,.tick]

/-- The name on the pad, which is also its spoken name. -/
def Pad.name : Pad → String
  | .kick => "Kick"
  | .snare => "Snare"
  | .hat => "Hat"
  | .bell => "Bell"
  | .chord => "Chord"
  | .chirp => "Chirp"
  | .drone => "Drone"
  | .tick => "Tick"

/-- Does the pad play until it is pressed again? -/
def Pad.loops : Pad → Bool
  | .drone | .tick => true
  | _ => false

/-- The format of the clips and of the stream: signed 16-bit mono at 48 000 Hz. -/
def spec : Audio.Spec := {rate := 48000,channels := .mono,format := .s16le}

/-- The most sounds at once. -/
def voiceLimit : Nat := 8

/-- The limits of the board: the usual ones with a small pool. -/
def limits : Limits := {Limits.default with audioVoices := voiceLimit}

/-- The length of a clip in frames. The loops hold whole periods: 200 ms and 500 ms. -/
def Pad.frames : Pad → Nat
  | .kick => 14400
  | .snare => 10560
  | .hat => 4800
  | .bell => 76800
  | .chord => 67200
  | .chirp => 16800
  | .drone => 9600
  | .tick => 24000

/-- A sine wave of the height `level`; one turn is 16384. Bhaskara's rational approximation,
which is within 0.2 % and needs no table. -/
def sine (turn : Nat) (level : Int) : Int :=
  let p := turn % 16384
  let h := p % 8192
  let q := h * (8192 - h)
  let y : Int := 16 * q * level / (335544320 - 4 * q : Nat)
  if p < 8192 then y else -y

/-- The phase of a steady tone of `hz` at frame `i`. -/
private def tone (hz i : Nat) : Nat := i * hz * 16384 / 48000

/-- The phase of a tone that glides evenly from `first` to `last` hertz in `n` frames. -/
private def glide (first last n i : Nat) : Nat :=
  let turns : Int := first * i + ((last : Int) - first) * (i * i / (2 * n) : Nat)
  (turns * 16384 / 48000).toNat

/-- A level that falls from 1024 to 0 in `n` frames, fast at first. -/
private def decay (n i : Nat) : Nat :=
  let r := (n - i) * 1024 / n
  r * r / 1024

private def scaled (x : Int) (level : Nat) : Int := x * level / 1024

/-- `n` values of a fixed-seed generator (Park and Miller), from −8192 to 8191. Each run of the
program makes the same noise. -/
def noise (n : Nat) : Array Int :=
  (n.fold (fun _ _ (s : Nat × Array Int) =>
    let x := s.1 * 48271 % 2147483647
    (x,s.2.push (((x / 1024 % 16384 : Nat) : Int) - 8192))) (20211,Array.emptyWithCapacity n)).2

/-- The sample of frame `i`. `hiss` is the noise, as long as the clip. -/
private def Pad.sample (hiss : Array Int) (p : Pad) (i : Nat) : Int :=
  let n := p.frames
  -- Two milliseconds of attack, so that no sound starts with a click.
  let attack := fun (x : Int) => x * (min i 96 : Nat) / 96
  let h := fun k => hiss[k]?.getD 0
  match p with
  | .kick => attack (scaled (sine (glide 170 42 n i) 13000) (decay n i))
  | .snare =>
    let soft := (h i + h (i-1) + h (i-2) + h (i-3)) / 3
    attack (scaled soft (decay n i) + scaled (sine (tone 185 i) 5000) (decay 4800 i))
  | .hat => attack (scaled ((h i - h (i-1)) / 2) (decay n i))
  | .bell => attack (scaled (sine (tone 660 i) 5000) (decay n i) +
      scaled (sine (tone 1822 i) 2600) (decay 38400 i) +
      scaled (sine (tone 3564 i) 1400) (decay 14400 i))
  | .chord => attack (scaled (sine (tone 262 i) 3000 + sine (tone 330 i) 2700 +
      sine (tone 392 i) 2700 + sine (tone 523 i) 1500) (decay n i))
  | .chirp => attack (scaled (sine (glide 520 1560 n i) 7000) (decay n i))
  | .drone =>
    -- Every part has a whole number of periods in the clip, so the loop has no seam.
    let swell := 896 + sine (tone 5 i) 128
    (sine (tone 110 i) 4200 + sine (tone 165 i) 2400 + sine (tone 220 i) 1500) * swell / 1024
  | .tick => attack (scaled (sine (tone 1200 i) 8000) (decay 2400 i))

/-- A clip and the outline that its pad shows. -/
structure Sound where
  /-- The sound. -/
  clip : Audio.Clip limits
  /-- The loudest sample in each part of the clip, from 0 to 32768. -/
  outline : Array Nat

/-- The bars of an outline. -/
private def bars : Nat := 28

/-- Compute the sound of a pad. -/
def Pad.sound (p : Pad) : Result Sound := do
  let hiss := match p with
    | .snare | .hat => noise p.frames
    | _ => #[]
  let clip ← Audio.Clip.tabulate limits spec p.frames fun f _ => p.sample hiss f
  let part := p.frames / bars
  let outline := (Array.range bars).map fun k =>
    part.fold (fun i _ top => max top (clip.pcm.sample (k * part + i) 0).natAbs) 0
  return {clip,outline}

/-! ## The program -/

/-- How far the sound is written ahead: 300 ms. It has to be longer than a repaint. -/
def aheadTime : Duration := 300000000

/-- How far the sound is written ahead before the window changes: 600 ms. -/
def paintAheadTime : Duration := 600000000

/-- The time between display frames that the board needs: 50 ms. Nothing in the window moves. -/
def interval : Duration := 50000000

/-- The shortest time between two changes of the window while something plays: 200 ms. -/
def paintEvery : Duration := 200000000

/-- `aheadTime` in frames of the stream. -/
def ahead : Nat := Audio.framesOfDuration spec.rate aheadTime

/-- `paintAheadTime` in frames of the stream. -/
def paintAhead : Nat := Audio.framesOfDuration spec.rate paintAheadTime

/-- The only effects are sound requests. -/
inductive Fx where
  | audio (r : Audio.Request)

/-- The sound request in an effect. -/
def Fx.request? : Fx → Option Audio.Request
  | .audio r => some r

/-- The stream with this id. The device holds 40 ms; the rest of `ahead` waits in the
session, which hands it over without the program. -/
def speaker (id : Audio.StreamId) : Audio.Player Fx where
  effect := .audio
  id := id
  spec := spec
  cfg := {latency := 40000000,maxQueue := 800000000}

/-- A sound that can be heard: a voice and the pad it came from. -/
structure Playing where
  /-- The pad. -/
  pad : Pad
  /-- The voice. -/
  voice : VoiceId
  /-- A loop that was switched off and plays its pass to the end. -/
  ending : Bool := false
  /-- The voice has left the pool, and its sound ends at this frame of the stream. -/
  ends : Option Nat := none
  deriving DecidableEq, Repr

/-- The stream that can be heard. -/
structure Stream where
  /-- Its id. -/
  id : Audio.StreamId
  /-- The frames written to it. -/
  written : Nat := 0
  /-- All of it is written; the session plays the rest and closes it. -/
  stopped : Bool := false
  deriving DecidableEq, Repr

/-- What the window tells about the sound. -/
structure Shown where
  /-- What can be heard, the oldest first. -/
  playing : List Playing := []
  /-- Why the session is silent. -/
  fault : Option String := none
  /-- Something to tell about the last press. -/
  note : Option String := none
  deriving DecidableEq, Repr

/-- The state of the board. The fields of `Shown` are the current ones; `shown` is what the
window shows until the next frame. -/
structure Model extends Shown where
  /-- The sounds of `Pad.all`, in that order. -/
  sounds : Array Sound
  /-- The pool. -/
  voices : Voices limits spec
  /-- What the window shows. -/
  shown : Shown := {}
  /-- When the window last changed, since the pool was empty. -/
  painted : Option Instant := none
  /-- An answer said that the queue is long enough for a paint, so the window can change. -/
  filled : Bool := false
  /-- The stream. `none` with voices in the pool means that the time of the frames moves
  them on. -/
  stream : Option Stream := none
  /-- The id of the next stream. -/
  nextStream : Audio.StreamId := 0
  /-- The position without a stream. -/
  clock : FrameClock := {}
  /-- The volume in percent. -/
  volume : Nat := 80
  /-- Make no sound requests at all. -/
  muted : Bool := false

/-- What can happen. -/
inductive Msg where
  /-- A pad was pressed. -/
  | press (pad : Pad)
  /-- The slider moved. -/
  | volume (percent : Rat)
  /-- Silence, now. -/
  | stopAll
  /-- A key anywhere in the window. -/
  | key (event : KeyEvent)
  /-- The next display frame, while something plays. -/
  | frame (info : FrameInfo)
  /-- An answer about a stream. -/
  | sound (id : Audio.StreamId) (status : Status)

/-- Render `n` frames of the pool and write them, if there is a stream. The stream ends with
the last voice. -/
private def feed (m : Model) (n : Nat) : Model × List (Cmd Msg Fx) :=
  if n == 0 then (m,[]) else
  match m.voices.render n with
  | .error e => ({m with note := some (toString e)},[])
  | .ok (pcm,voices) =>
    let idle := voices.count == 0
    let m := {m with
      voices,note := if idle then none else m.note}
    match m.stream with
    | none => ({m with playing := m.playing.filter fun p => voices.isPlaying p.voice},[])
    | some s =>
      let out := speaker s.id
      let written := s.written + n
      -- What was rendered now is heard later.
      let playing := m.playing.map fun p =>
        if p.ends.isNone && !voices.isPlaying p.voice then {p with ends := some written} else p
      ({m with playing,stream := some {s with written,stopped := idle}},
        out.write pcm.bytes :: if idle then [out.stop] else [])

/-- Make room in a full pool: the oldest sound that is not a loop goes, or the oldest loop. -/
private def makeRoom (m : Model) : Model :=
  if m.voices.count < voiceLimit then {m with note := none} else
  let live := m.playing.filter (·.ends.isNone)
  match (live.find? fun p => !p.pad.loops) <|> live.head? with
  | none => m
  | some old => {m with
      voices := m.voices.stop old.voice,playing := m.playing.filter (· != old)
      note := some s!"{voiceLimit} sounds at once: the oldest {old.pad.name} made way."}

/-- Start the sound of a pad, and the stream if nothing played before. -/
private def start (m : Model) (pad : Pad) : Model × List (Cmd Msg Fx) :=
  let quiet := m.voices.count == 0
  let m := makeRoom m
  let started : Result (VoiceId × Voices limits spec) := do
    let some sound := m.sounds[pad.ctorIdx]? | throw (.notFound "sound of the pad")
    m.voices.play sound.clip {looping := pad.loops}
  match started with
  | .error e => ({m with note := some (toString e)},[])
  | .ok (voice,voices) =>
    let m := {m with
      -- A new stream starts at once, beside the rest of the last one.
      voices,playing := (if quiet then [] else m.playing) ++ [{pad,voice}]
      painted := if quiet then none else m.painted}
    if !quiet then (m,[])
    else if m.muted then ({m with clock := {}},[])
    else
      let out := speaker m.nextStream
      let (m,cmds) := feed
        {m with stream := some {id := m.nextStream},nextStream := m.nextStream + 1,filled := false} paintAhead
      (m,out.start :: out.volume m.volume :: cmds)

/-- Start a sound, or switch a loop on or off. -/
private def press (m : Model) (pad : Pad) : Model × List (Cmd Msg Fx) :=
  match if pad.loops then m.playing.find? (fun p => p.pad == pad && p.ends.isNone) else none with
  | none => start m pad
  | some p =>
    let ending := !p.ending
    ({m with
      voices := m.voices.setLooping p.voice (!ending),note := none
      playing := m.playing.map fun q => if q == p then {q with ending} else q},[])

private def stopAll (m : Model) : Model × List (Cmd Msg Fx) :=
  ({m with voices := m.voices.stopAll,playing := [],stream := none,note := none},
    match m.stream with
    | some s => [(speaker s.id).stop (drain := false)]
    | none => [])

/-- The pad of a key: 1 to 8 without Control, Alt or Meta. -/
def Pad.ofKey (k : KeyEvent) : Option Pad := do
  guard (!k.modifiers.control && !k.modifiers.alt && !k.modifiers.«meta» && k.composition == .plain)
  let .character c := k.logical | none
  guard ('1' ≤ c)
  Pad.all[c.toNat - '1'.toNat]?

/-- An answer of the session: note why it is silent, and fill the queue. -/
private def heard (m : Model) (id : Audio.StreamId) (st : Status) : Model × List (Cmd Msg Fx) :=
  let m := match st.state with
    | .failed reason => {m with fault := some reason}
    | .playing => {m with fault := none}
    | _ => m
  match m.stream with
  | none => (m,[])
  | some s =>
    if s.id != id then (m,[])
    -- The end, or the session refused the stream. Then the frames keep the time.
    else if st.state == .closed then
      ({m with stream := none,clock := {},playing := if s.stopped then [] else m.playing},[])
    else if st.accepted != s.written then (m,[])
    else
    let at_ := s.written - st.queued
    let m := {m with playing := m.playing.filter (·.ends.all (at_ < ·))}
    if s.stopped then ({m with filled := true},[])
    else if m.shown == m.toShown then feed m (ahead - st.queued)
    -- Fill up for the paint. The answer to that write says that it has arrived.
    else if st.queued < (ahead + paintAhead) / 2 then feed m (paintAhead - st.queued)
    else ({m with filled := true},[])

/-- Let the window show the current state, if the queue can last through the paint. -/
private def settle (m : Model) (now : Instant) : Model :=
  if m.shown == m.toShown then m
  else if m.stream.isNone || (m.filled && m.painted.all (· + paintEvery ≤ now)) then
    {m with shown := m.toShown,painted := some now,filled := false}
  else m

/-- One step of the board. -/
def update (msg : Msg) (m : Model) : Model × List (Cmd Msg Fx) :=
  match msg with
  | .press pad => press m pad
  | .stopAll => stopAll m
  | .key k =>
    if !k.down || k.repeat then (m,[])
    else if k.logical == .escape then stopAll m
    else match Pad.ofKey k with
      | some pad => press m pad
      | none => (m,[])
  | .volume v =>
    let volume := min 100 v.floor.toNat
    ({m with volume},match m.stream with
      | some s => [(speaker s.id).volume volume]
      | none => [])
  | .frame info =>
    let m := settle m info.time
    match m.stream with
    | some s => (m,[(speaker s.id).query])
    | none =>
      let clock := m.clock.advance spec.rate info.delta
      feed {m with clock} (clock.frames - m.clock.frames)
  | .sound id st => heard m id st

/-- Frames are wanted only while something can be heard or the window is behind. -/
def subscriptions (m : Model) : List (Sub Msg) :=
  .rawKeys Msg.key ::
    if m.voices.count == 0 && m.stream.isNone && m.shown == m.toShown then [] else [.frames Msg.frame]

/-- With nothing playing, and nothing new to show, the board asks for no frames (M-10). -/
theorem idle_sleeps (m : Model) (voices : m.voices.count = 0) (stream : m.stream = none)
    (shown : m.shown = m.toShown) : subscriptions m = [.rawKeys Msg.key] := by
  simp [subscriptions,voices,stream,shown]

/-! ## The window -/

/-- The state of the sound in plain words. -/
def status (m : Model) : String :=
  let s := m.shown
  let names := (s.playing.map (·.pad.name)).eraseDups
  let what := ", ".intercalate names
  let note := match s.note with
    | some n => " " ++ n
    | none => ""
  if m.muted then
    "Muted by --mute." ++ (if names.isEmpty then "" else s!" On the board: {what}.") ++ note
  else if let some reason := s.fault then s!"Silent: {reason}." ++ note
  else if names.isEmpty then "Ready. Press a pad or a key from 1 to 8." ++ note
  else if m.volume == 0 then s!"The volume is 0. On the board: {what}." ++ note
  else s!"Playing: {what}." ++ note

/-- The size of the window. -/
def size : Size := ⟨486,324⟩

-- All bars are one path. The rasterizer then keeps one mask for a pad and not one for each bar.
private def outline (sound : Sound) (frame : IRect) (s : Scale) (ink : Rgba) : DisplayList :=
  let unit := s.factor
  let loudest := sound.outline.foldl max 1
  let mid : Rat := frame.y0 + (frame.height : Rat) * 23 / 32
  let left : Rat := frame.x0 + ((frame.width : Rat) - (3 * bars - 1 : Nat) * unit) / 2
  let path := sound.outline.toList.zipIdx.foldl (fun path (top,i) =>
    let half := unit * (max 1 (12 * top / loudest) : Nat)
    path.append (.rect (left + 3 * unit * i) (mid-half) (2 * unit) (2 * half))) Path.empty
  .fill path .nonzero (.solid ink)

-- A grid cell makes its child as large as the cell. A frame would only centre the button.
private def cell : Grid where
  columns := #[.fixed 104]
  rows := #[.fixed 74]
  cells := #[⟨0,0,1,1⟩]
  valid := by simp [GridCell.Valid]
  apart := by simp

private def padView (m : Model) (pad : Pad) : View Msg :=
  let lit := m.shown.playing.any fun p => p.pad == pad && !p.ending
  View.Grid (grid := some cell) (ViewM.emit {
    kind := .button
    props := {
      -- The empty second line leaves the lower half of the pad to the outline.
      label := s!"{pad.ctorIdx + 1}  {pad.name}\n ",accessibilityLabel := some pad.name
      accessibilityRole := if pad.loops then some .switch else none
      checked := if pad.loops then some lit else none
      buttonStyle := some (if lit then .prominent else .standard)
      draw := (m.sounds[pad.ctorIdx]?).map outline}
    handlers := {onTap := some (Msg.press pad)}} |>.font .headline)

/-- The board. It has few words, because every glyph is measured again for every frame. -/
def view (m : Model) : View Msg :=
  let silent := m.muted || m.shown.fault.isSome || m.volume == 0
  (VStack (spacing := 14) (alignment := .leading) do
    Text "Sound board" |>.font .title
    HStack (spacing := 10) do
      Icon (if silent then .volumeX else .volume2) (size := 20)
        |>.foreground (if silent then .secondary else .accent)
      Text (status m)
    for row in [[Pad.kick,.snare,.hat,.bell],[.chord,.chirp,.drone,.tick]] do
      HStack (spacing := 10) do
        for pad in row do padView m pad
    HStack (spacing := 12) do
      Text "Volume"
      Slider "Volume" ⟨m.volume,Msg.volume⟩ 0 100 5 150
      Text s!"{m.volume}%" |>.monospacedDigits |>.foreground .secondary
      View.Spacer
      Text "Esc" |>.font .caption |>.foreground .secondary
      Button "Stop all" Msg.stopAll |>.disabled m.shown.playing.isEmpty)
    |>.frame (width := some 446)
    |>.padding 20
    |>.frame (maxWidth := .infinity) (maxHeight := .infinity)
    |>.background .canvas

/-- The board before anything was pressed, with its sounds computed. -/
def initial (muted : Bool := false) : Result Model := do
  let voices ← Voices.create limits spec
  let sounds ← Pad.all.mapM Pad.sound
  return {sounds,voices,muted}

/-- The program. An answer names its stream, because a stream that has just ended and the next
one can both be answered. With `muted` it has no effects. -/
def program (muted : Bool := false) : Result (Program Model Msg Fx (Audio.StreamId × Status)) := do
  let m ← initial muted
  return {
    init := (m,[])
    update
    scene := fun m => Window "Sound board" (view m)
    subscriptions
    onEffect := fun _ (id,status) => some (.sound id status)}

end LeanGtk.SoundBoard
