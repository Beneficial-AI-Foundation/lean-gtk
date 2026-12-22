import LeanGtk.Backend.Audio.Null
import LeanGtk.Audio.Wav

/-!
# Testing sound without a device (Plan.md §5.10, §4.15 M-8, M-11)

A program's sound requests are values, so a test can collect them with their times and ask what
would have been heard. `Test.Audio.run` gives them to a session on the capture device
(`Audio.Null.Rig`) and lets the time between them pass. The `Outcome` has the PCM of every
stream, the answers the app would have got, and the session at the end; `Outcome.toWav` makes a
WAV file of a stream, to compare with a golden file.

**What a track contains.** The clock of a stream runs only while the stream has frames queued
or expects sound. So a track has no silence for the time before the first write, for a pause,
or after a flush until the next write. Sound missing in the middle of a stream is silence in the
track and an underrun in the status. Between two requests the time passes in steps of
`Config.tick`; the sound does not depend on it, but the number of underruns does, and so does
the silence at the very end of a stream, which fills up the last step.

**After the last request** the run goes on until every stream that is not paused has played what
it has queued, or until `Config.stop`.

**Schedules.** `Test.Audio.replay` has no clock: the device's demands are part of the schedule,
between the requests. It plays the same schedule as a device that must be fed
(`Style.demand`) and as one that grants credit (`Style.credit`).

**Conformance (M-11).** `Script.conformance` is a schedule with the sound and the counters it
must give, written down from the pure pipeline and not through a session. Every sound backend
runs its requests: the clocked null device, both styles of `replay`, the sound-server stream and
the macOS driver. Its times are such that a clock at the nominal rate makes the demands of the
schedule by itself. No demand asks for more than is queued, so no backend has to add silence.
-/

namespace LeanGtk.Test.Audio

open LeanGtk.Audio LeanGtk.Audio.Null

/-- The longest time a run may cover, unless the test says otherwise: ten minutes. -/
@[noinline] def defaultLongest : Nat := 600000000000

/-- How to run a list of requests. Times are in nanoseconds. -/
structure Config where
  /-- The layout and encoding of the device; `none` takes each stream as it is. -/
  output : Option DeviceFormat := none
  /-- The longest step of the clock: 10 ms. -/
  tick : Nat := 10000000
  /-- The most bytes recorded of one stream: 16 MiB. What does not fit is counted, and `pcm`
  and `toWav` refuse such a stream. -/
  limit : Nat := 16777216
  /-- When to stop; `none` is when everything queued has been played. -/
  stop : Option Nat := none
  /-- The latest time allowed for a request and for `stop`. -/
  longest : Nat := defaultLongest

/-- What came of a run. -/
structure Outcome (lim : Limits) where
  /-- The session, the device and the recording at the end. -/
  rig : Rig lim
  /-- The time at the end. -/
  time : Nat := 0
  /-- The answers to `start`, `query` and `stop`, each with the time and the stream, the
  newest first (`answers` has them in order). -/
  heard : List (Nat × StreamId × Status) := []
  /-- The errors for the driver's log, the newest first (`log` has them in order). -/
  logged : List (Nat × Error) := []

namespace Outcome

variable {lim : Limits}

/-- The session at the end. -/
def session (o : Outcome lim) : Session lim := o.rig.session

/-- The answers the app got, in order. -/
def answers (o : Outcome lim) : List (Nat × StreamId × Status) := o.heard.reverse

/-- The errors for the driver's log, in order. -/
def log (o : Outcome lim) : List (Nat × Error) := o.logged.reverse

/-- The recording of every stream that got a buffer, in the order they first did. -/
def tracks (o : Outcome lim) : List Track :=
  match o.rig.capture with
  | some c => c.tracks
  | none => []

/-- The recordings under an id, one for each time it was started and played. -/
def tracksOf (o : Outcome lim) (id : StreamId) : List Track :=
  o.tracks.filter fun t => t.id == id

/-- The sound of a stream, in the format of the device. `nth` counts the times the id was
started and played, from 0. A recording that did not fit is an error. -/
def pcm (o : Outcome lim) (id : StreamId) (nth : Nat := 0) : Result Pcm :=
  match (o.tracksOf id)[nth]? with
  | some t => t.pcm lim
  | none => .error (.notFound "recorded sound stream")

/-- The sound of a stream as a WAV file. -/
def toWav (o : Outcome lim) (id : StreamId) (nth : Nat := 0) : Result ByteArray :=
  match o.pcm id nth with
  | .ok p => Wav.encode lim p
  | .error e => .error e

/-- The status of an id now, as a query would answer it. -/
def status (o : Outcome lim) (id : StreamId) : Status :=
  ((o.session.handle (.query id)).answer).getD {}

/-- One request at the time `t`. -/
def ask (o : Outcome lim) (t : Nat) (q : Request) : Outcome lim :=
  let r := o.rig.request q
  { rig := r.rig, time := t
    heard := match r.answer with
      | some a => (t, q.id, a) :: o.heard
      | none => o.heard
    logged := match r.log with
      | some e => (t, e) :: o.logged
      | none => o.logged }

end Outcome

/-! ## Against the clock -/

/-- `n` steps of the clock. -/
def ticks {lim : Limits} (tick : Nat) : Nat → Rig lim → Rig lim
  | 0, r => r
  | n + 1, r => ticks tick n (r.advance tick)

/-- Let `d` nanoseconds pass, in steps of at most `tick`. With nothing playing there is nothing
to do. -/
def pass {lim : Limits} (tick : Nat) (r : Rig lim) (d : Nat) : Rig lim :=
  if r.session.needsClock then (ticks tick (d / tick) r).advance (d % tick) else r

/-- Tick until no stream has frames for the device, at most `n` times. Counts the ticks. -/
def playOut {lim : Limits} (tick : Nat) : Nat → Outcome lim → Outcome lim
  | 0, o => o
  | n + 1, o =>
    if o.session.waiting.isEmpty then o
    else playOut tick n { o with rig := o.rig.advance tick, time := o.time + tick }

/-- The ticks in which the fullest queue at the lowest rate is played. -/
def playOutTicks (lim : Limits) (tick : Nat) : Nat :=
  durationUntil minRate 0 lim.audioQueue / tick + 1

/-- The error of a time before the one it follows. -/
def unordered : Error := .invalidArgument "times of a sound test are not in order"

/-- The error of a time after `Config.longest`. -/
def tooLong : Error := .invalidArgument "time of a sound test is above the longest allowed"

/-- Move on to the time `t`. -/
def reach {lim : Limits} (cfg : Config) (o : Outcome lim) (t : Nat) : Result (Outcome lim) :=
  if t < o.time then .error unordered
  else if cfg.longest < t then .error tooLong
  else .ok { o with rig := pass cfg.tick o.rig (t - o.time), time := t }

/-- The requests in order, each at its time. -/
def runAll {lim : Limits} (cfg : Config) :
    List (Nat × Request) → Outcome lim → Result (Outcome lim)
  | [], o => .ok o
  | (t, q) :: rest, o =>
    match reach cfg o t with
    | .ok o => runAll cfg rest (o.ask t q)
    | .error e => .error e

/-- The step of the clock is positive, and no stream can have more frames due in one step than
one advance asks for; so no silence is left out of a track. -/
def Config.check (cfg : Config) (lim : Limits) : Result Unit :=
  if cfg.tick = 0 then .error (.invalidArgument "tick of a sound test is 0")
  else lim.check .audioQueue (framesOfDuration lim.audioRate cfg.tick + 1)

/-- Plays the sound requests of a program, each with the time in nanoseconds at which it was
made, on the capture device (Plan.md §5.10). The times count from any start and must not go
back. The first request is at its own time after 0. -/
def run (requests : List (Nat × Request)) (cfg : Config := {}) (lim : Limits := .default) :
    Result (Outcome lim) :=
  match cfg.check lim with
  | .error e => .error e
  | .ok () =>
    match runAll cfg requests { rig := .start lim cfg.output (some cfg.limit) } with
    | .error e => .error e
    | .ok o =>
      match cfg.stop with
      | some t => reach cfg o t
      | none => .ok (playOut cfg.tick (playOutTicks lim cfg.tick) o)

/-! ## Against a schedule -/

/-- How the device of a schedule gets its frames. -/
inductive Style where
  /-- It must be fed: `Event.demand`. -/
  | demand
  /-- It grants credit: `Event.take`. -/
  | credit
  deriving DecidableEq, Repr

/-- One thing in a schedule. -/
inductive Cue where
  /-- The app asks. -/
  | ask (q : Request)
  /-- The device wants frames for the open stream of this id. -/
  | want (id : StreamId) (frames : Nat)

/-- The device's side of a cue: the event for the stream. -/
def Style.event (style : Style) (key : StreamKey) (spec : Spec) (frames : Nat) : Event :=
  match style with
  | .demand => .demand key frames
  | .credit => .take key (spec.bytesOfFrames frames)

/-- One cue at the time `t`. -/
def cue {lim : Limits} (style : Style) (o : Outcome lim) (t : Nat) : Cue → Result (Outcome lim)
  | .ask q => .ok (o.ask t q)
  | .want id frames =>
    match lim.check .audioQueue frames with
    | .error e => .error e
    | .ok () =>
      match o.session.find id with
      | some e =>
        if e.stream.isClosed then .error (.notFound "open sound stream of a schedule")
        else .ok { o with
          rig := o.rig.event (style.event e.key e.stream.deviceSpec frames), time := t }
      | none => .error (.notFound "open sound stream of a schedule")

/-- The cues in order. -/
def replayAll {lim : Limits} (style : Style) :
    List (Nat × Cue) → Outcome lim → Result (Outcome lim)
  | [], o => .ok o
  | (t, c) :: rest, o =>
    if t < o.time then .error unordered
    else
      match cue style o t c with
      | .ok o => replayAll style rest o
      | .error e => .error e

/-- Plays a schedule of requests and device demands. No clock runs: the times only have to be
in order. -/
def replay (style : Style) (cues : List (Nat × Cue)) (output : Option DeviceFormat := none)
    (limit : Nat := 16777216) (lim : Limits := .default) : Result (Outcome lim) :=
  replayAll style cues { rig := .start lim output (some limit) }

/-! ## The conformance script -/

/-- A schedule, and what every backend must make of it. -/
structure Script where
  /-- What to call it. -/
  name : String
  /-- The requests and the demands, with their times in nanoseconds. At one time the demands
  come first: they are for the time that has passed. -/
  cues : List (Nat × Cue)
  /-- The bytes each stream must hand over, in its own format. -/
  sound : List (StreamId × ByteArray)
  /-- The final status of each stream. -/
  final : List (StreamId × Status)

namespace Script

/-- The requests with their times, for a backend that has a device or a clock of its own. -/
def requests (s : Script) : List (Nat × Request) :=
  s.cues.filterMap fun (t, c) => match c with
    | .ask q => some (t, q)
    | .want _ _ => none

/-- The time of the last cue. -/
def length (s : Script) : Nat := s.cues.foldl (fun n c => max n c.1) 0

/-- What is wrong with an outcome, one line for each difference; empty when the backend
conforms. -/
def differences {lim : Limits} (s : Script) (o : Outcome lim) : List String :=
  (s.sound.filterMap fun (id, want) =>
    match o.pcm id with
    | .ok p => if p.bytes = want then none
      else some s!"stream {id}: {p.bytes.size} bytes, not the {want.size} expected"
    | .error e => some s!"stream {id}: {e}") ++
  s.final.filterMap fun (id, want) =>
    if o.status id = want then none
    else some s!"stream {id}: status {repr (o.status id)}, expected {repr want}"

/-- Mono, signed 16-bit, 8 000 Hz: eight frames in a millisecond. -/
def mono : Spec := { rate := 8000, channels := .mono, format := .s16le }

/-- Stereo, unsigned 8-bit, 8 000 Hz. -/
def stereo : Spec := { rate := 8000, channels := .stereo, format := .u8 }

/-- Frames `start` to `start + n` of a rising mono ramp. No two of the first 200 frames are
equal. -/
def ramp (start n : Nat) : Pcm :=
  Pcm.ofFn mono n fun f _ => ((start + f : Nat) : Int) * 250 - 20000

/-- Frames `start` to `start + n` of a rising stereo ramp whose channels differ. -/
def stairs (start n : Nat) : Pcm :=
  Pcm.ofFn stereo n fun f c => (((start + f) * 2 + c : Nat) : Int) * 256 - 32768

/-- A queue of 32 frames (4 ms) and a latency target of 16 (2 ms). -/
def small (overflow : Overflow) : StreamConfig :=
  { latency := 2000000, maxQueue := 4000000, overflow }

/-- Cues at a time in milliseconds. -/
def atMs (ms : Nat) (cues : List Cue) : List (Nat × Cue) := cues.map ((ms * 1000000, ·))

/-- Buffers one after the other. -/
def join (ps : List Pcm) : ByteArray := ps.foldl (fun b p => b ++ p.bytes) .empty

/-- The script of the conformance suite (M-11). Three streams, one for each overflow policy:

* stream 0 (mono, `dropNewest`): write, half gain, pause and resume, unity gain, an overflow
  that loses the 8 newest frames, a flush that drops 16, a write after it, and a stop with a
  drain;
* stream 1 (stereo, `dropOldest`): an overflow that loses the 8 oldest frames, and a drain;
* stream 2 (mono, `flush`): an overflow that loses the 16 queued frames, and a stop without a
  drain that loses 8. -/
def conformance : Script where
  name := "conformance"
  cues :=
    atMs 0 [.ask (.start 0 mono (small .dropNewest)), .ask (.write 0 (ramp 0 24).bytes)] ++
    atMs 1 [.want 0 8, .ask (.gain 0 32768)] ++
    atMs 2 [.want 0 8, .ask (.pause 0 true)] ++
    atMs 3 [.ask (.write 0 (ramp 24 16).bytes), .ask (.query 0)] ++
    atMs 4 [.ask (.pause 0 false)] ++
    atMs 5 [.want 0 8, .ask (.gain 0 65536), .ask (.write 0 (ramp 40 24).bytes),
      .ask (.start 1 stereo (small .dropOldest)), .ask (.write 1 (stairs 0 32).bytes)] ++
    atMs 6 [.want 0 8, .want 1 8, .ask (.write 1 (stairs 32 16).bytes)] ++
    atMs 7 [.want 0 8, .want 1 8, .ask (.flush 0), .ask (.write 0 (ramp 64 16).bytes),
      .ask (.start 2 mono (small .flush)), .ask (.write 2 (ramp 100 24).bytes)] ++
    atMs 8 [.want 0 8, .want 1 8, .want 2 8, .ask (.stop 0 true),
      .ask (.write 2 (ramp 124 24).bytes)] ++
    atMs 9 [.want 0 8, .want 1 8, .want 2 8, .ask (.stop 1 true)] ++
    atMs 10 [.want 1 8, .want 2 8, .ask (.stop 2 false), .ask (.query 0), .ask (.query 1)]
  sound :=
    [(0, join [ramp 0 8, (ramp 8 16).gain 32768, ramp 24 16, ramp 64 16]),
      (1, join [stairs 0 8, stairs 16 32]),
      (2, join [ramp 100 8, ramp 124 16])]
  final :=
    [(0, { state := .closed, accepted := 80, delivered := 56, dropped := 24 }),
      (1, { state := .closed, accepted := 48, delivered := 40, dropped := 8 }),
      (2, { state := .closed, accepted := 48, delivered := 24, dropped := 24 })]

/-- The scripts every sound backend runs. -/
def all : List Script := [conformance]

end Script

end LeanGtk.Test.Audio
