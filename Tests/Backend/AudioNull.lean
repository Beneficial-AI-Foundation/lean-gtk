import LeanGtk.Test.Audio
import Tests.Kit.Golden
import Tests.Kit.Prop
import Tests.Kit.Suite

/-!
# Null and capture device suite (task 20.9; Plan.md §4.15 M-1, M-5, M-8, M-10, M-11, §5.10)

The conformance script in every style; odd rates against display frames; long pauses; drains;
the null device taking over from a lost one; the limit of the recorder; bad schedules; random
schedules against a model written here, which keeps lists of bytes and one exact fraction for
the time; and golden WAV files. The properties are proved in
`LeanGtk/Proofs/Correctness/AudioDevices.lean`; these tests run the compiled code.
-/

namespace Tests.Backend.AudioNull

open LeanGtk LeanGtk.Audio LeanGtk.Audio.Null LeanGtk.Test.Audio Tests.Kit

/-- One display frame at 60 Hz, rounded. -/
def frame : Nat := 16666667

/-- One hour. -/
@[noinline] def hour : Nat := 3600000000000

/-- Mono, signed 16-bit, 44 100 Hz. -/
def cd : Audio.Spec := { rate := 44100, channels := .mono, format := .s16le }

/-- Mono, unsigned 8-bit, 44 100 Hz: a frame is one byte. -/
def bytesSpec : Audio.Spec := { rate := 44100, channels := .mono, format := .u8 }

/-- The bytes `from`, `from + 1`, … modulo 251. -/
def count (start n : Nat) : ByteArray :=
  (List.range n).foldl (fun b i => b.push (UInt8.ofNat ((start + i) % 251))) .empty

/-- Run operations on a fresh rig that records. -/
def rig (ops : List Rig.Op) : Rig .default := (Rig.start .default none (some 1000000)).run ops

/-- The status of a stream. -/
def statusOf (r : Rig .default) (id : StreamId) : Status :=
  ((r.session.handle (.query id)).answer).getD {}

/-- What was recorded, by key. -/
def heard (r : Rig .default) (k : StreamKey) : List UInt8 :=
  match r.capture.bind (·.find k) with
  | some t => t.bytes.data.toList
  | none => []

/-- A run failed, with this error. -/
def failsWith {lim : Limits} (r : Result (Outcome lim)) (e : Error) : Bool :=
  match r with
  | .error x => x == e
  | .ok _ => false

/-! ## Conformance -/

/-- Every script, on the schedule in both styles and on the clock with several ticks. -/
def conformance : IO Nat := do
  let mut bad := 0
  for s in Script.all do
    let runs : List (String × Result (Outcome .default)) :=
      [("demand", replay .demand s.cues), ("credit", replay .credit s.cues),
        ("clock", Test.Audio.run s.requests),
        ("clock, stopped", Test.Audio.run s.requests { stop := some s.length }),
        ("clock, odd tick", Test.Audio.run s.requests { tick := 333333 })]
    for (style, r) in runs do
      match r with
      | .error e => bad := bad + (← expect s!"{s.name}, {style}: {e}" false)
      | .ok o =>
        for d in s.differences o do bad := bad + (← expect s!"{s.name}, {style}: {d}" false)
        bad := bad + (← expect s!"{s.name}, {style}: nothing for the log" o.log.isEmpty)
        bad := bad + (← expect s!"{s.name}, {style}: nine answers" (o.answers.length == 9))
  return bad

/-! ## Time -/

/-- 44 100 Hz against display frames: after `k` frames exactly `⌊k · frame · rate / 10⁹⌋`
frames are played, whatever the cut. -/
def oddRates : IO Nat := do
  let start : List Rig.Op :=
    [.request (.start 0 bytesSpec { maxQueue := 5000000000 / 2 }),
      .request (.write 0 (count 0 100000))]
  let mut r := rig start
  let mut ok := true
  for k in List.range 100 do
    r := r.advance frame
    if (statusOf r 0).delivered != (k + 1) * frame * 44100 / nsPerSecond then ok := false
  let whole := rig (start ++ [.advance (100 * frame)])
  let mut bad ← expect "44 100 Hz against display frames" ok
  bad := bad + (← expect "one advance or a hundred: the same status"
    (statusOf whole 0 == statusOf r 0))
  bad := bad + (← expect "one advance or a hundred: the same sound"
    (heard whole 0 == heard r 0 && heard r 0 == (count 0 73500).data.toList))
  bad := bad + (← expect "one advance or a hundred: the same clock"
    (whole.device.lines.map (·.clock) == r.device.lines.map (·.clock)))
  return bad

/-- An hour in one advance: the queue is played once, one underrun is counted, and the clock
stands where it should. -/
def longPause : IO Nat := do
  let r := rig [.request (.start 0 bytesSpec), .request (.write 0 (count 0 1000)), .advance hour]
  let mut bad ← expect "an hour's pause: one underrun, nothing lost" (statusOf r 0 ==
    { state := .playing, accepted := 1000, delivered := 1000, underruns := 1 })
  bad := bad + (← expect "an hour's pause: at most one queue of sound"
    ((heard r 0).length == Limits.default.audioQueue))
  bad := bad + (← expect "an hour's pause: the clock has the whole time"
    (r.device.lines.map (·.clock.frames) == [3600 * 44100]))
  let r := r.run [.request (.write 0 (count 0 441)), .advance 10000000]
  bad := bad + (← expect "an hour's pause: the sound goes on"
    ((statusOf r 0).delivered == 1441 && (statusOf r 0).underruns == 1))
  -- An app that stops writing without a pause: the gap is one underrun, and then nobody wakes.
  let dry := r.advance 40000000
  let much := (List.range 100).foldl (fun r _ => r.advance 40000000) dry
  bad := bad + (← expect "an unfed stream: a tick until the gap is counted, then none"
    (r.nextTick.isSome && dry.nextTick == none && much.nextTick == none))
  bad := bad + (← expect "an unfed stream: one underrun for each gap"
    ((statusOf dry 0).underruns == 2 && (statusOf much 0).underruns == 2))
  let next := much.run [.request (.write 0 (count 0 441))]
  bad := bad + (← expect "an unfed stream: a write starts the ticks again"
    (next.nextTick.isSome && (statusOf (next.advance 20000000) 0).underruns == 3))
  return bad

/-- Drains, and the time until the next tick. -/
def drains : IO Nat := do
  let start : List Rig.Op :=
    [.request (.start 0 bytesSpec), .request (.write 0 (count 0 441)),
      .request (.stop 0 true)]
  -- 441 frames at 44 100 Hz are exactly 10 ms.
  let before := rig (start ++ [.advance 9999999])
  let after := before.advance 1
  let mut bad ← expect "a drain is not done too early"
    ((statusOf before 0).queued == 1 && before.device.lines.length == 1)
  bad := bad + (← expect "a drain is done in time" (statusOf after 0 ==
    { state := .closed, accepted := 441, delivered := 441 }))
  bad := bad + (← expect "a drain leaves nothing behind"
    (after.device.lines.isEmpty && after.session.leaving.isEmpty && after.nextTick == none))
  bad := bad + (← expect "a drain has no silence" (heard after 0 == (count 0 441).data.toList))
  let r := rig []
  bad := bad + (← expect "nothing open, no tick" (r.nextTick == none))
  let r := r.run [.request (.start 0 bytesSpec)]
  bad := bad + (← expect "nothing written, no tick" (r.nextTick == none))
  let r := r.run [.request (.write 0 (count 0 441))]
  -- Half of 80 ms at 44 100 Hz is 1 764 frames.
  bad := bad + (← expect "a tick at half the latency" (r.nextTick == some 40000000))
  let p := r.run [.advance 5000000, .request (.pause 0 true)]
  bad := bad + (← expect "paused, no tick" (p.nextTick == none))
  let q := p.advance hour
  bad := bad + (← expect "paused, time changes nothing"
    (statusOf q 0 == statusOf p 0 && q.device.lines.map (·.clock) == p.device.lines.map (·.clock)
      && heard q 0 == heard p 0))
  let s := r.run [.request (.stop 0 false)]
  bad := bad + (← expect "a stop frees the line at once"
    (s.device.lines.isEmpty && s.session.leaving.isEmpty && (statusOf s 0).dropped == 441))
  return bad

/-- A credit device is lost in the middle, with one stream draining, and the null device takes
over. -/
def takeOver : IO Nat := do
  let steps : List Input :=
    [.request (.start 0 bytesSpec), .request (.start 1 bytesSpec), .device (.started 0),
      .device (.started 1), .request (.write 0 (count 0 1000)),
      .request (.write 1 (count 0 100)), .device (.take 0 300), .device (.take 1 100),
      .request (.stop 1 true)]
  let s := steps.foldl (fun (s : Session .default) i => (s.step i).session) (.empty .default)
  let r := Rig.takeOver s "gone"
  let mut bad ← expect "lost: one stream is still leaving" (s.leaving == [1])
  bad := bad + (← expect "taken over: nothing is leaving" r.session.leaving.isEmpty)
  bad := bad + (← expect "taken over: one line" (r.device.lines.map (·.key) == [0]))
  bad := bad + (← expect "taken over: the state has the reason" (statusOf r 0 ==
    { state := .failed "gone", accepted := 1000, delivered := 300, queued := 700 }))
  let r := r.run [.advance 10000000]
  bad := bad + (← expect "taken over: the queue drains"
    ((statusOf r 0).delivered == 741 && (statusOf r 0).queued == 259))
  let r := r.run [.request (.start 2 bytesSpec), .request (.write 2 (count 0 441)),
    .advance 10000000, .request (.stop 0 true), .request (.stop 2 true)]
  bad := bad + (← expect "taken over: a new stream plays too"
    ((statusOf r 2).delivered == 441 && r.device.lines.isEmpty))
  let never := (Rig.takeOver (.empty .default) "no server").run
    [.request (.start 0 bytesSpec), .request (.write 0 (count 0 441)), .advance 5000000]
  bad := bad + (← expect "never a device: the sound is played to nobody" (statusOf never 0 ==
    { state := .failed "no server", accepted := 441, delivered := 220, queued := 221 }))
  return bad

/-! ## The recorder and bad schedules -/

/-- The limit of the recorder, and every refusal. -/
def refusals : IO Nat := do
  let two : Audio.Spec := { rate := 8000, channels := .stereo, format := .s16le }
  let reqs : List (Nat × Request) :=
    [(0, .start 0 two), (0, .write 0 (count 0 400)), (0, .stop 0 true)]
  let mut bad := 0
  match Test.Audio.run reqs { limit := 101, tick := 12500000 } with
  | .error e => bad := bad + (← expect s!"a small recorder: {e}" false)
  | .ok o =>
    bad := bad + (← expect "a small recorder keeps whole frames and counts the rest"
      (o.tracks.map (fun t => (t.bytes.data.toList, t.missed, t.truncated)) ==
        [((count 0 100).data.toList, 300, true)]))
    bad := bad + (← expect "a truncated recording is an error"
      (match o.toWav 0 with
        | .error e => e == .limitExceeded .audioClip 400 100
        | .ok _ => false))
    bad := bad + (← expect "an unknown stream is an error"
      (match o.pcm 7 with
        | .error e => e == .notFound "recorded sound stream"
        | .ok _ => false))
  match Test.Audio.run reqs { limit := 400, tick := 12500000 } with
  | .error e => bad := bad + (← expect s!"an exact recorder: {e}" false)
  | .ok o => bad := bad + (← expect "an exact recorder misses nothing"
      (o.tracks.map (fun t => (t.size, t.missed)) == [(400, 0)]))
  bad := bad + (← expect "times that go back" (failsWith
    (Test.Audio.run [(5, .query 0), (4, .query 0)]) unordered))
  bad := bad + (← expect "a time that is too long" (failsWith
    (Test.Audio.run [(5, .query 0)] { longest := 4 }) tooLong))
  bad := bad + (← expect "no tick" (failsWith (Test.Audio.run [] { tick := 0 })
    (.invalidArgument "tick of a sound test is 0")))
  bad := bad + (← expect "a tick above the queue" (failsWith
    (Test.Audio.run [] {} { Limits.default with audioQueue := 1920 })
    (.limitExceeded .audioQueue 1921 1920)))
  bad := bad + (← expect "a demand for no stream" (failsWith
    (replay .demand [(0, .want 0 1)]) (.notFound "open sound stream of a schedule")))
  -- The same id twice gives two recordings.
  let again := [(0, Request.start 0 two), (0, .write 0 (count 0 4)), (0, .stop 0 true),
    (1000000, .start 0 two), (1000000, .write 0 (count 4 8)), (1000000, .stop 0 true)]
  match Test.Audio.run again with
  | .error e => bad := bad + (← expect s!"an id used twice: {e}" false)
  | .ok o => bad := bad + (← expect "an id used twice has two recordings"
      ((o.tracksOf 0).map (fun t => t.bytes.data.toList.take 4) ==
        [(count 0 4).data.toList, (count 4 4).data.toList]))
  return bad

/-! ## Random schedules against a model -/

/-- A stream of the model: bytes in a list, and the time as one fraction. -/
structure Model where
  /-- Queued bytes. -/
  queued : List UInt8 := []
  /-- What the recorder should have, in pieces, the newest first. -/
  out : List (List UInt8) := []
  /-- Billionths of a frame carried. -/
  part : Nat := 0
  /-- Counters: accepted, delivered, dropped, underruns. -/
  acc : Nat := 0
  /-- Delivered. -/
  del : Nat := 0
  /-- Dropped. -/
  dro : Nat := 0
  /-- Underruns. -/
  und : Nat := 0
  /-- Held. -/
  paused : Bool := false
  /-- Written to since the last flush. -/
  primed : Bool := false
  /-- The gap the stream is in was counted: no frame was written since. -/
  counted : Bool := false
  /-- Stopped with a drain. -/
  draining : Bool := false
  /-- Ended. -/
  closed : Bool := false

/-- The cap of the model's queue, in frames: 5 ms. -/
def cap : Nat := 220

/-- One move of a schedule. -/
inductive Move where
  /-- Write so many bytes. -/
  | write (n : Nat)
  /-- Hold or go on. -/
  | pause (p : Bool)
  /-- Drop the queue. -/
  | flush
  /-- End with a drain. -/
  | drain
  /-- Time passes. -/
  | wait (d : Nat)
  deriving Repr

/-- The model's side of a move. The bytes written count up from the number accepted. -/
def Model.move (m : Model) : Move → Model
  | .write n =>
    if m.closed || m.draining then m
    else
      let all := m.queued ++ (count m.acc n).data.toList
      { m with
        queued := all.take cap, acc := m.acc + n, dro := m.dro + (all.length - cap)
        primed := m.primed || n != 0, counted := m.counted && n == 0 }
  | .pause p => { m with paused := p }
  | .flush => { m with
      queued := [], dro := m.dro + m.queued.length, primed := false
      closed := m.closed || m.draining }
  | .drain =>
    if m.closed || m.draining then m
    else if m.queued.isEmpty then { m with closed := true } else { m with draining := true }
  | .wait d =>
    if m.paused || m.closed || (m.queued.isEmpty && !m.primed) then m
    else
      let ticks := m.part + d * 44100
      let n := ticks / 1000000000
      let got := m.queued.take n
      let left := m.queued.drop n
      let short := m.primed && !m.draining && !m.counted && got.length < n
      { m with
        queued := left, part := ticks % 1000000000, del := m.del + got.length
        out := (got ++ List.replicate (n - got.length) 128) :: m.out
        und := m.und + (if short then 1 else 0), counted := m.counted || short
        closed := m.draining && left.isEmpty }

/-- The rig's side of a move. -/
def op (r : Rig .default) : Move → Rig.Op
  | .write n => .request (.write 0 (count (statusOf r 0).accepted n))
  | .pause p => .request (.pause 0 p)
  | .flush => .request (.flush 0)
  | .drain => .request (.stop 0 true)
  | .wait d => .advance d

/-- The rig agrees with the model after a schedule. -/
def agrees (moves : List Move) : Bool :=
  let r := rig [.request (.start 0 bytesSpec { maxQueue := 5000000, overflow := .dropNewest })]
  let (r, m) := moves.foldl (fun (r, m) v => (r.step (op r v), Model.move m v)) (r, ({} : Model))
  let s := statusOf r 0
  -- A write after the end is reported in the state only.
  s.accepted == m.acc && s.delivered == m.del && s.dropped == m.dro && s.underruns == m.und &&
    s.queued == m.queued.length && heard r 0 == m.out.reverse.flatten &&
    r.device.lines.isEmpty == m.closed && r.session.leaving.isEmpty

/-- A random move: mostly writes and display-sized waits. -/
def genMove : Gen Move :=
  Gen.frequency (Gen.pure .flush)
    [(8, do return .write (← Gen.nat 150)), (8, do return .wait (← Gen.nat 5000000)),
      (2, do return .pause (← Gen.bool)), (2, Gen.pure (.pause false)), (1, Gen.pure .flush),
      (1, Gen.pure .drain)]

/-- A schedule, for the report. -/
structure Schedule where
  /-- The moves. -/
  moves : List Move

instance : ToString Schedule := ⟨fun s => reprStr s.moves⟩

/-- Random schedules. -/
def schedules : IO Nat :=
  checkWith "a random schedule gives the model's sound and counters"
    (do return ⟨← Gen.listOf 40 genMove⟩ : Gen Schedule)
    (fun s => (shrinkList (fun _ => []) s.moves).map Schedule.mk)
    (fun s => agrees s.moves) (trials := 300)

/-- A random cut of a time gives the sound of one advance. -/
def cuts : IO Nat :=
  checkWith "however time is cut, the same frames are played"
    (Gen.listOf 12 (Gen.nat 3000000)) (shrinkList shrinkNat)
    (fun ds =>
      let start := rig [.request (.start 0 cd), .request (.write 0 (count 0 4000)),
        .request (.start 1 bytesSpec), .request (.write 1 (count 0 900))]
      let a := ds.foldl Rig.advance start
      let b := start.advance ds.sum
      [0, 1].all fun id =>
        let (s, t) := (statusOf a id, statusOf b id)
        s.delivered == t.delivered && s.queued == t.queued && s.dropped == t.dropped &&
          heard a id == heard b id) (trials := 100)

/-! ## Golden files -/

/-- A triangle wave of 441 Hz at 44 100 Hz, between −12 000 and 12 000. -/
def triangle (i : Nat) : Int :=
  let t := i % 100
  if t < 50 then (t : Int) * 480 - 12000 else 36000 - (t : Int) * 480

/-- An app that writes the frames due at each display frame, as an emulator does: three display
frames of a tone, the last at half gain, then a stop with a drain. -/
def tone : List (Nat × Request) :=
  let clocks := (List.range 4).map fun k => framesOfDuration 44100 (k * frame)
  let part := fun (a b : Nat) => (Pcm.ofFn cd (b - a) fun f _ => triangle (a + f)).bytes
  [(0, .start 0 cd)] ++
    ((clocks.zip clocks.tail).zipIdx.flatMap fun ((a, b), k) =>
      (if k = 2 then [(k * frame, Request.gain 0 32768)] else []) ++
        [(k * frame, .write 0 (part a b))]) ++
    [(3 * frame, .stop 0 true)]

/-- Unsigned stereo at 11 025 Hz: two ramps against each other, a pause, 1 ms of missing sound
and a drain. -/
def ramps : List (Nat × Request) :=
  let s : Audio.Spec := { rate := 11025, channels := .stereo, format := .u8 }
  let part := fun (a n : Nat) => (Pcm.ofFn s n fun f c =>
    let x : Int := ((a + f) % 256 : Nat) * 256 - 32768
    if c = 0 then x else -x).bytes
  [(0, .start 0 s), (0, .write 0 (part 0 441)), (20000000, .pause 0 true),
    (50000000, .pause 0 false), (71000000, .write 0 (part 441 111)), (71000000, .stop 0 true)]

/-- Stereo, signed 16-bit, for a device that takes mono, unsigned 8-bit: an odd number of
bytes. -/
def narrow : List (Nat × Request) :=
  let s : Audio.Spec := { rate := 8000, channels := .stereo, format := .s16le }
  [(0, .start 3 s),
    (0, .write 3 (Pcm.ofFn s 333 fun f c => triangle (f * (c + 1)) * 2).bytes),
    (0, .stop 3 true)]

/-- The WAV files: name, stream, requests and configuration. The tick ends each drain on a
frame that depends on nothing else. -/
def files : List (String × StreamId × List (Nat × Request) × Config) :=
  [("tone-44100-mono-s16.wav", 0, tone, {}),
    ("ramps-11025-stereo-u8.wav", 0, ramps, { tick := 1000000 }),
    ("narrow-8000-mono-u8.wav", 3, narrow,
      { tick := 125000, output := some { channels := .mono, format := .u8 } })]

/-- The bytes of a golden file. -/
def wav (id : StreamId) (reqs : List (Nat × Request)) (cfg : Config) : Result ByteArray := do
  (← Test.Audio.run reqs cfg).toWav id

/-- Golden WAV files, byte for byte. -/
def goldens : IO Nat := do
  let mut bad := 0
  for (name, id, reqs, cfg) in files do
    match wav id reqs cfg with
    | .error e => bad := bad + (← expect s!"{name}: {e}" false)
    | .ok b => bad := bad + (← golden (System.FilePath.mk "audio" / name) b)
  return bad

/-- The suite. -/
def suite : Tests.Suite where
  name := "backend.audioNull"
  run := do
    let mut bad := 0
    for part in [conformance, oddRates, longPause, drains, takeOver, refusals, schedules, cuts,
        goldens] do
      bad := bad + (← part)
    return bad

end Tests.Backend.AudioNull
