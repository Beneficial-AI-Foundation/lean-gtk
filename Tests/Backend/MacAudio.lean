import LeanGtk.Backend.Audio.Mac
import LeanGtk.Test.Audio
import Tests.Kit.Prop
import Tests.Kit.Suite

/-!
# macOS sound suite, pure side (task 20.19a; Plan.md §4.15 M-7, M-8, M-10, M-11, §5.10)

`Audio.Mac` runs here against a model of the shim written in Lean: a ring for each stream, a
device that empties it at the nominal rate, and faults on demand. `Tests/Backend/MacAudio.c`
tests the C side of the same contract; the bytes of `sampleStatus` are checked in both. The
suite runs the conformance script, a clip played by the clock of `State.nextTick` alone, every
kind of failure, malformed statuses, and random requests with random faults. The properties
are proved in `LeanGtk/Proofs/Correctness/MacAudio.lean`; these tests run the compiled code.
-/

namespace Tests.Backend.MacAudio

open LeanGtk LeanGtk.Audio LeanGtk.Audio.Mac Tests.Kit

/-! ## The model of the shim -/

/-- One native stream. -/
structure Native where
  key : StreamKey
  spec : Audio.Spec
  capacity : Nat
  clock : FrameClock := {}
  written : Nat := 0
  taken : Nat := 0
  flushed : Nat := 0
  finished : Nat := 0
  underruns : Nat := 0
  silence : Nat := 0
  fed : Bool := false
  paused : Bool := false

/-- What goes wrong. -/
inductive Fault where
  /-- Nothing. -/
  | none
  /-- `open` fails. -/
  | «open»
  /-- `pause` and `flush` fail. -/
  | calls
  /-- The status is garbage. -/
  | garbage
  /-- The status has an `OSStatus`. -/
  | error
  /-- The ring takes one frame less than it said. -/
  | short
  /-- The positions go backwards. -/
  | backwards
  /-- The device finishes nothing. -/
  | stuck
  deriving DecidableEq, Repr, Inhabited

/-- The native side. -/
structure World where
  /-- The rings are at most this large. -/
  most : Nat := maxRing
  /-- What was taken is finished one step later. -/
  late : Bool := false
  fault : Fault := .none
  open_ : List Native := []
  /-- The bytes accepted, by key, also after the end. -/
  heard : List (StreamKey × ByteArray) := []
  statuses : Nat := 0
  closed : List StreamKey := []
  /-- The contract was broken: more than the room, a part of a frame, or a dead key. -/
  broken : List String := []

/-- Little-endian bytes of a number. -/
def le (width n : Nat) : List UInt8 := (List.range width).map fun i => UInt8.ofNat (n >>> (8 * i))

/-- The layout of `lgtk_audio_status_t`. -/
def encode (r : Report) : ByteArray :=
  ⟨(le 4 1 ++ le 4 (if r.paused then 1 else 0) ++ le 4 r.capacity ++
    le 4 (r.error % 4294967296).toNat ++ le 8 r.written ++ le 8 r.taken ++ le 8 r.flushed ++
    le 8 r.finished ++ le 8 r.underruns ++ le 8 r.silence).toArray⟩

/-- The status of a native stream. -/
def Native.report (n : Native) : Report :=
  { paused := n.paused, capacity := n.capacity, error := 0, written := n.written,
    taken := n.taken, flushed := n.flushed, finished := n.finished, underruns := n.underruns,
    silence := n.silence }

/-- The device plays for `d` nanoseconds. -/
def Native.play (n : Native) (late stuck : Bool) (d : Nat) : Native :=
  if n.paused then n else
    let want := framesDue n.spec.rate n.clock.rem d
    let from_ := max n.taken n.flushed
    let fed := n.fed && n.flushed ≤ n.taken
    let got := min want (n.written - from_)
    { n with
      clock := n.clock.advance n.spec.rate d, taken := from_ + got
      finished := if stuck then n.finished else if late then n.taken else from_ + got
      silence := n.silence + (want - got)
      underruns := n.underruns + if got < want ∧ (fed ∨ got ≠ 0) then 1 else 0
      fed := if want = 0 then fed else got = want }

namespace World

def find (w : World) (k : StreamKey) : Option Native := w.open_.find? (·.key == k)

def set (w : World) (n : Native) : World :=
  { w with open_ := w.open_.map fun x => if x.key == n.key then n else x }

def play (w : World) (d : Nat) : World :=
  { w with open_ := w.open_.map (·.play w.late (w.fault == .stuck) d) }

def complain (w : World) (s : String) : World := { w with broken := s :: w.broken }

/-- What was accepted for a key. -/
def bytes (w : World) (k : StreamKey) : ByteArray := ((w.heard.find? (·.1 == k)).map (·.2)).getD .empty

/-- One call of the shim. -/
def exec (w : World) (c : Command) : Option Mac.Input × World :=
  match c with
  | .open k spec ring period =>
    let w := if ring = 0 ∨ ring > maxRing ∨ period = 0 ∨ period > maxPeriod ∨ (w.find k).isSome
      then w.complain "bad open" else w
    if w.fault = .open then (some (.opened k (some "no device")), w)
    else (some (.opened k none), { w with
      open_ := w.open_ ++ [{ key := k, spec, capacity := min ring w.most }]
      heard := w.heard ++ [(k, .empty)] })
  | .write k b =>
    match w.find k with
    | none => (some (.failed k "no handle"), w.complain "write without a stream")
    | some n =>
      let frames := b.size / n.spec.frameBytes
      let room := n.capacity - (n.written - n.taken)
      let w := if b.size % n.spec.frameBytes ≠ 0 ∨ room < frames ∨ frames = 0 then
        w.complain s!"write of {b.size} bytes into {room} frames" else w
      let got := if w.fault = .short then frames - 1 else frames
      (some (.wrote k got), { w.set { n with written := n.written + got } with
        heard := w.heard.map fun (x, y) => (x, if x == k then y ++ b else y) })
  | .status k =>
    match w.find k with
    | none => (some (.failed k "no handle"), w.complain "status without a stream")
    | some n =>
      let r := n.report
      let b := match w.fault with
        | .garbage => ByteArray.mk (Array.replicate 64 255)
        | .error => encode { r with error := -50 }
        | .backwards => encode { r with finished := 0 }
        | _ => encode r
      (some (.status k b), { w with statuses := w.statuses + 1 })
  | .pause k p =>
    match w.find k with
    | none => (some (.failed k "no handle"), w.complain "pause without a stream")
    | some n => if w.fault = .calls then (some (.failed k "refused"), w)
      else (none, w.set { n with paused := p })
  | .flush k =>
    match w.find k with
    | none => (some (.failed k "no handle"), w.complain "flush without a stream")
    | some n => if w.fault = .calls then (some (.failed k "refused"), w)
      else (none, w.set { n with flushed := n.written })
  | .close k =>
    (none, { w with open_ := w.open_.filter (·.key != k), closed := k :: w.closed })

end World

/-- The machine and the model, and the time. -/
structure Sim where
  state : State .default := .start .default
  world : World := {}
  time : Nat := 0
  answers : List Status := []

namespace Sim

/-- One input, carried through. -/
def input (s : Sim) (i : Mac.Input) : Sim :=
  let (r, w) := Mac.run (m := StateM World) (fun c w => w.exec c) s.state i s.world
  { s with state := r.state, world := w, answers := r.answer.toList ++ s.answers }

/-- Time passes, for the device and then for the machine. -/
def pass (s : Sim) (d : Nat) : Sim :=
  { { s with world := s.world.play d }.input (.advance d) with time := s.time + d }

/-- Pass the time to `t` as a driver does, from tick to tick. Counts the ticks. -/
def reach : Nat → Sim → Nat → Sim × Nat
  | 0, s, _ => (s, 0)
  | fuel + 1, s, t =>
    match s.state.nextTick with
    | some d =>
      if s.time + d ≤ t then let (r, n) := reach fuel (s.pass d) t; (r, n + 1)
      else (s.pass (t - s.time), 0)
    | none => (s.pass (t - s.time), 0)

def ask (s : Sim) (q : Request) : Sim := s.input (.request q)

def status (s : Sim) (id : StreamId) : Status :=
  ((s.state.session.handle (.query id)).answer).getD {}

/-- Nothing is left on either side. -/
def quiet (s : Sim) : Bool :=
  s.world.open_.isEmpty && s.state.lines.isEmpty && s.state.silent.lines.isEmpty &&
    s.state.session.leaving.isEmpty && s.state.nextTick == none

end Sim

/-! ## Conformance (M-11) -/

/-- The script of every backend. The device has rings of 8 frames, which it plays in the
millisecond between two looks, so the demands are those of the schedule. -/
def conformance : IO Nat := do
  let mut bad := 0
  for script in Test.Audio.Script.all do
    let mut s : Sim := { world := { most := 8 } }
    for (t, q) in script.requests do
      for _ in List.range (t / 1000000 - s.time / 1000000) do s := s.pass 1000000
      bad := bad + (← expect "the times are whole milliseconds" (s.time == t))
      s := s.ask q
    -- Ids are started once and in order, so the keys are the ids.
    for (id, want) in script.sound do
      bad := bad + (← expect s!"{script.name}: the bytes of stream {id}"
        (s.world.bytes id == want))
    for (id, want) in script.final do
      bad := bad + (← expect s!"{script.name}: stream {id} is {repr (s.status id)}"
        (s.status id == want))
    bad := bad + (← expect s!"{script.name}: nine answers" (s.answers.length == 9))
    bad := bad + (← expect s!"{script.name}: {s.world.broken}" s.world.broken.isEmpty)
    s := s.pass 1000000
    bad := bad + (← expect s!"{script.name}: nothing is left" s.quiet)
  return bad

/-! ## Playing by the clock -/

/-- Five seconds. -/
@[noinline] def fiveSeconds : Nat := 5000000000

/-- One minute. -/
@[noinline] def minute : Nat := 60000000000

/-- Mono, signed 16-bit, 44 100 Hz. -/
def cd : Audio.Spec := { rate := 44100, channels := .mono, format := .s16le }

/-- A buffer of `n` frames of `s` whose bytes count from `start`. -/
def count (s : Audio.Spec) (start n : Nat) : ByteArray :=
  (List.range (n * s.frameBytes)).foldl
    (fun b i => b.push (UInt8.ofNat ((start * s.frameBytes + i) % 251))) .empty

/-- A clip of 200 ms, written at once: `nextTick` alone keeps the ring filled, with few looks
and no underrun; then the drain ends and the ticks stop. -/
def clip : IO Nat := do
  let data := count cd 0 8820
  let s := ((({ world := { late := true } } : Sim).ask (.start 0 cd)).ask (.write 0 data)).ask
    (.stop 0 true)
  let mut bad ← expect "there is something to do at once" (s.state.nextTick == some 0)
  let (s, ticks) := s.reach 1000 1000000000
  bad := bad + (← expect "the clip is complete" (s.world.bytes 0 == data))
  bad := bad + (← expect "the clip has no underrun" (s.status 0 ==
    { state := .closed, accepted := 8820, delivered := 8820 }))
  bad := bad + (← expect s!"{ticks} ticks for 200 ms" (ticks ≤ 20))
  bad := bad + (← expect "nothing is left after the clip"
    (s.quiet && s.world.closed == [0] && s.world.broken.isEmpty))
  return bad

/-- Nothing playing, no tick (M-10); one underrun when the app stops writing, then rest. -/
def rest : IO Nat := do
  let s : Sim := {}
  let mut bad ← expect "no stream, no tick" (s.state.nextTick == none)
  let s := s.ask (.start 0 cd)
  bad := bad + (← expect "nothing written, no tick" (s.state.nextTick == none))
  let s := s.ask (.write 0 (count cd 0 1000))
  let p := (s.reach 100 5000000).1.ask (.pause 0 true)
  bad := bad + (← expect "paused, no tick" (p.state.nextTick == none))
  let (q, ticks) := p.reach 100 fiveSeconds
  bad := bad + (← expect "a pause of 5 s has no tick" (ticks == 0 && q.world.statuses == p.world.statuses))
  let q := q.ask (.pause 0 false)
  bad := bad + (← expect "a pause ends at once" (q.state.nextTick == some 0))
  let (s, ticks) := s.reach 100 fiveSeconds
  bad := bad + (← expect s!"the app stops writing: {ticks} ticks in 5 s, then none"
    (ticks ≤ 5 && s.state.nextTick == none))
  let s := (s.ask (.write 0 (count cd 1000 1000))).pass 0
  bad := bad + (← expect "the underrun is counted once" ((s.status 0).underruns == 1))
  let s := s.ask (.flush 0)
  bad := bad + (← expect "flushed, no tick" (s.state.nextTick == none))
  return bad

/-! ## Failures -/

/-- Each fault while a stream plays: the session goes on in silence, the native stream is
closed, and a drain ends. -/
def faults : IO Nat := do
  let mut bad := 0
  for f in [Fault.open, .calls, .garbage, .error, .short, .backwards] do
    let s : Sim := { world := { fault := if f = .open then f else .none } }
    let s := (s.ask (.start 0 cd)).ask (.write 0 (count cd 0 8000))
    let s := (s.reach 100 50000000).1
    let s := { s with world := { s.world with fault := f } }
    let s := (s.ask (.pause 0 true)).ask (.pause 0 false)
    let s := (s.reach 100 140000000).1
    let st := s.status 0
    let failed := match st.state with | .failed r => r != "" | _ => false
    bad := bad + (← expect s!"{repr f}: {repr st}"
      (failed && s.world.open_.isEmpty && s.world.broken.isEmpty && s.state.lines.isEmpty))
    bad := bad + (← expect s!"{repr f}: the queue goes on emptying"
      (st.delivered > 2205 && st.accepted == 8000))
    let s := ((s.ask (.stop 0 true)).reach 100 1000000000).1
    bad := bad + (← expect s!"{repr f}: the drain ends" (s.quiet && (s.status 0).state == .closed &&
      (s.status 0).delivered == 8000))
  -- One stream fails, the other does not notice.
  let s := ((({} : Sim).ask (.start 0 cd)).ask (.start 1 cd)).ask (.write 1 (count cd 0 500))
  let s := ((s.input (.failed 0 "gone")).ask (.stop 1 true)).reach 100 1000000000 |>.1
  bad := bad + (← expect "a failure stays with its stream" (s.world.closed == [1, 0] &&
    s.world.bytes 1 == count cd 0 500 && (s.status 1).state == .closed &&
    (s.status 0).state == .failed "gone"))
  return bad

/-- A device that finishes nothing cannot hold a drain for ever. -/
def stuck : IO Nat := do
  let s : Sim := { world := { fault := .stuck } }
  let s := ((s.ask (.start 0 cd)).ask (.write 0 (count cd 0 100))).ask (.stop 0 true)
  let (s, ticks) := s.reach 1000 minute
  expect s!"a stuck drain is given up after {ticks} ticks"
    (s.quiet && maxStalls ≤ ticks && ticks ≤ maxStalls + 3)

/-! ## Status -/

/-- The bytes that `layout` in `Tests/Backend/MacAudio.c` makes with the C struct. -/
def sampleStatus : ByteArray :=
  ⟨#[1, 0, 0, 0, 1, 0, 0, 0, 100, 0, 0, 0, 0xce, 0xff, 0xff, 0xff,
    8, 7, 6, 5, 4, 3, 2, 1, 0, 7, 6, 5, 4, 3, 2, 1, 1, 7, 6, 5, 4, 3, 2, 1,
    0xf0, 6, 6, 5, 4, 3, 2, 1, 3, 0, 0, 0, 0, 0, 0, 0, 0x22, 0x11, 0, 0, 0, 0, 0, 0]⟩

@[noinline] def samplePosition : Nat := 0x0102030405060700

def fails (b : ByteArray) : Bool := match Report.decode b with | .ok _ => false | .error _ => true

/-- The layout shared with C, and one change at a time. -/
def statuses : IO Nat := do
  let r : Report := { paused := true, capacity := 100, error := -50, written := samplePosition + 8
                      taken := samplePosition, flushed := samplePosition + 1
                      finished := samplePosition - 16, underruns := 3, silence := 0x1122 }
  let mut bad ← expect "the layout of the C struct"
    ((Report.decode sampleStatus).toOption == some r && encode r == sampleStatus)
  let base : Report := { r with error := 0, written := 50, taken := 40, flushed := 45, finished := 30 }
  let cases : List (String × ByteArray) :=
    [("empty", .empty), ("short", sampleStatus.extract 0 63), ("long", sampleStatus.push 0),
      ("version", sampleStatus.set! 0 2), ("flags", sampleStatus.set! 4 2),
      ("no ring", encode { base with capacity := 0 }),
      ("huge ring", encode { base with capacity := maxRing + 1 }),
      ("overfull", encode { base with capacity := 9 }),
      ("taken", encode { base with taken := 51 }), ("finished", encode { base with finished := 41 }),
      ("flushed", encode { base with flushed := 51 }),
      ("written", encode { base with written := maxCount + 1, taken := maxCount }),
      ("underruns", encode { base with underruns := maxCount + 1 }),
      ("silence", encode { base with silence := maxCount + 1 })]
  bad := bad + (← expect "a sound status" ((Report.decode (encode base)).toOption == some base))
  for (name, b) in cases do bad := bad + (← expect s!"status refused: {name}" (fails b))
  return bad

/-! ## Random runs -/

/-- One thing that happens in a random run. -/
inductive Act where
  | ask (q : Request)
  | pass (ms : Nat)
  | fault (f : Fault)

def Act.text : Act → String
  | .ask (.start i s c) => s!"start {i} {repr s} {repr c.latency}"
  | .ask (.write i b) => s!"write {i} {b.size}"
  | .ask q => s!"request {q.id}"
  | .pass ms => s!"pass {ms}"
  | .fault f => s!"fault {repr f}"

instance : ToString Act := ⟨Act.text⟩

/-- Three ids; mono 16-bit or stereo 8-bit. -/
def genAct (withFaults : Bool) : Gen Act :=
  Gen.bind (Gen.nat 2) fun id => Gen.bind (Gen.nat 2000) fun n =>
    Gen.frequency (Gen.pure (.pass (n % 40)))
      ([(6, Gen.pure (.pass (n % 40))), (6, Gen.pure (.ask (.write id (count cd 0 n)))),
        (4, Gen.pure (.ask (.start id (if n % 2 = 0 then cd else { cd with channels := .stereo, format := .u8 })
          { latency := (n % 90 + 1) * 1000000 }))),
        (1, Gen.pure (.ask (.pause id (n % 2 = 0)))), (1, Gen.pure (.ask (.pause id false))),
        (1, Gen.pure (.ask (.flush id))), (1, Gen.pure (.ask (.gain id (n * 40)))),
        (1, Gen.pure (.ask (.stop id (n % 3 ≠ 0))))] ++
      if withFaults then [(1, Gen.pure (.fault ([Fault.none, .none, .open, .calls, .garbage, .error,
        .short, .backwards, .stuck].getD (n % 9) .none)))] else [])

/-- Run, checking after each step that a stream leaves only with its line and that rest means
no tick. At the end everything is stopped with a drain, and nothing may be left. -/
def sound (acts : List Act) : Bool := Id.run do
  let mut s : Sim := { world := { late := true } }
  let mut ok := true
  for a in acts do
    match a with
    | .ask q => s := s.ask q
    | .pass ms => s := (s.reach 1000 (s.time + ms * 1000000)).1
    | .fault f => s := { s with world := { s.world with fault := f } }
    let st := s.state
    ok := ok && st.session.leaving.all fun k => (st.find k).any (·.draining)
    ok := ok && (st.session.needsClock || !st.session.leaving.isEmpty || st.nextTick == none)
    ok := ok && st.lines.length == s.world.open_.length
  for id in [0, 1, 2] do s := (s.ask (.pause id false)).ask (.stop id true)
  s := (s.reach 3000 (s.time + minute)).1
  return ok && s.quiet && s.world.broken.isEmpty

/-- Random requests, with and without faults. -/
def random : IO Nat := do
  let mut bad ← checkWith "requests in any order leave nothing behind" (Gen.listOf 40 (genAct false))
    (shrinkList fun _ => []) sound (trials := 60)
  bad := bad + (← checkWith "faults at any time leave nothing behind" (Gen.listOf 40 (genAct true))
    (shrinkList fun _ => []) sound (trials := 60))
  bad := bad + (← checkWith "any 64 bytes are refused or make sense"
    (Gen.pair (Gen.nat 63) (Gen.nat 255)) (fun _ => [])
    (fun (i, x) => match Report.decode (sampleStatus.set! i (UInt8.ofNat x)) with
      | .ok r => decide r.Valid
      | .error _ => true) (trials := 500))
  return bad

/-- The suite. -/
def suite : Tests.Suite where
  name := "backend.macAudio"
  run := do
    let mut bad := 0
    for part in [conformance, clip, rest, faults, stuck, statuses, random] do
      bad := bad + (← part)
    return bad

end Tests.Backend.MacAudio
