import LeanGtk.Audio.Stream
import Tests.Kit.Suite
import Tests.Kit.Gen
import Tests.Kit.Prop

/-!
# Sound stream suite (task 20.8a; Plan.md §4.15 M-5, M-8, M-10, §5.10)

Random histories of the stream machine against a model written here: plain lists of frames,
its own sample arithmetic, and flags. The app's format, the device's format, the overflow
policy and the cap are random too. Then fixed examples for opening, writing, gain, pausing,
draining, failing and underruns, and a full-size stream to show the cost. The properties are
proved in `LeanGtk/Proofs/Correctness/AudioDelivery.lean`; these tests run the compiled code.
-/

namespace Tests.Audio.Stream

open LeanGtk LeanGtk.Audio Tests.Kit

/-- A spec from a layout and a format, at 8 000 Hz: one frame lasts 125 000 ns. -/
def mkSpec (stereo s16 : Bool) : Audio.Spec :=
  { rate := 8000, channels := if stereo then .stereo else .mono
    format := if s16 then .s16le else .u8 }

/-- A configuration with a cap of `cap` frames at 8 000 Hz. Not inlined, so that the compiler
folds no product above 2^32. -/
@[noinline] def config (cap : Nat) (policy : Overflow := .flush) : StreamConfig :=
  { maxQueue := cap * 125000, overflow := policy }

/-- One frame more than the default limit for queues, at 8 000 Hz, in nanoseconds. -/
@[noinline] def overLong : Nat := 262145 * 125000

/-- The samples of a frame, decoded here. -/
def samplesOf (s16 : Bool) : List UInt8 → List Int
  | lo :: hi :: rest =>
    if s16 then
      let u : Int := lo.toNat + 256 * hi.toNat
      (if u ≥ 32768 then u - 65536 else u) :: samplesOf s16 rest
    else ((lo.toNat : Int) - 128) * 256 :: samplesOf s16 (hi :: rest)
  | [b] => if s16 then [] else [((b.toNat : Int) - 128) * 256]
  | [] => []

/-- One sample scaled, rounded down and saturated. -/
def scale (g : Nat) (x : Int) : Int :=
  let y := Int.fdiv (x * g) 65536
  if y > 32767 then 32767 else if y < -32768 then -32768 else y

/-- The bytes of a sample, encoded here. -/
def bytesOf (s16 : Bool) (x : Int) : List UInt8 :=
  if s16 then
    let u := (if x < 0 then x + 65536 else x).toNat
    [UInt8.ofNat (u % 256), UInt8.ofNat (u / 256)]
  else [UInt8.ofNat ((x + 32768).toNat / 256)]

/-- What the device should get for one frame. -/
def expected (s16 stereo' s16' : Bool) (g : Nat) (frame : List UInt8) : List UInt8 :=
  let xs := (samplesOf s16 frame).map (scale g)
  let ys := match xs, stereo' with
    | [l, r], false => [Int.fdiv (l + r) 2]
    | [x], true => [x, x]
    | xs, _ => xs
  ys.flatMap (bytesOf s16')

/-- The model of a stream. -/
structure Model where
  /-- The queued frames, oldest first. -/
  queued : List (List UInt8) := []
  /-- Frames written, delivered and dropped, and underruns. -/
  accepted : Nat := 0
  /-- Frames given to the device. -/
  delivered : Nat := 0
  /-- Frames lost. -/
  dropped : Nat := 0
  /-- Underruns. -/
  underruns : Nat := 0
  /-- The gain. -/
  gain : Nat := 65536
  /-- Held by the app. -/
  paused : Bool := false
  /-- A device is there. -/
  started : Bool := false
  /-- The first failure. -/
  failure : Option String := none
  /-- Written since opened or flushed. -/
  primed : Bool := false
  /-- The gap the stream is in was counted: no frame was written since. -/
  counted : Bool := false
  /-- Stopped by the app. -/
  stopped : Bool := false
  /-- Ended. -/
  closed : Bool := false
  /-- Ended with every frame handed out. -/
  drained : Bool := false

/-- Do frames move? -/
def Model.serving (m : Model) : Bool := m.started && !m.paused && !m.closed

/-- The state the app should see. -/
def Model.state (m : Model) : StreamState :=
  match m.closed, m.failure, m.paused, m.started with
  | true, _, _, _ => .closed
  | _, some r, _, _ => .failed r
  | _, _, true, _ => .paused
  | _, _, _, true => .playing
  | _, _, _, _ => .starting

/-- End a drain when nothing is left. -/
def Model.settle (m : Model) (drained : Bool) : Model :=
  if m.stopped && !m.closed && m.queued.isEmpty then { m with closed := true, drained } else m

/-- Hand out up to `n` frames. -/
def Model.deliver (m : Model) (n : Nat) : List (List UInt8) × Model :=
  if m.serving then
    let out := m.queued.take n
    (out, { m with
      queued := m.queued.drop n, delivered := m.delivered + out.length }.settle true)
  else ([], m)

/-- Write frames under a policy. -/
def Model.write (m : Model) (policy : Overflow) (cap : Nat) (new : List (List UInt8)) : Model :=
  let total := m.queued.length + new.length
  let kept :=
    if total ≤ cap then m.queued ++ new
    else match policy with
      | .dropNewest => m.queued ++ new.take (cap - m.queued.length)
      | .dropOldest => (m.queued ++ new).drop (total - cap)
      | .flush => new.drop (new.length - cap)
  { m with
    queued := kept, accepted := m.accepted + new.length
    dropped := m.dropped + (total - kept.length), primed := m.primed || !new.isEmpty
    counted := m.counted && new.isEmpty }

/-- Does the stream agree with the model? -/
def agrees {lim : Limits} (st : Audio.Stream lim) (m : Model) : Bool :=
  st.contents == m.queued &&
    st.status == { state := m.state, accepted := m.accepted, delivered := m.delivered
                   queued := m.queued.length, dropped := m.dropped, underruns := m.underruns } &&
    st.gain == m.gain && st.isClosed == m.closed && st.isDrained == m.drained &&
    st.serving == m.serving && m.accepted == m.delivered + m.queued.length + m.dropped &&
    st.quiescent == (m.paused || m.closed || m.queued.isEmpty)

/-- `n` frames of `k` bytes that depend on `seed`. -/
def frames (k seed n : Nat) : List (List UInt8) :=
  (List.range n).map fun i => (List.range k).map fun j => UInt8.ofNat (seed * 31 + i * 77 + j * 101)

/-- Run raw operations on the stream and the model; `false` at the first disagreement in an
output or a state. -/
def runBoth {lim : Limits} (s16 st' s16' : Bool) :
    Audio.Stream lim → Model → List (Nat × Nat) → Bool
  | st, m, [] => agrees st m
  | st, m, (kind, n) :: ops =>
    let next := fun st m => runBoth s16 st' s16' st m ops
    agrees st m &&
      match kind with
      | 0 | 1 | 2 | 3 | 4 =>
        let new := frames st.spec.frameBytes (m.accepted + ops.length) n
        match st.write new.flatten.toByteArray with
        | .ok st1 => !m.stopped && next st1 (m.write st.policy st.cap new)
        | .error _ => m.stopped && next st m
      | 5 | 6 | 7 =>
        -- An odd credit on purpose: only whole frames may come back.
        let (p, st1) := st.take n
        let (out, m1) := m.deliver (n / st.deviceSpec.frameBytes)
        p.spec == st.deviceSpec && p.bytes.size ≤ n &&
          p.bytes.toList == out.flatMap (expected s16 st' s16' m.gain) && next st1 m1
      | 8 | 9 | 10 =>
        let (out, m1) := m.deliver n
        let missing := n - out.length
        let counts := m.serving && !m.stopped && m.primed && !m.counted && missing != 0
        match st.demand n with
        | .ok (p, st1) =>
          p.spec == st.deviceSpec && p.frames == n &&
            p.bytes.toList == out.flatMap (expected s16 st' s16' m.gain) ++
              List.replicate (missing * st.deviceSpec.frameBytes) (if s16' then 0 else 128) &&
            next st1 { m1 with
              underruns := m1.underruns + (if counts then 1 else 0), counted := m.counted || counts }
        | .error _ => false
      | 11 | 12 =>
        let p := n % 3 == 0
        next (st.setPaused p) { m with paused := p }
      | 13 =>
        let g := [0, 1, 30000, 65535, 65536, 65537, 200000][n % 7]?.getD 65536
        next (st.setGain g) { m with gain := g }
      | 14 =>
        next st.flush ({ m with
          queued := [], dropped := m.dropped + m.queued.length, primed := false }.settle false)
      | 15 => next st.deviceStarted { m with started := true }
      | 16 =>
        next (st.deviceFailed s!"reason {n}")
          { m with started := true, failure := some (m.failure.getD s!"reason {n}") }
      | 17 =>
        let counts := m.serving && !m.stopped && m.primed
        next st.deviceUnderflow
          { m with
            underruns := m.underruns + (if counts then 1 else 0)
            counted := m.counted || (counts && m.queued.isEmpty) }
      | _ =>
        if m.closed then next (st.stop (n % 2 == 0)) m
        else if n % 2 == 0 then next (st.stop true) ({ m with stopped := true }.settle true)
        else next (st.stop false) { m with
          queued := [], dropped := m.dropped + m.queued.length, stopped := true
          closed := true, drained := false }

/-- A policy from a number. -/
def policyOf : Nat → Overflow
  | 0 => .dropNewest
  | 1 => .dropOldest
  | _ => .flush

/-- One random history. The device starts after the first few operations when `late`. -/
def runCase (policy : Nat) (s d : Bool × Bool) (cap : Nat) (late : Bool)
    (ops : List (Nat × Nat)) : Bool :=
  let device : DeviceFormat :=
    { channels := if d.1 then .stereo else .mono, format := if d.2 then .s16le else .u8 }
  match Audio.Stream.create Limits.default (mkSpec s.1 s.2) (config (cap + 1) (policyOf policy))
      device with
  | .ok st =>
    let ops := if late then ops.take 5 ++ (15, 0) :: ops.drop 5 else (15, 0) :: ops
    runBoth s.2 d.1 d.2 st {} ops
  | .error _ => false

/-- Property checks, `trials` trials for each policy. -/
def props (trials : Nat := 250) : IO Nat := do
  let mut fails := 0
  let two := Gen.pair Gen.bool Gen.bool
  for policy in [0, 1, 2] do
    -- Without a stop, so that long histories stay alive.
    fails := fails + (← check s!"{repr (policyOf policy)}: every history agrees with the model"
      (Gen.pair (Gen.pair (Gen.pair two two) (Gen.pair (Gen.nat 11) Gen.bool))
        (Gen.listOf 40 (Gen.pair (Gen.nat 17) (Gen.nat 14))))
      (fun (((s, d), (cap, late)), ops) => runCase policy s d cap late ops)
      (trials := trials))
    fails := fails + (← check s!"{repr (policyOf policy)}: and with stops and drains"
      (Gen.pair (Gen.pair (Gen.pair two two) (Gen.pair (Gen.nat 11) Gen.bool))
        (Gen.listOf 25 (Gen.pair (Gen.nat 19) (Gen.nat 6))))
      (fun (((s, d), (cap, late)), ops) => runCase policy s d cap late ops)
      (trials := trials))
  return fails

/-- Bytes from numbers. -/
def raw (xs : List Nat) : ByteArray := (xs.map UInt8.ofNat).toByteArray

/-- The bytes of a buffer as numbers. -/
def nats (p : Pcm) : List Nat := p.bytes.toList.map UInt8.toNat

/-- The error of a result, if it is one. -/
def errorOf {α : Type} : Result α → Option Error
  | .error e => some e
  | .ok _ => none

/-- The state and the counters accepted, delivered, queued, dropped, underruns. -/
def view {lim : Limits} (st : Audio.Stream lim) : StreamState × List Nat :=
  let r := st.status
  (r.state, [r.accepted, r.delivered, r.queued, r.dropped, r.underruns])

/-- What a demand gives and the stream after it; a refused demand gives nothing. -/
def fed {lim : Limits} (st : Audio.Stream lim) (n : Nat) : List Nat × Audio.Stream lim :=
  match st.demand n with
  | .ok (p, st') => (nats p, st')
  | .error _ => ([], st)

/-- Opening a stream. -/
def opening : IO Nat := do
  let mut fails := 0
  let lim := Limits.default
  let s := mkSpec false false
  let err := fun (s : Audio.Spec) (cfg : StreamConfig) => errorOf (Audio.Stream.create lim s cfg)
  fails := fails + (← expect "the default configuration opens at 48 000 Hz"
    ((Audio.Stream.create lim {}).toOption.map (fun st =>
      (st.latency, st.cap, st.gain, view st)) ==
      some (3840, 12000, 65536, (.starting, [0, 0, 0, 0, 0]))))
  fails := fails + (← expect "a rate out of scope is refused"
    (err { rate := 7999 } {} == some (Audio.Spec.rateTooLow 7999) &&
      err { rate := 192001 } {} == some (.limitExceeded .audioRate 192001 192000)))
  fails := fails + (← expect "a cap or a target below one frame is refused, one frame is not"
    (err s { maxQueue := 124999 } == some (.invalidArgument "sound queue cap is 0 frames") &&
      err s { latency := 124999 } ==
        some (.invalidArgument "sound latency target is 0 frames") &&
      err s { maxQueue := 125000, latency := 125000 } == none))
  let most := lim.audioQueue
  fails := fails + (← expect "a cap or a target above the limit is refused, not clamped"
    (err s (config most) == none &&
      err s (config (most + 1)) == some (.limitExceeded .audioQueue (most + 1) most) &&
      err s { latency := overLong } ==
        some (.limitExceeded .audioQueue (most + 1) most)))
  return fails

/-- Fixed examples on a mono unsigned 8-bit stream with a cap of 8 frames. -/
def examples : IO Nat := do
  let mut fails := 0
  let lim := Limits.default
  let s := mkSpec false false
  match Audio.Stream.create lim s (config 8) with
  | .error _ => return (← expect "a stream of 8 frames opens" false)
  | .ok st0 =>
  let write := fun (st : Audio.Stream lim) xs => (st.write (raw xs)).toOption.getD st
  let st1 := write st0.deviceStarted [1, 2, 3, 4, 5]
  -- Before the device starts.
  let early := write st0 [1, 2]
  fails := fails + (← expect "nothing moves before the device starts, and no underrun counts"
    ((early.take 10).1.frames == 0 && (fed early 3).1 == [128, 128, 128] &&
      view (fed early 3).2 == (.starting, [2, 0, 2, 0, 0])))
  -- Before the first write, and after a flush.
  fails := fails + (← expect "silence before the first write is no underrun"
    ((fed st0.deviceStarted 2).1 == [128, 128] &&
      view (fed st0.deviceStarted 2).2 == (.playing, [0, 0, 0, 0, 0])))
  fails := fails + (← expect "silence after a flush is no underrun"
    (view (fed st1.flush 2).2 == (.playing, [5, 0, 0, 5, 0])))
  -- Both device styles.
  let (p, st2) := st1.take 3
  fails := fails + (← expect "a credit of 3 bytes gives 3 frames"
    (nats p == [1, 2, 3] && view st2 == (.playing, [5, 3, 2, 0, 0])))
  fails := fails + (← expect "a larger credit gives what is queued, unpadded"
    (nats (st2.take 100).1 == [4, 5]))
  let (xs, st3) := fed st2 4
  fails := fails + (← expect "a demand is padded and counts one underrun"
    (xs == [4, 5, 128, 128] && view st3 == (.playing, [5, 5, 0, 0, 1])))
  let gap := (fed (fed st3 4).2 1).2
  fails := fails + (← expect "a gap is one underrun, and silence after it; a write ends the gap"
    ((fed st3 4).1 == [128, 128, 128, 128] && view gap == (.playing, [5, 5, 0, 0, 1]) &&
      !gap.alert && gap.expecting && view (fed (write gap []) 1).2 == view gap &&
      view (fed (write gap [6]) 3).2 == (.playing, [6, 6, 0, 0, 2])))
  fails := fails + (← expect "a gap that a credit device reported is not counted again"
    (view (fed (st1.take 100).2.deviceUnderflow 3).2 == (.playing, [5, 5, 0, 0, 1])))
  fails := fails + (← expect "a demand above the limit is refused"
    (errorOf (st1.demand (lim.audioQueue + 1)) ==
      some (.limitExceeded .audioQueue (lim.audioQueue + 1) lim.audioQueue)))
  fails := fails + (← expect "a credit device reports its underruns"
    (view st1.deviceUnderflow == (.playing, [5, 0, 5, 0, 1]) &&
      view (st1.setPaused true).deviceUnderflow == (.paused, [5, 0, 5, 0, 0])))
  -- Pause.
  let held := st1.setPaused true
  fails := fails + (← expect "a paused stream gives nothing and keeps its frames"
    (held.quiescent && (held.take 9).1.frames == 0 && (fed held 2).1 == [128, 128] &&
      view (fed held 2).2 == (.paused, [5, 0, 5, 0, 0]) &&
      nats ((held.setPaused false).take 2).1 == [1, 2]))
  -- Gain, from the next frame handed out.
  let (_, half) := (st1.take 2)
  fails := fails + (← expect "a new gain holds for frames written before it"
    (nats ((half.setGain 32768).take 9).1 == [65, 66, 66] &&
      nats ((half.setGain 0).take 9).1 == [128, 128, 128]))
  -- Writes that are refused.
  let st16 := (Audio.Stream.create lim (mkSpec true true) (config 8)).toOption
  fails := fails + (← expect "a partial frame is refused"
    ((st16.bind fun st => errorOf (st.write (raw [1, 2, 3, 4, 5]))) ==
      some (Pcm.partialFrame (mkSpec true true) 5)))
  fails := fails + (← expect "an oversized write is refused"
    (errorOf (st1.write (ByteArray.mk (Array.replicate (lim.audioWrite + 1) 0))) ==
      some (.limitExceeded .audioWrite (lim.audioWrite + 1) lim.audioWrite)))
  -- Stop.
  let draining := st1.stop true
  fails := fails + (← expect "a drain refuses writes and keeps the queue"
    (errorOf (draining.write (raw [9])) == some Audio.Stream.stopped &&
      view draining == (.playing, [5, 0, 5, 0, 0]) && !draining.isClosed))
  let (xs, ended) := fed draining 7
  fails := fails + (← expect "a drain ends with its last frame, without an underrun"
    (xs == [1, 2, 3, 4, 5, 128, 128] && ended.isDrained &&
      view ended == (.closed, [5, 5, 0, 0, 0]) && (fed ended 2).1 == [128, 128] &&
      view (fed ended 2).2 == (.closed, [5, 5, 0, 0, 0])))
  fails := fails + (← expect "a stop without a drain drops and counts, also during a drain"
    (view (st1.stop false) == (.closed, [5, 0, 0, 5, 0]) && !(st1.stop false).isDrained &&
      view (draining.stop false) == (.closed, [5, 0, 0, 5, 0])))
  fails := fails + (← expect "a flush ends a drain, not drained"
    (view draining.flush == (.closed, [5, 0, 0, 5, 0]) && !draining.flush.isDrained))
  fails := fails + (← expect "a drain with nothing queued ends at once"
    ((st0.stop true).isDrained && errorOf ((st0.stop true).write (raw [])) ==
      some Audio.Stream.stopped))
  -- Failure.
  let failed := (early.deviceFailed "no server").deviceFailed "again"
  fails := fails + (← expect "a failed stream says why and goes on"
    (view failed == (.failed "no server", [2, 0, 2, 0, 0]) &&
      nats ((write failed [3]).take 9).1 == [1, 2, 3]))
  -- Requests and their defaults.
  fails := fails + (← expect "requests name their stream; the defaults are those of the plan"
    ((Request.stop 7).id == 7 && (Request.start 3 {}).id == 3 &&
      Request.stop 7 == .stop 7 true && Request.start 3 {} == .start 3 {} {} &&
      ({} : StreamConfig) ==
        { latency := 80000000, maxQueue := 250000000, overflow := .flush } &&
      ({} : Status).state == .closed))
  return fails

/-- The way to the device on chosen frames. -/
def rendering : IO Nat := do
  let mut fails := 0
  let out := fun (st s16 : Bool) (d : DeviceFormat) (g : Nat) (xs : List Nat) =>
    let p := Pcm.ofBytes Limits.default .audioWrite (mkSpec st s16) (raw xs)
    p.toOption.map fun p => nats (render d g p)
  fails := fails + (← expect "u8 mono at half gain keeps its low byte on a 16-bit device"
    -- (129 − 128) · 256 / 2 = 128, on both channels.
    (out false false ⟨.stereo, .s16le⟩ 32768 [129] == some [128, 0, 128, 0]))
  fails := fails + (← expect "stereo to mono is the floor of the average"
    (out true true ⟨.mono, .s16le⟩ 65536 [1, 0, 2, 0, 255, 255, 0, 0] == some [1, 0, 255, 255]))
  fails := fails + (← expect "a large gain saturates before the mix"
    -- 32767 and −1 at gain 2: 32767 and −2, average 16382.
    (out true true ⟨.mono, .s16le⟩ 131072 [255, 127, 255, 255] == some [254, 63]))
  fails := fails + (← expect "16-bit to 8-bit rounds down"
    (out false true ⟨.mono, .u8⟩ 65536 [255, 0, 255, 255] == some [128, 127]))
  return fails

/-- Take everything in pieces of `credit` bytes; the bytes counted and the stream left. -/
def drainBy {lim : Limits} (credit : Nat) : Nat → Nat → Audio.Stream lim → Nat × Audio.Stream lim
  | 0, n, st => (n, st)
  | fuel + 1, n, st =>
    let (p, st) := st.take credit
    if p.frames = 0 then (n, st) else drainBy credit fuel (n + p.bytes.size) st

/-- One second at 48 000 Hz, written in small pieces and taken in small pieces: linear cost
and constant stack. -/
def fullSize : IO Nat := do
  let mut fails := 0
  let s : Audio.Spec := { channels := .mono }
  let piece := raw (List.replicate 1600 1)
  match Audio.Stream.create Limits.default s { maxQueue := 1000000000 } {} with
  | .error _ => fails := fails + (← expect "a stream of one second opens" false)
  | .ok st =>
    let st := (List.range 60).foldl (fun st _ => (st.write piece).toOption.getD st)
      st.deviceStarted
    fails := fails + (← expect "full size: 60 writes fill one second"
      (view st == (.playing, [48000, 0, 48000, 0, 0])))
    let (n, st) := drainBy 4099 1000 0 (st.stop true)
    fails := fails + (← expect "full size: everything arrives, as stereo, and the drain ends"
      (n == 192000 && st.isDrained && view st == (.closed, [48000, 48000, 0, 0, 0])))
  return fails

/-- The sound stream suite. -/
def suite : Suite where
  name := "audio.stream"
  run := do
    return (← props) + (← opening) + (← examples) + (← rendering) + (← fullSize)

end Tests.Audio.Stream
