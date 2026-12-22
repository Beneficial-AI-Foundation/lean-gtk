import LeanGtk.Audio.Format
import Tests.Kit.Suite
import Tests.Kit.Gen
import Tests.Kit.Prop

/-!
# Sound format suite (task 20.2; Plan.md §4.15 M-1, §5.10)

Fixed examples and property tests for `Audio.SampleFormat`, `Audio.Channels`, `Audio.Spec`,
the checked constructor `Audio.Spec.check` and the arithmetic between frames and bytes. The
properties are proved in `LeanGtk/Proofs/Correctness/AudioFormat.lean`; these tests exercise
the compiled code. The exact-time half of M-1 is in `Tests/Audio/Time.lean`.
-/

namespace Tests.Audio.Format

open LeanGtk LeanGtk.Audio Tests.Kit

/-- Do two results agree? (`Except` has no `BEq`.) -/
def sameResult (a b : Result Audio.Spec) : Bool :=
  match a, b with
  | .ok x, .ok y => x == y
  | .error e, .error f => e == f
  | _, _ => false

/-- Is the result an "unsupported" error? -/
def isUnsupported (a : Result Audio.Spec) : Bool :=
  match a with
  | .error (.unsupported _) => true
  | _ => false

/-- A spec from raw test material. -/
def mkSpec (rate : Nat) (stereo s16 : Bool) : Audio.Spec :=
  { rate, channels := if stereo then .stereo else .mono, format := if s16 then .s16le else .u8 }

/-- The default limits with the sound rate limit replaced. -/
def limitsWithRate (rate : Nat) : Limits := { Limits.default with audioRate := rate }

/-- The four combinations of layout and format. -/
def shapes : List (Bool × Bool) := [(false, false), (false, true), (true, false), (true, true)]

/-- Raw material for a spec and a count: a rate, a layout, a format and a number. -/
def genSpecAnd (hi : Nat) : Gen ((Nat × (Bool × Bool)) × Nat) :=
  Gen.pair (Gen.pair (Gen.nat 400000) (Gen.pair Gen.bool Gen.bool)) (Gen.nat hi)

/-- Property checks, `trials` trials each. -/
def props (trials : Nat := 100) : IO Nat := do
  let mut fails := 0
  fails := fails + (← check "bytes = frames · channels · width" (genSpecAnd 10000000)
    (fun ((rate, (st, s16)), n) =>
      let s := mkSpec rate st s16
      s.bytesOfFrames n == n * s.channels.count * s.format.width &&
        s.bytesOfFrames n == n * (if st then 2 else 1) * (if s16 then 2 else 1))
    (trials := trials))
  fails := fails + (← check "frames to bytes and back is the identity" (genSpecAnd 10000000)
    (fun ((rate, (st, s16)), n) =>
      let s := mkSpec rate st s16
      s.framesOfBytes (s.bytesOfFrames n) == n && decide (s.WholeFrames (s.bytesOfFrames n)) &&
        s.tailBytes (s.bytesOfFrames n) == 0)
    (trials := trials))
  fails := fails + (← check "bytes split into whole frames and a short tail"
    (genSpecAnd 10000000)
    (fun ((rate, (st, s16)), b) =>
      let s := mkSpec rate st s16
      s.bytesOfFrames (s.framesOfBytes b) + s.tailBytes b == b &&
        decide (s.tailBytes b < s.frameBytes) &&
        (decide (s.WholeFrames b) == (s.tailBytes b == 0)) &&
        (decide (s.WholeFrames b) == (s.bytesOfFrames (s.framesOfBytes b) == b)))
    (trials := trials))
  fails := fails + (← check "chunks cut at frame boundaries hold the same frames"
    (Gen.pair (genSpecAnd 1000000) (Gen.nat 1000000))
    (fun (((rate, (st, s16)), n), b) =>
      let s := mkSpec rate st s16
      s.framesOfBytes (s.bytesOfFrames n + b) == n + s.framesOfBytes b &&
        s.tailBytes (s.bytesOfFrames n + b) == s.tailBytes b)
    (trials := trials))
  fails := fails + (← check "check accepts exactly the rates from 8000 Hz to the limit"
    (Gen.pair (genSpecAnd 400000) (Gen.nat 7))
    (fun (((rate, (st, s16)), limit), mode) =>
      -- Three trials in eight put the rate on or next to a boundary.
      let rate := match mode with
        | 0 => limit
        | 1 => limit + 1
        | 2 => if rate % 2 == 0 then 7999 else 8000
        | _ => rate
      let s := mkSpec rate st s16
      let lim := limitsWithRate limit
      let r := Audio.Spec.check lim s
      let valid := decide (8000 ≤ rate ∧ rate ≤ limit)
      (decide (s.Valid lim) == valid) &&
        (if valid then sameResult r (.ok s)
         else if limit < rate then sameResult r (.error (.limitExceeded .audioRate rate limit))
         else isUnsupported r))
    (trials := trials))
  return fails

/-- Fixed examples: sizes, the two first consumers' formats, boundary rates and degenerate
inputs. -/
def examples : IO Nat := do
  let mut fails := 0
  -- Sizes of the formats and layouts.
  fails := fails + (← expect "u8 is one byte" (SampleFormat.u8.width == 1))
  fails := fails + (← expect "s16le is two bytes" (SampleFormat.s16le.width == 2))
  fails := fails + (← expect "mono is one sample" (Channels.mono.count == 1))
  fails := fails + (← expect "stereo is two samples" (Channels.stereo.count == 2))
  fails := fails + (← expect "frame sizes are 1, 2, 2, 4"
    (shapes.map (fun (st, s16) => (mkSpec 48000 st s16).frameBytes) == [1, 2, 2, 4]))
  -- The default spec.
  let dflt : Audio.Spec := {}
  fails := fails + (← expect "default spec is 48000 Hz stereo s16le"
    (dflt.rate == 48000 && dflt.channels == .stereo && dflt.format == .s16le))
  fails := fails + (← expect "the Inhabited default is the default spec"
    ((default : Audio.Spec) == dflt))
  fails := fails + (← expect "default spec is accepted by the default limits"
    (sameResult (Audio.Spec.check Limits.default dflt) (.ok dflt)))
  -- 44 100 Hz mono s16le (the emulator's stream).
  let nes : Audio.Spec := { rate := 44100, channels := .mono }
  fails := fails + (← expect "44100 mono s16le: frame is 2 bytes" (nes.frameBytes == 2))
  fails := fails + (← expect "44100 mono s16le: one second is 88200 bytes"
    (nes.bytesOfFrames 44100 == 88200))
  fails := fails + (← expect "44100 mono s16le: 88200 bytes are 44100 frames"
    (nes.framesOfBytes 88200 == 44100 && decide (nes.WholeFrames 88200)))
  fails := fails + (← expect "44100 mono s16le: 88201 bytes are 44100 frames and a tail of 1"
    (nes.framesOfBytes 88201 == 44100 && nes.tailBytes 88201 == 1 &&
      !decide (nes.WholeFrames 88201)))
  fails := fails + (← expect "44100 mono s16le is accepted"
    (sameResult (Audio.Spec.check Limits.default nes) (.ok nes)))
  -- 48 000 Hz stereo s16le (the default).
  fails := fails + (← expect "48000 stereo s16le: frame is 4 bytes" (dflt.frameBytes == 4))
  fails := fails + (← expect "48000 stereo s16le: one second is 192000 bytes"
    (dflt.bytesOfFrames 48000 == 192000))
  fails := fails + (← expect "48000 stereo s16le: 7 bytes are 1 frame and a tail of 3"
    (dflt.framesOfBytes 7 == 1 && dflt.tailBytes 7 == 3 && !decide (dflt.WholeFrames 7)))
  fails := fails + (← expect "48000 stereo s16le: 3 bytes hold no frame"
    (dflt.framesOfBytes 3 == 0 && dflt.tailBytes 3 == 3))
  -- Degenerate sizes.
  fails := fails + (← expect "zero frames are zero bytes, for every shape"
    (shapes.all fun (st, s16) => (mkSpec 48000 st s16).bytesOfFrames 0 == 0))
  fails := fails + (← expect "zero bytes are zero whole frames, for every shape"
    (shapes.all fun (st, s16) =>
      let s := mkSpec 48000 st s16
      s.framesOfBytes 0 == 0 && s.tailBytes 0 == 0 && decide (s.WholeFrames 0)))
  fails := fails + (← expect "one byte short of a frame is no frame, for every shape"
    (shapes.all fun (st, s16) =>
      let s := mkSpec 48000 st s16
      s.framesOfBytes (s.frameBytes - 1) == 0 &&
        s.tailBytes (s.frameBytes - 1) == s.frameBytes - 1))
  fails := fails + (← expect "u8 mono: every byte count is whole frames"
    ((List.range 9).all fun b => decide ((mkSpec 8000 false false).WholeFrames b)))
  -- Boundary rates under the default limits, for every shape.
  let lim := Limits.default
  fails := fails + (← expect "rate 7999 is unsupported"
    (shapes.all fun (st, s16) => isUnsupported (Audio.Spec.check lim (mkSpec 7999 st s16))))
  fails := fails + (← expect "rate 7999 gives the rateTooLow error"
    (sameResult (Audio.Spec.check lim (mkSpec 7999 true true))
      (.error (Audio.Spec.rateTooLow 7999))))
  fails := fails + (← expect "rate 8000 is accepted unchanged"
    (shapes.all fun (st, s16) =>
      sameResult (Audio.Spec.check lim (mkSpec 8000 st s16)) (.ok (mkSpec 8000 st s16))))
  fails := fails + (← expect "rate 192000 is accepted unchanged"
    (shapes.all fun (st, s16) =>
      sameResult (Audio.Spec.check lim (mkSpec 192000 st s16)) (.ok (mkSpec 192000 st s16))))
  fails := fails + (← expect "rate 192001 exceeds the limit"
    (shapes.all fun (st, s16) =>
      sameResult (Audio.Spec.check lim (mkSpec 192001 st s16))
        (.error (.limitExceeded .audioRate 192001 192000))))
  fails := fails + (← expect "rate 0 is unsupported"
    (isUnsupported (Audio.Spec.check lim (mkSpec 0 true true))))
  fails := fails + (← expect "Valid agrees at the four boundaries"
    ([7999, 8000, 192000, 192001].map (fun r => decide ((mkSpec r true true).Valid lim)) ==
      [false, true, true, false]))
  -- A lowered limit, and a limit below the minimum.
  let low := limitsWithRate 44100
  fails := fails + (← expect "limit 44100: 44100 is accepted"
    (sameResult (Audio.Spec.check low nes) (.ok nes)))
  fails := fails + (← expect "limit 44100: 48000 exceeds it"
    (sameResult (Audio.Spec.check low dflt) (.error (.limitExceeded .audioRate 48000 44100))))
  let tiny := limitsWithRate 4000
  fails := fails + (← expect "limit 4000: 6000 exceeds the limit (the limit is tested first)"
    (sameResult (Audio.Spec.check tiny (mkSpec 6000 true true))
      (.error (.limitExceeded .audioRate 6000 4000))))
  fails := fails + (← expect "limit 4000: 3000 is unsupported"
    (isUnsupported (Audio.Spec.check tiny (mkSpec 3000 true true))))
  fails := fails + (← expect "limit 4000: no rate is valid"
    ([0, 3000, 4000, 4001, 8000, 48000].all fun r =>
      !decide ((mkSpec r true true).Valid tiny)))
  -- The messages name the numbers.
  fails := fails + (← expect "the low-rate message names the rate and the minimum"
    (toString (Audio.Spec.rateTooLow 7999) ==
      "unsupported: sound rate 7999 Hz is below the minimum of 8000 Hz"))
  fails := fails + (← expect "the limit message names the limit, the rate and the bound"
    (toString (Error.limitExceeded .audioRate 192001 192000) ==
      "limit exceeded: sound rate (Hz) is 192001, limit 192000"))
  return fails

/-- The sound format suite. -/
def suite : Suite where
  name := "audio.format"
  run := do
    return (← props) + (← examples)

end Tests.Audio.Format
