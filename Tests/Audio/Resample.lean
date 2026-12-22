import LeanGtk.Audio.Resample
import Tests.Kit.Suite
import Tests.Kit.Gen
import Tests.Kit.Prop

/-!
# Resampler suite (task 20.5; Plan.md §4.15 M-3)

Fixed vectors and property tests for `Audio.Ratio`, `Audio.Resample.run` and
`Audio.Pcm.resample`. The outputs are compared with a model written here on its own: going
down, every input is repeated `num` times and blocks of `den` are averaged; going up, the
input frame of each output is searched for. The properties are proved in
`LeanGtk/Proofs/Correctness/Resample.lean`; these tests exercise the compiled code.
-/

namespace Tests.Audio.Resample

open LeanGtk LeanGtk.Audio LeanGtk.Audio.Resample Tests.Kit

/-- The ratio `(a + 1) / (b + 1)`: every pair of numbers is a ratio. -/
def ratio (a b : Nat) : Ratio := ⟨a + 1, b + 1, Nat.succ_pos a, Nat.succ_pos b⟩

/-- The outputs of a whole stream. -/
def outs (r : Ratio) (xs : List Int) : List Int := (run r start xs).2

/-- The box average, by repeating each input `num` times and averaging blocks of `den`. -/
def modelDown (r : Ratio) (xs : List Int) : List Int :=
  let units := xs.flatMap (List.replicate r.num)
  (List.range (units.length / r.den)).map fun k =>
    ((units.drop (k * r.den)).take r.den).foldl (· + ·) 0 / (r.den : Int)

/-- The interpolation: output `k` is read at time `(k + 1) · den`, and input `i` is reached at
time `(i + 1) · num`, coming from the input before it. -/
def modelUp (r : Ratio) (xs : List Int) : List Int :=
  (List.range (xs.length * r.num / r.den)).map fun k =>
    let time := (k + 1) * r.den
    let i := (time - 1) / r.num
    let cur := xs.getD i 0
    let prev := if i = 0 then cur else xs.getD (i - 1) 0
    let left : Int := (i + 1) * r.num - time
    (left * prev + (r.num - left) * cur) / r.num

/-- The outputs by the model. -/
def model (r : Ratio) (xs : List Int) : List Int :=
  if r.num ≤ r.den then modelDown r xs else modelUp r xs

/-- Sample values, on a boundary one time in four. -/
def genSample : Gen Int :=
  Gen.frequency (Gen.intRange (-32768) 32767)
    [(6, Gen.intRange (-32768) 32767), (1, Gen.pure (-32768)), (1, Gen.pure 32767)]

/-- Raw material: the two parts of a ratio and the samples of a stream. -/
def genStream : Gen ((Nat × Nat) × List Int) :=
  Gen.pair (Gen.pair (Gen.nat 11) (Gen.nat 11)) (Gen.listOf 40 genSample)

/-- A spec from raw test material. -/
def mkSpec (rate : Nat) (stereo s16 : Bool) : Audio.Spec :=
  { rate, channels := if stereo then .stereo else .mono, format := if s16 then .s16le else .u8 }

/-- A buffer from raw samples; an odd last sample of stereo is dropped. -/
def mk (s : Audio.Spec) (xs : List Int) : Pcm :=
  Pcm.ofFn s (xs.length / s.channels.count) fun f c => xs.getD (f * s.channels.count + c) 0

/-- `Pcm.resample` under the default limit for a clip. -/
def resampled (rate : Nat) (p : Pcm) : Option Pcm :=
  (p.resample Limits.default .audioClip rate).toOption

/-- Is the result exactly this error? -/
def isError (r : Result Pcm) (e : Error) : Bool :=
  match r with
  | .error e' => e' == e
  | .ok _ => false

/-- Property checks, `trials` trials each. -/
def props (trials : Nat := 100) : IO Nat := do
  let mut fails := 0
  fails := fails + (← check "the outputs are those of the independent model" genStream
    (fun ((a, b), xs) => outs (ratio a b) xs == model (ratio a b) xs)
    (trials := trials))
  fails := fails + (← check "the outputs are the closed form"
    (Gen.pair (Gen.pair (Gen.nat 11) (Gen.nat 11)) (Gen.listOf 16 genSample))
    (fun ((a, b), xs) => outs (ratio a b) xs == reference (ratio a b) xs)
    (trials := trials))
  fails := fails + (← check "count and phase are quotient and remainder" genStream
    (fun ((a, b), xs) =>
      let r := ratio a b
      let o := run r start xs
      o.2.length == xs.length * r.num / r.den && o.1.phase == xs.length * r.num % r.den)
    (trials := trials))
  fails := fails + (← check "sample by sample equals the whole, state included" genStream
    (fun ((a, b), xs) =>
      let r := ratio a b
      let o := xs.foldl (fun (s, ys) x => let t := run r s [x]; (t.1, ys ++ t.2)) (start, [])
      o == run r start xs)
    (trials := trials))
  fails := fails + (← check "every output lies between the least and the greatest input" genStream
    (fun ((a, b), xs) =>
      let lo := xs.foldl min 32767
      let hi := xs.foldl max (-32768)
      (outs (ratio a b) xs).all fun y => decide (lo ≤ y ∧ y ≤ hi))
    (trials := trials))
  fails := fails + (← check "a constant stays constant; ratio 1 is the identity" genStream
    (fun ((a, b), xs) =>
      let r := ratio a b
      let c := xs.headD 7
      outs r (List.replicate xs.length c) ==
          List.replicate (xs.length * r.num / r.den) c &&
        outs (ratio a a) xs == xs)
    (trials := trials))
  fails := fails + (← check "inputsFor is the least input that gives m outputs"
    (Gen.pair (Gen.pair (Gen.nat 11) (Gen.nat 11)) (Gen.pair (Gen.nat 11) (Gen.nat 30)))
    (fun ((a, b), (ph, m)) =>
      let r := ratio a b
      let phase := ph % r.den
      let n := r.inputsFor phase m
      decide (m ≤ r.outputs phase n) && (n == 0 || decide (r.outputs phase (n - 1) < m)))
    (trials := trials))
  fails := fails + (← check "buffers: chunks equal the whole, for every shape"
    (Gen.pair genStream (Gen.pair (Gen.pair Gen.bool Gen.bool) (Gen.nat 20)))
    (fun (((a, b), xs), ((st, s16), cut)) =>
      let r := ratio a b
      let p := mk (mkSpec 8000 st s16) xs
      let whole := p.resampleChunk r 9000 {}
      let x := (p.take cut).resampleChunk r 9000 {}
      let y := (p.drop cut).resampleChunk r 9000 x.1
      whole.1 == y.1 && whole.2.bytes.toList == x.2.bytes.toList ++ y.2.bytes.toList &&
        whole.2.spec == mkSpec 9000 st s16)
    (trials := trials))
  fails := fails + (← check "buffers: each channel is resampled on its own and then stored"
    (Gen.pair genStream (Gen.pair Gen.bool Gen.bool))
    (fun (((a, b), xs), (st, s16)) =>
      let r := ratio a b
      let p := mk (mkSpec 8000 st s16) xs
      let q := (p.resampleChunk r 9000 {}).2
      (List.range p.spec.channels.count).all fun c =>
        let ins := (List.range p.frames).map (p.sample · c)
        (List.range q.frames).map (q.sample · c) ==
          (model r ins).map fun y => if s16 then y else y / 256 * 256)
    (trials := trials))
  return fails

/-- Fixed examples: vectors of each direction, rounding, ratios, limits, a long input. -/
def examples : IO Nat := do
  let mut fails := 0
  -- Down.
  fails := fails + (← expect "2 to 1 averages pairs, rounded down; an odd last frame waits"
    (outs (ratio 0 1) [1, 2, -1, -2, 32767, 32767, 5] == [1, -2, 32767]))
  fails := fails + (← expect "2/3 splits the middle input between two outputs"
    (outs (ratio 1 2) [30, 60, 90] == [40, 80]))
  fails := fails + (← expect "the state going down holds the partial sum"
    (run (ratio 1 2) start [30, 60] == (⟨1, some 60⟩, [40])))
  -- Up.
  fails := fails + (← expect "1 to 2 repeats the first frame, then interpolates"
    (outs (ratio 1 0) [10, 20, 0] == [10, 10, 15, 20, 10, 0]))
  fails := fails + (← expect "3/2 interpolates in thirds, rounded down"
    (outs (ratio 2 1) [0, 3, -3, 1] == [0, 1, 3, -1, -2, 1]))
  fails := fails + (← expect "the extremes need no saturation"
    (outs (ratio 1 0) [32767, -32768, 32767] == [32767, 32767, -1, -32768, -1, 32767]))
  fails := fails + (← expect "no input, no output"
    (run (ratio 4 2) start [] == (start, [])))
  -- Ratios.
  fails := fails + (← expect "44100 to 48000 Hz is 160/147"
    ((Ratio.ofRates 48000 44100).toOption.map (fun r => (r.num, r.den)) == some (160, 147)))
  fails := fails + (← expect "a zero part is refused"
    ((Ratio.check 0 1).toOption.isNone && (Ratio.check 1 0).toOption.isNone &&
      (Ratio.ofRates 0 5).toOption.isNone && (Ratio.ofRates 5 0).toOption.isNone &&
      (Ratio.ofRates 0 0).toOption.isNone))
  fails := fails + (← expect "147 frames at 160/147 give 160, and 48000 outputs need 44100"
    (match Ratio.ofRates 48000 44100 with
      | .ok r => r.outputs 0 147 == 160 && r.phaseAfter 0 147 == 0 && r.inputsFor 0 48000 == 44100
      | .error _ => false))
  -- Buffers.
  let stereo := mk (mkSpec 8000 true true) [10, -10, 20, -20]
  fails := fails + (← expect "stereo channels do not mix"
    ((resampled 16000 stereo).map Pcm.samples == some [10, -10, 10, -10, 15, -15, 20, -20]))
  fails := fails + (← expect "resampling to the own rate is the identity"
    (resampled 8000 stereo == some stereo))
  let monoU8 := mk (mkSpec 16000 false false) [0, 256, 256, 256]
  fails := fails + (← expect "u8 stores the output rounded down to a multiple of 256"
    ((resampled 8000 monoU8).map Pcm.samples == some [0, 256]))
  fails := fails + (← expect "silence stays silence"
    (resampled 48000 (Pcm.silence (mkSpec 44100 true false) 441) ==
      some (Pcm.silence (mkSpec 48000 true false) 480)))
  -- Refusals.
  let small : Limits := { Limits.default with audioClip := 15 }
  fails := fails + (← expect "a result above the limit is refused with its exact size"
    (isError (stereo.resample small .audioClip 16000) (.limitExceeded .audioClip 16 15)))
  fails := fails + (← expect "a rate out of scope is refused"
    (isError (stereo.resample Limits.default .audioClip 192001)
        (.limitExceeded .audioRate 192001 192000) &&
      (resampled 7999 stereo).isNone))
  fails := fails + (← expect "a buffer with rate 0 is refused"
    (resampled 8000 (mk (mkSpec 0 false true) [1, 2])).isNone)
  -- A long input: stack-safe and linear.
  let long := (List.range 60000).map fun i => ((i * 37 % 2001 : Nat) : Int) - 1000
  let down := outs (ratio 146 159) long
  let up := outs (ratio 159 146) long
  fails := fails + (← expect "60000 frames in both directions"
    (down.length == 60000 * 147 / 160 && up.length == 60000 * 160 / 147 &&
      up.all fun y => decide (-1000 ≤ y ∧ y ≤ 1000)))
  return fails

/-- The resampler suite. -/
def suite : Suite where
  name := "audio.resample"
  run := do
    return (← props) + (← examples)

end Tests.Audio.Resample
