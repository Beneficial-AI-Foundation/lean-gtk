import LeanGtk.Audio.Mix
import Tests.Audio.Gain

/-!
# Mixing suite (task 20.4; Plan.md §4.15 M-2, §5.10)

Fixed vectors and property tests for `Audio.mixSamples`, `Audio.Pcm.mixFrames` and
`Audio.Pcm.mix`: one exact sum and one saturation, any order, the empty mix, one voice, voices
of unequal length and independence of the chunks. The properties are proved in
`LeanGtk/Proofs/Correctness/AudioMix.lean`; these tests exercise the compiled code.
-/

namespace Tests.Audio.Mix

open LeanGtk LeanGtk.Audio Tests.Kit Tests.Audio.Pcm Tests.Audio.Gain

/-- `n` frames of the mix, or `none` when a voice has another format. -/
def mixN (s : Audio.Spec) (n : Nat) (vs : List MixVoice) : Option Audio.Pcm :=
  if h : ∀ v ∈ vs, v.pcm.spec = s then some (Pcm.mixFrames s n vs h) else none

/-- The whole mix, or `none` when a voice has another format. -/
def mixAll (s : Audio.Spec) (vs : List MixVoice) : Option Audio.Pcm :=
  if h : ∀ v ∈ vs, v.pcm.spec = s then some (Pcm.mix s vs h) else none

/-- Raw material for voices of one format: the shape, then a gain and bytes for each. -/
def genVoices : Gen ((Bool × Bool) × List (Nat × List Nat)) :=
  Gen.pair (Gen.pair Gen.bool Gen.bool)
    (Gen.listOf 5 (Gen.pair genGain (Gen.listOf 32 (Gen.nat 255))))

/-- Voices from raw material. -/
def mkVoices (s : Audio.Spec) (raw : List (Nat × List Nat)) : List MixVoice :=
  raw.map fun (g, bytes) => { pcm := mk s bytes, gain := g }

/-- The sum of a list, written out independently of the library. -/
def sumOf (xs : List Int) : Int := xs.foldr (fun x acc => x + acc) 0

/-- Property checks, `trials` trials each. -/
def props (trials : Nat := 100) : IO Nat := do
  let mut fails := 0
  fails := fails + (← check "samples: the exact sum, saturated once, in either order"
    (Gen.listOf 12 (Gen.intRange (-32768) 32767))
    (fun xs => mixSamples xs == sat (sumOf xs) && mixSamples xs.reverse == mixSamples xs)
    (trials := trials))
  fails := fails + (← check "voices: exact total of sample · gain, one rounding, one saturation"
    genVoices
    (fun ((st, s16), raw) =>
      let s := mkSpec 48000 st s16
      let vs := mkVoices s raw
      let n := vs.foldr (fun v m => max v.pcm.frames m) 0
      match mixAll s vs with
      | none => false
      | some m =>
        m.spec == s && m.frames == n &&
          (List.range n).all fun f => (List.range s.channels.count).all fun c =>
            let total := sumOf (vs.map fun v =>
              if f < v.pcm.frames then v.pcm.sample f c * (v.gain : Int) else 0)
            let y := sat (total / 65536)
            m.sample f c == if s16 then y else y / 256 * 256)
    (trials := trials))
  fails := fails + (← check "the order of the voices does not matter" genVoices
    (fun ((st, s16), raw) =>
      let s := mkSpec 48000 st s16
      let vs := mkVoices s raw
      let m := mixAll s vs
      m.isSome && mixAll s vs.reverse == m && mixAll s (vs.drop 1 ++ vs.take 1) == m)
    (trials := trials))
  fails := fails + (← check "one voice is itself after its gain"
    (Gen.pair genGain genRaw)
    (fun (g, (st, s16), raw) =>
      let s := mkSpec 48000 st s16
      let p := mk s raw
      mixAll s [{ pcm := p }] == some p &&
        mixAll s [{ pcm := p, gain := g }] == some (p.gain g))
    (trials := trials))
  fails := fails + (← check "mixing in chunks equals mixing at once"
    (Gen.pair (Gen.pair (Gen.nat 20) (Gen.nat 20)) genVoices)
    (fun ((a, b), (st, s16), raw) =>
      let s := mkSpec 48000 st s16
      let vs := mkVoices s raw
      match mixN s (a + b) vs, mixN s a vs, mixN s b (dropVoices vs a) with
      | some m, some m1, some m2 => m.bytes == m1.bytes ++ m2.bytes
      | _, _, _ => false)
    (trials := trials))
  return fails

/-- Fixed examples: saturation, cancelling voices, lengths, silence, a long mix. -/
def examples : IO Nat := do
  let mut fails := 0
  let monoS16 := mkSpec 48000 false true
  let monoU8 := mkSpec 8000 false false
  let stereoS16 := mkSpec 48000 true true
  let voice (xs : List Int) (g : Nat := 65536) : MixVoice :=
    { pcm := (encoded monoS16 xs).getD (Pcm.empty monoS16), gain := g }
  fails := fails + (← expect "saturation happens once, at the end"
    (mixSamples [30000, 30000, -30000] == 30000 && mixSamples [30000, -30000, 30000] == 30000 &&
      mixSamples [-30000, 30000, 30000] == 30000))
  fails := fails + (← expect "a sum out of range saturates at both ends"
    (mixSamples [32767, 1] == 32767 && mixSamples [-32768, -1] == -32768 &&
      mixSamples [32767, 32767, 32767] == 32767))
  fails := fails + (← expect "the empty mix and one sample"
    (mixSamples [] == 0 && mixSamples [-32768] == -32768 && mixSamples [32767] == 32767))
  fails := fails + (← expect "voices that cancel leave no trace of the peak"
    ((mixAll monoS16 [voice [30000], voice [30000], voice [-30000]]).map Pcm.samples ==
      some [30000]))
  fails := fails + (← expect "a peak above the range is cancelled before it is saturated"
    ((mixAll monoS16 [voice [30000] 131072, voice [-30000]]).map Pcm.samples == some [30000]))
  fails := fails + (← expect "halves are added before the one rounding"
    ((mixAll monoS16 [voice [1] 32768, voice [1] 32768]).map Pcm.samples == some [1]))
  fails := fails + (← expect "a shorter voice is silent after its end"
    ((mixAll monoS16 [voice [1, 2, 3], voice [10], voice []]).map Pcm.samples ==
      some [11, 2, 3]))
  fails := fails + (← expect "a fixed length cuts long voices and pads with silence"
    ((mixN monoS16 2 [voice [1, 2, 3], voice [10]]).map Pcm.samples == some [11, 2] &&
      (mixN monoS16 5 [voice [1, 2, 3], voice [10]]).map Pcm.samples == some [11, 2, 3, 0, 0]))
  fails := fails + (← expect "no voices: silence of the asked length, or the empty buffer"
    (mixN monoU8 3 [] == some (Pcm.silence monoU8 3) &&
      (mixN monoU8 3 []).map (fun p => nats p.bytes) == some [128, 128, 128] &&
      mixAll stereoS16 [] == some (Pcm.empty stereoS16)))
  fails := fails + (← expect "u8 voices add around 128 and saturate"
    ((mixAll monoU8 [{ pcm := mk monoU8 [130, 255, 0] }, { pcm := mk monoU8 [131, 255, 0] }]).map
      (fun p => nats p.bytes) == some [133, 255, 0]))
  fails := fails + (← expect "stereo channels are mixed apart"
    ((mixAll stereoS16 [{ pcm := (encoded stereoS16 [1, 2, 3, 4]).getD (Pcm.empty stereoS16) },
        { pcm := (encoded stereoS16 [10, 20]).getD (Pcm.empty stereoS16) }]).map Pcm.samples ==
      some [11, 22, 3, 4]))
  -- A long mix: folds and tail calls only.
  let long := Pcm.ofFn stereoS16 25000 fun f c => (f : Int) % 1000 - 500 * c
  fails := fails + (← expect "four long voices at a quarter each are the voice"
    (mixAll stereoS16 (List.replicate 4 { pcm := long, gain := 16384 }) == some long))
  fails := fails + (← expect "a sum of 200000 samples"
    (mixSamples (List.replicate 100000 1 ++ List.replicate 100000 (-1)) == 0))
  return fails

/-- The mixing suite. -/
def suite : Suite where
  name := "audio.mix"
  run := do
    return (← props) + (← examples)

end Tests.Audio.Mix
