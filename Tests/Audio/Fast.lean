import LeanGtk.Audio.Fast.All
import Tests.Audio.Gain

/-!
# Fast sound kernel suite (task 20.22a; Plan.md §8.4, P-1)

The compiled fast kernels of `Audio/Fast/` against the references, on random buffers of both
formats and layouts, extreme samples, gains of any size, voices that are empty or end early,
states no stream reaches, and streams cut into chunks. The equalities are proved in
`LeanGtk/Proofs/Correctness/FastAudio.lean`; these tests exercise the compiled code of both
sides, 64-bit arithmetic included.

**How two implementations are compared.** This module imports the `@[csimp]` theorems, so a
call of `Pcm.gain` here is compiled as `Pcm.gainFast`, and comparing the two would compare the
kernel with itself. The functions `ref…` below are therefore copies of the bodies of the
references. They are built from `Pcm.ofFn`, `Pcm.map` and `Resample.run`, which no `@[csimp]`
theorem replaces, so they run the reference code; the `example` after each copy checks by
`rfl` that it is still the reference.
-/

namespace Tests.Audio.Fast

open LeanGtk LeanGtk.Audio Tests.Kit Tests.Audio.Pcm Tests.Audio.Gain

/-! ## Copies of the references -/

/-- The body of `Pcm.convert`. -/
def refConvert (ch : Channels) (fmt : SampleFormat) (p : Audio.Pcm) : Audio.Pcm :=
  Pcm.ofFn { rate := p.spec.rate, channels := ch, format := fmt } p.frames (p.remix ch)

example : @refConvert = @Pcm.convert := rfl

/-- The body of `Pcm.gain`. -/
def refGain (g : Nat) (p : Audio.Pcm) : Audio.Pcm := p.map (applyGain g)

example : @refGain = @Pcm.gain := rfl

/-- The body of `Pcm.fade`. -/
def refFade (φ : Fade) (pos : Nat) (p : Audio.Pcm) : Audio.Pcm :=
  Pcm.ofFn p.spec p.frames fun f c => applyGain (φ.gainAt (pos + f)) (p.sample f c)

example : @refFade = @Pcm.fade := rfl

/-- The body of `Pcm.mixFrames`. -/
def refMix (s : Audio.Spec) (n : Nat) (vs : List MixVoice)
    (_h : ∀ v ∈ vs, v.pcm.spec = s) : Audio.Pcm :=
  Pcm.ofFn s n (mixLevel vs)

example : @refMix = @Pcm.mixFrames := rfl

/-- The body of `Pcm.resampleChunk`. -/
def refResample (r : Ratio) (rate : Nat) (s : Resample.State) (p : Audio.Pcm) :
    Resample.State × Audio.Pcm :=
  let a := Resample.run r (s.chan 0) (p.channel 0)
  let b := Resample.run r (s.chan 1) (p.channel 1)
  let xs := a.2.toArray
  let ys := b.2.toArray
  (⟨a.1.phase, a.1.hold, b.1.hold⟩,
    Pcm.ofFn { p.spec with rate } xs.size fun f c => if c = 0 then xs.getD f 0 else ys.getD f 0)

example : @refResample = @Pcm.resampleChunk := rfl

/-! ## Material -/

/-- A gain far beyond every range: `2^100`. -/
@[noinline] def hugeGain : Nat := 1267650600228229401496703205376

/-- The gain from which every sample saturates: `2^31`. -/
@[noinline] def capGain : Nat := 2147483648

/-- A gain of any size: the usual ones, those around the cap of the kernels, and huge ones. -/
def genAnyGain : Gen Nat := fun r =>
  let (mode, r) := Gen.nat 9 r
  match mode with
  | 0 => (hugeGain, r)
  | 1 => let (k, r) := Gen.nat 4 r; (capGain - 2 + k, r)
  | 2 => Gen.nat capGain r
  | _ => genGain r

/-- A byte, often one that makes an extreme sample. -/
def genByte : Gen Nat :=
  Gen.frequency (Gen.nat 255)
    [(4, Gen.nat 255), (1, Gen.pure 0), (1, Gen.pure 255), (1, Gen.pure 128), (1, Gen.pure 127)]

/-- Raw material for a buffer: a layout, a format and bytes. -/
def genBuf (maxLen : Nat := 64) : Gen ((Bool × Bool) × List Nat) :=
  Gen.pair (Gen.pair Gen.bool Gen.bool) (Gen.listOf maxLen genByte)

/-- A buffer from its material. -/
def buf (m : (Bool × Bool) × List Nat) : Audio.Pcm := mk (mkSpec 48000 m.1.1 m.1.2) m.2

/-- The four targets of a conversion. -/
def targets : List (Channels × SampleFormat) :=
  [(.mono, .u8), (.mono, .s16le), (.stereo, .u8), (.stereo, .s16le)]

/-- Voices of one format from gains and bytes. -/
def voices (s : Audio.Spec) (raw : List (Nat × List Nat)) : List MixVoice :=
  raw.map fun (g, bytes) => { pcm := mk s bytes, gain := g }

/-- The fast and the reference mix agree on `n` frames; `false` when a voice has another
format. -/
def mixAgrees (s : Audio.Spec) (n : Nat) (vs : List MixVoice) : Bool :=
  if h : ∀ v ∈ vs, v.pcm.spec = s then Pcm.mixFramesFast s n vs h == refMix s n vs h else false

/-- The ratio `(a + 1) / (b + 1)`. -/
def ratio (a b : Nat) : Ratio := ⟨a + 1, b + 1, Nat.succ_pos a, Nat.succ_pos b⟩

/-- The material of a held value: a kind and a number. -/
def genHold : Gen (Nat × Int) := Gen.pair (Gen.nat 5) (Gen.intRange (-32768) 32767)

/-- A held value from its material: none, a sample, or a number of any size. -/
def holdOf (m : Nat × Int) : Option Int :=
  match m.1 with
  | 0 => none
  | 1 => some (m.2 * hugeGain)
  | 2 => some (m.2 * 10)
  | _ => some m.2

/-- The fast and the reference resampler agree on the state and the buffer. -/
def resampleAgrees (r : Ratio) (s : Resample.State) (p : Audio.Pcm) : Bool :=
  p.resampleChunkFast r 44100 s == refResample r 44100 s p

/-- Resample a buffer cut after `cuts` frames each, with the fast kernel: the bytes in order
and the last state. -/
def inChunks (r : Ratio) (p : Audio.Pcm) (cuts : List Nat) : Resample.State × ByteArray :=
  let (s, q, out) := cuts.foldl (fun (s, q, out) n =>
    let (s, o) := (Pcm.take q n).resampleChunkFast r 44100 s
    (s, Pcm.drop q n, out ++ o.bytes)) (({} : Resample.State), p, ByteArray.empty)
  let (s, o) := q.resampleChunkFast r 44100 s
  (s, out ++ o.bytes)

/-! ## Checks -/

/-- Property checks, `trials` trials each. -/
def props (trials : Nat := 200) : IO Nat := do
  let mut fails := 0
  fails := fails + (← check "convert: fast = reference, every target" genBuf
    (fun m =>
      let p := buf m
      (targets.all fun (ch, fmt) => p.convertFast ch fmt == refConvert ch fmt p) &&
        p.toFormatFast .u8 == refConvert p.spec.channels .u8 p &&
        p.toChannelsFast .mono == refConvert .mono p.spec.format p)
    (trials := trials))
  fails := fails + (← check "gain: fast = reference, gains of any size"
    (Gen.pair genAnyGain genBuf)
    (fun (g, m) => (buf m).gainFast g == refGain g (buf m))
    (trials := trials))
  fails := fails + (← check "fade: fast = reference, any ends, length and position"
    (Gen.pair (Gen.pair (Gen.pair genAnyGain genAnyGain) (Gen.nat 40))
      (Gen.pair (Gen.nat 45) genBuf))
    (fun (φ, pos, m) => (buf m).fadeFast (mkFade φ) pos == refFade (mkFade φ) pos (buf m))
    (trials := trials))
  fails := fails + (← check "mix: fast = reference, voices empty, ended or longer than the mix"
    (Gen.pair (Gen.nat 40)
      (Gen.pair (Gen.pair Gen.bool Gen.bool)
        (Gen.listOf 8 (Gen.pair genGain (Gen.listOf 64 genByte)))))
    (fun (n, (st, s16), raw) =>
      let s := mkSpec 48000 st s16
      mixAgrees s n (voices s raw))
    (trials := trials))
  fails := fails + (← check "mix: fast = reference, gains of any size"
    (Gen.pair (Gen.pair Gen.bool Gen.bool)
      (Gen.listOf 5 (Gen.pair genAnyGain (Gen.listOf 32 genByte))))
    (fun ((st, s16), raw) =>
      let s := mkSpec 48000 st s16
      mixAgrees s 20 (voices s raw))
    (trials := trials))
  fails := fails + (← check "resample: fast = reference from the start"
    (Gen.pair (Gen.pair (Gen.nat 12) (Gen.nat 12)) genBuf)
    (fun ((a, b), m) => resampleAgrees (ratio a b) {} (buf m))
    (trials := trials))
  fails := fails + (← check "resample: fast = reference from any state, reachable or not"
    (Gen.pair (Gen.pair (Gen.pair (Gen.nat 12) (Gen.nat 12)) (Gen.nat 15))
      (Gen.pair (Gen.pair genHold genHold) genBuf))
    (fun (((a, b), phase), (l, r), m) =>
      resampleAgrees (ratio a b) { phase, left := holdOf l, right := holdOf r } (buf m))
    (trials := trials))
  fails := fails + (← check "resample: any cut into chunks gives the reference of the whole"
    (Gen.pair (Gen.pair (Gen.pair (Gen.nat 12) (Gen.nat 12)) (Gen.listOf 8 (Gen.nat 7))) genBuf)
    (fun (((a, b), cuts), m) =>
      let whole := refResample (ratio a b) 44100 {} (buf m)
      inChunks (ratio a b) (buf m) cuts == (whole.1, whole.2.bytes))
    (trials := trials))
  return fails

/-- Every sample value, as one mono buffer in signed 16-bit. -/
def everySample : Audio.Pcm :=
  Pcm.ofFn (mkSpec 48000 false true) 65536 fun f _ => (f : Int) - 32768

/-- Fixed examples: every sample value, the range guards, the calls by the usual names. -/
def examples : IO Nat := do
  let mut fails := 0
  let all := everySample
  let stereo := mkSpec 48000 true true
  let mono := mkSpec 48000 false true
  fails := fails + (← expect "every sample value converts like the reference"
    (all.convertFast .stereo .u8 == refConvert .stereo .u8 all &&
      all.convertFast .stereo .s16le == refConvert .stereo .s16le all))
  fails := fails + (← expect "every sample value scales like the reference"
    ([1, 30000, 65535, 65537, capGain, hugeGain].all fun g => all.gainFast g == refGain g all))
  fails := fails + (← expect "unity is the buffer, zero is silence"
    (all.gainFast 65536 == all && all.gainFast 0 == Pcm.silence mono 65536))
  fails := fails + (← expect "a long fade up and a long fade down"
    (all.fadeFast ⟨0, 65536, 65536⟩ 0 == refFade ⟨0, 65536, 65536⟩ 0 all &&
      all.fadeFast ⟨131072, 7, 70000⟩ 100 == refFade ⟨131072, 7, 70000⟩ 100 all))
  -- Two huge voices of opposite sign cancel: only an exact sum gets the third voice right.
  let loud (x : Int) : MixVoice := { pcm := Pcm.ofFn stereo 3 fun _ _ => x, gain := hugeGain }
  let quiet : MixVoice := { pcm := Pcm.ofFn stereo 5 fun f c => 100 * f + c }
  fails := fails + (← expect "gains beyond the range of the kernel are still exact"
    (mixAgrees stereo 6 [loud 5, quiet, loud (-5)] &&
      (if h : ∀ v ∈ [loud 5, quiet, loud (-5)], v.pcm.spec = stereo then
        (Pcm.mixFramesFast stereo 6 _ h).samples ==
          [0, 1, 100, 101, 200, 201, 300, 301, 400, 401, 0, 0]
      else false)))
  let staircase := (List.range 9).map fun i : Nat =>
    ({ pcm := Pcm.ofFn stereo (100 * i) fun f c => (f : Int) * 37 % 20011 - 9000 * c
       gain := 20000 + i } : MixVoice)
  fails := fails + (← expect "voices that end one after another, and silence after the last"
    (mixAgrees stereo 1000 staircase && mixAgrees stereo 1000 staircase.reverse &&
      mixAgrees stereo 450 staircase && mixAgrees stereo 0 staircase && mixAgrees stereo 10 []))
  let sweep := Pcm.ofFn stereo 5000 fun f c => ((f * f * (c + 3) % 65536 : Nat) : Int) - 32768
  fails := fails + (← expect "44100 to 48000 and back, 8000 up, 96000 down"
    ([ratio 159 146, ratio 146 159, ratio 5 0, ratio 0 1, ratio 6 6].all fun r =>
      resampleAgrees r {} sweep && resampleAgrees r {} (sweep.convertFast .mono .u8)))
  let big (n : Nat) : Ratio := ⟨capGain + n, capGain, by unfold capGain; omega, by decide⟩
  let extremes := Pcm.ofFn stereo 40 fun f c => if (f + c) % 3 = 0 then 32767 else -32768
  fails := fails + (← expect "ratios at and above the largest the kernel takes"
    ([0, 1, 12345].all fun n =>
      resampleAgrees (big n) {} extremes &&
        resampleAgrees ⟨(big n).den, (big n).num, (big n).den_pos, (big n).num_pos⟩ {} extremes))
  fails := fails + (← expect "the usual names give the same buffers"
    (all.gain 30000 == refGain 30000 all && all.toFormat .u8 == refConvert .mono .u8 all &&
      all.toChannels .stereo == refConvert .stereo .s16le all &&
      (sweep.resample Limits.default .audioClip 44100).toOption ==
        some (refResample (ratio 146 159) 44100 {} sweep).2))
  return fails

/-- The fast sound kernel suite. -/
def suite : Suite where
  name := "audio.fast"
  run := do
    return (← props) + (← examples)

end Tests.Audio.Fast
