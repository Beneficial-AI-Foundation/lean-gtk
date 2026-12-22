import LeanGtk.Audio.Gain
import Tests.Audio.Pcm

/-!
# Gain and fade suite (task 20.4; Plan.md §4.15 M-2, §5.10)

Fixed vectors and property tests for `Audio.applyGain`, `Audio.Pcm.gain`, `Audio.Fade` and
`Audio.Pcm.fade`: unity and zero on the bytes, rounding and saturation, the shape of a fade,
and independence of the chunks. The properties are proved in
`LeanGtk/Proofs/Correctness/AudioMix.lean`; these tests exercise the compiled code.
-/

namespace Tests.Audio.Gain

open LeanGtk LeanGtk.Audio Tests.Kit Tests.Audio.Pcm

/-- `applyGain`, kept as a call so that the compiler does not fold large products of test
constants. -/
@[noinline] def gainOf (g : Nat) (x : Int) : Int := applyGain g x

/-- A gain: often 0, unity or its neighbours, otherwise up to eight times unity. -/
def genGain : Gen Nat := fun r =>
  let (mode, r) := Gen.nat 7 r
  match mode with
  | 0 => (0, r)
  | 1 => (65536, r)
  | 2 => Gen.natRange 65530 65540 r
  | 3 => Gen.nat 524288 r
  | _ => Gen.nat 65536 r

/-- The material of a fade: start, target and length. -/
def genFade : Gen ((Nat × Nat) × Nat) := Gen.pair (Gen.pair genGain genGain) (Gen.nat 20)

/-- A fade from its material. -/
def mkFade (m : (Nat × Nat) × Nat) : Fade := { start := m.1.1, target := m.1.2, frames := m.2 }

/-- The gains of the first `n` frames of a fade. -/
def gains (φ : Fade) (n : Nat) : List Nat := (List.range n).map φ.gainAt

/-- Property checks, `trials` trials each. -/
def props (trials : Nat := 100) : IO Nat := do
  let mut fails := 0
  fails := fails + (← check "a gain is the floor of the product, saturated once"
    (Gen.pair genGain genValue)
    (fun (g, x) =>
      let y := gainOf g x
      let q := x * (g : Int) / 65536
      y == sat q && inRange y && decide (q * 65536 ≤ x * g ∧ x * g < q * 65536 + 65536))
    (trials := trials))
  fails := fails + (← check "a gain of at most unity lies between 0 and the sample"
    (Gen.pair (Gen.nat 65536) (Gen.intRange (-32768) 32767))
    (fun (g, x) =>
      let y := gainOf g x
      y == x * (g : Int) / 65536 && decide (min 0 x ≤ y ∧ y ≤ max 0 x))
    (trials := trials))
  fails := fails + (← check "unity keeps every byte and 0 gives the bytes of silence" genRaw
    (fun ((st, s16), raw) =>
      let p := mk (mkSpec 48000 st s16) raw
      (p.gain 65536).bytes == p.bytes &&
        nats (p.gain 0).bytes == List.replicate p.bytes.size (if s16 then 0 else 128))
    (trials := trials))
  fails := fails + (← check "a buffer's gain scales each sample in its own format"
    (Gen.pair genGain genRaw)
    (fun (g, (st, s16), raw) =>
      let p := mk (mkSpec 22050 st s16) raw
      let q := p.gain g
      q.spec == p.spec && q.frames == p.frames &&
        q.samples == p.samples.map fun x =>
          let y := sat (x * (g : Int) / 65536)
          if s16 then y else y / 256 * 256)
    (trials := trials))
  fails := fails + (← check "gain chunk by chunk equals gain on the whole"
    (Gen.pair (Gen.pair genGain (Gen.nat 14)) genRaw)
    (fun ((g, n), (st, s16), raw) =>
      let p := mk (mkSpec 48000 st s16) raw
      (p.gain g).bytes == ((p.take n).gain g).bytes ++ ((p.drop n).gain g).bytes)
    (trials := trials))
  fails := fails + (← check "a fade is monotone, between its ends, on target from its last frame"
    genFade
    (fun m =>
      let φ := mkFade m
      let gs := gains φ 24
      let ordered := (gs.zip gs.tail).all fun (a, b) =>
        if φ.start ≤ φ.target then decide (a ≤ b) else decide (b ≤ a)
      ordered && gs.all (fun g => decide (min φ.start φ.target ≤ g ∧ g ≤ max φ.start φ.target)) &&
        (List.range 24).all fun i =>
          if φ.start == φ.target then φ.gainAt i == φ.target
          else (φ.gainAt i == φ.target) == decide (φ.frames ≤ i + 1))
    (trials := trials))
  fails := fails + (← check "a fade gives every channel of a frame the gain of that frame"
    (Gen.pair (Gen.pair genFade (Gen.nat 24)) genRaw)
    (fun ((m, pos), (st, s16), raw) =>
      let φ := mkFade m
      let p := mk (mkSpec 44100 st s16) raw
      let q := p.fade φ pos
      q.spec == p.spec && q.frames == p.frames &&
        (List.range p.frames).all fun f =>
          (List.range p.spec.channels.count).all fun c =>
            let y := sat (p.sample f c * (φ.gainAt (pos + f) : Int) / 65536)
            q.sample f c == if s16 then y else y / 256 * 256)
    (trials := trials))
  fails := fails + (← check "a fade in chunks that carry the position equals the whole fade"
    (Gen.pair (Gen.pair genFade (Gen.pair (Gen.nat 14) (Gen.nat 14))) genRaw)
    (fun ((m, a, b), (st, s16), raw) =>
      let φ := mkFade m
      let p := mk (mkSpec 48000 st s16) raw
      let p1 := p.take a
      let p2 := (p.drop a).take b
      let p3 := (p.drop a).drop b
      (p.fade φ 0).bytes ==
        (p1.fade φ 0).bytes ++ (p2.fade φ p1.frames).bytes ++
          (p3.fade φ (p1.frames + p2.frames)).bytes)
    (trials := trials))
  return fails

/-- Fixed examples: rounding, saturation, the ends of a fade, a long buffer. -/
def examples : IO Nat := do
  let mut fails := 0
  let monoS16 := mkSpec 48000 false true
  let monoU8 := mkSpec 8000 false false
  let stereoS16 := mkSpec 48000 true true
  -- Gain on samples.
  fails := fails + (← expect "half gain rounds down, also below zero"
    ([3, -3, 1, -1, 32767, -32768].map (gainOf 32768) == [1, -2, 0, -1, 16383, -16384]))
  fails := fails + (← expect "double gain saturates and does not wrap"
    ([16383, 16384, 32767, -16384, -16385, -32768].map (gainOf 131072) ==
      [32766, 32767, 32767, -32768, -32768, -32768]))
  fails := fails + (← expect "a very large gain still saturates"
    ([1, -1, 0].map (gainOf 4294901760) == [32767, -32768, 0]))
  fails := fails + (← expect "the least gain" ([32767, -32768, 0].map (gainOf 1) == [0, -1, 0]))
  -- Gain on buffers.
  fails := fails + (← expect "s16le bytes after half gain"
    ((encoded monoS16 [256, -256]).map (fun p => nats (p.gain 32768).bytes) ==
      some [0x80, 0x00, 0x80, 0xff]))
  fails := fails + (← expect "u8 bytes after half gain: 0, 128, 255 become 64, 128, 191"
    (nats ((mk monoU8 [0, 128, 255]).gain 32768).bytes == [64, 128, 191]))
  fails := fails + (← expect "u8 at unity and at 0"
    (nats ((mk monoU8 [0, 1, 127, 128, 255]).gain 65536).bytes == [0, 1, 127, 128, 255] &&
      nats ((mk monoU8 [0, 1, 127, 128, 255]).gain 0).bytes == [128, 128, 128, 128, 128]))
  -- Fades.
  fails := fails + (← expect "up over four frames"
    (gains { start := 0, target := 65536, frames := 4 } 6 ==
      [16384, 32768, 49152, 65536, 65536, 65536]))
  fails := fails + (← expect "down over four frames"
    (gains { start := 65536, target := 0, frames := 4 } 6 == [49152, 32768, 16384, 0, 0, 0]))
  fails := fails + (← expect "steps round towards the start, both ways"
    (gains { start := 0, target := 10, frames := 3 } 4 == [3, 6, 10, 10] &&
      gains { start := 10, target := 0, frames := 3 } 4 == [7, 4, 0, 0]))
  fails := fails + (← expect "a change smaller than the length waits for the last frame"
    (gains { start := 5, target := 6, frames := 4 } 5 == [5, 5, 5, 6, 6] &&
      gains { start := 6, target := 5, frames := 4 } 5 == [6, 6, 6, 5, 5]))
  fails := fails + (← expect "over no frames and over one frame the change is immediate"
    (gains { start := 7, target := 9, frames := 0 } 2 == [9, 9] &&
      gains { start := 7, target := 9, frames := 1 } 2 == [9, 9]))
  fails := fails + (← expect "both channels of a frame get the same gain"
    ((encoded stereoS16 [1000, -1000, 1000, -1000]).map
      (fun p => (p.fade { start := 0, target := 65536, frames := 2 } 0).samples) ==
        some [500, -500, 1000, -1000]))
  fails := fails + (← expect "a fade of the empty buffer is empty"
    ((Pcm.empty stereoS16).fade { start := 0, target := 65536, frames := 2 } 1 ==
      Pcm.empty stereoS16))
  -- A long buffer: folds and tail calls only.
  let long := Pcm.ofFn stereoS16 50000 fun f c => (f : Int) % 1000 - 500 * c
  fails := fails + (← expect "100000 samples at unity and through a fade to unity"
    (long.gain 65536 == long &&
      (long.fade { start := 0, target := 65536, frames := 100 } 0).drop 99 == long.drop 99))
  return fails

/-- The gain and fade suite. -/
def suite : Suite where
  name := "audio.gain"
  run := do
    return (← props) + (← examples)

end Tests.Audio.Gain
