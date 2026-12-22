import LeanGtk.Audio.Gain
import LeanGtk.Audio.Fast.Sample

/-!
# Fast gain and fade (Plan.md §4.15 M-2, §8.4, P-1)

`Pcm.gainFast` and `Pcm.fadeFast` give the bytes of `Pcm.gain` and `Pcm.fade` for every gain,
fade, position and buffer. A module that imports this one gets them in compiled code
(`@[csimp]`, `gain_eq_gainFast`, `fade_eq_fadeFast`).

* Unity gain returns the buffer itself, untouched, and gain 0 is a fill with silence.
* Otherwise the loop reads a sample, multiplies in 64 bits, shifts and stores; it makes no
  list and no big integer.
* A gain is any `Nat`. From `gainCap = 2^31` on, every sample other than 0 saturates, so a
  larger gain gives the same samples as the cap (`applyGain_min`) and the 64-bit product never
  overflows. The kernels need no fallback to the reference.
* A fade computes the gain once for each frame. A chunk that lies wholly after the fade, or a
  fade between equal gains, is a plain gain.
-/

namespace LeanGtk.Audio

namespace Fast

/-- From this gain on, every sample but 0 saturates: `2^31`, that is 32768 times unity. -/
def gainCap : Nat := 2147483648

/-- A gain above the cap acts as the cap. -/
theorem applyGain_min (g : Nat) (x : Int) : applyGain (min g gainCap) x = applyGain g x := by
  unfold gainCap
  by_cases h : g ≤ 2147483648
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right (by omega)]
    have hg : (2147483648 : Int) ≤ (g : Int) := by omega
    unfold applyGain Sample.clamp
    rcases Int.lt_trichotomy x 0 with hx | hx | hx
    · have h1 := Int.mul_le_mul_of_nonpos_left (Int.le_of_lt hx) hg
      omega
    · subst hx; simp
    · have h1 := Int.mul_le_mul_of_nonneg_left hg (Int.le_of_lt hx)
      omega

/-- A gain as a word, capped. -/
@[inline] def gainWord (g : Nat) : Int64 := Int64.ofNat (min g gainCap)

/-- A sample times a capped gain fits. -/
theorem fits_mul {x : Int} (hx : Sample.InRange x) {g : Nat} (hg : g ≤ gainCap) :
    Fits (x * (g : Int)) := by
  unfold Sample.InRange at hx
  unfold gainCap at hg
  have h1 := Int.mul_le_mul_of_nonneg_right hx.1 (Int.natCast_nonneg g)
  have h2 := Int.mul_le_mul_of_nonneg_right hx.2 (Int.natCast_nonneg g)
  unfold Fits
  omega

/-- Scale a sample and store it. -/
@[inline] def pushScaled (f : SampleFormat) (b : ByteArray) (x g : Int64) : ByteArray :=
  push f b (scale (x * g))

/-- `pushScaled` stores the sample after its gain. -/
theorem pushScaled_eq (f : SampleFormat) (b : ByteArray) {x : Int} (hx : Sample.InRange x)
    (g : Nat) : pushScaled f b (Int64.ofInt x) (gainWord g) = f.push b (applyGain g x) := by
  have hf := fits_mul hx (Nat.min_le_right g gainCap)
  unfold pushScaled gainWord
  rw [← Int64.ofInt_eq_ofNat, ← Int64.ofInt_mul, scale_eq hf,
    push_eq _ _ (by unfold Fits at *; omega), ← applyGain_min g x, applyGain, push_clamp]

/-- The bytes of a buffer after a gain. -/
def gainBytes (g : Nat) (p : Pcm) : ByteArray :=
  let f := p.spec.format
  let src := p.bytes
  let w := gainWord g
  build p.sampleCount 0 (ByteArray.emptyWithCapacity src.size) fun b k =>
    pushScaled f b (read f src k) w

/-- `gainBytes` gives the bytes of the reference. -/
theorem gainBytes_eq (g : Nat) (p : Pcm) : gainBytes g p = (p.gain g).bytes := by
  unfold Pcm.gain Pcm.map
  rw [ofFn_bytes _ _ p.bytes.size]
  exact build_congr _ fun b k _ _ => by
    rw [sample_div_mod, read_eq, pushScaled_eq _ _ (decodeAt_inRange _ _ _)]
    rfl

/-- The bytes of a chunk after a fade: one gain for each frame. -/
def fadeBytes (φ : Fade) (pos : Nat) (p : Pcm) : ByteArray :=
  let f := p.spec.format
  let src := p.bytes
  let out := ByteArray.emptyWithCapacity src.size
  match p.spec.channels with
  | .mono => build p.frames 0 out fun b i =>
      pushScaled f b (read f src i) (gainWord (φ.gainAt (pos + i)))
  | .stereo => build p.frames 0 out fun b i =>
      let g := gainWord (φ.gainAt (pos + i))
      pushScaled f (pushScaled f b (read f src (i + i)) g) (read f src (i + i + 1)) g

/-- `fadeBytes` gives the bytes of the reference. -/
theorem fadeBytes_eq (φ : Fade) (pos : Nat) (p : Pcm) :
    fadeBytes φ pos p = (p.fade φ pos).bytes := by
  unfold Pcm.fade fadeBytes
  rw [ofFn_bytes_frames _ _ p.bytes.size]
  unfold pushFrame
  cases hc : p.spec.channels
  · exact build_congr _ fun b i _ _ => by
      simp only [sample_mono hc, read_eq, pushScaled_eq _ _ (decodeAt_inRange _ _ _)]
  · exact build_congr _ fun b i _ _ => by
      simp only [sample_left hc, sample_right hc, read_eq,
        pushScaled_eq _ _ (decodeAt_inRange _ _ _)]

end Fast

namespace Pcm

open Fast

/-- `Pcm.gain`, fast: unity returns the buffer, 0 fills with silence, any other gain is one
64-bit multiplication for each sample. -/
def gainFast (g : Nat) (p : Pcm) : Pcm :=
  if g = unityGain then p
  else if g = 0 then silence p.spec p.frames
  else ⟨p.spec, gainBytes g p, by rw [gainBytes_eq]; exact (p.gain g).whole⟩

/-- P-1: the fast gain is the reference, for every gain and buffer; compiled code runs the
fast one. -/
@[csimp] theorem gain_eq_gainFast : @gain = @gainFast := by
  funext g p
  unfold gainFast
  split
  · next h => rw [h, gain_unity]
  · split
    · next h => rw [h, gain_zero]
    · exact Pcm.ext rfl (gainBytes_eq g p).symm

/-- `Pcm.fade`, fast: a chunk after the end of the fade, or a fade between equal gains, is a
gain; otherwise one gain for each frame and one 64-bit multiplication for each sample. -/
def fadeFast (φ : Fade) (pos : Nat) (p : Pcm) : Pcm :=
  if φ.frames ≤ pos + 1 ∨ φ.start = φ.target then p.gainFast φ.target
  else ⟨p.spec, fadeBytes φ pos p, by rw [fadeBytes_eq]; exact (p.fade φ pos).whole⟩

/-- P-1: the fast fade is the reference, for every fade, position and chunk; compiled code runs
the fast one. -/
@[csimp] theorem fade_eq_fadeFast : @fade = @fadeFast := by
  funext φ pos p
  unfold fadeFast
  split
  · next h =>
    rw [← gain_eq_gainFast]
    rcases h with h | h
    · exact fade_of_le h p
    · exact fade_const h pos p
  · exact Pcm.ext rfl (fadeBytes_eq φ pos p).symm

end Pcm

end LeanGtk.Audio
