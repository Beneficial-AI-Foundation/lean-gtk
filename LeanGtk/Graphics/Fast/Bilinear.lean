import LeanGtk.Core.FastInt
import LeanGtk.Graphics.Fast.Nearest

/-! # Prepared bilinear sampling (Plan.md §4.3 R-8, §8.4 P-1)

Reuse the exact device-centre axes for nearest and bilinear draws. Test
the image bounds before rounding to subpixels. The four clamped taps use
eight fractional bits per axis, a UInt32 accumulator and one final rounding.
This candidate is opt-in pending paired measurements.
-/

namespace LeanGtk.FastBilinear
open DisplayList FastNearest Image Raster

/-- One interpolation stage leaving its factor of 256 in the accumulator. -/
@[inline] def lerp (a b : UInt32) (f : UInt8) : UInt32 :=
  a * (256 - f.toUInt32) + b * f.toUInt32

private theorem lerp_eq (a b : UInt32) (f : UInt8)
    (ha : a.toNat ≤ 65280) (hb : b.toNat ≤ 65280) :
    (lerp a b f).toNat = lerpW a.toNat b.toNat f.toNat := by
  have hf := f.toNat_lt
  have bound := (lerpW_bounds (lo := 0) (hi := 65280) (f := f.toNat)
    (by omega) ⟨Nat.zero_le _, ha⟩ ⟨Nat.zero_le _, hb⟩).2
  unfold lerpW at bound ⊢
  simp only [lerp, UInt32.toNat_add, UInt32.toNat_mul]
  rw [UInt32.toNat_sub_of_le _ _ (by simp [UInt32.le_iff_toNat_le]; omega)]
  simp only [UInt8.toNat_toUInt32, UInt32.reduceToNat]
  omega

/-- Two-stage fixed-point channel with a single half-up rounding. -/
def channel (fx fy a b c d : UInt8) : UInt8 :=
  let top := lerp a.toUInt32 b.toUInt32 fx
  let bottom := lerp c.toUInt32 d.toUInt32 fx
  ((lerp top bottom fy + 32768) >>> (16 : UInt32)).toUInt8

private theorem row (a b f : UInt8) :
    (lerp a.toUInt32 b.toUInt32 f).toNat = lerpW a.toNat b.toNat f.toNat ∧
    (lerp a.toUInt32 b.toUInt32 f).toNat ≤ 65280 := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have hf := f.toNat_lt
  rw [lerp_eq _ _ _ (by rw [UInt8.toNat_toUInt32]; omega)
    (by rw [UInt8.toNat_toUInt32]; omega), UInt8.toNat_toUInt32, UInt8.toNat_toUInt32]
  exact ⟨rfl, (lerpW_bounds (lo := 0) (hi := 255) (by omega)
    ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, by omega⟩).2⟩

/-- At most 65280 per row and 16711680 before rounding. Neither the
products, the accumulator, the rounding addition nor the byte cast wraps. -/
theorem channel_eq (fx fy a b c d : UInt8) :
    (channel fx fy a b c d).toNat =
      bilinChan fx.toNat fy.toNat a.toNat b.toNat c.toNat d.toNat := by
  obtain ⟨ht,htop⟩ := row a b fx
  obtain ⟨hb,hbot⟩ := row c d fx
  have hf := fy.toNat_lt
  have bound := (lerpW_bounds (lo := 0) (hi := 65280) (f := fy.toNat)
    (by omega) ⟨Nat.zero_le _, htop⟩ ⟨Nat.zero_le _, hbot⟩).2
  rw [ht,hb] at bound
  simp only [channel, UInt32.toNat_toUInt8, UInt32.toNat_shiftRight,
    UInt32.toNat_add, UInt32.reduceToNat, Nat.shiftRight_eq_div_pow, Nat.reduceMod,
    Nat.reducePow, lerp_eq _ _ fy htop hbot, ht, hb, bilinChan]
  omega

private theorem channel_mono {x y a b c d r s t u : UInt8}
    (ha : a.toNat ≤ r.toNat) (hb : b.toNat ≤ s.toNat)
    (hc : c.toNat ≤ t.toNat) (hd : d.toNat ≤ u.toNat) :
    (channel x y a b c d).toNat ≤ (channel x y r s t u).toNat := by
  rw [channel_eq, channel_eq]
  exact bilinChan_mono ha hb hc hd

/-- Interpolate premultiplied RGBA with the same weights for alpha and colour. -/
def blend (x y : UInt8) (a b c d : Rgba) : Rgba :=
  ⟨channel x y a.r b.r c.r d.r,
   channel x y a.g b.g c.g d.g,
   channel x y a.b b.b c.b d.b,
   channel x y a.a b.a c.a d.a,
   channel_mono a.r_le b.r_le c.r_le d.r_le,
   channel_mono a.g_le b.g_le c.g_le d.g_le,
   channel_mono a.b_le b.b_le c.b_le d.b_le⟩

/-- All subpixel fractions fit bytes, so the reference clamp is inactive. -/
theorem blend_eq (x y : UInt8) (a b c d : Rgba) :
    blend x y a b c d = bilerp x.toNat y.toNat a b c d := by
  have byte (r s t u : UInt8) : channel x y r s t u =
      UInt8.ofNat (bilinChan x.toNat y.toNat r.toNat s.toNat t.toNat u.toNat) := by
    rw [← channel_eq, UInt8.ofNat_toNat]
  have hx : x.toNat ≤ 256 := Nat.le_of_lt x.toNat_lt
  have hy : y.toNat ≤ 256 := Nat.le_of_lt y.toNat_lt
  apply Rgba.ext <;>
    simp only [blend, byte, bilerp, bilerpChan, Nat.min_eq_left hx, Nat.min_eq_left hy] <;> rfl

/-- Bilinear lookup at signed subpixel coordinates with reference edge clamping. -/
def sample (img : Image) (u v : Int) : Rgba :=
  let (a,b,c,d) := taps img u v
  blend (frac u).toUInt8 (frac v).toUInt8 a b c d

/-- Pointwise identity before applying any display transform. -/
theorem sample_eq : sample = sampleBilinear := by
  funext img u v
  have exactFrac (i : Int) : (frac i).toUInt8.toNat = frac i :=
    toNat_ofNat_le (Nat.le_of_lt_succ (frac_lt i))
  unfold sample sampleBilinear
  cases taps img u v with
  | mk a rest =>
    obtain ⟨b,c,d⟩ := rest
    simp only [blend_eq, exactFrac]

/-- Round the unreduced axis fraction directly, without constructing a Rat. -/
def subpixel (a : Axis) (i : Int) : Int :=
  roundDivI (a.numerator i * subUnit) a.divisor

/-- Integer subpixel conversion includes exact half ties and negative values. -/
theorem subpixel_eq (a : Axis) (i : Int) : subpixel a i = toSub (a.value i) := by
  have h := roundDivI_near (a.numerator i * subUnit) a.divisor a.positive
  have e : ((a.numerator i * subUnit : Int) : Rat) / a.divisor =
      a.value i * (subpxPerPx : Rat) := by
    simp only [Axis.value, Rat.intCast_mul, subUnit, subpxPerPx]
    grind
  rw [e] at h
  rw [toSub_eq_roundHalf]
  symm
  rw [roundHalf_eq_iff]
  unfold subpixel
  constructor <;> grind

/-- Reuse a grid from FastNearest.prepare? across a draw of either filter.
Keep the exact floor test separate from subpixel rounding at the boundary. -/
def sampleGrid (g : Grid) (p : Px) (img : Image) : ImageFilter → Rgba
  | .nearest => g.sample p img
  | .bilinear =>
    if img.bounds.contains ⟨g.x.index p.1, g.y.index p.2⟩ then
      sample img (subpixel g.x p.1) (subpixel g.y p.2)
    else .transparent

/-- The prepared sampler preserves the reference's half-open image domain. -/
theorem sampleGrid_eq {t : Aff} {g : Grid} (found : prepare? t = some g)
    (p : Px) (img : Image) (filter : ImageFilter) :
    sampleGrid g p img filter = sampleImage t p img filter := by
  cases filter with
  | nearest => exact FastNearest.sample_eq found p img
  | bilinear =>
    simp only [sampleGrid, sampleImage, ← point_eq found p, Axis.index_eq, subpixel_eq, sample_eq]

/-- Single-pixel dispatch. Unsupported transforms retain full affine sampling. -/
def sampleImageFast (t : Aff) (p : Px) (img : Image) (filter : ImageFilter) : Rgba :=
  match prepare? t with
  | some g => sampleGrid g p img filter
  | none => sampleImage t p img filter

/-- Dispatch is extensionally equal to the reference for both filters. -/
theorem sampleImageFast_eq : sampleImageFast = sampleImage := by
  funext t p img filter
  cases found : prepare? t with
  | some g => simpa only [sampleImageFast, found] using sampleGrid_eq found p img filter
  | none => simp only [sampleImageFast, found]

/-- The standalone image scaler floors the source position in subpixels.
Use checked UInt64 coordinates here and preserve the image size policy. -/
def scaleBilinear (lim : Limits) (img : Image) (tw th : Nat) : Result Image :=
  generate lim tw th fun x y =>
    sample img (FastInt.sample lim x img.w tw) (FastInt.sample lim y img.h th)

/-- Equality includes the size-limit errors and the unbounded arithmetic fallback. -/
theorem scaleBilinear_eq : scaleBilinear = Image.scaleBilinear := by
  funext lim img tw th
  simp only [scaleBilinear, Image.scaleBilinear, FastInt.sample_eq, FastInt.sampleRef, sample_eq]

end LeanGtk.FastBilinear
