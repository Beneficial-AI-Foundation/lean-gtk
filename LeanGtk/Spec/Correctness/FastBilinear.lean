import LeanGtk.Graphics.Fast.Bilinear

/-! # Fixed-point image filtering (Plan.md §4.3 R-8, §8.4 P-1) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
The fixed-width two-axis accumulator returns the exact reference channel
for every byte fraction and every set of four byte taps (R-8, P-1). -/
def fast_bilinear_channel : Prop :=
  ∀ fx fy a b c d, (FastBilinear.channel fx fy a b c d).toNat =
    Image.bilinChan fx.toNat fy.toNat a.toNat b.toNat c.toNat d.toNat

/-- PRIMARY SPEC
Fixed-point sampling at every signed subpixel pair gives the reference
premultiplied colour, including clamped taps at all four edges (R-8, P-1). -/
def fast_bilinear_sample : Prop :=
  FastBilinear.sample = Image.sampleBilinear

/-- PRIMARY SPEC
Prepared image draws agree exactly with the display-list sampler for both
filters, including all affine fallbacks and transparent pixels (R-8, P-1). -/
def fast_bilinear_draw : Prop :=
  FastBilinear.sampleImageFast = DisplayList.sampleImage

/-- PRIMARY SPEC
Checked fixed-point scaling gives the same image or size error as fresh
bilinear resampling at any source and destination dimensions (R-8, P-1). -/
def fast_bilinear_scale : Prop :=
  FastBilinear.scaleBilinear = Image.scaleBilinear

end LeanGtk.Spec
