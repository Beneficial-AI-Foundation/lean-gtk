import LeanGtk.Spec.Correctness.FastBilinear

/-! # Fixed-point bilinear correctness (Plan.md §4.3 R-8, §8.4 P-1) -/

namespace LeanGtk.Proofs

/-- Each interpolation stage and final rounding fits in a word. -/
theorem fast_bilinear_channel : Spec.fast_bilinear_channel := FastBilinear.channel_eq

/-- The source taps match and their fractions fit in bytes. -/
theorem fast_bilinear_sample : Spec.fast_bilinear_sample := FastBilinear.sample_eq

/-- Exact centres and subpixel conversion preserve every display sample. -/
theorem fast_bilinear_draw : Spec.fast_bilinear_draw := FastBilinear.sampleImageFast_eq

/-- Checked source coordinates and exact byte interpolation preserve the output. -/
theorem fast_bilinear_scale : Spec.fast_bilinear_scale := FastBilinear.scaleBilinear_eq

end LeanGtk.Proofs
