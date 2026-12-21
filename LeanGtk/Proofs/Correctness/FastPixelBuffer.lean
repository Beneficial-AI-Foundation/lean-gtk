import LeanGtk.Spec.Correctness.FastPixelBuffer

/-! # Pixel conversion equivalence (Plan.md §4 P-1, §8.4, R-NES-1) -/

namespace LeanGtk.Proofs

/-- The per-buffer equality holds at every choice of limits. -/
theorem fast_pixel_buffer : Spec.fast_pixel_buffer :=
  funext fun buffer => funext (PixelBuffer.Fast.decode_eq buffer)

end LeanGtk.Proofs
