import LeanGtk.Spec.Correctness.FastBlit

/-! # Proof of full-frame blit dispatch (Plan.md §4.3 R-8, §8.4 P-1, R-NES-8) -/

namespace LeanGtk.Proofs

/-- Both raster choices certify the same fresh surface and transfer bytes. -/
theorem fast_blit_present : LeanGtk.Spec.fast_blit_present :=
  Presentation.present_eq_fastPresent

end LeanGtk.Proofs
