import LeanGtk.Spec.Correctness.BlitOpacity

/-! # Integer blit alpha checks (Plan.md §4.3 R-8, §8.4 P-1, R-NES-8) -/

namespace LeanGtk.Proofs

/-- Proven cursor steps visit the reference alpha positions in reverse order. -/
theorem blit_opacity : Spec.blit_opacity :=
  Presentation.BlitOpacity.scan_eq_scanFast

end LeanGtk.Proofs
