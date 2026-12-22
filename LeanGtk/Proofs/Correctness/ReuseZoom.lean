import LeanGtk.Spec.Correctness.ReuseZoom

/-! # Exact 3× presentation reuse (Plan.md §4.12 P-1, P-3, §8.4 R-NES-8) -/

namespace LeanGtk.Proofs

/-- Compose the row, previous-front and complete presenter equalities. -/
theorem reuse_zoom : Spec.reuse_zoom :=
  ⟨@Image.Fast.scaleNearestReuse_eq,Presentation.scaleFrom_eq,
    Presentation.surfacePresent_eq_reusePresent⟩

end LeanGtk.Proofs
