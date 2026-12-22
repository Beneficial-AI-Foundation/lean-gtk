import LeanGtk.Spec.Correctness.IncrementalShape

/-! # Shaping checkpoint coherence (Plan.md §4.12 P-3, §8.4) -/

namespace LeanGtk.Proofs

/-- Compose the two right-to-left scans, retaining the exact error order. -/
theorem incremental_shape_get : Spec.incremental_shape_get :=
  fun fonts old size text => TextReshape.get_eq fonts old size text

end LeanGtk.Proofs
