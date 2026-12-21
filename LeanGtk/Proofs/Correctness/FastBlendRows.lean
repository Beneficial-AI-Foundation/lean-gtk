import LeanGtk.Spec.Correctness.FastBlendRows

/-! # In-place row refinement (Plan.md §4.3 R-6, §4.12 P-1, §8.4) -/

namespace LeanGtk.Proofs

/-- The proved byte-offset loop refines the two surface folds for every clip. -/
theorem fast_blend_rows : Spec.fast_blend_rows :=
  funext fun s => funext fun clip => funext (Blend.rows_eq s clip)

end LeanGtk.Proofs
