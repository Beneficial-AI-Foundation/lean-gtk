import LeanGtk.Spec.Correctness.SpansRow

/-! # Refinement of the closure-free rows (Plan.md §4.3 R-6, R-7, R-8, §4.12 P-1, §8.4) -/

namespace LeanGtk.Proofs

/-- The masked colour rows refine the reference fold. -/
theorem solid_rows : Spec.solid_rows := SolidRow.rows_eq

/-- The image rows refine the reference fold. -/
theorem image_rows : Spec.image_rows := ImageRow.rows_eq

/-- The identity grid is the untransformed image. -/
theorem plain_image_rows : Spec.plain_image_rows := ImageRow.plain_eq

end LeanGtk.Proofs
