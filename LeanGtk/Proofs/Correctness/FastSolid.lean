import LeanGtk.Spec.Correctness.FastSolid

/-! # Bulk constant colour correctness (Plan.md §4.3 R-1, §8.4 P-1) -/

namespace LeanGtk.Proofs

/-- Every append preserves the period of the RGBA seed. -/
theorem fast_solid_row : Spec.fast_solid_row := FastSolid.row_spec

/-- Row replication has identical dimensions and raw channels. -/
theorem fast_solid_image : Spec.fast_solid_image := FastSolid.image_eq

/-- Each bulk copy selects exactly the pixels of the reference row. -/
theorem fast_solid_fill : Spec.fast_solid_fill := FastSolid.fillRect_eq

end LeanGtk.Proofs
