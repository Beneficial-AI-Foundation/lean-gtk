import LeanGtk.Spec.Correctness.RowReuse

/-! # Certified scanline reuse (Plan.md §4.3 R-8, §8.4 P-1, P-3, R-NES-8) -/

namespace LeanGtk.Proofs

/-- The prior expansion has the same channel bytes as three fresh copies. -/
theorem row_reuse : Spec.row_reuse := fun _ => Image.Fast.reuseRow_eq

end LeanGtk.Proofs
