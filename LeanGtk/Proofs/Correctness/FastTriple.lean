import LeanGtk.Spec.Correctness.FastTriple

/-! # Unrolled horizontal zoom (Plan.md §4.3 R-8, §8.4 P-1, R-NES-8) -/

namespace LeanGtk.Proofs

/-- Replacing the inner row loop preserves the entire reference result. -/
theorem fast_image_triple : LeanGtk.Spec.fast_image_triple :=
  ⟨Image.Fast.scaleNearest_eq_triple,
   Image.Fast.scaleNearest_eq_triple.symm.trans Image.Fast.scaleNearest_eq⟩

end LeanGtk.Proofs
