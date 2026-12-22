import LeanGtk.Spec.Correctness.FastBoundaries

/-! # Simple hard-line scan correctness (Plan.md §4.4 T-4, §8.4 P-1) -/

namespace LeanGtk.Proofs

/-- A complete simple scan reproduces the delayed decisions. A miss uses
the original algorithm on the entire input. -/
theorem fast_boundaries : Spec.fast_boundaries :=
  Unicode.LineBreak.boundaries_eq_fast

end LeanGtk.Proofs
