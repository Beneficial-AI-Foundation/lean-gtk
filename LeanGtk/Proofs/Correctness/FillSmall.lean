import LeanGtk.Spec.Correctness.FillSmall

/-! # Correctness of the small-array filler (Plan.md §4.3 R-7, §8.4 P-1) -/

namespace LeanGtk.Proofs
open Raster

/-- Both sorts are stable, so they agree. -/
theorem small_sort : Spec.small_sort := fun _ => SmallSort.sortBy_eq

/-- Crossings use the position as key, edges their top. -/
theorem small_sort_filler : Spec.small_sort_filler :=
  ⟨SmallSort.crossings_eq, SmallSort.sortEdges_eq⟩

/-- Every row leaves the accumulator cleared for the next one. -/
theorem dense_rows : Spec.dense_rows := Dense.coverage_eq

/-- Copied runs equal pushed runs. -/
theorem sparse_rows : Spec.sparse_rows := Sparse.sparseCoverage_eq

end LeanGtk.Proofs
