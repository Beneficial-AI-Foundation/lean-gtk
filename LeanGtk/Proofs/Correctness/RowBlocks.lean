import LeanGtk.Spec.Correctness.RowBlocks

/-! # Certified scanline replacement (Plan.md §4.3 R-8, §8.4 P-1, P-3) -/

namespace LeanGtk.Proofs

/-- Each completed three-row block agrees with the fresh image. -/
theorem rowBlocks_scale : Spec.rowBlocks_scale :=
  @Image.Fast.scaleNearestBlocks_eq

/-- Both update paths reproduce the same checked reference result. -/
theorem rowBlocks_reuse : Spec.rowBlocks_reuse :=
  Image.Fast.scaleNearestReuse_eq_blocks

end LeanGtk.Proofs
