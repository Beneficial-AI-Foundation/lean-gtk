import LeanGtk.Spec.Correctness.Flatten

/-!
# Proofs of `LeanGtk.Spec.Correctness.Flatten` (G-5)

Each theorem restates a lemma proved next to the code in `Graphics/Flatten.lean` (ported from
safe-pdf `SafePdf/Core/Raster/Fill.lean`).
-/

namespace LeanGtk.Proofs

open LeanGtk LeanGtk.Raster

/-- Restates `Raster.cubic_flatten_err` (from `flatten_err`, `segCount_tol_of_cap`,
`flatten_err_tol`). -/
theorem flatten_within_tol : LeanGtk.Spec.flatten_within_tol :=
  fun cfg p0 p1 p2 p3 hfine k hk t ht0 ht1 =>
    cubic_flatten_err cfg p0 p1 p2 p3 hfine k hk t ht0 ht1

/-- Restates `Raster.flattenPath_size_le` (from `flatten_size_le`). -/
theorem flatten_size_bound : LeanGtk.Spec.flatten_size_bound := flattenPath_size_le

/-- Restates `Raster.segCount_spec`. -/
theorem flatten_seg_count : LeanGtk.Spec.flatten_seg_count := segCount_spec

/-- Restates `Raster.bezAt_near` (from `bezNum_eq`, `roundDivI_err`). -/
theorem flatten_vertex_rounding : LeanGtk.Spec.flatten_vertex_rounding :=
  fun n k p0 p1 p2 p3 hn => bezAt_near n k hn p0 p1 p2 p3

/-- Restates `Raster.quad_elevate_exact`. -/
theorem quad_elevation_exact : LeanGtk.Spec.quad_elevation_exact := quad_elevate_exact

end LeanGtk.Proofs
