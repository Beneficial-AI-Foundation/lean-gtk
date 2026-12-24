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

/-- From `Raster.segCount_capped`, `Raster.flatten_err_large` and `Raster.cubic_flatten_dev`. -/
theorem flatten_within_cap : LeanGtk.Spec.flatten_within_cap := by
  intro cfg p0 p1 p2 p3 M cap large
  have capped : segCount cap M cfg.tol = cap := segCount_capped _ _ _ cfg.one_le_segCap large
  refine ⟨capped,flatten_err_large _ _ _ cfg.one_le_segCap large,fun k hk t ht0 ht1 => ?_⟩
  have h := cubic_flatten_dev cfg p0 p1 p2 p3 k
  dsimp only at h
  rw [show segCount cfg.segCap (flatness p0 p1 p2 p3) cfg.tol = cfg.segCap from capped] at h
  exact h hk t ht0 ht1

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
