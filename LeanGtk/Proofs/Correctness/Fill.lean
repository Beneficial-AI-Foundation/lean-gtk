import LeanGtk.Spec.Correctness.Fill
import LeanGtk.Graphics.FillLemmas

/-!
# Proofs of `LeanGtk.Spec.Correctness.Fill` (R-7, S-6)

Each theorem restates lemmas proved next to the filler in `Graphics/Fill.lean` and
`Graphics/FillLemmas.lean`.
-/

namespace LeanGtk.Proofs

open LeanGtk LeanGtk.Raster

/-- Restates `Raster.fill_eq_spec`. -/
theorem fill_eq_coverage_spec : LeanGtk.Spec.fill_eq_coverage_spec :=
  fun edges rule clip cfg x y => fill_eq_spec edges rule clip cfg x y

/-- From `Raster.fillCounted_fst`, `Raster.fillCounted_steps_le` and `Raster.fill_dims_le`. -/
theorem fill_work_bound : LeanGtk.Spec.fill_work_bound :=
  fun edges rule clip cfg =>
    ⟨fillCounted_fst edges rule clip cfg, fillCounted_steps_le edges rule clip cfg,
      fill_dims_le edges rule clip cfg⟩

end LeanGtk.Proofs
