import LeanGtk.Spec.Correctness.CoverageSpec

/-!
# Proofs of `LeanGtk.Spec.Correctness.CoverageSpec` (R-7)

Each theorem restates lemmas proved next to the specification in `Graphics/Coverage.lean`.
-/

namespace LeanGtk.Proofs

open LeanGtk LeanGtk.Raster LeanGtk.Raster.Coverage

/-- From `Coverage.area_le`, `Coverage.spec_toNat` and `covByte_eq_roundHalf`. -/
theorem coverage_in_range : LeanGtk.Spec.coverage_in_range := by
  intro es rule clip cfg x y
  have ha := area_le es rule cfg x y
  have hr := covByte_eq_roundHalf _ cfg.one_le_samples _ ha
  have hb := (covByte cfg.samples (area es rule cfg x y)).toNat_lt
  refine ⟨ha, spec_toNat es rule clip cfg x y, ?_, ?_⟩ <;> rw [← hr] <;> omega

/-- Restates `Coverage.spec_rect`. -/
theorem coverage_rect_exact : LeanGtk.Spec.coverage_rect_exact :=
  fun r clip rev rule cfg x y hx hy => spec_rect rule r clip rev hx hy cfg x y

/-- Restates `Coverage.spec_append`. -/
theorem coverage_disjoint_areas_add : LeanGtk.Spec.coverage_disjoint_areas_add :=
  fun es₁ es₂ rule cfg clip x y h => spec_append es₁ es₂ rule cfg clip x y h

/-- Restates `Coverage.spec_translate`. -/
theorem coverage_translate : LeanGtk.Spec.coverage_translate :=
  fun es rule clip cfg dx dy x y => spec_translate es rule clip cfg dx dy x y

end LeanGtk.Proofs
