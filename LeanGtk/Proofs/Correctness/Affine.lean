import LeanGtk.Spec.Correctness.Affine

/-!
# Proofs of `LeanGtk.Spec.Correctness.Affine` (G-2)

Each theorem restates a lemma proved next to the code in `Core/Affine.lean` (ported from
safe-pdf `SafePdf/Core/Raster/Geom.lean`).
-/

namespace LeanGtk.Proofs

open LeanGtk

/-- Restates `Aff.apply_mul`. -/
theorem aff_apply_comp : LeanGtk.Spec.aff_apply_comp := Aff.apply_mul

/-- Restates `Aff.mul_assoc`. -/
theorem aff_comp_assoc : LeanGtk.Spec.aff_comp_assoc := Aff.mul_assoc

/-- Restates `Aff.id_mul`. -/
theorem aff_id_comp : LeanGtk.Spec.aff_id_comp := Aff.id_mul

/-- Restates `Aff.mul_id`. -/
theorem aff_comp_id : LeanGtk.Spec.aff_comp_id := Aff.mul_id

/-- Restates `Aff.inv_apply_apply`. -/
theorem aff_inv_apply_apply : LeanGtk.Spec.aff_inv_apply_apply :=
  fun t p h => Aff.inv_apply_apply t h p

/-- Restates `Aff.apply_inv_apply`. -/
theorem aff_apply_inv_apply : LeanGtk.Spec.aff_apply_inv_apply :=
  fun t q h => Aff.apply_inv_apply t h q

end LeanGtk.Proofs
