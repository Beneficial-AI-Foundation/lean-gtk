import LeanGtk.Spec.Correctness.Numbers

/-!
# Proofs of `LeanGtk.Spec.Correctness.Numbers` (G-3, G-4)

Each theorem restates a lemma proved next to the code in `Core/Len.lean` and
`Core/Scale.lean`.
-/

namespace LeanGtk.Proofs

open LeanGtk

/-- Restates `snap_mono`. -/
theorem snap_monotone : LeanGtk.Spec.snap_monotone :=
  fun _ _ h => snap_mono h

/-- Restates `snap_add_int`. -/
theorem snap_shift_whole_pixels : LeanGtk.Spec.snap_shift_whole_pixels :=
  snap_add_int

/-- Restates `snap_adjacent_cover`. -/
theorem snap_adjacent_no_gap : LeanGtk.Spec.snap_adjacent_no_gap :=
  fun _ _ _ hab hbc p => snap_adjacent_cover hab hbc p

/-- Restates `snap_adjacent_disjoint`. -/
theorem snap_adjacent_no_overlap : LeanGtk.Spec.snap_adjacent_no_overlap :=
  snap_adjacent_disjoint

/-- Restates `Scale.edge_mono`. -/
theorem len_edge_monotone : LeanGtk.Spec.len_edge_monotone :=
  fun s _ _ h => s.edge_mono h

/-- Restates `Len.toRat_add`. -/
theorem len_add_exact : LeanGtk.Spec.len_add_exact := Len.toRat_add

/-- Restates `Len.toRat_sub`. -/
theorem len_sub_exact : LeanGtk.Spec.len_sub_exact := Len.toRat_sub

/-- Restates `Len.toRat_neg`. -/
theorem len_neg_exact : LeanGtk.Spec.len_neg_exact := Len.toRat_neg

/-- Restates `Len.toRat_smul`. -/
theorem len_mul_int_exact : LeanGtk.Spec.len_mul_int_exact := Len.toRat_smul

/-- Restates `Len.le_iff_toRat_le`. -/
theorem len_order_exact : LeanGtk.Spec.len_order_exact := Len.le_iff_toRat_le

/-- Restates `Len.ofRat_toRat`. -/
theorem len_round_trip : LeanGtk.Spec.len_round_trip := Len.ofRat_toRat

/-- Restates `Len.ofRat_error`. -/
theorem len_rounding_error_le_half_unit : LeanGtk.Spec.len_rounding_error_le_half_unit :=
  Len.ofRat_error

/-- Restates `Scale.toSubpx_error`. -/
theorem device_conversion_error_le_half_subpixel :
    LeanGtk.Spec.device_conversion_error_le_half_subpixel :=
  Scale.toSubpx_error

/-- Restates `Scale.toSubpx_mono`. -/
theorem device_conversion_monotone : LeanGtk.Spec.device_conversion_monotone :=
  fun s _ _ h => s.toSubpx_mono h

end LeanGtk.Proofs
