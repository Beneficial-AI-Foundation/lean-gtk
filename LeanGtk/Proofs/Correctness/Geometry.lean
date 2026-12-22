import LeanGtk.Spec.Correctness.Geometry

/-!
# Proofs of `LeanGtk.Spec.Correctness.Geometry` (G-1)

Each theorem restates a lemma proved next to the code in `Core/Geom.lean` and
`Core/Region.lean`.
-/

namespace LeanGtk.Proofs

open LeanGtk

/-- Restates `GRect.contains_inter`. -/
theorem rect_inter_contains : LeanGtk.Spec.rect_inter_contains :=
  fun a b p => GRect.contains_inter a b p

/-- Restates `GRect.inter_comm`. -/
theorem rect_inter_comm : LeanGtk.Spec.rect_inter_comm :=
  fun a b => GRect.inter_comm a b

/-- Restates `GRect.inter_assoc`. -/
theorem rect_inter_assoc : LeanGtk.Spec.rect_inter_assoc :=
  fun a b c => GRect.inter_assoc a b c

/-- Restates `GRect.inter_self` and `GRect.inter_self_of_isNormal`. -/
theorem rect_inter_idempotent : LeanGtk.Spec.rect_inter_idempotent :=
  fun a => ⟨GRect.inter_self a, GRect.inter_self_of_isNormal⟩

/-- Restates `GRect.subset_hull_left` and `GRect.subset_hull_right`. -/
theorem rect_subset_union : LeanGtk.Spec.rect_subset_union :=
  fun a b => ⟨GRect.subset_hull_left a b, GRect.subset_hull_right a b⟩

/-- Restates `GRect.hull_subset`. -/
theorem rect_union_least : LeanGtk.Spec.rect_union_least :=
  fun _ _ _ ha hb => GRect.hull_subset ha hb

/-- Restates `GRect.normalize_of_isEmpty` and `GRect.contains_normalize`. -/
theorem rect_empty_normal_form : LeanGtk.Spec.rect_empty_normal_form :=
  fun a => ⟨GRect.normalize_of_isEmpty, GRect.contains_normalize a⟩

/-- Restates `GRect.inter_isNormal`, `GRect.hull_isNormal` and `GRect.normalize_isNormal`. -/
theorem rect_ops_normal : LeanGtk.Spec.rect_ops_normal :=
  fun a b => ⟨GRect.inter_isNormal a b, GRect.hull_isNormal a b, GRect.normalize_isNormal a⟩

/-- Restates `GRect.eq_of_contains_iff`. -/
theorem rect_normal_unique : LeanGtk.Spec.rect_normal_unique :=
  fun _ _ ha hb h => GRect.eq_of_contains_iff ha hb h

/-- Restates `GRegion.contains_union`. -/
theorem region_union_contains : LeanGtk.Spec.region_union_contains :=
  fun r s p => GRegion.contains_union r s p

/-- Restates `GRegion.contains_inter`. -/
theorem region_inter_contains : LeanGtk.Spec.region_inter_contains :=
  fun r s p => GRegion.contains_inter r s p

/-- Restates `GRegion.contains_diff`. -/
theorem region_diff_contains : LeanGtk.Spec.region_diff_contains :=
  fun r s p => GRegion.contains_diff r s p

end LeanGtk.Proofs
