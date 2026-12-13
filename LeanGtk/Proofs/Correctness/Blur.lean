import LeanGtk.Spec.Correctness.Blur

/-!
# Proofs of `LeanGtk.Spec.Correctness.Blur` (R-11)

Each theorem restates lemmas proved next to the code in `Graphics/Blur.lean`.
-/

namespace LeanGtk.Proofs

open LeanGtk LeanGtk.Blur

/-- From `Blur.blur_eq`, `Blur.hRef_get_toNat`, `Blur.vRef_get_toNat` and
`Blur.mean_eq_roundHalf`. -/
theorem blur_eq_three_box_filters : LeanGtk.Spec.blur_eq_three_box_filters := by
  refine ⟨fun r₁ r₂ r₃ m => blur_eq r₁ r₂ r₃ m, fun _ _ => rfl, fun r m x y => ⟨?_, ?_⟩⟩
  · rw [hRef_get_toNat, mean_eq_roundHalf]
  · rw [vRef_get_toNat, mean_eq_roundHalf]

/-- From `Blur.windowSum_le`, `Blur.mean_le_255` and `Blur.mean_eq_roundHalf`. -/
theorem blur_values_in_range : LeanGtk.Spec.blur_values_in_range := by
  intro r m x y
  have h1 := windowSum_le (get_toNat_le m · y) x r
  have h2 := windowSum_le (get_toNat_le m x ·) y r
  have h3 := mean_le_255 (get_toNat_le m · y) x r
  have h4 := mean_le_255 (get_toNat_le m x ·) y r
  have e1 := mean_eq_roundHalf r (hSum r m x y)
  have e2 := mean_eq_roundHalf r (vSum r m x y)
  unfold hSum at e1 ⊢
  unfold vSum at e2 ⊢
  rw [← e1, ← e2]
  omega

/-- From `Blur.blur_bounds`, `Blur.blur_get_outside` and `Blur.blurR_get_outside`. -/
theorem blur_zero_outside_grown_bounds : LeanGtk.Spec.blur_zero_outside_grown_bounds :=
  ⟨fun r₁ r₂ r₃ m => ⟨blur_bounds r₁ r₂ r₃ m, blur_get_outside r₁ r₂ r₃ m⟩,
    blurR_get_outside⟩

end LeanGtk.Proofs
