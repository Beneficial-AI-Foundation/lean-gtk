import LeanGtk.Spec.Correctness.WinAppearance

/-! # The user's settings on Windows (Plan.md §4.9 X-7, §4.10 B-9) -/

namespace LeanGtk.Proofs
open Win.Loop

private theorem percent_scale (n : Nat) (lo : 100 ≤ n) (hi : n ≤ 225) :
    1 ≤ (n : Rat) / 100 ∧ (n : Rat) / 100 ≤ 9 / 4 := by
  have a : (100 : Rat) ≤ n := by exact_mod_cast lo
  have b : (n : Rat) ≤ 225 := by exact_mod_cast hi
  constructor <;> grind

/-- The decoder accepts only such reports, and reads them so. -/
theorem win_appearance_exact : Spec.win_appearance_exact := by
  intro b a h
  obtain ⟨size, r, rest, p, small, only, e⟩ := Win.Appearance.notice_ok b a h
  subst e
  have s := percent_scale (Win.Appearance.percent r.lines) (by simp only [Win.Appearance.percent]; omega)
    (by simp only [Win.Appearance.percent]; omega)
  refine ⟨size, r, rest, p, small, only, rfl, rfl, ?_, s.1, s.2, fun lo hi => ?_⟩
  · exact (apply_ite (r.code.toNat.testBit ·) _ _ _).symm
  · have k : Win.Appearance.percent r.lines = r.lines.toNat := by
      simp only [Win.Appearance.percent]; omega
    simp only [Win.Appearance.read, k]

/-- The question comes before every wait. -/
theorem win_appearance_first : Spec.win_appearance_first :=
  fun _ _ _ _ _ _ s t h f k => s.plan_look t h f k

end LeanGtk.Proofs
