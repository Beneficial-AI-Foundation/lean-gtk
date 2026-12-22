import LeanGtk.Spec.Security.Grants

/-! # File chooser grants (Plan.md §4.11 C-3) -/

namespace LeanGtk.Proofs
open FileChooser

/-- Navigation, listing responses and cancellation never finish with a grant. -/
theorem chooser_grant : Spec.chooser_grant := by
  constructor
  · intro s i g
    cases g with
    | mk path dialog =>
      by_cases h : i = .user s.ticket (.confirm s.name)
      · subst i
        cases hc : s.candidate <;> simp [step,hc,eq_comm]
      · simp [step,h]
        split <;> simp
  · rintro ⟨ticket⟩
    exact ⟨ticket,rfl⟩

/-- Inspect the successful listing and the mode-specific candidate checks. -/
theorem chooser_path : Spec.chooser_path := by
  intro s i g h
  obtain ⟨_,hc,hd⟩ := (chooser_grant.1 s i g).mp h
  rw [hd]
  exact FileChooser.State.candidate_path s g.path hc

end LeanGtk.Proofs
