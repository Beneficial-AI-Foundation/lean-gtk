import LeanGtk.Spec.Correctness.MacInputLoop

/-! # Proofs: input methods in the AppKit loop (Plan.md §3.4, §4.6 H-10, §4.10 B-9) -/

namespace LeanGtk.Proofs
open Mac Mac.Loop

/-- Proves `Spec.mac_input_told`. -/
theorem mac_input_told : Spec.mac_input_told := by
  intro σ μ ε ρ τ lim s t
  refine ⟨fun ask resume h => ?_,fun ms resume h opened => (s.plan_quiet t ms resume h opened).2⟩
  obtain ⟨differs,owed,unset,⟨b,shown,rfl⟩,rfl⟩ := s.plan_ime t ask resume h
  refine ⟨differs,owed,unset,fun on => ?_,fun _ => ⟨_,rfl,rfl,rfl⟩,fun m _ _ ops tell now has => ?_⟩
  · unfold Ime.State.ask at on ⊢
    split at on
    next f =>
      split at on
      next same => exact ⟨by simp [same],b,_,shown,f,same⟩
      next => exact absurd rfl on
    next => exact absurd rfl on
  · simp [perform,performWith,now,h,has]

/-- Proves `Spec.mac_input_taken`. -/
theorem mac_input_taken : Spec.mac_input_taken := by
  intro σ μ ε ρ τ lim s t sample ms resume h opened over
  obtain ⟨rest,k⟩ := s.plan_compose t sample ms resume h opened over
  refine ⟨rest,fun record text => (k record text).trans ?_⟩
  cases (s.ime.take lim record).2 <;> rfl

/-- Proves `Spec.mac_input_given`. -/
theorem mac_input_given : Spec.mac_input_given := by
  refine ⟨fun σ μ ε ρ τ lim s t act h => ⟨?_,?_⟩,?_⟩
  · exact (s.plan_moves t act h).imp fun _ g n e => (g n e).2
  · rintro ms resume rfl opened
    exact (s.plan_quiet t ms resume h opened).1
  · intro σ μ ε ρ lim b record e key ready room read action isKey numbered
    rw [Backend.step_key b record e key ready room read action isKey numbered,isKey]

end LeanGtk.Proofs
