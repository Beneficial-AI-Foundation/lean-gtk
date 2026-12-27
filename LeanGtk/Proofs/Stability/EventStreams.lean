import LeanGtk.Spec.Stability.EventStreams

/-! # Input repair correctness (Plan.md §4.6 H-3) -/

namespace LeanGtk.Proofs

open Validator

/-- Every channel flips on every delivered transition of that channel (H-3). -/
theorem event_alternation : Spec.event_alternation := by
  intro lim s raw h
  have v := run_valid lim s raw
  exact ⟨v.unique h, v.alternates h⟩

/-- Recover the prefix that witnesses each delivered event's precondition (H-3). -/
theorem event_validation : Spec.event_validation := by
  intro lim s raw
  have v := run_valid lim s raw
  refine ⟨v, ?_⟩
  intro pre e post he
  rw [he] at v
  obtain ⟨u,hp,hr,ha,_⟩ := v.before pre e post
  refine ⟨u,hp,hr,ha,?_⟩
  intro pos mods stamp hm
  rw [hm] at ha
  exact ha

/-- All outstanding transitions close before forwarding the barrier (H-3). -/
theorem event_reset : Spec.event_reset := by
  intro lim s e h
  rw [step_reset lim s e h]
  exact ⟨by simp only [repairs,List.append_assoc],rfl,rfl,rfl⟩

end LeanGtk.Proofs
