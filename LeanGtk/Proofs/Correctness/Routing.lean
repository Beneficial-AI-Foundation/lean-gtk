import LeanGtk.Spec.Correctness.Routing

/-! # Validation, activation and ownership across presentation (Plan.md §4.6, §4.7, §4.11) -/

namespace LeanGtk.Proofs

/-- Reverse accumulation and subscription observation preserve the validated fold. -/
theorem routing_order : Spec.routing_order := by
  intro μ α lim cfg s now raw out
  exact ⟨Route.batch_eq cfg s now raw, rfl, Route.batch_state cfg s now raw⟩

/-- Installation advances the session, and closure releases transient state. -/
theorem routing_present : Spec.routing_present := by
  intro μ α lim cfg s now root fresh out ended session ctx
  exact ⟨rfl,rfl,Route.present_focus cfg s now root,Route.present_lost cfg s now root,
    rfl,rfl,rfl,rfl,rfl⟩

/-- An authorized live press keeps its owner between presentations. -/
theorem routing_grab : Spec.routing_grab := by
  intro μ α lim cfg s now root fresh session ctx
  exact ⟨Route.allowed_press cfg ctx s, Route.present_keeps cfg s now root⟩

end LeanGtk.Proofs
