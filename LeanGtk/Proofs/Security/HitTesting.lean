import LeanGtk.Spec.Security.HitTesting

/-! # Pointer routing starts inside every applicable clip (Plan.md §4.6 H-1) -/

namespace LeanGtk.Proofs

/-- The target and its entire route are available for the event at this point. -/
theorem hit_geometry : Spec.hit_geometry := by
  intro μ lim t p accept n h
  have eligible := ((HitTarget.hit_iff t p accept n).mp h).1
  obtain ⟨inside, nonempty⟩ := n.visible accept p eligible
  obtain ⟨allowed, frame, self, ancestors⟩ := eligible
  refine ⟨HitTarget.route t p accept n h, allowed, frame, inside, nonempty, ?_⟩
  intro a ha
  rcases List.mem_cons.mp ha with rfl | ha
  · exact self
  · exact ancestors a ha

/-- Reverse traversal finds the last possible recipient in document paint order. -/
theorem hit_topmost : Spec.hit_topmost :=
  fun _ _ t p accept => ⟨HitTarget.hit_iff t p accept, HitTarget.miss_iff t p accept⟩

end LeanGtk.Proofs
