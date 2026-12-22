import LeanGtk.Spec.Correctness.Springs

/-! # Spring proofs for the integer integrator (Plan.md §4.8 A-2 and A-3) -/

namespace LeanGtk.Proofs

open Anim

/-- Both caps constrain every scheduled deadline. The deadline branch snaps exactly. -/
theorem spring_deadline : Spec.spring_deadline := by
  intro lim c now initial target
  let s := Spring.start lim c now initial target
  have h := Spring.duration_bounds lim c
  exact ⟨rfl, Nat.add_le_add_left h.1 now, Nat.add_le_add_left h.2 now,
    s.sample_initial, s.sample_end⟩

/-- Exact state transfer and the immediate-snap boundary rule. -/
theorem spring_retarget : Spec.spring_retarget :=
  fun s lim c time target => ⟨rfl, s.sample_retarget lim c time target⟩

/-- A valid moving spring cannot accidentally take the instant branch. -/
theorem spring_continuity : Spec.spring_continuity := by
  intro s lim c time target hr hd hs ha
  rw [Spring.sample_retarget, ite_eq_right (Nat.ne_of_gt (c.duration_pos lim hr hd hs ha))]

/-- Work and step composition for the integrator used by sampling. -/
theorem spring_steps : Spec.spring_steps := ⟨Spring.steps_bound, Spring.Weights.integrate_add⟩

end LeanGtk.Proofs
