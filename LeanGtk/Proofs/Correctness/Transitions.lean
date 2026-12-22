import LeanGtk.Spec.Correctness.Transitions

/-! # Detached removal visuals (Plan.md §4.8 A-8) -/

namespace LeanGtk.Proofs
open Transitions

/-- Only incoming live samples participate in the presented layout. -/
theorem transition_isolation : Spec.transition_isolation := by
  intro μ lim s src time reduce
  refine ⟨s.live_id src time reduce, ?_, ?_, ?_⟩ <;>
    intros <;> rw [s.live_without_ghosts src time reduce]

/-- Both memory retention and compositing stop at the absolute deadline. -/
theorem transition_deadline : Spec.transition_deadline := by
  intro μ lim s src time reduce g viewport
  exact ⟨s.mem_advance time reduce g, fun h =>
    ⟨g.expired time src.scale h,s.paint_expired src time viewport reduce g h⟩⟩

/-- Successful commits pass the combined admission check or clear all work. -/
theorem transition_commit : Spec.transition_commit := by
  intro μ lim old current prior time request
  exact ⟨update_reduced old current prior time request,update_bound old current prior time request⟩

end LeanGtk.Proofs
