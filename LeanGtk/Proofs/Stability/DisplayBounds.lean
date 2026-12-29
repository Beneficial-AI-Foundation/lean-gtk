import LeanGtk.Spec.Stability.DisplayBounds

/-! # What waits for the X11 display (Plan.md §4.1 S-7, review/PLAN.md §7b) -/

namespace LeanGtk.Proofs
open X11 X11.Multi

/-- No session exists at the start, so every session of the run comes from a setup reply. -/
theorem display_changes_bounded : Spec.display_changes_bounded := by
  intro σ μ ε ρ lim s t reports opened run
  refine ⟨(Staging.run_within opened run).1,fun live wire present => ?_⟩
  have start : RandR.Link.Consistent s := by
    intro _ w found
    rw [(Staging.blank opened).2] at found
    contradiction
  exact (RandR.Link.turns_consistent start run live wire present).1.queues

/-- The application has a turn only when no change waits. -/
theorem display_changes_ordered : Spec.display_changes_ordered := by
  intro σ μ ε ρ lim b r ok
  exact (Staging.iteration_staged ok).2.imp id fun h => ⟨h.1,h.2.2⟩

/-- A frame is due twice, for its properties and for its pixels. -/
theorem display_changes_progress : Spec.display_changes_progress := by
  intro σ μ ε ρ lim b
  exact ⟨Staging.due_le b.1,fun r now ok => Staging.iteration_due now ok⟩

end LeanGtk.Proofs
