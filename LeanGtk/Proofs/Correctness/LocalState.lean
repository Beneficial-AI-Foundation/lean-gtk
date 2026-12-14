import LeanGtk.Spec.Correctness.LocalState

/-! # Reconciliation and local state (Plan.md §4.7 V-2) -/

namespace LeanGtk.Proofs

/-- The decoder reads the selected live state, or decodes the new initial value. -/
theorem local_state_preserved : Spec.local_state_preserved :=
  fun _ _ _ resolve old n path a =>
    ⟨LocalState.preserved resolve old n path a, LocalState.reset resolve old n path a⟩

/-- Typed dispatch and deferred construction agree with state selection. -/
theorem local_state_render : Spec.local_state_render :=
  fun _ _ _ => ⟨LocalState.write_read, LocalState.render_state, stateful_body⟩

end LeanGtk.Proofs
