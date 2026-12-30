import LeanGtk.Spec.Correctness.EditorRenewed

/-! # Proof of `Spec/Correctness/EditorRenewed.lean` (review/PLAN.md §4b.stale.focus) -/

namespace LeanGtk.Proofs

/-- By `Flow.known`, an induction over the entries of the run, and `Flow.editor_renewed` for the last one. -/
theorem editor_renewed : Spec.editor_renewed := by
  intro _ _ _ _ lim profile p _ mode _ _ _ _ o did run
  have input := Windows.History.staged_intake (lim := lim) profile mode p
  exact ⟨fun rest w stored => run.flow.known input rest o w stored,fun s source => run.flow.editor_renewed input source o⟩

end LeanGtk.Proofs
