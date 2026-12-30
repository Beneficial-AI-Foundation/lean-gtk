import LeanGtk.Spec.Correctness.EditorRenewed

/-! # Proof of `Spec/Correctness/EditorRenewed.lean` (review/PLAN.md §4b.stale.focus) -/

namespace LeanGtk.Proofs

/-- By `Run.known`, an induction over the entries of the run, and `Run.editor_renewed` for the last one. -/
theorem editor_renewed : Spec.editor_renewed := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ o did run
  exact ⟨fun rest w stored => run.known rest o w stored,fun s source => run.editor_renewed source o⟩

end LeanGtk.Proofs
