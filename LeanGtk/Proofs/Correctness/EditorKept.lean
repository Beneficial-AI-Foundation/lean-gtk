import LeanGtk.Spec.Correctness.EditorKept

/-! # Proof of `Spec/Correctness/EditorKept.lean` (review/PLAN.md §4b.stale) -/

namespace LeanGtk.Proofs

/-- By `Run.editor_kept`, an induction over the entries since the first of the two views. -/
theorem editor_kept : Spec.editor_kept := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ did run drawn between again silent
  exact run.editor_kept drawn between silent again

end LeanGtk.Proofs
