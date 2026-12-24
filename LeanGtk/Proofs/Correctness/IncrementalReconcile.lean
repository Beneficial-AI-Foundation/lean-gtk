import LeanGtk.Spec.Correctness.IncrementalReconcile

/-! # Dirty and clean reconciliation (Plan.md §4.7 V-6, §8.4 P-1, P-3) -/

namespace LeanGtk.Proofs
open IncrementalReconcile

/-- The policy's fixed point justifies skipping reconciliation only when clean. -/
theorem incremental_reconcile : Spec.incremental_reconcile := by
  intro κ μ _ _ p make key prior
  exact step_eq p make key prior

/-- The memoised declaration agrees with the fresh view before validation. -/
theorem incremental_reconcile_memo : Spec.incremental_reconcile_memo := by
  intro κ μ _ _ buildView lim key cache make
  constructor
  · intro prior
    rw [step_eq, ViewM.checked, Memo.one_eq]
    rfl
  · intro e
    simp [step]

end LeanGtk.Proofs
