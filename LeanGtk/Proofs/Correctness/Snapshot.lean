import LeanGtk.Spec.Correctness.Snapshot

/-! # From ordered updates to a single painted model (Plan.md §4.7 V-5) -/

namespace LeanGtk.Proofs

open Snapshot

/-- Projecting away the pending commands recovers the application-only fold. -/
theorem snapshot_updates : Spec.snapshot_updates := by
  intro σ μ ε ρ p model messages
  have h (b : Batch σ μ ε) :
      (messages.foldl (Snapshot.update p) b).model =
        messages.foldl (fun current m => (p.update m current).1) b.model := by
    induction messages generalizing b with
    | nil => rfl
    | cons x xs ih =>
      rw [List.foldl_cons,List.foldl_cons,ih]
      rfl
  rw [fold_eq]
  exact ⟨rfl,h _⟩

/-- Read the exact stages of an accepted snapshot after ordinary keyed resolution. -/
theorem snapshot_frame : Spec.snapshot_frame := by
  intro σ μ ε ρ lim cfg p old model messages f h
  rw [Snapshot.run,fold_eq] at h
  exact buildWith_ok _ _ _ _ _ _ h

/-- Successful local snapshots include the committed write result and final model. -/
theorem snapshot_local : Spec.snapshot_local := by
  intro σ μ ε ρ lim cfg p old model messages f h
  simp only [runLocal,bind,Except.bind,fold_eq] at h
  split at h <;> try contradiction
  exact ⟨_,by assumption,buildWith_ok _ _ _ _ _ _ h⟩

end LeanGtk.Proofs
