import LeanGtk.Spec.Correctness.EditorInvariants

/-! # Full multiline editor safety (Plan.md §4.4 T-3) -/

namespace LeanGtk.Proofs
open EditCommands

/-- Buffer segmentation and the zipper bound are carried by every snapshot. -/
theorem editor_invariants : Spec.editor_invariants :=
  fun _ s => ⟨⟨s.buffer.valid,s.history.bounded,fun snap _ => snap.buffer.valid⟩,
    fun _ t _ => ⟨t.buffer.valid,t.history.bounded,fun snap _ => snap.buffer.valid⟩⟩

/-- Single edits and atomic groups share a fresh history push. Undo and redo
move the exact stored snapshots and reset the transient typing interval. -/
theorem editor_undo : Spec.editor_undo := by
  intro lim s
  exact ⟨fun op t => s.edit_ok t op,fun tx t => s.transaction_ok t tx,
    by
      intro t ok available
      simp only [State.apply,Except.ok.injEq] at ok
      subst t
      simp [State.apply,s.history.redo_undo available],
    by
      intro t ok available
      simp only [State.apply,Except.ok.injEq] at ok
      subst t
      simp [State.apply,s.history.undo_redo available]⟩

/-- An extension changes the current position only. -/
theorem editor_coalescing : Spec.editor_coalescing :=
  fun _ s t now op => s.coalesce_ok t now op

end LeanGtk.Proofs
