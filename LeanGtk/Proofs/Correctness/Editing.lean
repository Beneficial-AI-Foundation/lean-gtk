import LeanGtk.Spec.Correctness.Editing

/-! # Text editing invariants (Plan.md §4.4 T-3) -/

namespace LeanGtk.Proofs

/-- Snapshot invariants cover the initial state, every command and all restored states. -/
theorem editing_boundaries : Spec.editing_boundaries :=
  fun _ b => ⟨b.valid, fun _ _ h => TextBuffer.apply_valid h⟩

/-- A successful edit saves the previous buffer first. Undo and redo merely move
the zipper, preserving its contents and the bound on its total length. -/
theorem editing_history : Spec.editing_history :=
  fun _ h => ⟨h.bounded, fun _ _ capacity he => EditHistory.undo_apply capacity he,
    h.redo_undo, h.undo_redo⟩

end LeanGtk.Proofs
