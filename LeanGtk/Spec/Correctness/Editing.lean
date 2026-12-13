import LeanGtk.Text.History

/-! # Text editing safety and exact undo (Plan.md §4.4 T-3) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
T-3. The caret and both selection endpoints always lie on grapheme boundaries within
the current text. The segmentation is that of the entire current text and each successful
command preserves the invariant, including when adjacent clusters merge. -/
def editing_boundaries : Prop :=
  ∀ (lim : Limits) (b : TextBuffer lim), b.Valid ∧
    ∀ (e : Edit) (next : TextBuffer lim), b.apply e = .ok next → next.Valid

/-- PRIMARY SPEC
T-3. Undo restores the exact buffer after every successful editing command when undo
is enabled. With a step available in the corresponding direction, redo inverts undo
and undo inverts redo on the entire history. Undo and redo steps together never
exceed the configured limit. -/
def editing_history : Prop :=
  ∀ (lim : Limits) (h : EditHistory lim),
    h.length ≤ lim.undo ∧
    (∀ (e : Edit) (next : EditHistory lim), 0 < lim.undo → h.apply e = .ok next →
      next.undo.current = h.current) ∧
    (h.past ≠ [] → h.undo.redo = h) ∧
    (h.future ≠ [] → h.redo.undo = h)

end LeanGtk.Spec
