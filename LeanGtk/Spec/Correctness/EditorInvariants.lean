import LeanGtk.Text.EditCommands

/-! # Full multiline editor invariants (Plan.md §4.4 T-3) -/

namespace LeanGtk.Spec
open EditCommands

/-- PRIMARY SPEC
T-3. All current and retained positions are whole-grapheme ranges in their
own text. Every command, including movement, grouping, undo and redo,
preserves these invariants and the combined history limit. -/
def editor_invariants : Prop :=
  ∀ (lim : Limits) (s : State lim),
    let valid := fun t : State lim =>
      t.buffer.Valid ∧ t.history.past.length + t.history.future.length ≤ lim.undo ∧
      ∀ snap ∈ t.history.past ++ t.history.future, snap.buffer.Valid
    valid s ∧ ∀ cmd t, s.apply cmd = .ok t → valid t

/-- PRIMARY SPEC
T-3. A standalone edit or explicit transaction executes exactly and, with
undo enabled, undo of a changed buffer restores its exact prior snapshot.
No-ops preserve the whole history. Redo inverts an available undo and undo
inverts an available redo on the zipper, including both selection endpoints,
wrap affinity and preferred column. -/
def editor_undo : Prop :=
  ∀ (lim : Limits) (s : State lim),
    let restore := fun t : State lim =>
      if s.changed t.buffer then
        ∀ _ : 0 < lim.undo, t.history.undo.current = s.history.current
      else t.history = s.history
    (∀ op t, s.apply (.edit op) = .ok t → op.run s.buffer = .ok t.buffer ∧ restore t) ∧
    (∀ tx t, s.apply (.transaction tx) = .ok t → tx.run s.buffer = .ok t.buffer ∧ restore t) ∧
    (∀ t, s.apply .undo = .ok t → s.history.past ≠ [] →
      t.apply .redo = .ok {history := s.history}) ∧
    (∀ t, s.apply .redo = .ok t → s.history.future ≠ [] →
      t.apply .undo = .ok {history := s.history})

/-- PRIMARY SPEC
T-3. Each successful typing or deletion step executes exactly. A fresh
group with undo enabled restores the pre-group snapshot. Every continuation
retains that undo point and the past stack with no redo branch. A no-op
preserves the history. -/
def editor_coalescing : Prop :=
  ∀ (lim : Limits) (s t : State lim) now op,
    s.apply (.coalesce now op) = .ok t →
    op.run s.buffer = .ok t.buffer ∧
    (if s.changed t.buffer then
      if s.continues now op then
        t.history.past = s.history.past ∧ t.history.future = [] ∧
        t.history.undo.current = s.history.undo.current
      else ∀ _ : 0 < lim.undo, t.history.undo.current = s.history.current
     else t.history = s.history)

end LeanGtk.Spec
