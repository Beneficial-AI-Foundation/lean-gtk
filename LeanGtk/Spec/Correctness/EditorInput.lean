import LeanGtk.Event.EditorInput

/-! # Multiline input laws (Plan.md §4.4 T-3, §4.6 H-10) -/

namespace LeanGtk.Spec
open EditorInput

/-- PRIMARY SPEC
T-3. Every accepted event leaves the active and retained selections on
grapheme boundaries and preserves the shared history bound. A standalone
edit has its exact undo point when changed and undo is enabled. Continuing
a group preserves its original undo point. Redo inverts an available undo. -/
def editor_input_history : Prop :=
  ∀ (lim : Limits) (s t : State lim),
    (∀ layout now origin size event bidi handled,
      s.handle layout now origin size event bidi = .ok (t,handled) →
      t.buffer.Valid ∧ t.edits.history.past.length + t.edits.history.future.length ≤ lim.undo ∧
      ∀ b ∈ t.edits.history.past ++ t.edits.history.future, b.buffer.Valid) ∧
    (∀ op, s.command (.edit op) = .ok t → op.run s.buffer = .ok t.buffer ∧
      (if s.edits.changed t.buffer then
        ∀ _ : 0 < lim.undo, t.edits.history.undo.current = s.edits.history.current
       else t.edits.history = s.edits.history)) ∧
    (∀ now op, s.command (.coalesce now op) = .ok t →
      op.run s.buffer = .ok t.buffer ∧
      (if s.edits.changed t.buffer then
        if s.edits.continues now op then
          t.edits.history.past = s.edits.history.past ∧ t.edits.history.future = [] ∧
          t.edits.history.undo.current = s.edits.history.undo.current
        else ∀ _ : 0 < lim.undo, t.edits.history.undo.current = s.edits.history.current
       else t.edits.history = s.edits.history)) ∧
    (s.command .undo = .ok t → s.edits.history.past ≠ [] →
      t.command .redo = .ok s.reset)

/-- PRIMARY SPEC
H-10. Every successful multiline text batch without replacements inserts just
the commits, once each in order. `text_replace_once` has the batches with
replacements. A committed text event splices exactly the selected range
and clears the overlay. A reserved physical Compose completion has the
same result, including errors, as one standalone insertion. -/
def editor_input_commit : Prop :=
  ∀ (lim : Limits) (s t : State lim) now,
    (∀ xs, (∀ e ∈ xs, e.replaces = false) → s.run now xs = .ok t →
      (TextInput.commands xs).foldlM TextBuffer.apply s.buffer = .ok t.buffer) ∧
    (∀ layout origin size bidi value,
      s.handle layout now origin size ⟨.text (.commit value),false⟩ bidi = .ok (t,true) →
      t.preedit = none ∧ t.compose = .idle ∧
      t.buffer.text = s.buffer.slice 0 s.buffer.start ++ value ++
        s.buffer.slice s.buffer.stop s.buffer.length) ∧
    (∀ layout origin size bidi (k : KeyEvent) value, k.down = true → s.compose ≠ .idle →
      k.composition = .continuation → s.compose.decideKey k = .commit value →
      s.handle layout now origin size ⟨.key k,false⟩ bidi =
        (s.command (.edit (.insert value))).map (·,true))

/-- PRIMARY SPEC
H-10. Preedit cannot enter committed history. Cancelling a composition
without commits and replacements restores the current selection and whole undo zipper.
Focus loss or window teardown clears all transient input state. -/
def editor_input_cancel : Prop :=
  ∀ (lim : Limits) (s t : State lim) now,
    (∀ value cursor, s.text now (.preedit value cursor) = .ok t →
      t.edits.history = s.edits.history ∧ ∃ p, t.preedit = some p ∧ p.text = value ∧
        p.cursor = min cursor value.length) ∧
    (∀ xs, TextInput.commands xs = [] → (∀ e ∈ xs, e.replaces = false) → s.run now xs = .ok t →
      t.text now .cancel = .ok s.reset) ∧
    (∀ layout origin size bidi (event : Event), event.raw.resets = true →
      s.handle layout now origin size event bidi = .ok (s.reset,false))

end LeanGtk.Spec
