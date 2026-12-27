import LeanGtk.Event.TextInput

/-! # Text composition laws (Plan.md §4.6 H-10) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
H-10. Every successful stream without replacements has exactly the committed
history obtained by inserting each commit once in order. `text_replace_once` has
the streams with replacements. A single successful commit splices just
its payload between the unselected prefix and suffix and clears the overlay. -/
def text_input_commit : Prop :=
  ∀ (lim : Limits) (s next : TextInput lim),
    (∀ xs, (∀ e ∈ xs, e.replaces = false) → s.run xs = .ok next →
      (TextInput.commands xs).foldlM EditHistory.apply s.history = .ok next.history) ∧
    (∀ text, s.step (.commit text) = .ok next →
      next.composition = none ∧
      next.buffer.text = s.buffer.slice 0 s.buffer.start ++ text ++
        s.buffer.slice s.buffer.stop s.buffer.length)

/-- PRIMARY SPEC
H-10. A pre-edit changes only the overlay and bounds its scalar cursor. After
any successful sequence without commits and replacements, cancellation recovers the original
committed history and clears the overlay. Window reset events do the same. -/
def text_input_cancel : Prop :=
  ∀ (lim : Limits) (s next : TextInput lim),
    (∀ text cursor, s.step (.preedit text cursor) = .ok next →
      next.history = s.history ∧
      ∃ p, next.composition = some p ∧ p.text = text ∧ p.cursor = min cursor text.length) ∧
    (∀ xs, TextInput.commands xs = [] → (∀ e ∈ xs, e.replaces = false) → s.run xs = .ok next →
      next.step .cancel = .ok s.cancel) ∧
    (∀ e : Event, e.raw.resets = true → s.handle e = .ok s.cancel)

end LeanGtk.Spec
