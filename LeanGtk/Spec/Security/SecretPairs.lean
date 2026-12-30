import LeanGtk.App.SecretPairs

/-! # Two password fields with different passwords behave alike (Plan.md §4.9 X-6, §4.6 H-10, review/PLAN.md §4b.edit)

Two editors of a secret are alike (`TextInput.Alike`) if their outlines are equal: the number of characters, the caret,
the selection, all this for every step back and forward, and whether there is unfinished text. These statements
say that alike editors stay alike. `Route.Twin` is the conclusion for one edit: the same kind of edit, both refused with
the same error or both taken with alike editors afterwards, and no unreported change of the text.

**What is assumed** about an insertion or a deletion is the shape after it (`Shape.insert`, `Shape.delete`), which is
what the bullets show. Movements, selection, undo and redo need no assumption.

**Not said.** That a whole turn of the runtime keeps two machines related. That is row 4b.step.
-/

namespace LeanGtk.Spec

open LeanGtk.Route

/-- PRIMARY SPEC
X-6, H-10. Two alike editors of a secret stay alike under everything that the keyboard, an input method and the clipboard
can do. (1) A key that is no part of a dead-key sequence, the same in both or two keys that type a character:
both editors leave it to others, or for both it is the same kind of edit. This covers the arrows, Home and End, with and
without Shift and Control, select all, undo and redo, and it assumes nothing. For Backspace and Delete it assumes equal
shapes after the deletion. (2) A key of a dead-key sequence that takes the same kind of step. (3) Finished
text with equal shapes after it, unfinished text that both take or neither does, the end of unfinished text, and
replacements. (4) A paste, if both texts are above the limit of the clipboard or neither is, with equal shapes
after it. (5) The end of a dead-key sequence by another key. -/
def secret_pair_edits : Prop :=
  ∀ (lim : Limits) (c d : Editor lim), c.Alike d → c.input.secret = true →
    (∀ k l, (k = l ∨ k.down = l.down ∧ types k = true ∧ types l = true) →
      (k.logical = .backspace → k.modifiers.alt = false → c.input.composition = none →
        Shape.delete c.input.buffer .deleteBackward = Shape.delete d.input.buffer .deleteBackward) →
      (k.logical = .delete → k.modifiers.alt = false → c.input.composition = none →
        Shape.delete c.input.buffer .deleteForward = Shape.delete d.input.buffer .deleteForward) →
      Option.Rel (Twin c.input d.input (keyAct c.input k) (keyAct d.input l)) (editKey c.input k) (editKey d.input l)) ∧
    (∀ k l, StepAlike c.input d.input (c.composition k) (d.composition l) →
      Twin c.input d.input (TextInput.batchAct (c.composition k).events) (TextInput.batchAct (d.composition l).events)
        ((c.composition k).apply c.input) ((d.composition l).apply d.input)) ∧
    (∀ x y, TextAlike c.input d.input x y → Twin c.input d.input x.act y.act (c.input.step x) (d.input.step y)) ∧
    (∀ x y : String, decide (x.utf8ByteSize ≤ lim.clipboard) = decide (y.utf8ByteSize ≤ lim.clipboard) →
      Shape.insert c.input.buffer (Field.singleLine x) = Shape.insert d.input.buffer (Field.singleLine y) →
      let paste (e : Editor lim) (text : String) :=
        (FieldText.line e).guarded (do lim.check .clipboard text.utf8ByteSize; (FieldText.line e).paste text)
      (∃ e, paste c x = .error e ∧ paste d y = .error e) ∨
        ∃ m n, paste c x = .ok (.line m) ∧ paste d y = .ok (.line n) ∧ m.Alike n) ∧
    c.endLocal.Alike d.endLocal

/-- PRIMARY SPEC
X-6. Nobody can tell from the messages which of two passwords is edited. The router gives the result of an edit to the
field, `u` in one run and `v` in the other. If the two edits are twins, both turns have the same errors, and the
editors are alike afterwards. Either both send nothing to the program, or both tell their field a new text. So with
alike fields the number of messages is the same. -/
def secret_pair_messages : Prop :=
  ∀ (μ α : Type) (lim : Limits) (cfg : Config μ lim α) (s t : State μ lim α) (c d : Editor lim) (u v : HitTarget μ lim)
    (act act' : TextInput.Act) (r q : Result (TextInput lim)),
    s.editor = some c → t.editor = some d → focused s = some u → focused t = some v →
    c.input.secret = true → c.Alike d → Twin c.input d.input act act' r q →
    let out := changed cfg s act r
    let out' := changed cfg t act' q
    out.errors = out'.errors ∧ Option.Rel Editor.Alike out.state.editor out'.state.editor ∧
      (out.emissions = [] ∧ out'.emissions = [] ∨ ∃ x y,
        out.emissions = EventDispatch.emissions (EventDispatch.run u (.changed x) cfg.handler) ∧
        out'.emissions = EventDispatch.emissions (EventDispatch.run v (.changed y) cfg.handler))

end LeanGtk.Spec
