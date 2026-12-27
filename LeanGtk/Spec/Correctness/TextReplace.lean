import LeanGtk.Event.EditorInput
import LeanGtk.Backend.Mac.Ime

/-! # Exchange of text before the caret (Plan.md §4.4 T-3, §4.6 H-10; docs/requests-plan.md §5.11)

The accent menu of a held key on macOS replaces a letter that is already in the text. The event is
`TextEvent.replace`. That it reaches only the editor that it was made for, and never a secure field, is said
in `Security/MacInput` for all texts of input methods.
-/

namespace LeanGtk.Spec
namespace TextReplace

/-- The conditions under which `old` can be replaced by `new` in a text: nothing is selected, `old` stands
directly before the caret, has 1 to 16 characters and no line end, and is not `new`. -/
def Fits {lim : Limits} (b : TextBuffer lim) (old new : String) : Prop :=
  b.anchor = b.caret ∧ (∃ before, b.slice 0 b.caret = before ++ old) ∧
    old ≠ "" ∧ old.length ≤ 16 ∧ (∀ c ∈ old.toList, c ∉ TextBuffer.lineEnds) ∧ old ≠ new

/-- `after` is `b` with the letters `old` before the caret exchanged for `new`, and nothing else. The caret is
directly behind `new`. If `new` and the text after it join to one user-perceived character, it is behind that
one: it is the first boundary with all of `new` before it. -/
def Exchanged {lim : Limits} (b after : TextBuffer lim) (old new : String) : Prop :=
  ∃ before rest, b.slice 0 b.caret = before ++ old ∧ b.text = before ++ old ++ rest ∧
    after.text = before ++ new ++ rest ∧ after.anchor = after.caret ∧
    (before ++ new).utf8ByteSize ≤ (after.slice 0 after.caret).utf8ByteSize ∧
    ∀ i < after.caret, (after.slice 0 i).utf8ByteSize < (before ++ new).utf8ByteSize

end TextReplace
open TextReplace

/-- PRIMARY SPEC
H-10, T-3. A replacement in a text field. If the text is secret, if there is unfinished text, or if the old
letters do not stand directly before the caret with nothing selected, the field stays exactly as it is, with its
history. Otherwise the old letters are exchanged for the new ones and nothing else changes. One undo brings back
the text and the caret from before, with the old letter. The only possible error is that the text gets too long. -/
def text_replace_field : Prop :=
  ∀ (lim : Limits) (s : TextInput lim) (old new : String),
    (s.secret = true ∨ s.composition ≠ none ∨ ¬ Fits s.buffer old new →
      s.step (.replace old new) = .ok s) ∧
    (s.secret = false → s.composition = none → Fits s.buffer old new →
      (∀ e, s.step (.replace old new) = .error e →
        ∃ size, e = .limitExceeded .paragraphBytes size lim.paragraphBytes) ∧
      ∀ next, s.step (.replace old new) = .ok next →
        Exchanged s.buffer next.buffer old new ∧ next.composition = none ∧ next.secret = false ∧
        (0 < lim.undo → next.history.undo.current = s.buffer))

/-- PRIMARY SPEC
H-10, T-3. The same for an editor with several lines. Unfinished text is that of an input method or of the
toolkit's own Compose. The replacement never joins the undo step of the typing before it, so one undo brings back
the old letter, the caret and its position on the screen. -/
def text_replace_editor : Prop :=
  ∀ (lim : Limits) (s : EditorInput.State lim) (now : Nat) (old new : String),
    (s.preedit ≠ none ∨ s.compose ≠ .idle ∨ ¬ Fits s.buffer old new →
      s.text now (.replace old new) = .ok s) ∧
    (s.preedit = none → s.compose = .idle → Fits s.buffer old new →
      (∀ e, s.text now (.replace old new) = .error e →
        ∃ size, e = .limitExceeded .paragraphBytes size lim.paragraphBytes) ∧
      ∀ next, s.text now (.replace old new) = .ok next →
        Exchanged s.buffer next.buffer old new ∧ next.preedit = none ∧ next.compose = .idle ∧
        (0 < lim.undo → next.edits.history.undo.current = s.edits.history.current))

/-- PRIMARY SPEC
H-10. Every event of a stream takes effect at most once, also with replacements in it. After a successful stream
both controls hold the text of the reference `TextBuffer.replay`, which goes through the events once: it inserts
each commit, and carries out each replacement where it fits. Without replacements this is the insertion of the
commits in their order, as before there were any. -/
def text_replace_once : Prop :=
  ∀ (lim : Limits) (xs : List TextEvent),
    (∀ s next : TextInput lim, s.run xs = .ok next →
      TextBuffer.replay s.secret s.composition.isSome xs s.buffer = .ok next.buffer) ∧
    (∀ (s next : EditorInput.State lim) (now : Nat), s.run now xs = .ok next →
      TextBuffer.replay false (s.preedit.isSome || s.compose != .idle) xs s.buffer = .ok next.buffer) ∧
    ((∀ e ∈ xs, e.replaces = false) → ∀ (secret busy : Bool) (b : TextBuffer lim),
      TextBuffer.replay secret busy xs b = (TextInput.commands xs).foldlM TextBuffer.apply b)

/-- PRIMARY SPEC
B-1, H-10. The kind 4 of `LTX1` changes nothing for the others: the rules for the fields of a commit, a pre-edit
and a cancel are those from before, and none of them becomes a replacement. With `mac_input_decode` the same bytes
are accepted for them, with the same meaning. A record of kind 4 becomes a replacement of its two parts, and what
it puts in is free of control characters besides tabs and line ends. -/
def text_replace_record : Prop :=
  ∀ (lim : Limits) (r : Mac.Ime.Record),
    (r.kind ≠ .replace → r.event.replaces = false ∧ (r.Fits lim ↔
      r.editor ≠ 0 ∧ (r.kind ≠ .preedit → r.location = 0 ∧ r.length = 0) ∧
        (r.kind = .cancel → r.text = "") ∧ 24 + r.text.utf8ByteSize ≤ Mac.Ime.most lim)) ∧
    (r.kind = .replace → r.Fits lim → ∃ old new, r.event = .replace old new ∧ r.text = old ++ new ∧
      (Utf16.encode old.toList).length = r.location.toNat ∧ Win.Ime.clean new = new)

end LeanGtk.Spec
