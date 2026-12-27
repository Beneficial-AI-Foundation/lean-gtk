import LeanGtk.Backend.Mac.Ime

/-! # Text of input methods on macOS (Plan.md §4.6 H-10, §4.10 B-1, B-6; docs/requests-plan.md §5.11)

The statements end at the shim. That it sends a text with the number that it had when AppKit gave it
the text, and that it uses no input method for the number 0, is trusted.
-/

namespace LeanGtk.Spec
namespace MacInput
open Mac.Ime

/-- What the loop does with composed text: it takes a record, or writes the next text. -/
inductive Step where
  /-- Take the bytes of a record. -/
  | take (bytes : ByteArray)
  /-- Write the next text, if there is one. -/
  | write

/-- Do these steps while the program stands still. The answer has the texts that were written, in
order. -/
def run {σ μ : Type} {lim : Limits} (w : Runtime.State σ μ lim) :
    State → List Step → State × List TextEvent
  | s, [] => (s, [])
  | s, .take b :: rest => run w (s.take lim b).1 rest
  | s, .write :: rest =>
    let next := run w (s.release w).1 rest
    (next.1, (s.release w).2.toList ++ next.2)

/-- The records among the steps. -/
def taken (steps : List Step) : List ByteArray :=
  steps.filterMap fun | .take b => some b | .write => none

end MacInput

open Mac.Ime

/-- PRIMARY SPEC
H-10. Composed text reaches only the editor it was composed for. A good record with another number
than the present one changes nothing, and neither does any good record while no editor may take
text. A text is written only while the editor that the present number was given to has the focus. When
the number goes to another editor, no waiting text goes with it: at most a cancellation is left, and
that one is there if the editor still shows unfinished text from its last number. The new number is
never 0 and never the one before. -/
def mac_input_same_editor : Prop :=
  (∀ (lim : Limits) (s : State) (b : ByteArray) (r : Record), decode lim b = .ok r →
    s.editor = none ∨ r.editor ≠ s.number → s.take lim b = (s, none)) ∧
  (∀ (σ μ : Type) (lim : Limits) (w : Runtime.State σ μ lim) (s : State) (text : TextEvent),
    (s.release w).2 = some text →
      ∃ target owner, s.editor = some owner ∧ Win.Ime.focused w = some (target, owner)) ∧
  ∀ (σ μ : Type) (lim : Limits) (w : Runtime.State σ μ lim) (s : State) (published : Bool),
    (s.follow w published).editor ≠ s.editor →
      (∀ text ∈ (s.follow w published).waiting, text = .cancel) ∧
      ∀ owner, (s.follow w published).editor = some owner →
        (s.follow w published).number ≠ 0 ∧ (s.follow w published).number ≠ s.number ∧
        (s.composing = some owner → (s.follow w published).waiting = [.cancel])

/-- PRIMARY SPEC
H-10. An input method never works on a secret. Whenever the shim is told a number, and whenever a
composed text is written, the focus is in the editor of the present number. Neither that view nor one
around it is a secure field, marked as secure by the program, hidden or disabled, and what the editor
holds is not secret. -/
def mac_input_public : Prop :=
  ∀ (σ μ : Type) (lim : Limits) (w : Runtime.State σ μ lim) (s : State),
    s.ask w ≠ {} ∨ (s.release w).2 ≠ none →
      ∃ target owner, s.editor = some owner ∧ Route.focused w.host.route = some target ∧
        Lifecycle.owner? w.host.route.session target.id = some owner ∧
        (∀ n ∈ target.path,
          Win.Ime.closed (Host.routing w.cfg.host w.subscriptions) n = false) ∧
        ∀ ed, w.host.route.editor = some ed → ed.owner = owner ∧ ed.input.secret = false

/-- PRIMARY SPEC
B-1, B-6. The decoder of `LTX1` accepts exactly the bytes that a record with good fields has in the
documented layout: nothing is cut off, left over or ignored, and no two different inputs mean the same.
So an accepted input has 24 bytes and its text, within the limits for a reply and a paragraph. What the
editor is given is not longer than that text, and the caret lies inside it. A replacement gives the
editor the whole text, cut into the old part and the new one, and neither is empty. -/
def mac_input_decode : Prop :=
  ∀ (lim : Limits) (b : ByteArray) (r : Record),
    (decode lim b = .ok r ↔ b = r.encode ∧ r.Fits lim) ∧
    (decode lim b = .ok r →
      b.size = 24 + r.text.utf8ByteSize ∧ b.size ≤ lim.displayReply ∧
      r.text.utf8ByteSize ≤ lim.paragraphBytes ∧
      (∀ text, r.event = .commit text → text.utf8ByteSize ≤ r.text.utf8ByteSize) ∧
      (∀ text cursor, r.event = .preedit text cursor →
        text.utf8ByteSize ≤ r.text.utf8ByteSize ∧ cursor ≤ text.length) ∧
      (r.kind = .replace ↔ r.event.replaces) ∧
      ∀ old new, r.event = .replace old new →
        r.text = old ++ new ∧ old ≠ "" ∧ new ≠ "" ∧ old.length ≤ TextEvent.replaceable)

/-- PRIMARY SPEC
H-10. A commit is inserted once. While the editor of the present number keeps the focus and the queue
has room, the texts that were written, followed by those that still wait, are exactly those that waited
before, followed by one for each record, in order, however taking and writing take turns. And a key
that the shim got while it had a number brings no text of its own. -/
def mac_input_once : Prop :=
  (∀ (σ μ : Type) (lim : Limits) (w : Runtime.State σ μ lim) (s : State)
      (target : HitTarget μ lim) (owner : Lifecycle.Owner) (steps : List MacInput.Step)
      (records : List Record),
    Win.Ime.focused w = some (target, owner) → s.editor = some owner →
    (MacInput.taken steps).map (decode lim) = records.map .ok →
    (∀ r ∈ records, r.editor = s.number) →
    s.waiting.length + records.length ≤ lim.eventQueue →
      let out := MacInput.run w s steps
      out.2 ++ out.1.waiting = s.waiting ++ records.map (·.event)) ∧
  ∀ (editor : UInt32) (key : Mac.Event), editor ≠ 0 → keyEvents editor key = [key.raw]

/-- SECONDARY SPEC
H-10. The place of the caret, which AppKit counts in UTF-16 units, becomes the number of whole
characters before it: these fit into the units, and one more would not. So a place between the two
halves of a character is moved before the character, and a place after the end to the end. -/
def mac_input_caret : Prop :=
  ∀ (cs : List Char) (units : Nat),
    whole cs units ≤ cs.length ∧ (Utf16.encode (cs.take (whole cs units))).length ≤ units ∧
      (whole cs units < cs.length →
        units < (Utf16.encode (cs.take (whole cs units + 1))).length)

end LeanGtk.Spec
