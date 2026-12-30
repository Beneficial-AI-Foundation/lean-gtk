import LeanGtk.Backend.Win.Event

/-! # Win32 records and their text (Plan.md §4.10 B-1, B-6) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
B-1, B-6. The reader of Win32 records uses exactly one complete record of 136 bytes within the
display budget on success, whatever came before. It gives one or two events, their coordinates
are inside the configured range, and text has at most 123 bytes and fits the paragraph limit. -/
def win_event_progress : Prop :=
  ∀ (lim : Limits) (s : Win.State) (b : ByteArray) (out : Win.Step),
    Win.Event.decode lim s b = .ok out →
    b.size = 136 ∧ b.size ≤ lim.displayReply ∧ Win.Event.Consumed b ∧
    1 ≤ out.events.length ∧ out.events.length ≤ 2 ∧ (∀ e ∈ out.events, e.InRange lim) ∧
    ∀ t, RawEvent.text (.commit t) ∈ out.events →
      t.utf8ByteSize ≤ 123 ∧ t.utf8ByteSize ≤ lim.paragraphBytes

/-- SECONDARY SPEC
B-1, H-8. The time of a Win32 record is only beside its events. The program gets every pointer event without a
stamp, and a record with a time (`Win.Event.stamp?`) is one event of the pointer or of its wheel. -/
def win_event_stamp : Prop :=
  ∀ (lim : Limits) (s : Win.State) (b : ByteArray) (out : Win.Step), Win.Event.decode lim s b = .ok out →
    (∀ p, RawEvent.pointer p ∈ out.events → p.gestureTimeMs = none) ∧
    ∀ t, Win.Event.stamp? b = some t → (∃ p, out.events = [.pointer p]) ∨ ∃ p, out.events = [.scroll p]

/-- PRIMARY SPEC
B-1. Text in 16-bit units comes back as it was encoded, also when it is cut into two pieces at
any place, even inside a character. Nothing is dropped and no half is left waiting. -/
def win_utf16_roundtrip : Prop :=
  ∀ (cs : List Char) (us vs : List UInt16), us ++ vs = Utf16.encode cs →
    Utf16.feed (Utf16.feed {} us) vs = {text := String.ofList cs}

/-- SECONDARY SPEC
B-1. Any units at all, also damaged ones, give at most three bytes of text for each unit. -/
def win_utf16_bounded : Prop :=
  ∀ us : List UInt16, (Utf16.feed {} us).text.utf8ByteSize ≤ 3 * us.length

/-- SECONDARY SPEC
B-1. The texts read from two key presses that both carry units are together the text of the units
in one piece. So a character that arrives in two halves is typed once and whole. -/
def win_keys_joined : Prop :=
  ∀ (waiting : Option UInt16) (a b : Win.Keymap.Key), a.down = true → b.down = true →
    a.units ≠ [] → b.units ≠ [] →
    (Win.Keymap.read waiting a).text ++
        (Win.Keymap.read (Win.Keymap.read waiting a).high b).text =
      (Utf16.feed {high := waiting} (a.units ++ b.units)).text

end LeanGtk.Spec
