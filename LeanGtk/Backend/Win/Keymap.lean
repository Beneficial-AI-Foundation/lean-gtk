import LeanGtk.Core.Utf16
import LeanGtk.Event.Input

/-! # Keys of Windows (Plan.md §4.10 B-6, §5.7; docs/windows.md, "Keys")

The record of a key has its scan code, its virtual-key code, the modifiers and the text that
Windows says it types. Nothing here has state except the one half of a character that may wait
for the next key press.
-/

namespace LeanGtk.Win.Keymap

/-- The modifier bits of a record, in the order that `docs/windows.md` gives. -/
def held (flags : UInt32) (bit : Nat) : Bool := flags.toNat.testBit bit

/-- Left Control and right Alt together: what the AltGr key sends. -/
def altGr (flags : UInt32) : Bool := held flags 2 && held flags 5

/-- The modifiers as they are held. -/
def modifiers (flags : UInt32) : Modifiers :=
  { shift := held flags 0 || held flags 1, control := held flags 2 || held flags 3
    alt := held flags 4 || held flags 5, «meta» := held flags 6 || held flags 7
    capsLock := held flags 8, numLock := held flags 9 }

/-- The modifiers of a key that types text. AltGr chose the character, so its Control and Alt do
not count. A right Control or a left Alt held as well still does. -/
def typing (flags : UInt32) : Modifiers :=
  if altGr flags then {modifiers flags with control := held flags 3, alt := held flags 4}
  else modifiers flags

/-- Keys that have a name whatever the layout. The numbers are virtual-key codes. -/
def named (code : UInt32) : Option LogicalKey :=
  match code.toNat with
  | 0x08 => some .backspace
  | 0x09 => some .tab
  | 0x0D => some .enter
  | 0x10 | 0xA0 | 0xA1 => some .shift
  | 0x11 | 0xA2 | 0xA3 => some .control
  | 0x12 | 0xA4 | 0xA5 => some .alt
  | 0x14 => some .capsLock
  | 0x1B => some .escape
  | 0x20 => some .space
  | 0x21 => some .pageUp
  | 0x22 => some .pageDown
  | 0x23 => some .end
  | 0x24 => some .home
  | 0x25 => some .left
  | 0x26 => some .up
  | 0x27 => some .right
  | 0x28 => some .down
  | 0x2D => some .insert
  | 0x2E => some .delete
  | 0x5B | 0x5C => some .meta
  | 0x90 => some .numLock
  | n => if 0x70 ≤ n && n < 0x88 then some (.function (n - 0x6F)) else none

/-- A character that a key press may type: no control character. -/
def printable (c : Char) : Bool := c.toNat ≥ 32 && !(127 ≤ c.toNat && c.toNat < 160)

/-- Letters and digits by their virtual-key code. With Control held Windows gives a control
character as the text, and shortcuts still need the letter. -/
def plain (code : UInt32) (shift : Bool) : Option Char :=
  let n := code.toNat
  if 0x30 ≤ n && n ≤ 0x39 && !shift then some (Char.ofNat n)
  else if 0x41 ≤ n && n ≤ 0x5A then some (Char.ofNat (if shift then n else n + 32))
  else none

/-- What a key means: its name, the one character that it types, the letter on it, or its
virtual-key code. -/
def logical (code : UInt32) (shift : Bool) (text : List Char) : LogicalKey :=
  match named code with
  | some k => k
  | none =>
    match text with
    | [c] => if printable c then .character c else
      ((plain code shift).map LogicalKey.character).getD (.other code)
    | _ => ((plain code shift).map LogicalKey.character).getD (.other code)

/-- One key transition as the record has it. -/
structure Key where
  /-- The scan code, bit 8 for the extended prefix. -/
  scan : UInt32
  /-- The virtual-key code. -/
  code : UInt32
  /-- The modifier bits. -/
  flags : UInt32
  /-- True for a press. -/
  down : Bool
  /-- A press sent because the key is held. -/
  again : Bool := false
  /-- The text in 16-bit units. -/
  units : List UInt16 := []
  deriving DecidableEq, Repr, Inhabited

/-- A key without text still has the half before it waiting, because a modifier or a release may
come between the halves. -/
def read (waiting : Option UInt16) (k : Key) : Utf16.State :=
  if k.down && !k.units.isEmpty then Utf16.feed {high := waiting} k.units else {high := waiting}

/-- The events of one key, the half that waits after it, and the number of halves dropped. Text
is typed only by a press of printable characters without Control, Alt or the Windows key. -/
def events (waiting : Option UInt16) (k : Key) : List RawEvent × Option UInt16 × Nat :=
  let s := read waiting k
  let cs := s.text.toList
  let types := !cs.isEmpty && cs.all printable
  let m := if types then typing k.flags else modifiers k.flags
  let key : RawEvent := .key
    { physical := k.scan, logical := logical k.code m.shift cs, down := k.down, modifiers := m,
      «repeat» := k.again }
  let text := types && !m.control && !m.alt && !m.meta
  (if text then [key, .text (.commit s.text)] else [key], s.high, s.dropped)

/-- Every record gives its key first, and at most one text after it. -/
theorem events_shape (waiting : Option UInt16) (k : Key) :
    ∃ e, (events waiting k).1 = [.key e] ∧ e.physical = k.scan ∧ e.down = k.down ∨
      (∃ s, (events waiting k).1 = [.key e, .text (.commit s)]) ∧ e.physical = k.scan ∧
        e.down = k.down := by
  simp only [events]
  split <;> split <;> first
    | (refine ⟨_, .inr ⟨⟨_, rfl⟩, ?_, ?_⟩⟩ <;> rfl)
    | (refine ⟨_, .inl ⟨rfl, ?_, ?_⟩⟩ <;> rfl)

/-- Text comes from presses only. -/
theorem release_types_nothing (waiting : Option UInt16) (k : Key) (h : k.down = false) :
    (events waiting k).1.length = 1 ∧ (events waiting k).2.1 = waiting := by
  simp [events, read, h]

/-- Units cut into two presses give the same text as in one, wherever the cut is, also in the
middle of a character. -/
theorem joined (waiting : Option UInt16) (a b : Key) (ha : a.down = true) (hb : b.down = true)
    (na : a.units ≠ []) (nb : b.units ≠ []) :
    (read waiting a).text ++ (read (read waiting a).high b).text =
      (Utf16.feed {high := waiting} (a.units ++ b.units)).text := by
  have ea : a.units.isEmpty = false := by simpa using na
  have eb : b.units.isEmpty = false := by simpa using nb
  simp only [read, ha, hb, ea, eb, Bool.not_false, Bool.and_self, ↓reduceIte, Utf16.feed_append]
  exact (Utf16.feed_split _ _).2.symm

/-- The text of one key is at most three bytes for each unit, and three for the half before. -/
theorem read_size (waiting : Option UInt16) (k : Key) :
    (read waiting k).text.utf8ByteSize ≤ 3 * k.units.length + 3 := by
  unfold read
  split
  · have h := Utf16.feed_size {high := waiting} k.units
    have w : (Utf16.State.waiting {high := waiting}) ≤ 1 := by
      unfold Utf16.State.waiting; split <;> omega
    have z : ("" : String).utf8ByteSize = 0 := rfl
    simp only [z] at h
    omega
  · exact Nat.zero_le _

/-- A text event of a key is the text that was read. -/
theorem events_text (waiting : Option UInt16) (k : Key) (s : String)
    (h : RawEvent.text (.commit s) ∈ (events waiting k).1) : s = (read waiting k).text := by
  simp only [events] at h
  split at h <;> split at h <;> simp_all

end LeanGtk.Win.Keymap
