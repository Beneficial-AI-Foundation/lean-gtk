import LeanGtk.App.Sub
import LeanGtk.Backend.Win.Event

/-! # Settings of Windows for the look of programs (Plan.md §3.2, §4.9 X-7, §4.10 B-9; docs/windows.md)

The shim reports what Windows says, first as an answer and then with a record for every change. What
it means for a program is decided here.
-/

namespace LeanGtk.Win.Appearance

/-- The text size in percent. Windows offers 100 to 225, and has no number for a user who never
changed it. Any other number becomes the nearest of these. -/
def percent (n : UInt32) : Nat := min 225 (max 100 n.toNat)

/-- The settings of a program. The bits of `code` are: dark programs, a contrast theme, no
animations, and a window colour darker than its text. In a contrast theme the last one tells whether
the program is dark, because the first belongs to the usual colours. -/
def read (code lines : UInt32) : LeanGtk.Appearance :=
  let high := code.toNat.testBit 1
  { dark := if high then code.toNat.testBit 3 else code.toNat.testBit 0
    highContrast := high
    reduceMotion := code.toNat.testBit 2
    textScale := (percent lines : Rat) / 100 }

/-- Read a record with tag 18. It has the bits and the text size, and nothing else. `none` for the
other records. -/
def notice? (b : ByteArray) : Result (Option LeanGtk.Appearance) := do
  if b.extract 0 4 != ⟨#[18, 0, 0, 0]⟩ then return none
  let (r, rest) ← Event.parse b
  if rest.pos != 128 || b.size != 128 || r.code > 15 ||
      r != { tag := 18, code := r.code, lines := r.lines } then
    throw (.malformed "Win32" 0 "appearance record")
  return some (read r.code r.lines)

/-- An accepted record has tag 18, no unknown bit, and nothing but the bits and the text size. -/
theorem notice_ok (b : ByteArray) (a : LeanGtk.Appearance) (h : notice? b = .ok (some a)) :
    b.size = 128 ∧ ∃ r rest, Event.parse b = .ok (r, rest) ∧ r.code ≤ 15 ∧
      r = { tag := 18, code := r.code, lines := r.lines } ∧ a = read r.code r.lines := by
  simp only [notice?, bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h; done)
    | (cases h
       rename_i p c
       simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, not_or, ne_eq,
         Decidable.not_not] at c
       exact ⟨c.1.1.2, _, _, p, by simpa using c.1.2, c.2, rfl⟩)

end LeanGtk.Win.Appearance
