import LeanGtk.Text.Fast.Grapheme
import LeanGtk.Core.Error
import LeanGtk.Text.Unicode.Grapheme

/-!
# Reference text buffer (Plan.md §3.7, §4.4 T-2, T-3)

Offsets are counts of complete extended grapheme clusters, including the boundary after
the last cluster. The anchor is the fixed endpoint of a selection. The caret is its
moving endpoint. The array is tied to the segmentation of the whole text, so even a
sequence that changes neighbouring clusters cannot leave stale boundaries behind.
-/

namespace LeanGtk

attribute [local csimp] LeanGtk.Grapheme.clusters_eq_fast

/-- A text snapshot with its exact segmentation, size limit and two bounded positions. -/
structure TextBuffer (lim : Limits) where
  /-- The whole text. -/
  text : String
  /-- The text cut into user-perceived characters (extended grapheme clusters). -/
  clusters : Array String
  /-- The fixed end of the selection, counted in clusters from the start. -/
  anchor : Nat
  /-- The moving end of the selection. Equal to `anchor` if nothing is selected. -/
  caret : Nat
  bytes_le : text.utf8ByteSize ≤ lim.paragraphBytes
  segmented : clusters = Grapheme.clusters text
  anchor_le : anchor ≤ clusters.size
  caret_le : caret ≤ clusters.size

namespace TextBuffer

variable {lim : Limits}

/-- An empty text buffer under any limits. -/
def empty (lim : Limits) : TextBuffer lim :=
  ⟨"", Grapheme.clusters "", 0, 0, Nat.zero_le _, rfl, Nat.zero_le _, Nat.zero_le _⟩

/-- Create a buffer with no selection and the caret at the end. -/
def ofString (lim : Limits) (s : String) : Result (TextBuffer lim) :=
  if h : s.utf8ByteSize ≤ lim.paragraphBytes then
    let gs := Grapheme.clusters s
    .ok ⟨s, gs, gs.size, gs.size, h, rfl, Nat.le_refl _, Nat.le_refl _⟩
  else .error (.limitExceeded .paragraphBytes s.utf8ByteSize lim.paragraphBytes)

/-- The buffer has the given text. -/
theorem ofString_text {s : String} {b : TextBuffer lim} (ok : ofString lim s = .ok b) : b.text = s := by
  unfold ofString at ok
  split at ok
  · cases ok; rfl
  · cases ok

/-- Number of extended grapheme clusters in the buffer. -/
def length (b : TextBuffer lim) : Nat := b.clusters.size

/-- First boundary of the half-open selected range, regardless of direction. -/
def start (b : TextBuffer lim) : Nat := min b.anchor b.caret

/-- Boundary immediately after the selected text. -/
def stop (b : TextBuffer lim) : Nat := max b.anchor b.caret

/-- Text of a half-open cluster range. Indices beyond the buffer denote its end. -/
def slice (b : TextBuffer lim) (first last : Nat) : String :=
  String.join (b.clusters.extract first last).toList

/-- The selected text, in logical order. -/
def selected (b : TextBuffer lim) : String := b.slice b.start b.stop

/-- Set both endpoints, clamping requests beyond the buffer to the end. -/
def select (b : TextBuffer lim) (anchor caret : Nat) : TextBuffer lim :=
  { b with anchor := min anchor b.length, caret := min caret b.length
           anchor_le := Nat.min_le_right _ _, caret_le := Nat.min_le_right _ _ }

/-- T-3. Buffer positions range over the actual segmentation of the complete text. -/
def Valid (b : TextBuffer lim) : Prop :=
  b.clusters = Grapheme.clusters b.text ∧ b.text.utf8ByteSize ≤ lim.paragraphBytes ∧
    b.anchor ≤ b.length ∧ b.caret ≤ b.length ∧ b.start ≤ b.stop ∧ b.stop ≤ b.length

/-- All snapshots meet the boundary and selection invariant, including undo snapshots. -/
theorem valid (b : TextBuffer lim) : b.Valid := by
  have ha := b.anchor_le
  have hc := b.caret_le
  refine ⟨b.segmented, b.bytes_le, ha, hc, ?_, ?_⟩ <;> simp only [start, stop, length] <;> omega

end TextBuffer
end LeanGtk
