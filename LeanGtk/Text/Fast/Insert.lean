import LeanGtk.Text.Edit

/-! # Direct insertion at the end of a text buffer (Plan.md §4.4 T-3, §8.4 P-1)

The complete old prefix is already available as a string. A successful
append may merge the last cluster with new text, so segment the resulting
string in full. Its end is always the correct selection boundary.
-/

namespace LeanGtk.TextBuffer

variable {lim : Limits}

/-- Reject excess bytes before allocating the concatenation. The constructor
places both endpoints at the last boundary of the new segmentation. -/
def appendText (b : TextBuffer lim) (s : String) : Result (TextBuffer lim) := do
  lim.check .paragraphBytes (b.text.utf8ByteSize + s.utf8ByteSize)
  ofString lim (b.text ++ s)

/-- Only an empty selection at the document end permits direct append. -/
def applyFast (b : TextBuffer lim) (edit : Edit) : Result (TextBuffer lim) :=
  match edit with
  | .insert s =>
    if b.start = b.length then b.appendText s else b.apply edit
  | _ => b.apply edit

private def advance (offset : Nat) (state : Nat × Nat) (g : String) :=
  if state.1 < offset then (state.1 + g.utf8ByteSize, state.2 + 1) else state

private theorem fold_end (xs : List String) (valid : ∀ g ∈ xs, g ≠ "")
    (offset bytes n : Nat) (total : bytes + (String.join xs).utf8ByteSize = offset) :
    (xs.foldl (advance offset) (bytes,n)).2 = n + xs.length := by
  induction xs generalizing bytes n with
  | nil => rfl
  | cons x xs ih =>
    have positive : x.utf8ByteSize ≠ 0 := mt String.utf8ByteSize_eq_zero_iff.mp
      (valid x (by simp))
    rw [String.join_cons, String.utf8ByteSize_append] at total
    rw [List.foldl_cons, advance, ite_eq_left (by dsimp; omega)]
    dsimp only
    rw [ih (fun g hg => valid g (by simp [hg])) _ _ (by omega), List.length_cons]
    omega

private theorem boundary_end (s : String) :
    ((Grapheme.clusters s).foldl (advance s.utf8ByteSize) (0,0)).2 =
      (Grapheme.clusters s).size := by
  obtain ⟨joined,nonempty⟩ := Grapheme.partition s
  rw [← Array.foldl_toList, fold_end _ (by simpa using nonempty) _ _ _ (by simp [joined])]
  simp

private theorem whole (b : TextBuffer lim) : b.slice 0 b.length = b.text := by
  simp [slice, length, b.segmented, (Grapheme.partition b.text).1]

private theorem tail_empty (b : TextBuffer lim) : b.slice b.length b.length = "" := by
  simp [slice, String.join_nil]

/-- With no selected suffix, the reference splice joins the complete prefix
and no right-hand clusters. The boundary scan consumes every cluster. -/
theorem insert_end (b : TextBuffer lim) (s : String) (atEnd : b.start = b.length) :
    b.apply (.insert s) = b.appendText s := by
  have stopEnd : b.stop = b.length := by
    have := b.valid
    unfold Valid at this
    omega
  change (do
    let left := b.slice 0 b.start
    let right := b.slice b.stop b.length
    let offset := left.utf8ByteSize + s.utf8ByteSize
    lim.check .paragraphBytes (offset + right.utf8ByteSize)
    let next ← ofString lim (left ++ s ++ right)
    let pos := (next.clusters.foldl (advance offset) (0,0)).2
    return next.select pos pos) = _
  simp only [atEnd,stopEnd,whole,tail_empty,String.utf8ByteSize_empty,Nat.add_zero,
    String.append_empty,← String.utf8ByteSize_append,appendText]
  generalize b.text ++ s = text
  simp only [bind, Except.bind, ofString]
  split <;> try rfl
  by_cases fits : text.utf8ByteSize ≤ lim.paragraphBytes
  · simp only [fits, ↓reduceDIte, select, length, boundary_end, Nat.min_self]
    rfl
  · simp only [fits, ↓reduceDIte]

/-- Inactive compiler selector. Every command preserves the complete reference
result, including byte-limit errors and both selection endpoints. -/
theorem apply_eq_applyFast : @TextBuffer.apply = @applyFast := by
  funext lim b edit
  unfold applyFast
  split
  · split
    · exact insert_end b _ ‹_›
    · rfl
  · rfl

end LeanGtk.TextBuffer
