import LeanGtk.Text.Paragraph

/-! # What a paragraph keeps (Plan.md §4.1 S-4, §4.4 T-6, review/PLAN.md §7b)

A shaped run has one record for each scalar of its text, and shaping refuses a text over
`Limits.paragraphBytes`. The lines of a paragraph hold the same records again. -/

namespace LeanGtk
variable {lim : Limits}

/-- At most `paragraphBytes` records, in at most as many graphemes. -/
def ShapedRun.Few (r : ShapedRun lim) : Prop :=
  r.glyphs.length ≤ lim.paragraphBytes ∧ r.clusters.length ≤ lim.paragraphBytes

/-- A run within the limit. Its lines share the graphemes of the run, and there is at most one more line than
the limit has bytes. -/
structure Paragraph.Few (p : Paragraph lim) : Prop where
  /-- The records and graphemes. -/
  run : p.run.Few
  /-- Each grapheme is in one line. -/
  shared : p.lines.flatMap TextLine.clusters = p.run.clusters
  /-- The lines, also the empty one at the end. -/
  lines : p.lines.length ≤ lim.paragraphBytes + 1

private theorem join_length (xs : List String) (h : ∀ x ∈ xs, x ≠ "") : xs.length ≤ (String.join xs).length := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have one : x.length ≠ 0 := fun none => h x (.head _) (String.length_eq_zero_iff.mp none)
    have := ih fun x mem => h x (.tail _ mem)
    simp only [String.join_cons,String.length_append,List.length_cons]
    omega

private theorem utf8_length (cs : List Char) : cs.length ≤ (String.ofList cs).utf8ByteSize := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have split : String.ofList (c :: cs) = String.ofList [c] ++ String.ofList cs := by
      apply String.toList_inj.mp
      simp
    have one : (String.ofList [c]).utf8ByteSize = c.utf8Size := by
      rw [show String.ofList [c] = "".push c from String.toList_inj.mp (by simp),String.utf8ByteSize_push]
      simp
    have := c.utf8Size_pos
    rw [split,String.utf8ByteSize_append,one,List.length_cons]
    omega

private theorem length_bytes (s : String) : s.length ≤ s.utf8ByteSize := by
  simpa only [String.length_toList,String.ofList_toList] using utf8_length s.toList

/-- S-4. What `shape` accepts is within the limit. -/
theorem shape_few {fonts : Fallback lim} {size : Len} {text : String} {r : ShapedRun lim}
    (h : shape fonts size text = .ok r) : r.Few := by
  have bytes : text.utf8ByteSize ≤ lim.paragraphBytes := by
    unfold shape at h
    simp only [bind,Except.bind] at h
    split at h
    · contradiction
    · rename_i fits
      exact (Limits.check_eq_ok_iff ..).mp fits
  have scalars := Nat.le_trans (length_bytes text) bytes
  refine ⟨shape_count h ▸ scalars,Nat.le_trans ?_ scalars⟩
  have count := congrArg List.length (shape_clusters h)
  rw [List.length_map] at count
  have whole := Grapheme.partition text
  rw [count]
  exact Nat.le_trans (join_length _ fun x mem => whole.2 x (Array.mem_toList_iff.mp mem)) (by rw [whole.1]; omega)

/-- A run whose graphemes have no more records, one by one, is within the limit too. -/
theorem ShapedRun.Few.of_le {r s : ShapedRun lim} (h : r.Few)
    (le : s.clusters.map (·.glyphs.length) = r.clusters.map (·.glyphs.length)) : s.Few := by
  have count := congrArg List.length le
  simp only [List.length_map] at count
  unfold ShapedRun.Few ShapedRun.glyphs at *
  rw [List.length_flatMap,le,← List.length_flatMap,count]
  exact h

private theorem packed_rows {α : Type} {cut : α → α → Bool} {cost : α → Nat} {limit : Nat} {xs : List α}
    {rows : List (List α)} (h : LineBreak.Packed cut cost limit xs rows) : ∀ r ∈ rows, r ≠ [] := by
  have full : ∀ row, LineBreak.Joined cut row → row ≠ [] := by
    intro row h
    cases h <;> simp
  induction h with
  | nil => simp
  | cons fits _ _ ih =>
    intro r mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact full _ fits.1
    · exact ih r mem

private theorem rows_le {α : Type} (rows : List (List α)) (h : ∀ r ∈ rows, r ≠ []) :
    rows.length ≤ rows.flatten.length := by
  induction rows with
  | nil => exact Nat.le_refl _
  | cons r rows ih =>
    have one := List.length_pos_iff.mpr (h r (.head _))
    have := ih fun r mem => h r (.tail _ mem)
    simp only [List.length_cons,List.flatten_cons,List.length_append]
    omega

/-- S-4. A paragraph keeps what its run keeps, whatever its width. -/
theorem Paragraph.layout_few {r : ShapedRun lim} (h : r.Few) (s : ParagraphStyle) :
    (Paragraph.layout r s).Few := by
  refine ⟨h,Paragraph.partition r s,?_⟩
  obtain ⟨rows,packed,eq⟩ := Paragraph.wrapped r s
  have count := congrArg List.length eq
  simp only [List.length_map,List.length_append] at count
  have segments : r.segments.length ≤ r.clusters.length := by
    have := rows_le r.segments ?_
    · rwa [ShapedRun.segments_flatten] at this
    · intro row mem
      obtain ⟨marks,inside,rfl⟩ := List.mem_map.mp mem
      have := packed_rows (LineBreak.pack_spec _ _ _ _) marks inside
      simpa using this
  have := rows_le rows (packed_rows packed)
  rw [packed.flatten] at this
  have := h.2
  rw [count]
  split <;> simp <;> omega

end LeanGtk
