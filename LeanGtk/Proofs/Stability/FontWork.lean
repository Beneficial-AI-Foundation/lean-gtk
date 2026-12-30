import LeanGtk.Spec.Stability.FontWork

/-! # Proofs about the work of a font for a text (Plan.md §4.1 S-6, §4.4 T-5) -/

namespace LeanGtk.Proofs
open Sfnt

/-- The order of the groups is a fact that the character map keeps. -/
theorem cmap_search_work : Spec.cmap_search_work := by
  refine ⟨Cmap.lookupIn_eq_fast,fun bytes glyphs m ok r mem groups sub => ?_⟩
  have order := m.inOrder r mem
  rw [(parseCmap_info ok).1,CmapRecord.InOrder,sub] at order
  have few := groupsSorted_count order
  refine ⟨few,fun c => ?_⟩
  obtain ⟨same,rounds,_⟩ := groupSearchW_spec bytes r.base c 0 groups
  refine ⟨same,Nat.le_trans rounds ?_⟩
  rcases Nat.eq_zero_or_pos groups with h | h
  · subst h; decide
  · have : Nat.log2 (groups - 0) < 21 := (Nat.log2_lt (by omega)).2 (by omega)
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

/-- The numbers of tables are fields of the parsed fonts. The records of a span fit into the table. -/
theorem kerning_work : Spec.kerning_work := by
  refine ⟨fun _ k => k.few,fun _ g => g.few,fun size s read key stride => ?_,fun lim fonts size text r ok => ?_⟩
  · obtain ⟨same,rounds,zero⟩ := RecordSpan.searchW_spec read key 0 s.count
    refine ⟨same,?_⟩
    rcases Nat.eq_zero_or_pos s.count with h | h
    · rw [zero (by omega)]; omega
    · have fits := s.fits
      have := Nat.le_mul_of_pos_right s.count stride
      have low := Nat.log2_self_le (n := s.count) (by omega)
      have := (Nat.le_log2 (n := size) (k := Nat.log2 s.count) (by omega)).2 (by omega)
      simp only [Nat.sub_zero] at rounds
      omega
  · rw [shape_count ok]
    have bytes : text.length ≤ text.utf8ByteSize := by simpa [String.length_toList] using utf8_length text.toList
    refine Nat.le_trans bytes ?_
    simp only [shape,bind,Except.bind] at ok
    split at ok
    · contradiction
    · rename_i h
      exact (Limits.check_eq_ok_iff _ _ _).mp h

end LeanGtk.Proofs
