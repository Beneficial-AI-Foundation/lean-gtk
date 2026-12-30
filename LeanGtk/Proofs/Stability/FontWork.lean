import LeanGtk.Spec.Stability.FontWork

/-! # Proofs about the work of a font for one character (Plan.md §4.1 S-6, §4.4 T-5) -/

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

end LeanGtk.Proofs
