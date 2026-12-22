import LeanGtk.Spec.Correctness.Shape2

/-! # Advanced shaping preserves graphemes and caret boundaries (Plan.md §4.4 T-6) -/

namespace LeanGtk.Proofs

/-- Source-indexed projection preserves every character. The paragraph's
two-sided caret law therefore covers all original grapheme boundaries. -/
theorem advanced_shaping : Spec.advanced_shaping := by
  intro lim fonts size text o r h
  have part := shape2_clusters h
  obtain ⟨join, nonempty⟩ := Grapheme.partition text
  have chars : r.glyphs.map ShapedGlyph.char = text.toList := by
    rw [ShapedRun.glyphs, ShapedCluster.chars, part, join]
  have len : r.glyphs.length = text.length := by
    simpa only [List.length_map, String.length_toList] using congrArg List.length chars
  refine ⟨part, ?_, by rw [part, join], chars, len, ?_, ?_⟩
  · intro g hg
    have hm := List.mem_map_of_mem (f := ShapedCluster.text) hg
    rw [part] at hm
    exact nonempty _ (by simpa using hm)
  · rw [← len]
    exact List.length_filter_le _ _
  · intro s
    refine ⟨?_, Paragraph.caret_iff _⟩
    intro i hi
    have eq : r.clusters.length = (Grapheme.clusters text).size := by
      simpa using congrArg List.length part
    exact Paragraph.caret_roundtrip r s i (eq.symm ▸ hi)

end LeanGtk.Proofs
