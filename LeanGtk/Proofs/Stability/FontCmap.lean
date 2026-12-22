import LeanGtk.Spec.Stability.FontCmap

/-! # Character-map safety proofs (Plan.md §4.4 T-5, task 3.4b) -/

namespace LeanGtk.Proofs

open Sfnt

/-- The checked upper bound comes from the directory, including on fallback encodings. -/
theorem font_cmap_glyphs : Spec.font_cmap_glyphs := by
  intro d m h u g hg
  rw [← Directory.cmap_glyphs h]
  exact Cmap.glyphOfUnicode_lt hg

/-- Expand the minimum byte length in each format to bound its last indexed field. -/
theorem font_cmap_bounds : Spec.font_cmap_bounds := by
  intro bytes n m h
  obtain ⟨hb, hn⟩ := parseCmap_info h
  refine ⟨hb, hn, m.count_le, fun r hr => ?_⟩
  obtain ⟨hbnd, hlen⟩ := m.ranges r hr
  refine ⟨by rw [← hb]; exact hbnd, ?_⟩
  cases hs : r.sub <;> simp only [hs, CmapSub.minimum] at hlen <;> intros <;> omega

/-- Use the search invariant and the checked, subtable-relative address computation. -/
theorem font_cmap_indirect : Spec.font_cmap_indirect :=
  ⟨seg4Find_lt, fun _ _ _ _ _ _ _ h => glyphAddress_bounds h⟩

end LeanGtk.Proofs
