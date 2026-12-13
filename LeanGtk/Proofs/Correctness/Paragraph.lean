import LeanGtk.Spec.Correctness.Paragraph

/-! # Paragraph placement and advance accounting (Plan.md §4.4 T-4, T-6, T-7) -/

namespace LeanGtk.Proofs

/-- Flattening a run or a line preserves all glyph advances. -/
theorem paragraph_advance : Spec.paragraph_advance :=
  fun _ r s => ⟨r.advance_glyphs, TextLine.advance_glyphs, Paragraph.advance r s⟩

/-- The greedy passes and placement preserve the original shaped graphemes. -/
theorem paragraph_breaks : Spec.paragraph_breaks :=
  fun _ r s => ⟨Paragraph.partition r s, Paragraph.empty r s, Paragraph.wrapped r s⟩

/-- Font extents and accumulated line positions meet the vertical and horizontal rules. -/
theorem paragraph_position : Spec.paragraph_position :=
  fun _ r s => ⟨r.metrics_bounds s.lineHeight, Paragraph.positioned r s⟩

end LeanGtk.Proofs
