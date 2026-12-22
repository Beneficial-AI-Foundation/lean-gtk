import LeanGtk.Spec.Correctness.AtlasRead

/-! # Exact packed coverage (Plan.md §4.3 R-9, §4.12 P-3, P-6, §8.4) -/

namespace LeanGtk.Proofs

/-- The blit copies each source row into the new handle's rectangle. -/
theorem atlas_read_new : Spec.atlas_read_new := by
  intro w h slots a b m r hit
  exact GlyphAtlas.pack_new hit

/-- Shelf separation keeps every earlier handle outside the copy. -/
theorem atlas_read_old : Spec.atlas_read_old := by
  intro w h slots a b m r hit s mem
  exact GlyphAtlas.pack_old hit mem

/-- Compose exact atlas reads with the glyph rasterizer's pixel theorem. -/
theorem atlas_read_glyph : Spec.atlas_read_glyph := by
  intro w h slots a b g window r hit p inside
  exact ((GlyphAtlas.pack_new hit).2 p.1 p.2).trans (TextPaint.glyphMask_eq g window p inside)

end LeanGtk.Proofs
