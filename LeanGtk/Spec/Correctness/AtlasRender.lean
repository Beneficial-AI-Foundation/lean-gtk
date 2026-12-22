import LeanGtk.Text.Fast.AtlasRender

/-! # Cached glyph runs (Plan.md §4.3 R-9, §4.12 P-1/P-3, §8.4) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
P-3, R-9. Hits, misses and capacity bypasses give exactly the fresh
coverage bounds and read function. A hit keeps the page unchanged. -/
def atlas_cache_get : Prop :=
  ∀ {w h slots cap : Nat} (c : AtlasCache w h slots cap) (g : OutlineGlyph) (window : IRect),
    (c.get g window).1 = AtlasCache.fresh (TextPaint.glyphMask g window) ∧
    ∀ v, c.lookup g window = some v → c.get g window = (v, c)

/-- SECONDARY SPEC
P-3. A missing key that fits both the metadata budget and the page
is available for exact reuse immediately after insertion. -/
def atlas_cache_reuse : Prop :=
  ∀ {w h slots cap : Nat} (c : AtlasCache w h slots cap) (g : OutlineGlyph) (window : IRect),
    c.lookup g window = none → c.entries.size < slots → g.outline.cmds.size ≤ cap →
    ∀ r page, c.page.pack (TextPaint.glyphMask g window) = some (r, page) →
    (c.get g window).2.lookup g window = some (AtlasCache.fresh (TextPaint.glyphMask g window))

/-- PRIMARY SPEC
P-1, P-3, R-9. From any coherent cache the run renderer returns the
reference surface for every paint, clip and initial destination. -/
def atlas_render : Prop :=
  ∀ {w h slots cap : Nat} (c : AtlasCache w h slots cap) (t : TextPaint)
    (clip : IRegion) (s : Surface),
    (c.render t clip s).1 = LeanGtk.render t.displayList clip s

end LeanGtk.Spec
