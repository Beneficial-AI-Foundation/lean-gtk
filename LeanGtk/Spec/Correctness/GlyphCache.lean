import LeanGtk.Text.Fast.GlyphCache

/-! # Exact retained glyph coverage (Plan.md §4.3 R-9, §4.12 P-3, §8.4) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
P-3, R-9. A hit returns exactly the freshly rasterized mask, including its
origin and raw bytes, without replacing any resident entries. -/
def glyph_cache_lookup : Prop :=
  ∀ {slots budget maxCommands : Nat} (c : GlyphCache slots budget maxCommands)
    (g : OutlineGlyph) (window : IRect) (m : Mask), c.lookup g window = some m →
    m = TextPaint.glyphMask g window ∧ c.get g window = (m, c)

/-- PRIMARY SPEC
P-3, R-9. On a hit or miss the mask equals fresh rasterization and agrees
with individual pixel coverage throughout the requested window. Every
fitting result is available for immediate reuse. -/
def glyph_cache_get : Prop :=
  ∀ {slots budget maxCommands : Nat} (c : GlyphCache slots budget maxCommands)
    (g : OutlineGlyph) (window : IRect),
    let result := c.get g window
    result.1 = TextPaint.glyphMask g window ∧
    (∀ p : Px, window.contains ⟨p.1,p.2⟩ →
      result.1.get p.1 p.2 =
        DisplayList.coverage {} (DisplayList.edges {} (g.placement * Aff.id) g.outline)
          .nonzero p) ∧
    (0 < slots → result.1.data.size ≤ budget → g.outline.cmds.size ≤ maxCommands →
      result.2.lookup g window = some result.1)

/-- SECONDARY SPEC
P-3. The cache bounds the number of entries, the total coverage bytes
and the total number of retained path commands. -/
def glyph_cache_bounds : Prop :=
  ∀ {slots budget maxCommands : Nat} (c : GlyphCache slots budget maxCommands),
    c.entries.length ≤ slots ∧
    (c.entries.map fun e => e.mask.data.size).sum ≤ budget ∧
    (c.entries.map fun e => e.glyph.outline.cmds.size).sum ≤ slots * maxCommands

end LeanGtk.Spec
