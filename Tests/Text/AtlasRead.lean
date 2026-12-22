import LeanGtk.Text.Fast.AtlasRead
import LeanGtk.Text.Fast.GlyphCache
import Tests.Kit.Suite

/-! # Packed glyph coverage at device pixels (Plan.md §4.3 R-9, §4.12 P-3, P-6) -/

namespace Tests.Text.AtlasRead
open LeanGtk

private def reads : Bool := Id.run do
  let window : IRect := ⟨-2, -2, 4, 4⟩
  let g : OutlineGlyph := ⟨Path.rect 0 0 7 3, .translate (-3/2) (-1/2)⟩
  let other : OutlineGlyph := ⟨Path.rect 0 0 2 4, .translate (-1) (-2)⟩
  let (m, c) := (LeanGtk.GlyphCache.empty 2 128 32).get g window
  let (n, c) := c.get other window
  let some cached := c.lookup g window | return false
  if m.get (-2) 0 == n.get (-2) 0 then return false
  let page := GlyphAtlas.empty (max m.w n.w) (m.h + n.h) 3
  let some (first, page) := page.pack cached | return false
  let some (second, page) := page.pack n | return false
  let some (blank, page) := page.pack Mask.empty | return false
  if second.y != m.h then return false
  for j in [:8] do
    for i in [:8] do
      let p : Px := ((i : Int) - 3, (j : Int) - 3)
      let v := page.get first p.1 p.2
      if v != m.get p.1 p.2 || page.get second p.1 p.2 != n.get p.1 p.2 ||
          page.get blank p.1 p.2 != 0 then return false
      if window.contains ⟨p.1,p.2⟩ then
        let edges := DisplayList.edges {} (g.placement * Aff.id) g.outline
        if v != DisplayList.coverage {} edges .nonzero p then return false
  return true

/-- Distinguish handles with overlapping device rectangles after shelf wrap. -/
def suite : Suite where
  name := "text.atlasRead"
  run := expect "fractional glyph, overlapping device origins, empty insert and clipping" reads

end Tests.Text.AtlasRead
