import LeanGtk.Text.Render

/-! # Text placement, ink bounds and glyph masks (Plan.md §4.3 R-9, §4.4 T-7) -/

local notation "⟦" d "⟧" => LeanGtk.DisplayList.denote d

namespace LeanGtk.Spec

/-- PRIMARY SPEC
The final pen of a successfully painted line agrees with the measured width,
including hidden glyphs and trailing whitespace (T-7). -/
def text_paint_advance : Prop :=
  ∀ (lim : Limits) (line : TextLine lim) size origin out res,
    line.placeGlyphs size origin out = .ok res →
    res.1 = origin.x + line.x + line.width

/-- PRIMARY SPEC
A positioned run reports finite bounds. Outside those bounds its actual display
list leaves every background unchanged, both in the pixel semantics and on the
rendered surface under any repaint clip (T-7, R-9). -/
def text_ink_bounds : Prop :=
  ∀ t : TextPaint, t.displayList.bounds = some t.inkBounds ∧
    ∀ p : Px, ¬ t.inkBounds.contains ⟨p.1,p.2⟩ →
      (∀ dst, ⟦t.displayList⟧ p dst = dst) ∧
      ∀ clip s, (t.render clip s).get p.1 p.2 = s.get p.1 p.2

/-- SECONDARY SPEC
Rasterizing a glyph once and reading its mask within the window gives the same
coverage as sampling the outline afresh. Applying the masks in order yields the
same bytes as rendering the original display list (R-9). -/
def text_mask_render : Prop :=
  (∀ (g : OutlineGlyph) (window : IRect) (p : Px), window.contains ⟨p.1,p.2⟩ →
    (TextPaint.glyphMask g window).get p.1 p.2 =
      DisplayList.coverage {} (DisplayList.edges {} (g.placement * Aff.id) g.outline)
        .nonzero p) ∧
  ∀ (t : TextPaint) clip s, t.renderMasks clip s = render t.displayList clip s

end LeanGtk.Spec
