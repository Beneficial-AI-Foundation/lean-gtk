import LeanGtk.Text.Fast.AtlasRead
import LeanGtk.Text.Render

/-! # Packed coverage reads (Plan.md §4.3 R-9, §4.12 P-3, P-6, §8.4) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
P-3. The new atlas handle reads the inserted mask at every device pixel,
including zero coverage outside its bounds. -/
def atlas_read_new : Prop :=
  ∀ {w h slots : Nat} (a b : GlyphAtlas w h slots) (m : Mask) r,
    a.pack m = some (r, b) →
    r ∈ b.regions ∧ ∀ x y, b.get r x y = m.get x y

/-- PRIMARY SPEC
P-3, P-6. Inserting another mask keeps each earlier handle resident
and preserves all device reads through it. -/
def atlas_read_old : Prop :=
  ∀ {w h slots : Nat} (a b : GlyphAtlas w h slots) (m : Mask) r,
    a.pack m = some (r, b) → ∀ s ∈ a.regions,
    s ∈ b.regions ∧ ∀ x y, b.get s x y = a.get s x y

/-- PRIMARY SPEC
P-3, R-9. For a packed glyph every read inside its raster window agrees
with reference single-pixel coverage. -/
def atlas_read_glyph : Prop :=
  ∀ {w h slots : Nat} (a b : GlyphAtlas w h slots) (g : OutlineGlyph) (window : IRect) r,
    a.pack (TextPaint.glyphMask g window) = some (r, b) →
    ∀ p : Px, window.contains ⟨p.1,p.2⟩ →
      b.get r p.1 p.2 =
        DisplayList.coverage {} (DisplayList.edges {} (g.placement * Aff.id) g.outline)
          .nonzero p

end LeanGtk.Spec
