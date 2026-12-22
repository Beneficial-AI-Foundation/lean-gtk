import LeanGtk.Text.Fast.Atlas

/-! # Glyph atlas bounds and separation (Plan.md §4.12 P-6, §8.4) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
P-6. Every packed rectangle fits the page. The backing store has one
byte per pixel and even zero-area rectangles count against the slot limit. -/
def atlas_contained : Prop :=
  ∀ {w h slots : Nat} (a : GlyphAtlas w h slots),
    a.data.size = w * h ∧ a.regions.length ≤ slots ∧
    ∀ r ∈ a.regions, r.x + r.w ≤ w ∧ r.y + r.h ≤ h

/-- PRIMARY SPEC
P-6. No pixel in one packed rectangle belongs to any other rectangle. -/
def atlas_disjoint : Prop :=
  ∀ {w h slots : Nat} (a : GlyphAtlas w h slots),
    a.regions.Pairwise fun r s => ∀ x y : Nat,
      r.x ≤ x → x < r.x + r.w → r.y ≤ y → y < r.y + r.h →
      ¬ (s.x ≤ x ∧ x < s.x + s.w ∧ s.y ≤ y ∧ y < s.y + s.h)

/-- SECONDARY SPEC
P-6. A successful insertion records exactly the returned handle ahead of
all previous handles and preserves the mask's device rectangle. -/
def atlas_insert : Prop :=
  ∀ {w h slots : Nat} (a : GlyphAtlas w h slots) (m : Mask) r b,
    a.pack m = some (r, b) → b.regions = r :: a.regions ∧
    r.x0 = m.x0 ∧ r.y0 = m.y0 ∧ r.w = m.w ∧ r.h = m.h

end LeanGtk.Spec
