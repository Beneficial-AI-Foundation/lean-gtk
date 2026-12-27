import LeanGtk.Graphics.Cull
import LeanGtk.Graphics.Opaque

/-! # Display-list bounds, culling and occlusion (Plan.md §4.3 R-2, R-3, R-5) -/

local notation "⟦" d "⟧" => LeanGtk.DisplayList.denote d

namespace LeanGtk.Spec

open DisplayList

/-- PRIMARY SPEC
A display list leaves every pixel outside its conservative device bounds unchanged
for every possible initial colour (R-2). -/
def bounds_sound : Prop :=
  ∀ (d : DisplayList) (p : Px) (c : Rgba), ¬ Bounds.contains d.bounds p → ⟦d⟧ p c = c

/-- PRIMARY SPEC
Discarding commands outside a repaint region preserves the entire rendered surface (R-3). -/
def render_cull : Prop :=
  ∀ (region : IRegion) (d : DisplayList) (s : Surface),
    render (cull region d) region s = render d region s

/-- PRIMARY SPEC
The opaque region contains exactly those pixels whose final colour is independent of
the background (R-5). -/
def opaque_region : Prop :=
  ∀ (d : DisplayList) (p : Px), d.opaqueRegion p = true ↔ ∀ a b, ⟦d⟧ p a = ⟦d⟧ p b

/-- SECONDARY SPEC
Earlier siblings may be skipped inside the opaque region of the last child (R-5). -/
def skip_opaque_prefix : Prop :=
  ∀ (xs : List DisplayList) (d : DisplayList) (p : Px), d.opaqueRegion p = true →
    ∀ c, ⟦container (xs ++ [d])⟧ p c = ⟦d⟧ p c

end LeanGtk.Spec
