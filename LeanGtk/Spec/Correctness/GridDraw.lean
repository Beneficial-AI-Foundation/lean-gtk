import LeanGtk.Graphics.Fast.GridDraw

/-! # Device-clipped image draws (Plan.md §4.3 R-2, R-8, §8.4 P-1) -/

local notation "⟦" d "⟧" => LeanGtk.DisplayList.denote d

namespace LeanGtk.Spec

/-- PRIMARY SPEC
A nonconstant grid's device rectangle contains exactly the pixels whose
source centres are in the image, including reflections (R-2, R-8). -/
def grid_draw_box : Prop :=
  ∀ (g : FastNearest.Grid) (img : Image) (p : Px),
    g.x.step ≠ 0 → g.y.step ≠ 0 →
    ((GridDraw.box g img).contains ⟨p.1,p.2⟩ ↔
      img.bounds.contains ⟨g.x.index p.1,g.y.index p.2⟩)

/-- PRIMARY SPEC
A prepared operation has the original display-list denotation for every
device pixel and background, including clipped transforms of either
image filter, singular maps and all unsupported commands (P-1, R-8). -/
def grid_draw : Prop :=
  ∀ d : DisplayList, (GridDraw.prepare d).val = ⟦d⟧

end LeanGtk.Spec
