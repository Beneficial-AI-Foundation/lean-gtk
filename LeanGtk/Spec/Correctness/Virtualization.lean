import LeanGtk.Widgets.Lazy

/-! # Virtual list and grid specification (Plan.md §4.7 V-11, R-PDF-4) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
For fixed-height rows, rendering only the visible rows gives every viewport
pixel the same colour as rendering every row, for any grid width, cell artwork,
damage region and starting surface (V-11). -/
def lazy_pixels : Prop :=
  ∀ (l : LazyRows.Layout) (paint : LazyRows.Painter) (damage : IRegion)
    (dst : Surface) (p : Px),
    (render (l.draw paint) damage dst).get p.1 p.2 =
    (render (l.eager paint) damage dst).get p.1 p.2

end LeanGtk.Spec
