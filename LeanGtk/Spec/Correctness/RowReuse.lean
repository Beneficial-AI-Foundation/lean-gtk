import LeanGtk.Graphics.Fast.RowReuse

/-! # Certified scanline reuse (Plan.md §4.3 R-8, §8.4 P-1, P-3, R-NES-8) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
Given a certified previous 3× expansion, row reuse produces the exact
fresh row for every current image and row index. No matching dimensions
or premultiplication invariant are required of the source images
(R-8, P-1, P-3, R-NES-8). -/
def row_reuse : Prop :=
  ∀ (lim : Limits) (old scaled : Image) (cert : Image.scaleNearest lim 3 old = .ok scaled)
    (img : Image) (y : Nat),
    Image.Fast.reuseRow old scaled cert img y = Image.Fast.Triple.row img y

end LeanGtk.Spec
