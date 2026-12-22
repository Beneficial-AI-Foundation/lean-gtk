import LeanGtk.Graphics.Fast.RowBlocks

/-! # Updating 3× scanline blocks (Plan.md §4.3 R-8, §8.4 P-1, P-3, R-NES-8) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
Starting from any certified previous front, patching changed scanlines
produces exactly the fresh 3× nearest-neighbour result. This includes raw
alpha clamping and the same errors after a resize (R-8, P-1, P-3). -/
def rowBlocks_scale : Prop :=
  ∀ {lim} (old scaled : Image) (cert : Image.scaleNearest lim 3 old = .ok scaled) img,
    Image.Fast.scaleNearestBlocks old scaled cert img = Image.scaleNearest lim 3 img

/-- PRIMARY SPEC
The direct block updater can replace the existing previous-frame row
replicator for every input and limit (P-1, R-NES-8). -/
def rowBlocks_reuse : Prop :=
  @Image.Fast.scaleNearestReuse = @Image.Fast.scaleNearestBlocks

end LeanGtk.Spec
