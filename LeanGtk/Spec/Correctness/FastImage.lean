import LeanGtk.Graphics.Fast.Image

/-! # Exact integer image scaling (Plan.md §4.3 R-8, §8.4 P-1) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
For every source, integer zoom and size policy, expanding pixels once and
replicating rows gives exactly the same output bytes and dimensions or the
same error as the reference nearest-neighbour scaler (R-8, P-1). -/
def fast_image_scale_nearest : Prop :=
  Image.Fast.scaleNearest = Image.scaleNearest

end LeanGtk.Spec
