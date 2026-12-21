import LeanGtk.Graphics.Fast.Image

/-! # Exact 3× image specialization (Plan.md §4.3 R-8, §8.4 P-1, R-NES-8) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
For every source, policy and scale the unrolled 3× dispatch has the same
dimensions and bytes or exact rejection as both the generic replication
loop and reference nearest-neighbour scaler (R-8, P-1, R-NES-8). -/
def fast_image_triple : Prop :=
  Image.Fast.scaleNearest = Image.Fast.scaleNearestTriple ∧
  Image.Fast.scaleNearestTriple = Image.scaleNearest

end LeanGtk.Spec
