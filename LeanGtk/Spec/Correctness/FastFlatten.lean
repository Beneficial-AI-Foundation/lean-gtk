import LeanGtk.Graphics.Fast.Flatten

/-! # Exact integer flattening (Plan.md §4.2 G-5, §4.12 P-1, §8.4) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
P-1, G-5. Countdown forward differences give the same oriented edges as direct
Bézier evaluation for every step count and initial edge array. The full path
agrees with production under every transform, clip and configuration. -/
def fast_flatten_cubic : Prop :=
  (∀ n p0 p1 p2 p3 es, Raster.FastFlatten.cubic n p0 p1 p2 p3 es =
    Raster.cubicLoop n p0 p1 p2 p3 n 1 p0 es) ∧
  Raster.FastFlatten.flattenPath = Raster.flattenPath

end LeanGtk.Spec
