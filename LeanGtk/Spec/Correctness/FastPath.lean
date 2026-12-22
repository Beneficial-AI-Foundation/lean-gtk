import LeanGtk.Graphics.Fast.Stroke

/-! # Stroke path equivalence (Plan.md §4.2 G-5, §4.12 P-1, §8.4) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
P-1, G-5. The integer stroker preserves every centre-line vertex and join flag
for complete cubics and the ordered outline for every device and logical path. -/
def fast_path_stroke : Prop :=
  (∀ n a b c d acc, Raster.FastStroke.cubicPts n a b c d acc =
    Raster.Stroke.cubicPts n a b c d n 1 acc) ∧
  Raster.FastStroke.strokeDPath = Raster.Stroke.strokeDPath ∧
  Raster.FastStroke.strokePath = Raster.Stroke.strokePath

end LeanGtk.Spec
