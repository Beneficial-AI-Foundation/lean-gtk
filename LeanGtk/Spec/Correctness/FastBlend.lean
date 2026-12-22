import LeanGtk.Graphics.Fast.Blend

/-! # Packed source-over guarantees (Plan.md §4.3 R-6, §4.12 P-1, §8.4) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
P-1, R-6. Computing two channels in each machine word preserves every
premultiplied byte and the rounding of the reference compositor. -/
def fast_blend_packed : Prop := Blend.packed = over₈

/-- PRIMARY SPEC
P-1, R-6. Returning the destination for transparent sources and the source
for opaque ones, with packed blending elsewhere, preserves source-over. -/
def fast_blend_over : Prop := Blend.over = over₈

end LeanGtk.Spec
