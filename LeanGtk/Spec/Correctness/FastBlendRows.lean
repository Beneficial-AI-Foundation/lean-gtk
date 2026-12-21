import LeanGtk.Graphics.Fast.BlendRows

/-! # In-place blend rows (Plan.md §4.3 R-6, §4.12 P-1, §8.4) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
P-1, R-6. For every destination, clip and device-coordinate source, the
in-place rows equal mapping reference source-over across the region.
Equality covers the complete surface, including noncanonical raw bytes. -/
def fast_blend_rows : Prop :=
  Blend.rows = fun s clip src => s.mapRegion clip (fun p d => over₈ (src p) d)

end LeanGtk.Spec
