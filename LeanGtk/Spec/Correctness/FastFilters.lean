import LeanGtk.Graphics.Fast.Filters

/-! # PNG filter refinement (Plan.md §4.12 P-1, §8.4) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
P-1. Dispatching a PNG filter once per row and looking up Average and
Paeth predictions gives the same reconstructed bytes or error as the
production scanline decoder for every input, offset, length and stride. -/
def fast_filters_unfilter : Prop :=
  Png.FastFilters.unfilter = Png.Pixels.unfilter

end LeanGtk.Spec
