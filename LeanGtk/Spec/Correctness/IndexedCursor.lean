import LeanGtk.Tree.PixelStore

/-! # Indexed byte cursor contract (Plan.md §4.12 P-1, §8.4, R-NES-8) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
P-1. For all limits and all pixel buffers the checked cursor decoder
preserves the complete packed decoder result, including every dimension,
premultiplied byte and error for invalid lengths, palettes or indices. -/
def indexed_cursor_decode : Prop :=
  @PixelBuffer.Fast.decodeCursor = @PixelBuffer.Fast.decode

end LeanGtk.Spec
