import LeanGtk.Tree.Fast.PixelBuffer

/-! # Single-pass pixel conversion (Plan.md §4 P-1, §8.4, R-NES-1) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
P-1. For every packed RGB, straight RGBA or indexed frame and every choice
of limits, the single-pass decoder returns the same dimensions and bytes
or exactly the same error as the reference decoder. -/
def fast_pixel_buffer : Prop :=
  @PixelBuffer.Fast.decode = @PixelBuffer.decode

end LeanGtk.Spec
