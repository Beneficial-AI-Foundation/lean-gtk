import LeanGtk.App.Fast.Blit

/-! # Integer blit alpha checks (Plan.md §4.3 R-8, §8.4 P-1, R-NES-8) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
The bounded byte cursor agrees with the full alpha scan for every byte
buffer and pixel count, including shorter buffers, trailing bytes and
counts outside the machine-word range (P-1, R-8, R-NES-8). -/
def blit_opacity : Prop :=
  Presentation.BlitOpacity.scan = Presentation.BlitOpacity.scanFast

end LeanGtk.Spec
