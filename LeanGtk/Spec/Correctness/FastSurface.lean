import LeanGtk.App.Fast.Surface

/-! # Fresh surface shortcuts (Plan.md §4.3 R-1, R-4, R-10, §8.4 P-1) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
Preparing only the root clip over a bulk solid canvas preserves the whole
surface, including all bytes in the untouched margin (R-1, P-1). -/
def fast_surface_raster : Prop :=
  ∀ t p, Presentation.clippedRaster t p = Presentation.fresh t p.displayList

/-- PRIMARY SPEC
Choosing an integer blit, a clipped fresh render or the ordinary fallback
and sharing packed RGBA bytes returns the exact same frame, surface, damage,
uploads or error under every policy (R-4, R-10, P-1). -/
def fast_surface_present : Prop :=
  @Presentation.present = @Presentation.surfacePresent

end LeanGtk.Spec
