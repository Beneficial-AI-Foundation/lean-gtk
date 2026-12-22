import LeanGtk.App.Fast.Blit

/-! # Full-frame blit dispatch (Plan.md §4.3 R-8, §8.4 P-1, R-NES-8) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
Presenting with integer blit dispatch returns exactly the ordinary result
for every frame, target, resource policy and previous front. This includes
the retained snapshot, damage, upload rectangles and bytes, and errors
(P-1, R-4, R-8, R-10, R-NES-8). -/
def fast_blit_present : Prop :=
  @Presentation.present = @Presentation.fastPresent

end LeanGtk.Spec
