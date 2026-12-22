import LeanGtk.App.Fast.Reuse

/-! # Reusing expanded rows in presentation (Plan.md §4.12 P-1, P-3, §8.4 R-NES-8) -/

namespace LeanGtk.Spec
open Presentation

/-- PRIMARY SPEC
P-1, P-3. Reuse of a certified previous 3× expansion preserves the exact
image or limit error, even after a resize. Every previous front yields
the reference scale result. The complete presenter preserves the frame,
damage, uploads and errors of the current surface presenter. -/
def reuse_zoom : Prop :=
  (∀ (lim : Limits) (old scaled : Image) (cert : Image.scaleNearest lim 3 old = .ok scaled)
    (img : Image), Image.Fast.scaleNearestReuse old scaled cert img = Image.scaleNearest lim 3 img) ∧
  (∀ (lim : Limits) (old : Front) (img : Image),
    scaleFrom lim old img = Image.scaleNearest lim 3 img) ∧
  @surfacePresent = @reusePresent

end LeanGtk.Spec
