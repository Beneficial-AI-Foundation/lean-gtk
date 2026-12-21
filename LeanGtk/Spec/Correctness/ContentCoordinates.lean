import LeanGtk.Widgets.ContentOverlay

/-! # Exact page and window coordinates (Plan.md §4.2 G-2, R-PDF-3) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
G-2, R-PDF-3. Projecting an annotation to the screen and mapping it back
recovers the original page point exactly at every positive density. -/
def content_screen_content : Prop :=
  ∀ (p : ContentOverlay.Placement) (x : Pt), 0 < p.density →
    p.toContent (p.toScreen x) = x

/-- PRIMARY SPEC
G-2, R-PDF-3. Mapping a screen position to the page and back recovers
the same rational screen position at every positive density. -/
def screen_content_screen : Prop :=
  ∀ (p : ContentOverlay.Placement) (x : Pt), 0 < p.density →
    p.toScreen (p.toContent x) = x

end LeanGtk.Spec
