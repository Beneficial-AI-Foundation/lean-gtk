import LeanGtk.App.Fast.Blit

/-! # Reusable previous zoom (Plan.md §4.12 P-1, P-3, §8.4 R-NES-8) -/

namespace LeanGtk.Spec
open Presentation

/-- PRIMARY SPEC
P-1, P-3. A full opaque 3× nearest-neighbour front within both side
limits yields its actual source. Every recognized source scales exactly
to its stored surface and any certified 3× scaler reproduces that surface. -/
def front_zoom : Prop :=
  ∀ (lim : Limits) (old : Front),
    (∀ img : Image, old.target.w ≤ lim.side → old.target.h ≤ lim.side →
      3*img.w = old.target.w → 3*img.h = old.target.h →
      BlitOpacity.scan img.bytes (img.w*img.h) →
      (let r : IRect := ⟨0,0,old.target.w,old.target.h⟩
       old.displayList = .clip (.rect r) (.container [.clip (.rect r) (.container
         [.transform (⟨3,0,0,3,1/2,1/2⟩ : Aff) (.image img .nearest)])])) →
      (source? lim old).map Subtype.val = some img) ∧
    (∀ img : Image, (source? lim old).map Subtype.val = some img →
      Image.scaleNearest lim 3 img = .ok old.surface) ∧
    (∀ (scale : Image → Result Image) (correct : ∀ img, scale img = Image.scaleNearest lim 3 img),
      (source? lim old).isSome →
      (blit3With? lim scale correct old.target old.displayList).map Subtype.val = some old.surface)

end LeanGtk.Spec
