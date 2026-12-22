import LeanGtk.Graphics.Fast.Scroll

/-! # Certified vertical scroll reuse (Plan.md §4.3 R-7, §8.4 P-3) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
For either direction of whole-pixel scroll, each destination pixel within
the canvas comes from the translated front if possible. Newly exposed
pixels equal fresh rendering over the background (R-7, P-3). -/
def scroll_pixels : Prop :=
  ∀ {d} (paint : Scroll.Painter d) bg (s : Surface) (hp : s.Premul) (dy x y : Int),
    s.InB x y → (Scroll.raster paint bg s hp dy).get x y =
      if s.InB x (y-dy) then s.get x (y-dy) else (frame d bg s).get x y

/-- PRIMARY SPEC
If translated pixels agree on the overlap, bulk scroll and clipped
replacement give a byte-identical fresh frame (P-1, P-3, R-7). -/
def scroll_frame : Prop :=
  ∀ {d} (paint : Scroll.Painter d) bg (s : Surface) (hp : s.Premul) (dy : Int),
    (∀ x y, s.InB x y → s.InB x (y-dy) → s.get x (y-dy) = (frame d bg s).get x y) →
      Scroll.raster paint bg s hp dy = frame d bg s

end LeanGtk.Spec
