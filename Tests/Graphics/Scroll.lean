import LeanGtk.Graphics.Fast.Scroll
import Tests.Kit.Suite

/-! # Whole-row scrolling with translucent replacement (Plan.md §4.3 R-7, §8.4 P-3) -/

namespace Tests.Graphics.Scroll
open LeanGtk

private def checkShift (dy : Int) : Bool :=
  let old := Image.ofFn 3 5 fun x y => Rgba.ofRgb x.toUInt8 y.toUInt8 255
  let bg := Rgba.ofStraight ⟨31,42,54,127⟩
  let ink := Image.ofFn 2 5 fun _ y => Rgba.ofStraight ⟨201,y.toUInt8,18,104⟩
  let d := DisplayList.image ink .nearest
  let out := Scroll.raster (Scroll.reference d) bg old (Image.ofFn_premul _ _ _) dy
  let fresh := frame d bg old
  let expected := Image.ofFn 3 5 fun x y =>
    let src := (y : Int) - dy
    if 0 ≤ src ∧ src < 5 then old.get x src else fresh.get x y
  out.bytes == expected.bytes

/-- Both directions, a single surviving row, no motion and no overlap. -/
def suite : Suite where
  name := "graphics.scroll"
  run := expect "copy overlap and replace exposed rows over translucent background"
    ([-12,-5,-4,-1,0,1,4,5,12].all checkShift)

end Tests.Graphics.Scroll
