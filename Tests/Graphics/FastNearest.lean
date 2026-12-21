import LeanGtk.Graphics.Fast.Nearest
import LeanGtk.Widgets.PixelView
import Tests.Kit.Suite

/-! # Device-centre sampling against real PixelView draws (Plan.md §4.3 R-8, §8.4 P-1) -/

namespace Tests.Graphics.FastNearest
open LeanGtk LeanGtk.FastNearest

private def image := Image.ofFn 4 3 fun x y =>
  if x == 2 && y == 1 then .transparent else .ofRgb x.toUInt8 y.toUInt8 173

private def agrees (t : Aff) (p : Px) (filter : ImageFilter) : Bool :=
  sampleImageFast t p image filter == DisplayList.sampleImage t p image filter

private def view (mode : PixelScaling) (w h : Nat) : Bool := Id.run do
  let rect : IRect := ⟨-5,7,-5+w,7+h⟩
  let .container [.transform t (.image img .nearest)] := PixelView.draw image mode .transparent rect
    | return false
  let some g := prepare? t | return false
  if mode == .integerNearest then
    unless g.x.step == 1 && g.y.step == 1 && g.x.divisor == 3 && g.y.divisor == 3 do
      return false
  for y in [:h+2] do
    for x in [:w+2] do
      let i := (x : Int) - 1
      let j := (y : Int) - 1
      let p := (i-5, j+7)
      let expected := image.get (i * 4 / w) (j * 3 / h)
      unless g.sample p img == expected && agrees t p .nearest do return false
  return true

private def matrixCases : Bool := Id.run do
  for t in [Aff.id, ⟨-3/2,0,0,2/3,13/4,-7/5⟩, ⟨2/7,0,0,-5/8,-3/7,4/3⟩] do
    let some g := prepare? t | return false
    for x in [:13] do
      for y in [:13] do
        let p : Px := ((x : Int) - 6, (y : Int) - 6)
        let q := DisplayList.localPoint t p
        unless g.x.value p.1 == q.x && g.y.value p.2 == q.y &&
          agrees t p .nearest && agrees t p .bilinear do return false
  return true

private def fallback : Bool := Id.run do
  for t in [Aff.rotate 0 1, ⟨1,0,1/2,1,-1,0⟩, Aff.scale 0 1] do
    if (prepare? t).isSome then return false
    for p in [(0,0),(-1,1),(2,1),(4,3)] do
      unless agrees t p .nearest && agrees t p .bilinear do return false
  return true

/-- Exact grid selection, boundary samples and unsupported transforms. -/
def suite : Suite where
  name := "graphics.fastNearest"
  run := do
    let a ← expect "translated PixelView integer 3× with unit numerator stride"
      (view .integerNearest 12 9)
    let b ← expect "PixelView fractional resize, transparent padding" (view .nearest 7 2)
    let c ← expect "reflections and rational translations preserve subpixel points" matrixCases
    let d ← expect "rotation, shear and singular fallback" fallback
    return a + b + c + d

end Tests.Graphics.FastNearest
