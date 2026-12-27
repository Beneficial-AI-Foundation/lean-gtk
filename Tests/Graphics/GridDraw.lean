import LeanGtk.Graphics.Fast.GridDraw
import Tests.Kit.Suite

/-! # Transformed image operations (Plan.md §4.3 R-2, R-8, §8.4 P-1) -/

local notation "⟦" d "⟧" => LeanGtk.DisplayList.denote d

namespace Tests.Graphics.GridDraw
open LeanGtk LeanGtk.GridDraw

private def image : Image :=
  Image.ofFn 6 8 fun x y =>
    .ofStraight ⟨(x*39).toUInt8,(y*21).toUInt8,219,((x+2*y)%4*85).toUInt8⟩

private def agrees (d : DisplayList) (x y : Int) : Bool := Id.run do
  let op := (prepare d).val
  for j in [:16] do
    for i in [:15] do
      let p : Px := (x+i,y+j)
      for bg in [Rgba.transparent, .ofStraight ⟨212,9,82,71⟩, .ofRgb 11 240 255] do
        unless op p bg == ⟦d⟧ p bg do return false
  return true

private def pages : Bool := Id.run do
  -- Same 150% scale and device origin as the first page in S4.
  let m : Aff := ⟨3/2,0,0,3/2,48,-480⟩
  let r : IRect := ⟨51,-482,58,-470⟩
  for f in [ImageFilter.nearest, .bilinear] do
    let page := DisplayList.transform m (.image image f)
    let clipped := DisplayList.clip (.rect r) page
    unless (compile page).bounds == some ⟨48,-480,57,-468⟩ &&
        (compile clipped).bounds == some ⟨51,-480,57,-470⟩ &&
        agrees page 46 (-482) && agrees clipped 46 (-482) do return false
  return true

private def reflected : Bool := Id.run do
  -- Device centres on an exact reflected boundary belong to the lower
  -- source edge only. This shifts both integer endpoints by one.
  let reflection : Aff := ⟨-1,0,0,-1,1/2,1/2⟩
  for f in [ImageFilter.nearest, .bilinear] do
    let flip := DisplayList.transform reflection (.image image f)
    unless (compile flip).bounds == some ⟨-5,-7,1,1⟩ && agrees flip (-9) (-10) do return false
    let m : Aff := ⟨2/3,0,0,-5/4,-11/7,19/5⟩
    unless agrees (.transform m (.image image f)) (-5) (-8) do return false
    let tiny := Image.ofFn 0 3 fun _ _ => .transparent
    unless agrees (.transform m (.image tiny f)) (-5) (-8) do return false
  return true

private def fallback : Bool := Id.run do
  for m in [Aff.rotate 0 1, ⟨1,1/2,0,1,-3,0⟩, Aff.scale 0 1] do
    for f in [ImageFilter.nearest, .bilinear] do
      let d := DisplayList.transform m (.image image f)
      unless (compile d).bounds.isNone && agrees d (-8) (-2) &&
        agrees (.clip (.rect ⟨-2,0,4,7⟩) d) (-8) (-2) do return false
  return agrees (.opacityGroup 97 (.image image .bilinear)) (-1) (-2)

/-- Prepared draws compared with denotation on transparent and coloured backgrounds. -/
def suite : Suite where
  name := "graphics.gridDraw"
  run := do
    let a ← expect "150 percent page and fused rectangular clip" pages
    let b ← expect "reflected boundaries, fractional origins and empty images" reflected
    let c ← expect "rotation, shear, singular transform and opacity fallback" fallback
    return a + b + c

end Tests.Graphics.GridDraw
