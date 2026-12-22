import LeanGtk.Graphics.Fast.Bilinear
import Tests.Kit.Suite

/-! # Fixed-point filtering checks (Plan.md §4.3 R-8, §8.4 P-1) -/

namespace Tests.Graphics.FastBilinear
open LeanGtk LeanGtk.FastBilinear

private def image : Image :=
  Image.ofFn 3 2 fun x y =>
    Rgba.ofStraight ⟨(128*x).toUInt8, (255*y).toUInt8, 127, (85*(x+y)).toUInt8⟩

private def fractions : Bool := Id.run do
  unless channel 128 0 0 1 0 0 == 1 && channel 0 128 1 0 0 0 == 1 do return false
  for x in [:256] do
    for y in [:256] do
      let i := x.toUInt8
      let j := y.toUInt8
      unless channel i j 255 255 255 255 == 255 &&
          (channel i j 255 0 1 254).toNat == Image.bilinChan x y 255 0 1 254 do
        return false
  return true

private def edges : Bool := Id.run do
  for u in ([-1024,-1,0,127,128,129,255,256,639,640,767,768] : List Int) do
    for v in ([-128,0,1,127,128,129,255,384,512] : List Int) do
      unless sample image u v == Image.sampleBilinear image u v do return false
  -- A coordinate just outside the draw rounds to subpixel zero. A coordinate
  -- just inside the far edge rounds to the first subpixel outside the image.
  let shift := Aff.translate (1/2 + 1/1024) 0
  return sampleImageFast shift (0,1) image .bilinear == .transparent &&
    sampleImageFast shift (3,1) image .bilinear == image.get 2 1

private def draws : Bool := Id.run do
  -- S4 page scale and translated origin after a scroll, then a reflection.
  for t in [⟨3/2,0,0,3/2,48,-480⟩, ⟨-3/2,0,0,4/3,52,-480⟩] do
    let some g := FastNearest.prepare? t | return false
    for i in [:9] do
      for j in [:7] do
        let p : Px := ((i : Int)+47,(j : Int)-481)
        for f in [ImageFilter.nearest, .bilinear] do
          unless sampleGrid g p image f == DisplayList.sampleImage t p image f do return false
  for t in [Aff.scale 0 1, Aff.rotate 0 1, ⟨1,1/2,0,1,0,0⟩] do
    unless (FastNearest.prepare? t).isNone do return false
    for f in [ImageFilter.nearest, .bilinear] do
      unless sampleImageFast t (0,0) image f == DisplayList.sampleImage t (0,0) image f do
        return false
  return true

private def scale : Bool := Id.run do
  for lim in [Limits.default, {Limits.default with imageSide := 1}] do
    for w in [0,1,5,12] do
      let .ok a := scaleBilinear lim image w 7 | return false
      let .ok b := Image.scaleBilinear lim image w 7 | return false
      unless a.bytes == b.bytes && a.w == b.w && a.h == b.h do return false
  let .error (.limitExceeded .side 7 4) := scaleBilinear {Limits.default with side := 4}
      image 3 7 | return false
  return true

/-- Interpolation, clipping, prepared grids and standalone scaling. -/
def suite : Suite where
  name := "graphics.fastBilinear"
  run := do
    let a ← expect "all fraction pairs, maximum channels and half ties" fractions
    let b ← expect "clamped taps and half-open clip before subpixel rounding" edges
    let c ← expect "S4 grid, reflection, unsupported geometry and both filters" draws
    let d ← expect "checked scaling, oversized output and coordinate fallback" scale
    return a + b + c + d

end Tests.Graphics.FastBilinear
