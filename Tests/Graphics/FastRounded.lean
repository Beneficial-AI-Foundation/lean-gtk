import LeanGtk.Graphics.Fast.Rounded
import Tests.Kit.Suite

/-! # Compiled rounded interval coverage (Plan.md §4.3 R-7, §8.4 P-1) -/

namespace Tests.Graphics.FastRounded
open LeanGtk

private def same (a b : Mask) : Bool :=
  a.x0 == b.x0 && a.y0 == b.y0 && a.w == b.w && a.h == b.h && a.data == b.data

private def box : Rect := ⟨2,3,34,27⟩
private def window : IRect := ⟨-5,-7,40,33⟩

private def corners : Bool :=
  let es := DisplayList.edges {} Aff.id (Path.ofRoundedRect box 8)
  let mask := FastRounded.rounded box 8 window
  let top := FastRounded.row es .nonzero window {} 3
  let bottom := FastRounded.row es .nonzero window {} 26
  let partialPixel := fun x =>
    let v := top.sample x
    v != 0 && v != 255
  top.analytic && bottom.analytic && (List.range 8).any (fun i => partialPixel (2+i : Nat)) &&
    mask.get 2 3 == 0 && mask.get 18 3 == 255 && mask.get 18 15 == 255 &&
    same mask (Raster.fill es .nonzero window)

private def variants : Bool :=
  let cases : List (Rect × Len) :=
    [(box,0),(box,1),(box,99),(box,⟨-64⟩),(⟨-2,3,7,3⟩,1),
      (⟨⟨-81⟩,⟨13⟩,⟨759⟩,⟨563⟩⟩,⟨123⟩)]
  cases.all fun (r,rad) =>
    [window,⟨4,3,10,13⟩,⟨20,7,19,6⟩,⟨44,3,52,17⟩].all fun clip =>
      [0,4,19].all fun samples =>
        let cfg : Raster.Config := {vSamples := samples}
        let es := DisplayList.edges cfg Aff.id (Path.ofRoundedRect r rad)
        same (FastRounded.rounded r rad clip cfg) (Raster.fill es .nonzero clip cfg)

private def fallback : Bool :=
  let es := DisplayList.edges {} Aff.id (DisplayList.borderPath box 8 2)
  !(FastRounded.row es .evenOdd window {} 15).analytic &&
    same (FastRounded.fill es .evenOdd window) (Raster.fill es .evenOdd window)

/-- Check partial coverage on curved analytic rows, clip variants and
the four-crossing fallback on the middle of an inward border. -/
def suite : Suite where
  name := "graphics.fastRounded"
  run := do
    let a ← expect "radius-eight partial corner pixels on analytic rows" corners
    let b ← expect "clipped, fractional, clamped, empty and degenerate rounded masks" variants
    let c ← expect "four-crossing border rows retain exact even-odd coverage" fallback
    return a+b+c

end Tests.Graphics.FastRounded
