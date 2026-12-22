import LeanGtk.Graphics.Fast.Border
import Tests.Kit.Suite

/-! # Analytic border masks (Plan.md §4.3 R-6, R-7, §8.4 P-1) -/

namespace Tests.Graphics.FastBorder
open LeanGtk

private def same (a b : Mask) : Bool :=
  a.x0 == b.x0 && a.y0 == b.y0 && a.w == b.w && a.h == b.h && a.data == b.data

private def box : Rect := ⟨2,3,34,27⟩
private def window : IRect := ⟨-5,-7,40,33⟩

private def rounded : Bool :=
  let es := DisplayList.edges {} Aff.id (DisplayList.borderPath box 8 2)
  let mask := FastBorder.border box 8 2 window
  let top := FastBorder.row es window {} 3
  let middle := FastBorder.row es window {} 15
  top.analytic && middle.analytic && mask.get 2 3 == 0 && mask.get 18 3 == 255 &&
    middle.sample 2 == 255 && middle.sample 18 == 0 && middle.sample 33 == 255 &&
    same mask (Raster.fill es .evenOdd window)

private def variants : Bool :=
  let cases : List (Rect × Len × Len) :=
    [(box,0,1),(box,8,2),(box,99,18),(box,8,0),(box,8,⟨-64⟩),
     (⟨1,1,1,5⟩,2,1),(⟨4,3,2,7⟩,1,2),(⟨0,0,1,6⟩,0,⟨16⟩),
     (⟨⟨-81⟩,⟨13⟩,⟨759⟩,⟨563⟩⟩,⟨123⟩,⟨47⟩)]
  cases.all fun (r,rad,width) =>
    [window,⟨4,3,10,13⟩,⟨20,7,19,6⟩,⟨44,3,52,17⟩].all fun clip =>
      [0,4,19].all fun samples =>
        let cfg : Raster.Config := {vSamples := samples}
        let expected := if r.IsEmpty ∨ width ≤ 0 then Mask.empty else
          Raster.fill (DisplayList.edges cfg Aff.id (DisplayList.borderPath r rad width))
            .evenOdd clip cfg
        same (FastBorder.border r rad width clip cfg) expected

private def vertical (x wind : Int) : Raster.Edge := ⟨x,0,x,256,wind⟩

-- Lengths 64 and 65 round to 129 when rounded separately. The combined
-- length is 129 subpixels, which rounds once to 128 coverage units.
private def subpixels : Bool :=
  let check := fun (b c : Int) (expected : UInt8) =>
    let es := #[vertical 0 1,vertical b (-1),vertical c 1,vertical 256 (-1)]
    let row := FastBorder.row es window {} 0
    row.analytic && row.sample 0 == expected &&
      same (FastBorder.fill es window) (Raster.fill es .evenOdd window)
  check 64 191 128 && check 128 128 255 && check 0 256 0

private def fallback : Bool :=
  let es := #[vertical 0 1,vertical 26 (-1),vertical 75 1,
    vertical 100 (-1),vertical 128 1,vertical 220 (-1)]
  !(FastBorder.row es window {} 0).analytic &&
    same (FastBorder.fill es window) (Raster.fill es .evenOdd window)

/-- Check the four-crossing case, exact rounding, degenerate geometry,
coincident edges and unsupported winding sequences. -/
def suite : Suite where
  name := "graphics.fastBorder"
  run := do
    let a ← expect "rounded inner and outer contours use analytic rows" rounded
    let b ← expect "clipped, fractional, nonpositive and collapsed borders" variants
    let c ← expect "two bands share one rounding and ties contribute no extra cells" subpixels
    let d ← expect "six-crossing row uses reference fallback" fallback
    return a+b+c+d

end Tests.Graphics.FastBorder
