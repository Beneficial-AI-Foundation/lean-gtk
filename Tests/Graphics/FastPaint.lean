import LeanGtk.Graphics.Fast.Paint
import Tests.Kit.Suite

/-! # Repeated gradient samples (Plan.md §4.3, §8.4 P-1) -/

namespace Tests.Graphics.FastPaint
open LeanGtk

private def blue := Rgba.ofRgb 20 50 211
private def red := Rgba.ofStraight ⟨202,17,49,127⟩
private def green := Rgba.ofRgb 35 182 91

-- Compare the entire table and both fallback ranges. Include a hard edge,
-- a reversal after the edge and interpolation across both ends of the unit interval.
private def checkRamp (xs : List (Int × Rgba)) : Bool :=
  let q := FastPaint.table xs
  q.colors.size == (if xs.length < 2 then 0 else 65537) &&
    ([-1000000,-131072,-65537,-1,65537,90000,131072,1000000] : List Int).all
      (fun t => q.lookup t == Gradient.ramp16 xs t) &&
    Fold.range 0 65537 true (fun ok i => ok && q.lookup i == Gradient.ramp16 xs i)

private def ramps (seed : Nat) : Bool :=
  let edge : Int := seed % 65536
  let hard := [(-65536,blue),(edge,red),(edge,green),(131072,blue)]
  let q := FastPaint.table hard
  q.lookup edge == red && checkRamp hard &&
    checkRamp [(-65536,red),(7,blue),(7,green),(1,red),(9,blue),(65536,green),(131072,red)] &&
    checkRamp [(65537,red),(-1,green),(0,blue)] &&
    checkRamp [] && checkRamp [(0,blue)]

private def samples (t : Aff) (paint : Paint) : Bool :=
  let op := FastPaint.prepare t paint
  Fold.range 0 64 true fun ok i =>
    let p : Px := (i- (28 : Int), 9 - (i%23 : Int))
    ok && op.sample p == DisplayList.samplePaint t p paint

private def paints (seed : Nat) : Bool :=
  let stops := [(-1/2,blue),(1/3,red),(1/3+1/262144,green),(4/3,red)]
  let axis : Aff := ⟨1,1/3,-1,2,(seed%9 : Nat),3⟩
  let rad : Gradient :=
    { shape := .radial ⟨1,2⟩ (19/2),stops,toGrad := .translate (-2) 7 }
  samples axis (.solid red) && samples axis (.gradient rad) &&
    samples axis (.linear ⟨-3,2⟩ ⟨20,7⟩ stops) &&
    samples (.scale 0 2) (.linear ⟨4,5⟩ ⟨4,5⟩ stops) &&
    samples .id (.radial ⟨1,2⟩ 0 stops) &&
    samples axis (.linear ⟨1,1⟩ ⟨8,1⟩ []) && samples .id (.radial ⟨1,0⟩ 5 [(0,green)])

/-- Exercise every in-range key, out-of-range fallbacks and real paint sampling. -/
def suite : Suite where
  name := "graphics.fastPaint"
  run := do
    let a ← expect "all fixed-point keys, duplicates, reversed stops and fallback" (ramps 32768)
    let b ← expect "prepared device-space solids, linear and radial gradients" (paints 11)
    return a+b

end Tests.Graphics.FastPaint
