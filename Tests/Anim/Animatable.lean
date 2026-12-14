import LeanGtk.Anim.Animatable
import Tests.Kit.Suite

/-! # Interpolation at the native coordinate and color precision (Plan.md §4.8, §6.3) -/
namespace Tests.Anim.Animatable
open LeanGtk LeanGtk.Anim LeanGtk.Animatable

private def midpoint := Curve.easeInOut.eval (.ratio 1 2)

private def geometry : Bool :=
  let a : Point := ⟨⟨-9⟩,⟨10⟩⟩
  let b : Point := ⟨⟨2⟩,⟨-7⟩⟩
  let size : Size := ⟨20,40⟩
  let empty : Rect := ⟨10,6,10,6⟩
  let full : Rect := ⟨4,2,36,18⟩
  interpolate a b midpoint == ⟨⟨-3⟩,⟨2⟩⟩ &&
    interpolate b a midpoint == interpolate a b midpoint &&
    interpolate size ⟨12,60⟩ (.ratio 1 4) == ⟨18,45⟩ &&
    interpolate empty full .zero == empty && interpolate empty full .one == full &&
    interpolate empty full midpoint == ⟨7,4,23,12⟩ &&
    sample (0 : Len) 16 (-8192) == Len.ofPx (-2) &&
    sample (0 : Len) 16 73728 == 18 && sample a a 131072 == a

private def colors : Bool :=
  let red := Rgba.ofRgb 255 0 0
  let blue := Rgba.ofStraight ⟨0,0,255,64⟩
  let blend := interpolate red blue midpoint
  let fade := interpolate red Rgba.transparent midpoint
  blend.r == 128 && blend.g == 0 && blend.b == 32 && blend.a == 160 &&
    fade.r == 128 && fade.a == 128 &&
    interpolate (255 : UInt8) 0 midpoint == 128 &&
    sample (50 : UInt8) 200 (-1) == 50 && sample (200 : UInt8) 100 131072 == 100 &&
    sample red blue (-32768) == red && sample red blue 98304 == blue

-- A deliberately invalid sampler. Retain valid interior output while rejecting
-- out-of-range results, changed stationary values and incorrect endpoints.
private def custom : Bool :=
  let d : LeanGtk.Animatable Int := { sample := fun _ _ _ => 7, components := [id] }
  letI := d.clamped
  interpolate (10 : Int) 20 midpoint == 10 && interpolate (9 : Int) 1 midpoint == 7 &&
    interpolate (10 : Int) 0 .zero == 10 && interpolate (10 : Int) 0 .one == 0 &&
    sample (2 : Int) 2 20000 == 2 && sample (5 : Int) 8 70000 == 8

/-- Check signed geometry, premultiplied blending, opacity and the custom wrapper. -/
def suite : Suite where
  name := "anim.animatable"
  run := do
    let a ← expect "native coordinates and signed spring displacement" geometry
    let b ← expect "alpha and premultiplied channels" colors
    let c ← expect "unchecked interpolation guard" custom
    return a+b+c
end Tests.Anim.Animatable
