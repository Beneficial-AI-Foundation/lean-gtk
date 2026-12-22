import LeanGtk.Anim.Curve
import Tests.Kit.Suite

/-! # Fixed-point easing samples (Plan.md §4.8 A-1, §5.6) -/

namespace Tests.Anim.Curve

open LeanGtk.Anim

private def half : Progress := .ratio 1 2

private def timing : Bool :=
  Progress.ratio 0 0 == .one && Progress.ratio 0 2 == .zero &&
    (Progress.ratio 2 3).units == 43690 && Progress.ratio 3 3 == .one &&
    Progress.ratio 4 3 == .one && Progress.ofUnits 99999 == .one

private def signed : Bool :=
  lerp (-9) 2 half == -3 && lerp 2 (-9) half == -3 &&
    lerp (-8) 4 (.ratio 1 4) == -5 && lerp 100 (-20) (.ratio 3 4) == 10 &&
    lerp (2^90) (-(2^90)) half == 0

private def presets : Bool :=
  let t := Progress.ratio 1 4
  let a := Curve.easeIn.eval t
  let b := Curve.easeOut.eval t
  let c := Curve.easeInOut.eval t
  Curve.linear.eval t == t && a.units < t.units && t.units < b.units &&
    c.units < t.units && Curve.easeInOut.eval half == half &&
    (Curve.easeInOut.eval (.ratio 3 4)).units + c.units == 65536

-- x(u) = u³ and y(u) = 1 - (1-u)³, so x(1/2) = 1/8 and y(1/2) = 7/8.
private def inverse : Bool :=
  let c := Curve.cubic .zero .one .zero .one
  let t := Progress.ratio 1 8
  Curve.parameter .zero .zero t == 32768 && c.eval t == .ratio 7 8 &&
    (Curve.cubic .one .zero .zero .one).eval half == half &&
    c.eval .zero == .zero && c.eval .one == .one

/-- Check signed rounding, normalized time, presets and a nonuniform cubic. -/
def suite : Suite where
  name := "anim.curve"
  run := do
    let a ← expect "progress and deadlines" timing
    let b ← expect "nearest with ties upwards, signed and large coordinates" signed
    let c ← expect "linear and cubic presets" presets
    let d ← expect "exact inversion and flat tangents" inverse
    return a+b+c+d

end Tests.Anim.Curve
