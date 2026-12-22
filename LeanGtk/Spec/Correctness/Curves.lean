import LeanGtk.Anim.Curve

/-! # Interpolation and easing guarantees (Plan.md §4.8 A-1) -/

namespace LeanGtk.Spec

open Anim

/-- PRIMARY SPEC
For any two signed coordinates, interpolation starts and ends exactly at the
respective endpoints and stays between them in either direction (A-1). -/
def lerp_range : Prop :=
  ∀ a b : Int, lerp a b .zero = a ∧ lerp a b .one = b ∧
    ∀ t : Progress, min a b ≤ lerp a b t ∧ lerp a b t ≤ max a b

/-- PRIMARY SPEC
Every non-overshooting curve fixes both endpoints and sends all representable
unit times to the closed unit interval, including custom cubic controls (A-1). -/
def curve_range : Prop :=
  ∀ c : Curve, c.eval .zero = .zero ∧ c.eval .one = .one ∧
    ∀ t : Progress, 0 ≤ (c.eval t).units ∧ (c.eval t).units ≤ 65536

/-- SECONDARY SPEC
Before the final time, cubic inversion finds consecutive parameter ticks
whose exact horizontal coordinates bracket the requested time (A-1). -/
def curve_bisection : Prop :=
  ∀ a b t : Progress, t.units < 65536 →
    let u := Curve.parameter a b t
    u < 65536 ∧ Curve.coordinate a b u ≤ t.units * 65536^3 ∧
      t.units * 65536^3 < Curve.coordinate a b (u+1)

end LeanGtk.Spec
