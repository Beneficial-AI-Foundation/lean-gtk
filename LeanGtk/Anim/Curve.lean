/-!
# Fixed-point easing (Plan.md §3.5, §4.8 A-1, §5.6)

Progress is measured in 1/65536 units. Bézier control coordinates are in the
unit square. Bisection compares exact scaled integers, so even near a flat
tangent it doesn't lose the fractional part of the horizontal coordinate.
-/

namespace LeanGtk.Anim

/-- A closed unit interval on a grid with sixteen fractional bits. -/
structure Progress where
  units : Nat
  bound : units ≤ 65536
  deriving Repr, DecidableEq

namespace Progress

/-- Start of a transition. -/
def zero : Progress := ⟨0, by decide⟩

/-- End of a transition. -/
def one : Progress := ⟨65536, by decide⟩

/-- Saturate at the upper endpoint. -/
def ofUnits (n : Nat) : Progress := ⟨min n 65536, Nat.min_le_right ..⟩

/-- Truncate fractional ticks until the deadline. Zero duration completes immediately. -/
def ratio (elapsed duration : Nat) : Progress :=
  if elapsed < duration then ofUnits (elapsed * 65536 / duration) else one

/-- The first sample of a positive duration starts at zero. -/
@[simp] theorem ratio_zero {duration : Nat} (h : 0 < duration) :
    ratio 0 duration = zero := by
  simp [ratio, h, ofUnits, zero]

/-- Samples at and beyond the deadline are exactly one. -/
theorem ratio_end {elapsed duration : Nat} (h : duration ≤ elapsed) :
    ratio elapsed duration = one := by
  simp [ratio, Nat.not_lt.mpr h]

end Progress

/-- Signed interpolation rounded once, nearest with ties towards positive infinity. -/
def lerp (a b : Int) (t : Progress) : Int :=
  a + ((b - a) * t.units + 32768) / 65536

/-- Interpolation starts at its source. -/
@[simp] theorem lerp_zero (a b : Int) : lerp a b .zero = a := by
  simp [lerp, Progress.zero]

/-- Interpolation ends at its target. -/
@[simp] theorem lerp_one (a b : Int) : lerp a b .one = b := by
  simp [lerp, Progress.one]
  omega

/-- Interpolating identical values is constant. -/
@[simp] theorem lerp_self (a : Int) (t : Progress) : lerp a a t = a := by
  simp [lerp]

/-- Both endpoint orders give an inclusive range, even for negative coordinates. -/
theorem lerp_bounds (a b : Int) (t : Progress) :
    min a b ≤ lerp a b t ∧ lerp a b t ≤ max a b := by
  have h := t.bound
  have lo : (0 : Int) ≤ t.units := by omega
  have hi : (t.units : Int) ≤ 65536 := by omega
  unfold lerp
  by_cases hdir : 0 ≤ b - a
  · have := Int.mul_le_mul_of_nonneg_left hi hdir
    have := Int.mul_nonneg hdir lo
    omega
  · have hneg : b - a ≤ 0 := by omega
    have := Int.mul_le_mul_of_nonpos_left hneg hi
    have := Int.mul_le_mul_of_nonpos_left hneg lo
    omega

/-- Non-overshooting easing functions with unit-square cubic controls. -/
inductive Curve where
  /-- Constant speed. -/
  | linear
  /-- Start slowly. -/
  | easeIn
  /-- End slowly. -/
  | easeOut
  /-- Start and end slowly. -/
  | easeInOut
  /-- A cubic Bézier curve from (0,0) to (1,1) with these two control points, as in CSS
  `cubic-bezier`. -/
  | cubic (x₁ y₁ x₂ y₂ : Progress)
  deriving Repr, DecidableEq

namespace Curve

/-- Bernstein coordinate in units of 1/65536⁴, for parameter ticks in 0…65536
and fixed endpoints 0 and 1. -/
def coordinate (a b : Progress) (u : Nat) : Nat :=
  let v := 65536 - u
  3 * v * v * u * a.units + 3 * v * u * u * b.units + u * u * u * 65536

/-- Even before rounding or saturation, the exact scaled coordinate lies
within the unit interval. This also covers reversed and coincident controls. -/
theorem coordinate_bound (a b : Progress) (u : Nat) (hu : u ≤ 65536) :
    coordinate a b u ≤ 65536^4 := by
  let v := 65536 - u
  have hv : v + u = 65536 := Nat.sub_add_cancel hu
  calc
    _ ≤ 3 * v * v * u * 65536 + 3 * v * u * u * 65536 + u * u * u * 65536 :=
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ a.bound)
        (Nat.mul_le_mul_left _ b.bound)) (Nat.le_refl _)
    _ ≤ 3 * v * v * u * 65536 + 3 * v * u * u * 65536 + u * u * u * 65536 +
        v * v * v * 65536 := Nat.le_add_right ..
    _ = (v + u)^3 * 65536 := by grind
    _ = _ := by rw [hv]

private def bisect (f : Nat → Nat) (x : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | n+1, lo, hi =>
    let mid := (lo + hi) / 2
    if f mid ≤ x then bisect f x n mid hi else bisect f x n lo mid

private theorem bisect_bracket (f : Nat → Nat) (x n lo hi : Nat)
    (hlo : f lo ≤ x) (hhi : x < f hi) (hw : hi = lo + 2^n) :
    let u := bisect f x n lo hi
    lo ≤ u ∧ u < hi ∧ f u ≤ x ∧ x < f (u+1) := by
  induction n generalizing lo hi with
  | zero =>
    simp only [Nat.pow_zero] at hw
    subst hi
    exact ⟨Nat.le_refl _, Nat.lt_succ_self _, hlo, hhi⟩
  | succ n ih =>
    rw [Nat.pow_succ] at hw
    simp only [bisect]
    split
    · rename_i h
      obtain ⟨l, r, a, b⟩ := ih _ _ h hhi (by omega)
      exact ⟨by omega, r, a, b⟩
    · rename_i h
      obtain ⟨l, r, a, b⟩ := ih _ _ hlo (Nat.lt_of_not_ge h) (by omega)
      exact ⟨l, by omega, a, b⟩

-- Converting a 65536⁴-scaled coordinate back to grid ticks divides by
-- 65536³. Keep the divisor and half-up rounding offset in closed terms.
@[noinline] private def tickDivisor : Nat := 65536^3
@[noinline] private def roundingOffset : Nat := tickDivisor / 2

/-- Parameter at the lower edge of the final interval of the horizontal search. -/
def parameter (x₁ x₂ t : Progress) : Nat :=
  bisect (coordinate x₁ x₂) (t.units * tickDivisor) 16 0 65536

/-- Sixteen halvings suffice. The adjacent grid points straddle the desired time.
The endpoint at one is handled directly by the evaluator. -/
theorem parameter_bracket (x₁ x₂ t : Progress) (ht : t.units < 65536) :
    let u := parameter x₁ x₂ t
    u < 65536 ∧ coordinate x₁ x₂ u ≤ t.units * 65536^3 ∧
      t.units * 65536^3 < coordinate x₁ x₂ (u+1) := by
  refine (bisect_bracket (coordinate x₁ x₂) (t.units * 65536^3) 16 0 65536 ?_ ?_ rfl).2
  · simp [coordinate]
  · simp [coordinate]
    omega

private def sample (x₁ y₁ x₂ y₂ t : Progress) : Progress :=
  if t.units = 0 then .zero
  else if h : t.units = 65536 then .one
  else
    let u := parameter x₁ x₂ t
    -- Pick the closer of the two horizontal samples, resolving ties upwards.
    let sum := coordinate x₁ x₂ u + coordinate x₁ x₂ (u+1)
    let nearest := if 2 * t.units * tickDivisor < sum then u else u+1
    let y := coordinate y₁ y₂ nearest
    ⟨(y + roundingOffset) / tickDivisor, by
      unfold roundingOffset tickDivisor
      have ht := t.bound
      have hu : u < 65536 := (parameter_bracket x₁ x₂ t (by omega)).1
      have hy : y ≤ 65536^4 := coordinate_bound y₁ y₂ nearest (by
        unfold nearest
        split <;> omega)
      omega⟩

/-- Evaluate at normalized elapsed time. Presets use the standard cubic
control abscissae 0.42 and 0.58 rounded to the nearest grid point. -/
def eval (c : Curve) (t : Progress) : Progress :=
  match c with
  | .linear => t
  | .easeIn => sample (.ofUnits 27525) .zero .one .one t
  | .easeOut => sample .zero .zero (.ofUnits 38011) .one t
  | .easeInOut => sample (.ofUnits 27525) .zero (.ofUnits 38011) .one t
  | .cubic a b d e => sample a b d e t

/-- Easing fixes zero, including degenerate horizontal tangents. -/
@[simp] theorem eval_zero (c : Curve) : c.eval .zero = .zero := by
  cases c <;> rfl

/-- Easing fixes one independently of the search resolution. -/
@[simp] theorem eval_one (c : Curve) : c.eval .one = .one := by
  cases c <;> rfl

end Curve
end LeanGtk.Anim
