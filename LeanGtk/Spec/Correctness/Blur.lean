import LeanGtk.Graphics.Blur

/-!
# Box blur and box shadows (Plan.md §4.3 R-11)

Statements about `Graphics/Blur.lean`. A box pass of radius `r` replaces each pixel by the
mean of the `2r + 1` coverage values of its window (`x - r … x + r` in its row for the
horizontal pass `Blur.hRef`, `y - r … y + r` in its column for the vertical pass `Blur.vRef`;
coverage is 0 outside the mask), rounded half up. One box filter `Blur.boxRef r` is a
horizontal pass followed by a vertical one. The blur `Blur.blur r₁ r₂ r₃` runs three box
filters with fast sliding-window passes; `Blur.blurR R` splits a blur radius `R` into three
box radii adding up to `R`.
-/

namespace LeanGtk.Spec

open LeanGtk LeanGtk.Blur

/-- PRIMARY SPEC
The blurred mask equals three exact box filters of the coverage (R-11): for all radii and
every mask, the fast blur (sliding-window passes) is the same mask as three reference box
filters applied in turn, each a horizontal then a vertical pass; and every pixel of every
reference pass, inside or outside its rectangle, is the exact mean of the `2r + 1` coverage
values of its window rounded half up, `roundHalf (sum / (2r + 1))`. -/
def blur_eq_three_box_filters : Prop :=
  (∀ (r₁ r₂ r₃ : Nat) (m : Mask), blur r₁ r₂ r₃ m = boxRef r₃ (boxRef r₂ (boxRef r₁ m))) ∧
  (∀ (r : Nat) (m : Mask), boxRef r m = vRef r (hRef r m)) ∧
  ∀ (r : Nat) (m : Mask) (x y : Int),
    (((hRef r m).get x y).toNat : Int) =
        roundHalf ((hSum r m x y : Rat) / ((2 * r + 1 : Nat) : Rat)) ∧
      (((vRef r m).get x y).toNat : Int) =
        roundHalf ((vSum r m x y : Rat) / ((2 * r + 1 : Nat) : Rat))

/-- PRIMARY SPEC
Blurred values stay in 0…255 (R-11): in every box pass, the window of `2r + 1` coverage
values sums to at most `255 · (2r + 1)`, and its rounded mean lies between 0 and 255, so each
pass stores its mean in a byte without wrap-around or clamping. -/
def blur_values_in_range : Prop :=
  ∀ (r : Nat) (m : Mask) (x y : Int),
    hSum r m x y ≤ 255 * (2 * r + 1) ∧ vSum r m x y ≤ 255 * (2 * r + 1) ∧
    0 ≤ roundHalf ((hSum r m x y : Rat) / ((2 * r + 1 : Nat) : Rat)) ∧
    roundHalf ((hSum r m x y : Rat) / ((2 * r + 1 : Nat) : Rat)) ≤ 255 ∧
    0 ≤ roundHalf ((vSum r m x y : Rat) / ((2 * r + 1 : Nat) : Rat)) ∧
    roundHalf ((vSum r m x y : Rat) / ((2 * r + 1 : Nat) : Rat)) ≤ 255

/-- PRIMARY SPEC
The blur is zero outside the shape's bounds grown by the blur radius (R-11): the mask blurred
by three box filters of radii `r₁`, `r₂`, `r₃` covers exactly the input mask's rectangle grown
by `r₁ + r₂ + r₃` pixels on every side and is 0 at every pixel outside it; the blur of radius
`R` used by shadows is 0 outside the input's rectangle grown by `R`. -/
def blur_zero_outside_grown_bounds : Prop :=
  (∀ (r₁ r₂ r₃ : Nat) (m : Mask),
    (blur r₁ r₂ r₃ m).bounds = grow m.bounds (r₁ + r₂ + r₃) ∧
    ∀ x y : Int, ¬ (grow m.bounds (r₁ + r₂ + r₃)).contains ⟨x, y⟩ →
      (blur r₁ r₂ r₃ m).get x y = 0) ∧
  ∀ (R : Nat) (m : Mask) (x y : Int), ¬ (grow m.bounds R).contains ⟨x, y⟩ →
    (blurR R m).get x y = 0

end LeanGtk.Spec
