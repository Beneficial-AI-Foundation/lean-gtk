import LeanGtk.Core.Scale

/-!
# Rounding lengths and edges without `Rat` normalisation (Plan.md §3.5, §4.1 G-4, §4.12 P-1, §8.4)

`Scale.edge` turns a length into device pixels in `Rat`: one division, one product and one sum,
each brought to lowest terms, then a floor. The floor of a fraction does not depend on how the
fraction is written (`floor_of_eq`), so the numerator and denominator can be multiplied out and
divided once. The same holds for `roundHalf` and `Len.ofRat`.

The arithmetic is on `Int`, which Lean evaluates in machine words while the values are small and
exactly beyond that, so there is no range condition and no fallback.

The three equations hold for all inputs and are `@[csimp]`: compiled code that imports this file
runs the fast versions. The definitions in `Core/Len.lean` and `Core/Scale.lean` remain the
specification.
-/

namespace LeanGtk.EdgeInt

/-- A rational times its denominator is its numerator. -/
private theorem mul_den' (q : Rat) : q * (q.den : Rat) = (q.num : Rat) := by
  have h : (q.num : Rat) / (q.den : Rat) = q := by rw [← Rat.mkRat_eq_div, Rat.mkRat_self]
  have hne : (q.den : Rat) ≠ 0 := by
    have := Rat.natCast_lt_natCast.mpr q.den_pos; simp at this; grind
  generalize (q.den : Rat) = d at *
  rw [← h]; grind

/-- **The floor ignores the representation**: it can be computed from any fraction `a / d` equal
to `q`, reduced or not. -/
theorem floor_of_eq {q : Rat} {a d : Int} (hd : 0 < d) (h : q * (d : Rat) = (a : Rat)) :
    q.floor = a / d := by
  have hd' : (0 : Rat) < (d : Rat) := by simpa using Rat.intCast_lt_intCast.mpr hd
  have key (n : Int) : n ≤ q.floor ↔ n ≤ a / d := by
    rw [Rat.le_floor_iff, Int.le_ediv_iff_mul_le hd, ← Rat.intCast_le_intCast, Rat.intCast_mul, ← h]
    exact ⟨fun k => Rat.mul_le_mul_of_nonneg_right k (Rat.le_of_lt hd'),
      fun k => Rat.le_of_mul_le_mul_right k hd'⟩
  exact Int.le_antisymm ((key _).mp (Int.le_refl _)) ((key _).mpr (Int.le_refl _))

/-- **Rounding ignores the representation**: `roundHalf q` from any fraction `a / d` equal to
`q`. -/
theorem roundHalf_of_eq {q : Rat} {a d : Int} (hd : 0 < d) (h : q * (d : Rat) = (a : Rat)) :
    LeanGtk.roundHalf q = (2 * a + d) / (2 * d) := by
  unfold LeanGtk.roundHalf
  apply floor_of_eq (by omega)
  simp only [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_ofNat, ← h]
  grind

/-- `LeanGtk.roundHalf` with one integer division. -/
def roundHalf (q : Rat) : Int :=
  let d : Int := q.den
  (2 * q.num + d) / (2 * d)

/-- Integer rounding is the reference rounding, for every rational (G-4, P-1). -/
@[csimp] theorem roundHalf_eq_fast : @LeanGtk.roundHalf = @roundHalf := by
  funext q
  exact roundHalf_of_eq (by have := q.den_pos; omega) (by rw [Rat.intCast_natCast]; exact mul_den' q)

/-- `Len.ofRat` with one integer division. -/
def ofRat (q : Rat) : Len :=
  let d : Int := q.den
  ⟨(128 * q.num + d) / (2 * d)⟩

/-- The nearest length is the reference one, for every rational (G-4, P-1). -/
@[csimp] theorem ofRat_eq_fast : @Len.ofRat = @ofRat := by
  funext q
  have h : q * 64 * (((q.den : Nat) : Int) : Rat) = ((64 * q.num : Int) : Rat) := by
    rw [Rat.intCast_natCast, Rat.intCast_mul, ← mul_den' q, Rat.intCast_ofNat]; grind
  unfold Len.ofRat ofRat
  rw [roundHalf_of_eq (by have := q.den_pos; omega) h, ← Int.mul_assoc]
  rfl

/-- `Scale.edge` with one integer division: `u/64 · n/d` rounded is `(2un + 64d) / 128d`. -/
def edge (s : Scale) (x : Len) : Int :=
  let d : Int := 64 * (s.factor.den : Int)
  (2 * (x.units * s.factor.num) + d) / (2 * d)

/-- The snapped edge is the reference one, for every scale and length (G-3, P-1). -/
@[csimp] theorem edge_eq_fast : @Scale.edge = @edge := by
  funext s x
  unfold Scale.edge snap Scale.toDevicePx Len.toRat edge
  apply roundHalf_of_eq (by have := s.factor.den_pos; omega)
  rw [Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_natCast, ← mul_den' s.factor, Rat.intCast_ofNat]
  grind

end LeanGtk.EdgeInt
