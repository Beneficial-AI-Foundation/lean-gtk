import LeanGtk.Graphics.Fast.PathInt

/-!
# Rounded-rectangle paths with fewer `Rat` operations (Plan.md §3.5, §4.12 P-1, §8.4)

`Path.ofRoundedRect` writes seventeen points whose coordinates take only four values per axis, and
computes each of them anew. `ofRoundedRect` here computes each value once, and none at all for a
plain rectangle (radius at most 0), whose points are the corners. `Len.toRat` divides by 64
through two greatest common divisors; `dyadic` halves instead. The path is the same, term for
term (`ofRoundedRect_eq_fast`, `@[csimp]`).
-/

namespace LeanGtk.Raster.PathInt

open LeanGtk

/-- `n / 2ᵏ` in lowest terms, by halving, for `d = 2ᵏ`. -/
def dyadic (n : Int) : (k d : Nat) → d = 2 ^ k → Rat
  | 0, _, _ => ⟨n, 1, by decide, Nat.coprime_one_right _⟩
  | k + 1, d, h =>
    if e : n % 2 = 0 then dyadic (n / 2) k (d / 2) (by rw [h, Nat.pow_succ]; omega)
    else ⟨n, d, by rw [h]; exact Nat.ne_of_gt (Nat.pow_pos (by decide)), by
      rw [h]
      apply Nat.Coprime.pow_right
      show Nat.gcd n.natAbs 2 = 1
      rw [Nat.gcd_comm, Nat.gcd_rec, show n.natAbs % 2 = 1 by omega]
      decide⟩

/-- Halving gives the exact quotient. -/
theorem dyadic_eq (n : Int) (k d : Nat) (h : d = 2 ^ k) :
    dyadic n k d h = (n : Rat) / (d : Rat) := by
  induction k generalizing n d with
  | zero =>
    subst h
    show (n : Rat) = (n : Rat) / ((2 ^ 0 : Nat) : Rat)
    simp only [Nat.pow_zero, Rat.natCast_ofNat]; grind
  | succ k ih =>
    unfold dyadic
    split
    · rename_i e
      rw [ih]
      have hn : (n : Rat) = 2 * ((n / 2 : Int) : Rat) := by
        have : n = 2 * (n / 2) := by omega
        conv => lhs; rw [this]
        simp only [Rat.intCast_mul, Rat.intCast_ofNat]
      have hd : (d : Rat) = 2 * ((d / 2 : Nat) : Rat) := by
        have : d = 2 * (d / 2) := by rw [h, Nat.pow_succ]; omega
        conv => lhs; rw [this]
        simp only [Rat.natCast_mul, Rat.natCast_ofNat]
      have p : ((d / 2 : Nat) : Rat) ≠ 0 := by
        have q : 0 < d / 2 := by
          have := Nat.pow_pos (a := 2) (n := k) (by decide)
          rw [h, Nat.pow_succ]; omega
        have := Rat.natCast_lt_natCast.mpr q
        simp only [Rat.natCast_ofNat] at this; grind
      rw [hn, hd]; grind
    · rw [← Rat.mkRat_eq_div]
      exact (Rat.mkRat_self _).symm

/-- `Len.toRat` by halving. -/
@[inline] def toRat (x : Len) : Rat := dyadic x.units 6 64 (by decide)

/-- Halving a length gives its exact value. -/
theorem toRat_eq (x : Len) : toRat x = x.toRat := by
  rw [toRat, dyadic_eq, Len.toRat]; rfl

/-- The closed subpath of `Path.roundedRect` from its coordinate values: outer edges `x0`, `x1`,
arc ends `xa`, `xb` and arc controls `xc`, `xd`, and the same for `y`. -/
@[inline] def corners (x0 xa xd xc xb x1 y0 ya yd yc yb y1 : Rat) : Path :=
  ⟨#[.moveTo ⟨xa, y0⟩, .lineTo ⟨xb, y0⟩, .cubicTo ⟨xc, y0⟩ ⟨x1, yd⟩ ⟨x1, ya⟩,
    .lineTo ⟨x1, yb⟩, .cubicTo ⟨x1, yc⟩ ⟨xc, y1⟩ ⟨xb, y1⟩,
    .lineTo ⟨xa, y1⟩, .cubicTo ⟨xd, y1⟩ ⟨x0, yc⟩ ⟨x0, yb⟩,
    .lineTo ⟨x0, ya⟩, .cubicTo ⟨x0, yd⟩ ⟨xd, y0⟩ ⟨xa, y0⟩, .close]⟩

/-- `Path.ofRoundedRect` with every coordinate computed once. -/
def ofRoundedRect (r : Rect) (radius : Len) : Path :=
  let x0 := toRat r.x0
  let y0 := toRat r.y0
  let x1 := toRat r.x1
  let y1 := toRat r.y1
  if radius.units ≤ 0 then corners x0 x0 x0 x1 x1 x1 y0 y0 y0 y1 y1 y1
  else
    let q := Path.clampRadius (toRat (r.x1 - r.x0)) (toRat (r.y1 - r.y0)) (toRat radius)
    let k := Path.kappa * q
    let xa := x0 + q
    let xb := x1 - q
    let ya := y0 + q
    let yb := y1 - q
    corners x0 xa (xa - k) (xb + k) xb x1 y0 ya (ya - k) (yb + k) yb y1

private theorem clamp_zero (w h r : Rat) (hr : r ≤ 0) : Path.clampRadius w h r = 0 := by
  unfold Path.clampRadius
  have : min r (min (max 0 w) (max 0 h) / 2) ≤ 0 := by grind
  grind

/-- **The same path, term for term**, for every rectangle and radius (P-1). -/
@[csimp] theorem ofRoundedRect_eq_fast : @Path.ofRoundedRect = @ofRoundedRect := by
  funext r radius
  have ex : r.x0.toRat + (r.x1 - r.x0).toRat = r.x1.toRat := by rw [Len.toRat_sub]; grind
  have ey : r.y0.toRat + (r.y1 - r.y0).toRat = r.y1.toRat := by rw [Len.toRat_sub]; grind
  unfold ofRoundedRect Path.ofRoundedRect Path.roundedRect
  simp only [toRat_eq, ex, ey]
  split
  · rename_i h
    have hr : radius.toRat ≤ 0 := by
      have z := Rat.intCast_le_intCast.mpr h
      simp only [Rat.intCast_ofNat] at z
      rw [Len.toRat]; grind
    rw [clamp_zero _ _ _ hr]
    simp only [Rat.mul_zero, Rat.add_zero, Rat.sub_eq_add_neg, Rat.neg_zero]
    rfl
  · rfl

end LeanGtk.Raster.PathInt
