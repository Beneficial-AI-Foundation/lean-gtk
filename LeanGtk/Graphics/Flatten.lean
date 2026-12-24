import LeanGtk.Core.Limits
import LeanGtk.Core.Scale
import LeanGtk.Graphics.Path

/-!
# Bézier flattening (Plan.md §3.5, §4.2 G-5, §6.3 item 9; task 2.1)

Paths (`Graphics/Path.lean`, exact `Rat` points) become polygon edges in device subpixel
units (`Int`, 1/256 device pixel, `LeanGtk.subpxPerPx`), the input of the scanline filler
(task 2.3) and the stroker (task 2.4).

**Ported** from safe-pdf `SafePdf/Core/Raster/Fill.lean` at commit
`c5e694d63eff613103037b9c273ecb072ad8a8ba` (MIT, same organisation; recorded in
`docs/ported-code.md`): sections 1–4 below are safe-pdf's sections 1–4 (the ℚ model of a cubic
and the flattening bound; exact integer subdivision points with the 64-bit kernels; device
paths; flattening to edges), definitions and proofs unchanged apart from the namespace, with
the 64-bit helpers `fits31`, `fdivW`, `bmod64`, `fits31_iff`, `toInt64_toInt`, `fdivW_toInt`
copied from safe-pdf `SafePdf/Core/Content/GState.lean`. safe-pdf's content stage (`Fixed`
points of a PDF content stream, `ofContentPath`, the `IAff` 64-bit point mapping, `gcdW`,
`lcmW`) is replaced by section 5: a `Path` over `Rat` goes through an exact `Aff` (logical →
device pixels) and is rounded once per point (`toSub`). `Config` keeps only the fields of the
flattener, filler and stroker, with safe-pdf's default values; `Config.ofLimits` builds it from
`LeanGtk.Limits`, and `Config.ofLimits_default` shows the defaults agree. The device rectangle is lean-gtk's `IRect` (same field names as safe-pdf's).

## Pipeline

1. **Device path** (`DPath = Array DSeg`). `DPath.ofPath lim t p` maps every point of `p`
   through `t` and rounds it to subpixels (`toSub`, nearest, halves up), clamped to `±lim`.
   A quadratic becomes the cubic with controls `p0 + 2/3(c − p0)`, `p2 + 2/3(c − p2)`
   (`elevate`), computed in `Rat` (after the exact transform) before rounding: degree elevation
   is exact (`quad_elevate_exact`).
2. **Flattening** (`flatten`) turns the device path into polygon edges (`Edge`, oriented
   top-to-bottom with a winding sign; horizontal edges are dropped; every subpath is closed, as
   filling needs). A cubic is split into `n` uniform parameter steps, its points computed
   exactly in `Int` (`bezNum`, `bezNum_eq`) and rounded once (`roundDivI_err`). `n` is the least
   `n ≥ 1` with `3·M ≤ 4·tol·n²` (`segCount`, `segCount_spec`), where `M` is the largest absolute
   second difference of the control polygon (`flatness`), capped at `Config.segCap`. Curves
   whose control hull lies entirely on one side of the clip window become their chord (exact
   for the coverage inside the window).

## What is proven (G-5)

* **Error bound over ℚ** (`flatten_err`, from `bez_sub_chord`): on step `k` of `n`, every curve
  point `B(t)` is within `3·M/(4·n²)` of the chord point at the same parameter, per coordinate.
  With the chosen `n` (unless the cap was hit) that bound is `≤ tol` (`segCount_spec`,
  `segCount_tol_of_cap`, `flatten_err_tol`); `cubic_flatten_err` puts the three together for a
  device cubic. The implemented vertices are the exact `B(k/n)` rounded to the nearest subpixel
  (`bezAt_near`: error ≤ ½ unit per coordinate), so the implemented polyline is within
  `tol + ½` subpixel units of the curve per coordinate.
* **Size** (`flatten_size_le`, `flattenPath_size_le`): a path of `s` commands flattens to at most
  `cfg.segCap · s + 1` edges.
* **Forward differences** (`cubicFD_eq`) and the **64-bit kernels** (`@[csimp]`
  `toSub_eq_toSubW`, `bezAt_eq_bezAtW`, `cubicFD_eq_cubicFDW`): the compiled code computes the
  same vertices as the exact reference definitions.
* **Totality** by construction (structural recursion and `Array` folds).

## Where the scanline filler continues (task 2.3)

safe-pdf's `Fill.lean` continues after `flatten_size_le` with "## 5. Scanline coverage"
(`Mask`, `inside`, `Config.samples`, `addSpan`, …, the reference filler `fillEdgesCountedSpec`),
then "## 6. The fast rasterizer" (`AEdge`, …, `fillEdgesCounted`, `fillEdgesCountedR`,
`fillDPath`, `fillPath`) and "## 7. Checks". Its `fillDPath` corresponds to
`fill (flatten cfg clip p)` here, its `fillPath` to `fill (flattenPath cfg clip t p)`.
-/

namespace LeanGtk.Raster

open LeanGtk

/-! ## 1. The ℚ model of a cubic and the flattening bound -/

/-- One coordinate of the cubic Bézier curve with control values `p0 … p3` at parameter `t`
(Bernstein form, ISO 32000-2 §8.5.2.2). -/
def bez (p0 p1 p2 p3 t : Rat) : Rat :=
  (1 - t) * (1 - t) * (1 - t) * p0 + 3 * (1 - t) * (1 - t) * t * p1 +
    3 * (1 - t) * t * t * p2 + t * t * t * p3

/-- Second derivative of `bez` at `s`: `6·((1 − s)·Δ²₀ + s·Δ²₁)` with the control polygon's
second differences `Δ²₀ = p0 − 2p1 + p2`, `Δ²₁ = p1 − 2p2 + p3`. -/
def bezDD (p0 p1 p2 p3 s : Rat) : Rat :=
  6 * ((1 - s) * (p0 - 2 * p1 + p2) + s * (p1 - 2 * p2 + p3))

/-- Linear interpolation `u + r·(v − u)`. -/
def lerp (u v r : Rat) : Rat := u + r * (v - u)

/-- **Chord identity.** For a cubic `B` and `a ≠ b`, the deviation of `B(t)` from the chord
through `B(a)`, `B(b)` at the same parameter is `(t − a)(t − b)/2 · B''((a + b + t)/3)`
(the divided difference `B[a, b, t]` of a cubic is `B''` at the mean of its nodes over 2). -/
theorem bez_sub_chord (p0 p1 p2 p3 a b t : Rat) (h : b - a ≠ 0) :
    bez p0 p1 p2 p3 t - lerp (bez p0 p1 p2 p3 a) (bez p0 p1 p2 p3 b) ((t - a) / (b - a)) =
      (t - a) * (t - b) / 2 * bezDD p0 p1 p2 p3 ((a + b + t) / 3) := by
  simp only [bez, bezDD, lerp]
  grind

/-- On `[0, 1]`, `|B''| ≤ 6·M` when both second differences are bounded by `M`. -/
theorem bezDD_bound (p0 p1 p2 p3 s M : Rat) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (h1 : -M ≤ p0 - 2 * p1 + p2) (h1' : p0 - 2 * p1 + p2 ≤ M)
    (h2 : -M ≤ p1 - 2 * p2 + p3) (h2' : p1 - 2 * p2 + p3 ≤ M) :
    -(6 * M) ≤ bezDD p0 p1 p2 p3 s ∧ bezDD p0 p1 p2 p3 s ≤ 6 * M := by
  have hs : 0 ≤ 1 - s := by grind
  have a1 := Rat.mul_le_mul_of_nonneg_left h1 hs
  have a2 := Rat.mul_le_mul_of_nonneg_left h1' hs
  have b1 := Rat.mul_le_mul_of_nonneg_left h2 hs0
  have b2 := Rat.mul_le_mul_of_nonneg_left h2' hs0
  simp only [bezDD]; constructor <;> grind

/-- Squares are non-negative. -/
private theorem sq_nonneg' (x : Rat) : 0 ≤ x * x := by
  rcases Rat.le_total (a := 0) (b := x) with h | h
  · exact Rat.mul_nonneg h h
  · have := Rat.mul_nonneg (a := -x) (b := -x) (by grind) (by grind)
    grind

/-- `0 ≤ (t − a)(b − t) ≤ (b − a)²/4` on `[a, b]`. -/
private theorem quad_bound (a b t : Rat) (ha : a ≤ t) (hb : t ≤ b) :
    0 ≤ (t - a) * (b - t) ∧ (t - a) * (b - t) ≤ (b - a) * (b - a) / 4 := by
  have h0 := Rat.mul_nonneg (a := t - a) (b := b - t) (by grind) (by grind)
  refine ⟨h0, ?_⟩
  have := sq_nonneg' ((a + b) / 2 - t)
  grind

/-- `|u·v| ≤ U·V` from `0 ≤ u ≤ U`, `|v| ≤ V`. -/
private theorem mul_abs_bound (u U v V : Rat) (hu : 0 ≤ u) (hU : u ≤ U) (hv : -V ≤ v)
    (hv' : v ≤ V) : -(U * V) ≤ u * v ∧ u * v ≤ U * V := by
  have hV : 0 ≤ V := by grind
  have e1 := Rat.mul_le_mul_of_nonneg_left hv' hu
  have e2 := Rat.mul_le_mul_of_nonneg_left hv hu
  have e3 : u * V ≤ U * V := by
    have := Rat.mul_le_mul_of_nonneg_left hU hV; grind
  grind

/-- **Chord error on one parameter interval.** For `0 ≤ a < b ≤ 1` and `t ∈ [a, b]`, the
curve deviates from its chord over `[a, b]` by at most `3/4 · M · (b − a)²`. -/
theorem chord_err (p0 p1 p2 p3 M a b t : Rat) (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1)
    (hat : a ≤ t) (htb : t ≤ b)
    (h1 : -M ≤ p0 - 2 * p1 + p2) (h1' : p0 - 2 * p1 + p2 ≤ M)
    (h2 : -M ≤ p1 - 2 * p2 + p3) (h2' : p1 - 2 * p2 + p3 ≤ M) :
    -(3 / 4 * M * ((b - a) * (b - a))) ≤
        bez p0 p1 p2 p3 t - lerp (bez p0 p1 p2 p3 a) (bez p0 p1 p2 p3 b) ((t - a) / (b - a)) ∧
      bez p0 p1 p2 p3 t - lerp (bez p0 p1 p2 p3 a) (bez p0 p1 p2 p3 b) ((t - a) / (b - a)) ≤
        3 / 4 * M * ((b - a) * (b - a)) := by
  rw [bez_sub_chord _ _ _ _ _ _ _ (by grind)]
  have hdd := bezDD_bound p0 p1 p2 p3 ((a + b + t) / 3) M (by grind) (by grind) h1 h1' h2 h2'
  have hq := quad_bound a b t hat htb
  have hm := mul_abs_bound _ _ _ _ hq.1 hq.2 hdd.1 hdd.2
  have e : (t - a) * (t - b) / 2 * bezDD p0 p1 p2 p3 ((a + b + t) / 3) =
      -((t - a) * (b - t) * bezDD p0 p1 p2 p3 ((a + b + t) / 3)) / 2 := by grind
  rw [e]; constructor <;> grind

/-- **Flattening error bound (uniform subdivision).** Split the parameter range into `n`
equal steps; on step `k` (`k < n`), every curve point `B(t)`, `t ∈ [k/n, (k+1)/n]`, is within
`3·M / (4·n²)` of the point of the chord `B(k/n) → B((k+1)/n)` at the same parameter, and
vice versa (the correspondence is a bijection of the parameter), per coordinate. -/
theorem flatten_err (p0 p1 p2 p3 M : Rat) (n k : Nat) (hk : k < n) (t : Rat)
    (ht0 : (k : Rat) / n ≤ t) (ht1 : t ≤ ((k : Rat) + 1) / n)
    (h1 : -M ≤ p0 - 2 * p1 + p2) (h1' : p0 - 2 * p1 + p2 ≤ M)
    (h2 : -M ≤ p1 - 2 * p2 + p3) (h2' : p1 - 2 * p2 + p3 ≤ M) :
    -(3 * M / (4 * ((n : Rat) * n))) ≤
        bez p0 p1 p2 p3 t -
          lerp (bez p0 p1 p2 p3 ((k : Rat) / n)) (bez p0 p1 p2 p3 (((k : Rat) + 1) / n))
            (n * t - k) ∧
      bez p0 p1 p2 p3 t -
          lerp (bez p0 p1 p2 p3 ((k : Rat) / n)) (bez p0 p1 p2 p3 (((k : Rat) + 1) / n))
            (n * t - k) ≤ 3 * M / (4 * ((n : Rat) * n)) := by
  have hn : (0 : Rat) < n := by
    have : ((0 : Nat) : Rat) < ((n : Nat) : Rat) := Rat.natCast_lt_natCast.mpr (by omega)
    simpa using this
  have hkn : ((k : Rat) + 1) ≤ n := by
    have : ((k + 1 : Nat) : Rat) ≤ ((n : Nat) : Rat) := Rat.natCast_le_natCast.mpr (by omega)
    simpa using this
  have hk0 : (0 : Rat) ≤ k := by
    have : ((0 : Nat) : Rat) ≤ ((k : Nat) : Rat) := Rat.natCast_le_natCast.mpr (by omega)
    simpa using this
  have hne : (n : Rat) ≠ 0 := by grind
  have ha0 : (0 : Rat) ≤ (k : Rat) / n := by
    rw [Rat.div_def]; exact Rat.mul_nonneg hk0 (Rat.le_of_lt (Rat.inv_pos.mpr hn))
  have hab : (k : Rat) / n < ((k : Rat) + 1) / n := by
    rw [Rat.lt_div_iff hn]; grind
  have hb1 : ((k : Rat) + 1) / n ≤ 1 := by
    apply Rat.not_lt.mp; rw [Rat.lt_div_iff hn]; grind
  have h := chord_err p0 p1 p2 p3 M ((k : Rat) / n) (((k : Rat) + 1) / n) t ha0 hab hb1
    ht0 ht1 h1 h1' h2 h2'
  have e1 : (t - (k : Rat) / n) / (((k : Rat) + 1) / n - (k : Rat) / n) = n * t - k := by
    grind
  have e2 : 3 / 4 * M * ((((k : Rat) + 1) / n - (k : Rat) / n) *
      (((k : Rat) + 1) / n - (k : Rat) / n)) = 3 * M / (4 * ((n : Rat) * n)) := by
    grind
  rw [e1, e2] at h; exact h

/-- With `3·M ≤ 4·tol·n²` (the choice made by `segCount`), the flattening error bound of
`flatten_err` is at most `tol`. -/
theorem flatten_err_tol (M tol : Rat) (n : Nat) (hn : 0 < n)
    (h : 3 * M ≤ 4 * tol * ((n : Rat) * n)) : 3 * M / (4 * ((n : Rat) * n)) ≤ tol := by
  have hn' : (0 : Rat) < n := by
    have : ((0 : Nat) : Rat) < ((n : Nat) : Rat) := Rat.natCast_lt_natCast.mpr hn
    simpa using this
  have hpos : (0 : Rat) < 4 * ((n : Rat) * n) := by
    have := Rat.mul_pos hn' hn'; grind
  apply Rat.not_lt.mp; rw [Rat.lt_div_iff hpos]; grind

/-! ## 2. Exact integer evaluation of the subdivision points -/

/-- `n³ · B(k/n)` as an integer: `(n−k)³p0 + 3(n−k)²k·p1 + 3(n−k)k²·p2 + k³p3`. -/
def bezNum (n k : Nat) (p0 p1 p2 p3 : Int) : Int :=
  let j : Int := (n : Int) - k
  let k : Int := k
  j * j * j * p0 + 3 * j * j * k * p1 + 3 * j * k * k * p2 + k * k * k * p3

/-- `bezNum` is exact: divided by `n³` it is the ℚ curve point at `k/n`. -/
theorem bezNum_eq (n k : Nat) (hn : 0 < n) (p0 p1 p2 p3 : Int) :
    ((bezNum n k p0 p1 p2 p3 : Int) : Rat) / ((n : Rat) * n * n) =
      bez p0 p1 p2 p3 ((k : Rat) / n) := by
  have : (n : Rat) ≠ 0 := by
    intro h
    have h2 : ((n : Nat) : Rat) = ((0 : Nat) : Rat) := by simpa using h
    have := Rat.natCast_inj.mp h2; omega
  simp only [bezNum, bez, Rat.intCast_add, Rat.intCast_mul, Rat.intCast_sub,
    Rat.intCast_natCast, Rat.intCast_ofNat]
  grind

/-- `a / d` rounded to the nearest integer (halves up), for `d > 0`. -/
def roundDivI (a d : Int) : Int := (2 * a + d) / (2 * d)

/-- Rounding error of `roundDivI`: `|q·d − a| ≤ d/2`. -/
theorem roundDivI_err (a d : Int) (hd : 0 < d) :
    -d < 2 * (roundDivI a d * d - a) ∧ 2 * (roundDivI a d * d - a) ≤ d := by
  have h1 := Int.mul_ediv_add_emod (2 * a + d) (2 * d)
  have h2 := Int.emod_nonneg (2 * a + d) (b := 2 * d) (by omega)
  have h3 := Int.emod_lt_of_pos (2 * a + d) (b := 2 * d) (by omega)
  simp only [roundDivI]
  generalize (2 * a + d) / (2 * d) = q at *
  generalize (2 * a + d) % (2 * d) = r at *
  have : 2 * d * q = 2 * (q * d) := by grind
  constructor <;> omega
/-! ### 64-bit helpers (ported from safe-pdf `SafePdf/Core/Content/GState.lean`) -/

/-- `|v| ≤ 2³¹ − 1`: `v` is an unboxed `Int` in compiled code, and products of two such
values fit comfortably in 64 bits. -/
@[inline] def fits31 (v : Int) : Bool := -2147483647 ≤ v && v ≤ 2147483647

/-- `⌊s / d⌋` for `d > 0` in 64 bits (`Int64` `/` and `%` truncate toward zero;
`fdivW_toInt`). -/
@[inline] def fdivW (s d : Int64) : Int64 :=
  let q := s / d
  if s % d < 0 then q - 1 else q

/-- `Int.bmod` by `2⁶⁴` is the identity on the `Int64` range. -/
theorem bmod64 {v : Int} (h1 : -2 ^ 63 ≤ v) (h2 : v < 2 ^ 63) : v.bmod (2 ^ 64) = v :=
  Int.bmod_eq_of_le (by omega) (by omega)

/-- `fits31` as a bound on the absolute value. -/
theorem fits31_iff {v : Int} : fits31 v = true ↔ v.natAbs ≤ 2147483647 := by
  simp only [fits31, Bool.and_eq_true, decide_eq_true_eq]; omega

/-- Conversion to `Int64` is exact on the `Int64` range. -/
theorem toInt64_toInt {v : Int} (h1 : -2 ^ 63 ≤ v) (h2 : v < 2 ^ 63) : v.toInt64.toInt = v := by
  show (Int64.ofInt v).toInt = v
  rw [Int64.toInt_ofInt]; exact bmod64 h1 h2

/-- `fdivW` is floor division (`Int.ediv` for a positive divisor). -/
theorem fdivW_toInt (s d : Int64) (hd : 0 < d.toInt) (hs : -2 ^ 63 < s.toInt) :
    (fdivW s d).toInt = s.toInt / d.toInt := by
  have hsl := Int64.toInt_lt s
  have htq : (s / d).toInt = s.toInt.tdiv d.toInt := by
    rw [Int64.toInt_div]
    have := Int.natAbs_tdiv_le_natAbs s.toInt d.toInt
    exact bmod64 (by omega) (by omega)
  have htr : (s % d).toInt = s.toInt.tmod d.toInt := Int64.toInt_mod s d
  have hq := Int.natAbs_tdiv_le_natAbs s.toInt d.toInt
  have hdm := Int.mul_tdiv_add_tmod s.toInt d.toInt
  have hr1 := Int.tmod_lt_of_pos s.toInt hd
  have hr2 := Int.lt_tmod_of_pos s.toInt hd
  generalize s.toInt.tdiv d.toInt = q at *
  generalize s.toInt.tmod d.toInt = r at *
  unfold fdivW
  simp only [Int64.lt_iff_toInt_lt, htr, Int64.toInt_zero]
  split
  · next hr =>
    rw [Int64.toInt_sub, htq, Int64.toInt_one, bmod64 (by omega) (by omega)]
    refine ((Int.ediv_emod_unique (r := r + d.toInt) hd).mpr ⟨?_, by omega, by omega⟩).1.symm
    rw [Int.mul_sub, Int.mul_one]; omega
  · next hr =>
    rw [htq]
    exact ((Int.ediv_emod_unique (r := r) hd).mpr ⟨by omega, by omega, by omega⟩).1.symm


/-! ### 64-bit kernels (safe-pdf task 13.19)

`roundDivW` is `roundDivI` in `Int64` (`roundDivW_toInt`, for `|a|, d ≤ 2⁶⁰`); `bezNumW` is
`bezNum` with wrapping arithmetic, which is `Int64.ofInt` of the exact value (`bezNumW_ofInt`:
`Int64.ofInt` is a ring homomorphism), hence exact whenever the exact value is in range:
`bezNum_bound` bounds it by `n³ · M` for `k ≤ n` and control values within `±M`. The fast
definitions `toSubW`, `bezAtW` and `cubicFDW` below use them under a range guard, with the
exact definition as the fallback, and `@[csimp]` lemmas make the compiler use them. -/

/-- `roundDivI a d` in 64 bits (`roundDivW_toInt`). -/
@[inline] def roundDivW (a d : Int64) : Int64 := fdivW (2 * a + d) (2 * d)

/-- `roundDivW` is `roundDivI` for `|a| ≤ 2⁶⁰` and `0 < d ≤ 2⁶⁰`. -/
theorem roundDivW_toInt (a d : Int64) (ha : a.toInt.natAbs ≤ 2 ^ 60) (hd : 0 < d.toInt)
    (hd2 : d.toInt ≤ 2 ^ 60) : (roundDivW a d).toInt = roundDivI a.toInt d.toInt := by
  have b1 : -2 ^ 63 ≤ 2 * a.toInt ∧ 2 * a.toInt < 2 ^ 63 := by omega
  have b2 : -2 ^ 63 < 2 * a.toInt + d.toInt ∧ 2 * a.toInt + d.toInt < 2 ^ 63 := by omega
  have b3 : -2 ^ 63 ≤ 2 * d.toInt ∧ 2 * d.toInt < 2 ^ 63 := by omega
  have b4 : 0 < 2 * d.toInt := by omega
  have t2 : (2 : Int64).toInt = 2 := by decide
  have e1 : (2 * a).toInt = 2 * a.toInt := by
    rw [Int64.toInt_mul, t2]; exact bmod64 b1.1 b1.2
  have e2 : (2 * a + d).toInt = 2 * a.toInt + d.toInt := by
    rw [Int64.toInt_add, e1]; exact bmod64 (Int.le_of_lt b2.1) b2.2
  have e3 : (2 * d).toInt = 2 * d.toInt := by
    rw [Int64.toInt_mul, t2]; exact bmod64 b3.1 b3.2
  unfold roundDivW roundDivI
  rw [fdivW_toInt _ _ (by rw [e3]; exact b4) (by rw [e2]; exact b2.1), e2, e3]

/-- `bezNum` with wrapping 64-bit arithmetic. -/
@[inline] def bezNumW (n k p0 p1 p2 p3 : Int64) : Int64 :=
  let j := n - k
  j * j * j * p0 + 3 * j * j * k * p1 + 3 * j * k * k * p2 + k * k * k * p3

/-- `bezNumW` is `Int64.ofInt` of `bezNum` (both sides wrap modulo `2⁶⁴`). -/
theorem bezNumW_ofInt (n k : Nat) (p0 p1 p2 p3 : Int) :
    bezNumW (Int64.ofInt n) (Int64.ofInt k) (Int64.ofInt p0) (Int64.ofInt p1) (Int64.ofInt p2)
      (Int64.ofInt p3) = Int64.ofInt (bezNum n k p0 p1 p2 p3) := by
  simp only [bezNumW, bezNum, Int64.ofInt_add, Int64.ofInt_mul, Int64.ofInt_sub]
  rfl

/-- `c · p` lies within `±c · M` for `c ≥ 0` and `|p| ≤ M`. -/
theorem mul_within {c p M : Int} (hc : 0 ≤ c) (h1 : -M ≤ p) (h2 : p ≤ M) :
    -(c * M) ≤ c * p ∧ c * p ≤ c * M := by
  refine ⟨?_, Int.mul_le_mul_of_nonneg_left h2 hc⟩
  have := Int.mul_le_mul_of_nonneg_left h1 hc
  rw [Int.mul_neg] at this; exact this

/-- **Range of the subdivision numerators**: for `k ≤ n` and control values within `±M`,
`|bezNum n k p₀ p₁ p₂ p₃| ≤ n³ · M` (the Bernstein weights are non-negative and sum to `n³`). -/
theorem bezNum_bound (n k : Nat) (hk : k ≤ n) (M p0 p1 p2 p3 : Int)
    (h0 : p0.natAbs ≤ M.toNat) (h1 : p1.natAbs ≤ M.toNat) (h2 : p2.natAbs ≤ M.toNat)
    (h3 : p3.natAbs ≤ M.toNat) (hM : 0 ≤ M) :
    -((n : Int) * n * n * M) ≤ bezNum n k p0 p1 p2 p3 ∧
      bezNum n k p0 p1 p2 p3 ≤ (n : Int) * n * n * M := by
  have hj : (0 : Int) ≤ (n : Int) - k := by omega
  generalize hJ : (n : Int) - k = j at hj
  have hK : (0 : Int) ≤ k := Int.natCast_nonneg k
  have hn : (n : Int) = j + k := by omega
  have c0 : 0 ≤ j * j * j := Int.mul_nonneg (Int.mul_nonneg hj hj) hj
  have c1 : 0 ≤ 3 * j * j * (k : Int) :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by decide) hj) hj) hK
  have c2 : 0 ≤ 3 * j * (k : Int) * k :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by decide) hj) hK) hK
  have c3 : 0 ≤ (k : Int) * k * k := Int.mul_nonneg (Int.mul_nonneg hK hK) hK
  have w0 := mul_within (p := p0) (M := M) c0 (by omega) (by omega)
  have w1 := mul_within (p := p1) (M := M) c1 (by omega) (by omega)
  have w2 := mul_within (p := p2) (M := M) c2 (by omega) (by omega)
  have w3 := mul_within (p := p3) (M := M) c3 (by omega) (by omega)
  have hsum : (n : Int) * n * n * M =
      j * j * j * M + 3 * j * j * k * M + 3 * j * k * k * M + k * k * k * M := by
    rw [hn]; grind
  have hb : bezNum n k p0 p1 p2 p3 =
      j * j * j * p0 + 3 * j * j * k * p1 + 3 * j * k * k * p2 + k * k * k * p3 := by
    unfold bezNum; rw [hJ]
  rw [hb, hsum]
  omega

/-! ## 3. Device paths in subpixel fixed point -/

/-- Subpixel units per pixel (8 fractional bits). -/
def subUnit : Int := 256

/-- The default clamp of device coordinates, `2³⁰` subpixel units (about 4.2 million device
pixels), as safe-pdf's `Limits.coordLimit`. -/
def defaultCoordLimit : Nat := 1073741824

/-- A device point, in `1/256` device pixel units (y downward). -/
structure FPt where
  /-- Horizontal coordinate, subpixel units. -/
  x : Int
  /-- Vertical coordinate, subpixel units. -/
  y : Int
  deriving DecidableEq, Repr, Inhabited

/-- A device path segment, in subpixel units (`PathCmd` after the transform, with quadratics
elevated to cubics). -/
inductive DSeg where
  /-- Start a new subpath (implicitly closing the previous one, as filling does). -/
  | moveTo (p : FPt)
  /-- Straight line to `p`. -/
  | lineTo (p : FPt)
  /-- Cubic Bézier with controls `c1`, `c2`, ending at `p`. -/
  | curveTo (c1 c2 p : FPt)
  /-- Close the current subpath. -/
  | closePath
  deriving DecidableEq, Repr, Inhabited

/-- A device path. -/
abbrev DPath := Array DSeg

/-- Clamp to `[−lim, lim]` (`lim` = `Config.coordLimit`, default `2³⁰` subpixel units). -/
def clampCoord (v : Int) (lim : Int := (defaultCoordLimit : Int)) : Int :=
  max (-lim) (min lim v)

/-- A rational pixel coordinate in subpixel units, rounded to nearest (halves up). -/
def toSub (q : Rat) : Int := roundDivI (q.num * subUnit) (q.den : Int)

/-- `toSub` in 64 bits when the numerator and the denominator are unboxed (`fits31`), else
`toSub` (`toSub_eq_toSubW`, safe-pdf task 13.19). -/
def toSubW (q : Rat) : Int :=
  if fits31 q.num && q.den ≤ 2147483647 then
    (roundDivW (q.num.toInt64 * 256) (q.den : Int).toInt64).toInt
  else toSub q

/-- **The compiler runs `toSub` as `toSubW`**: they are equal. -/
@[csimp] theorem toSub_eq_toSubW : @toSub = @toSubW := by
  funext q
  unfold toSubW
  split
  · next h =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, fits31_iff] at h
    have hp := q.den_pos
    have hn := toInt64_toInt (v := q.num) (by omega) (by omega)
    have hd := toInt64_toInt (v := (q.den : Int)) (by omega) (by omega)
    have b1 : -2 ^ 63 ≤ q.num * 256 ∧ q.num * 256 < 2 ^ 63 := by omega
    have hm : (q.num.toInt64 * 256).toInt = q.num * 256 := by
      rw [Int64.toInt_mul, hn, show (256 : Int64).toInt = 256 by decide]
      exact bmod64 b1.1 b1.2
    have r := roundDivW_toInt (q.num.toInt64 * 256) (q.den : Int).toInt64
      (by rw [hm]; omega) (by rw [hd]; omega) (by rw [hd]; omega)
    rw [r, hm, hd]; rfl
  · rfl

/-- A device point (pixels, exact) in subpixel units clamped to `±lim`. -/
def FPt.ofPt (p : Pt) (lim : Int := (defaultCoordLimit : Int)) : FPt :=
  ⟨clampCoord (toSub p.x) lim, clampCoord (toSub p.y) lim⟩

/-! ## 4. Flattening to edges -/

/-- A non-horizontal polygon edge, `y0 < y1` (subpixel units), with winding `+1` if the
path runs downward (increasing `y`) along it, `−1` otherwise. -/
structure Edge where
  /-- Upper endpoint x. -/
  x0 : Int
  /-- Upper endpoint y. -/
  y0 : Int
  /-- Lower endpoint x. -/
  x1 : Int
  /-- Lower endpoint y (`> y0`). -/
  y1 : Int
  /-- Winding contribution, `±1`. -/
  wind : Int
  deriving DecidableEq, Repr, Inhabited

/-- Append the edge `a → b` (dropped when horizontal). -/
def pushLine (es : Array Edge) (a b : FPt) : Array Edge :=
  if a.y < b.y then es.push ⟨a.x, a.y, b.x, b.y, 1⟩
  else if b.y < a.y then es.push ⟨b.x, b.y, a.x, a.y, -1⟩
  else es

/-- `pushLine` adds at most one edge. -/
theorem pushLine_size (es : Array Edge) (a b : FPt) : (pushLine es a b).size ≤ es.size + 1 := by
  unfold pushLine; split
  · simp
  · split <;> simp

/-- The closed polygon through `pts` as edges (for the stroker, task 2.4). -/
def polygonEdges (pts : Array FPt) : Array Edge :=
  match pts[0]? with
  | none => #[]
  | some p0 =>
    let r := pts.foldl (fun (acc : Array Edge × FPt) q => (pushLine acc.1 acc.2 q, q)) (#[], p0)
    pushLine r.1 r.2 p0

/-- Raster configuration: flattening tolerance, anti-aliasing quality and the raster caps,
with safe-pdf's defaults (`Limits.curveSegCap` 512, `Limits.coordLimit` `2³⁰`,
`Limits.arcSegCap` 64, `Limits.maxDashSteps` 100 000). Shared by the flattener (this file),
the filler (task 2.3) and the stroker (task 2.4). None of the caps raises an error: the curve
cap only coarsens absurdly large curves (`segCount_tol_of_cap` states when it does not), the
clamp only moves points beyond ±4 million device pixels. -/
structure Config where
  /-- Flattening tolerance per coordinate, in subpixel units (default 26 ≈ 0.1 px: chords lie
  inside convex arcs, so a coarser tolerance visibly thins small glyphs — 0.2 px loses 4.5% of
  the area of a radius-5 disc, 0.1 px 1.6%). -/
  tol : Nat := 26
  /-- Sample rows per pixel row (vertical anti-aliasing levels), clamped to `1 … 16` (filler). -/
  vSamples : Nat := 4
  /-- Chords per cubic (values below 1 act as 1, `segCap`). -/
  curveSegCap : Nat := 512
  /-- Device coordinates are clamped to `±coordLimit` subpixel units. -/
  coordLimit : Nat := defaultCoordLimit
  /-- Chords per quarter of the pen ellipse (stroker; below 1 acts as 1). -/
  arcSegCap : Nat := 64
  /-- Dash steps per stroked path (above it: solid). -/
  maxDashSteps : Nat := 100000
  deriving Repr, Inhabited

/-- The raster configuration of a set of limits: each cap of `Limits` becomes the field of the
same role (`rasterTol` to `tol`, `vSamples`, `curveSegCap`, `coordLimit`, `arcSegCap`,
`maxDashSteps`). -/
def Config.ofLimits (l : Limits) : Config where
  tol := l.rasterTol
  vSamples := l.vSamples
  curveSegCap := l.curveSegCap
  coordLimit := l.coordLimit
  arcSegCap := l.arcSegCap
  maxDashSteps := l.maxDashSteps

/-- With the default limits the raster configuration is the default `Config` (behaviour is
unchanged by moving the caps into `Limits`). -/
theorem Config.ofLimits_default : Config.ofLimits Limits.default = {} := by
  rfl

/-- The effective chord cap per cubic: `max 1 curveSegCap`. -/
def Config.segCap (cfg : Config) : Nat := max 1 cfg.curveSegCap

/-- The effective chord cap is positive. -/
theorem Config.one_le_segCap (cfg : Config) : 1 ≤ cfg.segCap := Nat.le_max_left _ _

/-- The effective chord cap per quarter of the pen ellipse (stroker): `max 1 arcSegCap`. -/
def Config.arcCap (cfg : Config) : Nat := max 1 cfg.arcSegCap

/-- Upper bound on the vertices of one emitted stroke polygon: `4 · arcCap` (the pen). -/
def Config.polyCap (cfg : Config) : Nat := 4 * cfg.arcCap

/-- `|v| ≤ b` (on `natAbs`: no big-integer arithmetic for small `v`). -/
@[inline] def absLe (v : Int) (b : Nat) : Bool := v.natAbs ≤ b

/-- Search for the least `n ∈ [n₀, n₀ + fuel]` with `3·m ≤ 4·tol·n²` (else `n₀ + fuel`). -/
def segCountGo (m tol : Nat) : Nat → Nat → Nat
  | n, 0 => n
  | n, fuel + 1 => if 3 * m ≤ 4 * tol * (n * n) then n else segCountGo m tol (n + 1) fuel

/-- Number of chords for a cubic whose second differences are bounded by `m`: the least
`n ≥ 1` with `3·m ≤ 4·tol·n²`, capped at `cap` (callers pass `Config.segCap ≥ 1`). -/
def segCount (cap m tol : Nat) : Nat := segCountGo m tol 1 (cap - 1)

private theorem segCountGo_spec (m tol : Nat) : ∀ fuel n,
    n ≤ segCountGo m tol n fuel ∧ segCountGo m tol n fuel ≤ n + fuel ∧
      (3 * m ≤ 4 * tol * (segCountGo m tol n fuel * segCountGo m tol n fuel) ∨
        segCountGo m tol n fuel = n + fuel)
  | 0, n => by simp [segCountGo]
  | fuel + 1, n => by
    simp only [segCountGo]
    split
    · rename_i h; exact ⟨Nat.le_refl _, by omega, Or.inl h⟩
    · have ih := segCountGo_spec m tol fuel (n + 1)
      refine ⟨by omega, by omega, ?_⟩
      rcases ih.2.2 with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)

/-- **Chord count.** For a cap `≥ 1`: `1 ≤ n ≤ cap`, and either the flattening bound
`3·m ≤ 4·tol·n²` holds (so the error is `≤ tol`, `flatten_err_tol`) or the cap was hit. -/
theorem segCount_spec (cap m tol : Nat) (hcap : 1 ≤ cap) :
    1 ≤ segCount cap m tol ∧ segCount cap m tol ≤ cap ∧
      (3 * m ≤ 4 * tol * (segCount cap m tol * segCount cap m tol) ∨
        segCount cap m tol = cap) := by
  have h := segCountGo_spec m tol (cap - 1) 1
  simp only [segCount]
  have hc : 1 + (cap - 1) = cap := by omega
  rw [hc] at h
  exact ⟨h.1, h.2.1, h.2.2⟩

/-- **The cap condition.** If the cap itself is fine enough for the curve
(`3·m ≤ 4·tol·cap²`), the chosen chord count meets the flattening bound `3·m ≤ 4·tol·n²`, so
the per-coordinate error is `≤ tol` (`flatten_err_tol`). Without that condition the curve is
flattened with `cap` chords and the error is only `≤ 3·m / (4·cap²)` (`flatten_err`): the
documented degradation of `Config.curveSegCap`. -/
theorem segCount_tol_of_cap (cap m tol : Nat) (hcap : 1 ≤ cap)
    (h : 3 * m ≤ 4 * tol * (cap * cap)) :
    3 * m ≤ 4 * tol * (segCount cap m tol * segCount cap m tol) := by
  rcases (segCount_spec cap m tol hcap).2.2 with h' | h'
  · exact h'
  · rw [h']; exact h

/-- Absolute second difference `|a − 2b + c|`. -/
def dd2 (a b c : Int) : Nat := (a - 2 * b + c).natAbs

/-- The flatness measure `M` of a cubic: the largest absolute second difference of its
control polygon over both coordinates. -/
def flatness (p0 p1 p2 p3 : FPt) : Nat :=
  max (max (dd2 p0.x p1.x p2.x) (dd2 p1.x p2.x p3.x))
    (max (dd2 p0.y p1.y p2.y) (dd2 p1.y p2.y p3.y))

/-- The `k`-th of `n` uniform subdivision points, rounded to subpixel units. -/
def bezAt (n k : Nat) (p0 p1 p2 p3 : FPt) : FPt :=
  let d : Int := (n : Int) * n * n
  ⟨roundDivI (bezNum n k p0.x p1.x p2.x p3.x) d, roundDivI (bezNum n k p0.y p1.y p2.y p3.y) d⟩

/-- `|v| ≤ 2³⁰`, the range of the 64-bit Bézier kernels (`coordLimit` by default). -/
@[inline] def fits30 (v : Int) : Bool := absLe v 1073741824

/-- The guard of the 64-bit Bézier kernels: `0 < n ≤ 512` (so `n³ ≤ 2²⁷`) and every control
coordinate within `±2³⁰`; then every subdivision numerator `bezNum n k` with `k ≤ n` is within
`±2⁵⁷` (`bezNum_bound`). -/
@[inline] def bezOk (n : Nat) (p0 p1 p2 p3 : FPt) : Bool :=
  0 < n && n ≤ 512 && fits30 p0.x && fits30 p1.x && fits30 p2.x && fits30 p3.x &&
    fits30 p0.y && fits30 p1.y && fits30 p2.y && fits30 p3.y

/-- One rounded subdivision coordinate in 64 bits: `roundDivI (bezNum n k …) n³`. -/
@[inline] def bezCoordW (N K D : Int64) (a b c d : Int) : Int :=
  (roundDivW (bezNumW N K a.toInt64 b.toInt64 c.toInt64 d.toInt64) D).toInt

/-- Under `bezOk`, `n ≤ 512` and `k ≤ n`, the 64-bit coordinate is exact. -/
theorem bezCoordW_eq (n k : Nat) (hn0 : 0 < n) (hn : n ≤ 512) (hk : k ≤ n) (a b c d : Int)
    (ha : a.natAbs ≤ 1073741824) (hb : b.natAbs ≤ 1073741824) (hc : c.natAbs ≤ 1073741824)
    (hd : d.natAbs ≤ 1073741824) :
    bezCoordW (n : Int).toInt64 (k : Int).toInt64 ((n : Int) * n * n).toInt64 a b c d =
      roundDivI (bezNum n k a b c d) ((n : Int) * n * n) := by
  have hB := bezNum_bound n k hk 1073741824 a b c d ha hb hc hd (by decide)
  have hn3 : (n : Int) * n * n ≤ 134217728 := by
    have h1 : (n : Int) ≤ 512 := by omega
    have h0 : (0 : Int) ≤ n := by omega
    have := Int.mul_le_mul (Int.mul_le_mul h1 h1 h0 (by decide)) h1 h0 (by decide)
    exact this
  have hn3p : 0 < (n : Int) * n * n := by
    have h0 : (0 : Int) < n := by omega
    exact Int.mul_pos (Int.mul_pos h0 h0) h0
  have hM : (n : Int) * n * n * 1073741824 ≤ 144115188075855872 := by omega
  have hD : ((n : Int) * n * n).toInt64.toInt = (n : Int) * n * n :=
    toInt64_toInt (by omega) (by omega)
  have hN : bezNumW (n : Int).toInt64 (k : Int).toInt64 a.toInt64 b.toInt64 c.toInt64 d.toInt64 =
      Int64.ofInt (bezNum n k a b c d) := bezNumW_ofInt n k a b c d
  have hV : (Int64.ofInt (bezNum n k a b c d)).toInt = bezNum n k a b c d := by
    rw [Int64.toInt_ofInt]; exact bmod64 (by omega) (by omega)
  unfold bezCoordW
  rw [hN, roundDivW_toInt _ _ (by rw [hV]; omega) (by rw [hD]; exact hn3p) (by rw [hD]; omega),
    hV, hD]

/-- `bezAt` in 64 bits under `bezOk` and `k ≤ n`, else `bezAt` (`bezAt_eq_bezAtW`). -/
def bezAtW (n k : Nat) (p0 p1 p2 p3 : FPt) : FPt :=
  if bezOk n p0 p1 p2 p3 && k ≤ n then
    let N : Int64 := (n : Int).toInt64
    let K : Int64 := (k : Int).toInt64
    let D : Int64 := ((n : Int) * n * n).toInt64
    ⟨bezCoordW N K D p0.x p1.x p2.x p3.x, bezCoordW N K D p0.y p1.y p2.y p3.y⟩
  else bezAt n k p0 p1 p2 p3

/-- `bezOk` unpacked. -/
theorem bezOk_iff {n : Nat} {p0 p1 p2 p3 : FPt} : bezOk n p0 p1 p2 p3 = true ↔
    0 < n ∧ n ≤ 512 ∧ p0.x.natAbs ≤ 1073741824 ∧ p1.x.natAbs ≤ 1073741824 ∧
      p2.x.natAbs ≤ 1073741824 ∧ p3.x.natAbs ≤ 1073741824 ∧ p0.y.natAbs ≤ 1073741824 ∧
      p1.y.natAbs ≤ 1073741824 ∧ p2.y.natAbs ≤ 1073741824 ∧ p3.y.natAbs ≤ 1073741824 := by
  simp only [bezOk, fits30, absLe, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-- **The compiler runs `bezAt` as `bezAtW`** (also inside the stroker): they are equal. -/
@[csimp] theorem bezAt_eq_bezAtW : @bezAt = @bezAtW := by
  funext n k p0 p1 p2 p3
  unfold bezAtW
  split
  · next h =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h, hk⟩ := h
    obtain ⟨hn0, hn, a0, a1, a2, a3, b0, b1, b2, b3⟩ := bezOk_iff.mp h
    simp only
    rw [bezCoordW_eq n k hn0 hn hk _ _ _ _ a0 a1 a2 a3, bezCoordW_eq n k hn0 hn hk _ _ _ _ b0 b1 b2 b3]
    rfl
  · rfl

/-- Emit the chords `B((k−1)/n) → B(k/n)` for the remaining `fuel` steps; the last point is
`p3` exactly. -/
def cubicLoop (n : Nat) (p0 p1 p2 p3 : FPt) : (fuel k : Nat) → FPt → Array Edge → Array Edge
  | 0, _, _, es => es
  | fuel + 1, k, prev, es =>
    let q := if k = n then p3 else bezAt n k p0 p1 p2 p3
    cubicLoop n p0 p1 p2 p3 fuel (k + 1) q (pushLine es prev q)

private theorem cubicLoop_size (n : Nat) (p0 p1 p2 p3 : FPt) : ∀ fuel k prev es,
    (cubicLoop n p0 p1 p2 p3 fuel k prev es).size ≤ es.size + fuel
  | 0, _, _, _ => by simp [cubicLoop]
  | fuel + 1, k, prev, es => by
    simp only [cubicLoop]
    have := cubicLoop_size n p0 p1 p2 p3 fuel (k + 1)
      (if k = n then p3 else bezAt n k p0 p1 p2 p3)
      (pushLine es prev (if k = n then p3 else bezAt n k p0 p1 p2 p3))
    have := pushLine_size es prev (if k = n then p3 else bezAt n k p0 p1 p2 p3)
    omega

/-- `cubicLoop` by **forward differences** (safe-pdf task 7.2j): `bezNum n k` is a cubic polynomial in
`k`, so its value, first, second and third differences (`f`, `d1`, `d2`, `d3`; `d3` constant)
advance by additions only, exactly (`Int`). Same vertices as `cubicLoop` (`cubicLoopFD_eq`). -/
def cubicLoopFD (n : Nat) (p3 : FPt) (d : Int) :
    (fuel k : Nat) → FPt → (fx d1x d2x d3x fy d1y d2y d3y : Int) → Array Edge → Array Edge
  | 0, _, _, _, _, _, _, _, _, _, _, es => es
  | fuel + 1, k, prev, fx, d1x, d2x, d3x, fy, d1y, d2y, d3y, es =>
    let fx := fx + d1x
    let fy := fy + d1y
    let q : FPt := if k = n then p3 else ⟨roundDivI fx d, roundDivI fy d⟩
    cubicLoopFD n p3 d fuel (k + 1) q fx (d1x + d2x) (d2x + d3x) d3x fy (d1y + d2y) (d2y + d3y) d3y
      (pushLine es prev q)

/-- The third difference of `bezNum n k` in `k` is the constant `6·(p3 − p0 + 3·(p1 − p2))`. -/
theorem bezNum_d3 (n k : Nat) (p0 p1 p2 p3 : Int) :
    bezNum n (k + 3) p0 p1 p2 p3 - 3 * bezNum n (k + 2) p0 p1 p2 p3 +
      3 * bezNum n (k + 1) p0 p1 p2 p3 - bezNum n k p0 p1 p2 p3 =
        6 * (p3 - p0 + 3 * (p1 - p2)) := by
  simp only [bezNum, Int.natCast_add]
  grind

/-- The forward-difference start values at `k = 0`: `bezNum n 0 = n³·p0`, and the first and
second differences in closed form. -/
theorem bezNum_fd0 (n : Nat) (p0 p1 p2 p3 : Int) :
    bezNum n 0 p0 p1 p2 p3 = (n : Int) * n * n * p0 ∧
    bezNum n 1 p0 p1 p2 p3 - bezNum n 0 p0 p1 p2 p3 =
      3 * ((n : Int) * n) * (p1 - p0) + 3 * (n : Int) * (p0 - 2 * p1 + p2) +
        (p3 - p0 + 3 * (p1 - p2)) ∧
    bezNum n 2 p0 p1 p2 p3 - 2 * bezNum n 1 p0 p1 p2 p3 + bezNum n 0 p0 p1 p2 p3 =
      6 * (n : Int) * (p0 - 2 * p1 + p2) + 6 * (p3 - p0 + 3 * (p1 - p2)) := by
  simp only [bezNum]
  refine ⟨by grind, by grind, by grind⟩

/-- **Forward differences are exact**: started with the differences of `bezNum` at `m`,
`cubicLoopFD` emits exactly the edges of `cubicLoop` from vertex `m + 1` on. -/
theorem cubicLoopFD_eq (n : Nat) (p0 p1 p2 p3 : FPt) : ∀ fuel m prev es fx d1x d2x fy d1y d2y,
    fx = bezNum n m p0.x p1.x p2.x p3.x →
    d1x = bezNum n (m + 1) p0.x p1.x p2.x p3.x - bezNum n m p0.x p1.x p2.x p3.x →
    d2x = bezNum n (m + 2) p0.x p1.x p2.x p3.x - 2 * bezNum n (m + 1) p0.x p1.x p2.x p3.x +
      bezNum n m p0.x p1.x p2.x p3.x →
    fy = bezNum n m p0.y p1.y p2.y p3.y →
    d1y = bezNum n (m + 1) p0.y p1.y p2.y p3.y - bezNum n m p0.y p1.y p2.y p3.y →
    d2y = bezNum n (m + 2) p0.y p1.y p2.y p3.y - 2 * bezNum n (m + 1) p0.y p1.y p2.y p3.y +
      bezNum n m p0.y p1.y p2.y p3.y →
    cubicLoopFD n p3 ((n : Int) * n * n) fuel (m + 1) prev fx d1x d2x
        (6 * (p3.x - p0.x + 3 * (p1.x - p2.x))) fy d1y d2y (6 * (p3.y - p0.y + 3 * (p1.y - p2.y)))
        es =
      cubicLoop n p0 p1 p2 p3 fuel (m + 1) prev es
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | fuel + 1, m, prev, es, fx, d1x, d2x, fy, d1y, d2y, hf, h1, h2, hfy, h1y, h2y => by
    simp only [cubicLoopFD, cubicLoop]
    have ex : fx + d1x = bezNum n (m + 1) p0.x p1.x p2.x p3.x := by omega
    have ey : fy + d1y = bezNum n (m + 1) p0.y p1.y p2.y p3.y := by omega
    have hq : (if m + 1 = n then p3 else
        (⟨roundDivI (fx + d1x) ((n : Int) * n * n), roundDivI (fy + d1y) ((n : Int) * n * n)⟩ :
          FPt)) = (if m + 1 = n then p3 else bezAt n (m + 1) p0 p1 p2 p3) := by
      rw [ex, ey]; rfl
    rw [hq]
    have t3x := bezNum_d3 n m p0.x p1.x p2.x p3.x
    have t3y := bezNum_d3 n m p0.y p1.y p2.y p3.y
    refine cubicLoopFD_eq n p0 p1 p2 p3 fuel (m + 1) _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (try simp only [Nat.add_assoc, Nat.reduceAdd]) <;> omega

/-- The control hull of the cubic lies entirely on one side of the window (in subpixel
units `[cx0, cx1) × [cy0, cy1)`): then the chord replaces the curve exactly as far as
coverage inside the window is concerned. -/
def hullOutside (cx0 cy0 cx1 cy1 : Int) (p0 p1 p2 p3 : FPt) : Bool :=
  (p0.x ≤ cx0 && p1.x ≤ cx0 && p2.x ≤ cx0 && p3.x ≤ cx0) ||
  (cx1 ≤ p0.x && cx1 ≤ p1.x && cx1 ≤ p2.x && cx1 ≤ p3.x) ||
  (p0.y ≤ cy0 && p1.y ≤ cy0 && p2.y ≤ cy0 && p3.y ≤ cy0) ||
  (cy1 ≤ p0.y && cy1 ≤ p1.y && cy1 ≤ p2.y && cy1 ≤ p3.y)

/-- All `n` chords of a cubic by forward differences (`cubicLoopFD` started at `k = 0`);
equal to `cubicLoop n p0 p1 p2 p3 n 1 p0` (`cubicFD_eq`). -/
def cubicFD (n : Nat) (p0 p1 p2 p3 : FPt) (es : Array Edge) : Array Edge :=
  let N : Int := n
  let ax := p0.x - 2 * p1.x + p2.x
  let cx := p3.x - p0.x + 3 * (p1.x - p2.x)
  let ay := p0.y - 2 * p1.y + p2.y
  let cy := p3.y - p0.y + 3 * (p1.y - p2.y)
  cubicLoopFD n p3 (N * N * N) n 1 p0
    (N * N * N * p0.x) (3 * (N * N) * (p1.x - p0.x) + 3 * N * ax + cx) (6 * N * ax + 6 * cx) (6 * cx)
    (N * N * N * p0.y) (3 * (N * N) * (p1.y - p0.y) + 3 * N * ay + cy) (6 * N * ay + 6 * cy) (6 * cy)
    es

/-- `cubicFD` emits exactly the chords of `cubicLoop`. -/
theorem cubicFD_eq (n : Nat) (p0 p1 p2 p3 : FPt) (es : Array Edge) :
    cubicFD n p0 p1 p2 p3 es = cubicLoop n p0 p1 p2 p3 n 1 p0 es := by
  have hx := bezNum_fd0 n p0.x p1.x p2.x p3.x
  have hy := bezNum_fd0 n p0.y p1.y p2.y p3.y
  refine cubicLoopFD_eq n p0 p1 p2 p3 n 0 p0 es _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (try simp only [Nat.zero_add]) <;> omega

/-- `cubicLoopFD` with the forward differences in wrapping 64-bit arithmetic (safe-pdf task 13.19);
exact under `bezOk` (`cubicLoopFDW_eq`): the differences are `Int64.ofInt` of the exact ones,
and each rounded vertex numerator `bezNum n k` (`k ≤ n`) is in range. -/
def cubicLoopFDW (n : Nat) (p3 : FPt) (d : Int64) :
    (fuel k : Nat) → FPt → (fx d1x d2x d3x fy d1y d2y d3y : Int64) → Array Edge → Array Edge
  | 0, _, _, _, _, _, _, _, _, _, _, es => es
  | fuel + 1, k, prev, fx, d1x, d2x, d3x, fy, d1y, d2y, d3y, es =>
    let fx := fx + d1x
    let fy := fy + d1y
    let q : FPt := if k = n then p3 else ⟨(roundDivW fx d).toInt, (roundDivW fy d).toInt⟩
    cubicLoopFDW n p3 d fuel (k + 1) q fx (d1x + d2x) (d2x + d3x) d3x fy (d1y + d2y) (d2y + d3y)
      d3y (pushLine es prev q)

/-- `Int64.ofInt` turns an exact sum into the wrapping one. -/
theorem ofInt_add_eq {X Y Z : Int} (h : X + Y = Z) :
    Int64.ofInt X + Int64.ofInt Y = Int64.ofInt Z := by
  rw [← Int64.ofInt_add, h]

/-- The rounded vertex in 64 bits from the wrapped numerator and `n³` (`bezCoordW_eq`). -/
theorem roundDivW_bez (n k : Nat) (hn0 : 0 < n) (hn : n ≤ 512) (hk : k ≤ n) (a b c d : Int)
    (ha : a.natAbs ≤ 1073741824) (hb : b.natAbs ≤ 1073741824) (hc : c.natAbs ≤ 1073741824)
    (hd : d.natAbs ≤ 1073741824) :
    (roundDivW (Int64.ofInt (bezNum n k a b c d)) (Int64.ofInt ((n : Int) * n * n))).toInt =
      roundDivI (bezNum n k a b c d) ((n : Int) * n * n) := by
  have h := bezCoordW_eq n k hn0 hn hk a b c d ha hb hc hd
  unfold bezCoordW at h
  rw [show bezNumW (n : Int).toInt64 (k : Int).toInt64 a.toInt64 b.toInt64 c.toInt64 d.toInt64 =
      Int64.ofInt (bezNum n k a b c d) from bezNumW_ofInt n k a b c d] at h
  exact h

/-- **The 64-bit forward differences are exact**: started with `Int64.ofInt` of the differences
of `bezNum` at `m` (with `m + fuel ≤ n` and `bezOk`), `cubicLoopFDW` emits exactly the edges of
`cubicLoop` from vertex `m + 1` on. -/
theorem cubicLoopFDW_eq (n : Nat) (p0 p1 p2 p3 : FPt) (hok : bezOk n p0 p1 p2 p3 = true) :
    ∀ fuel m prev es (fx d1x d2x fy d1y d2y : Int), m + fuel ≤ n →
    fx = bezNum n m p0.x p1.x p2.x p3.x →
    d1x = bezNum n (m + 1) p0.x p1.x p2.x p3.x - bezNum n m p0.x p1.x p2.x p3.x →
    d2x = bezNum n (m + 2) p0.x p1.x p2.x p3.x - 2 * bezNum n (m + 1) p0.x p1.x p2.x p3.x +
      bezNum n m p0.x p1.x p2.x p3.x →
    fy = bezNum n m p0.y p1.y p2.y p3.y →
    d1y = bezNum n (m + 1) p0.y p1.y p2.y p3.y - bezNum n m p0.y p1.y p2.y p3.y →
    d2y = bezNum n (m + 2) p0.y p1.y p2.y p3.y - 2 * bezNum n (m + 1) p0.y p1.y p2.y p3.y +
      bezNum n m p0.y p1.y p2.y p3.y →
    cubicLoopFDW n p3 (Int64.ofInt ((n : Int) * n * n)) fuel (m + 1) prev (Int64.ofInt fx)
        (Int64.ofInt d1x) (Int64.ofInt d2x) (Int64.ofInt (6 * (p3.x - p0.x + 3 * (p1.x - p2.x))))
        (Int64.ofInt fy) (Int64.ofInt d1y) (Int64.ofInt d2y)
        (Int64.ofInt (6 * (p3.y - p0.y + 3 * (p1.y - p2.y)))) es =
      cubicLoop n p0 p1 p2 p3 fuel (m + 1) prev es
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | fuel + 1, m, prev, es, fx, d1x, d2x, fy, d1y, d2y, hm, hf, h1, h2, hfy, h1y, h2y => by
    obtain ⟨hn0, hn, a0, a1, a2, a3, b0, b1, b2, b3⟩ := bezOk_iff.mp hok
    simp only [cubicLoopFDW, cubicLoop]
    have t3x := bezNum_d3 n m p0.x p1.x p2.x p3.x
    have t3y := bezNum_d3 n m p0.y p1.y p2.y p3.y
    have ex : Int64.ofInt fx + Int64.ofInt d1x =
        Int64.ofInt (bezNum n (m + 1) p0.x p1.x p2.x p3.x) := ofInt_add_eq (by omega)
    have ey : Int64.ofInt fy + Int64.ofInt d1y =
        Int64.ofInt (bezNum n (m + 1) p0.y p1.y p2.y p3.y) := ofInt_add_eq (by omega)
    have hq : (if m + 1 = n then p3 else
        (⟨(roundDivW (Int64.ofInt fx + Int64.ofInt d1x) (Int64.ofInt ((n : Int) * n * n))).toInt,
          (roundDivW (Int64.ofInt fy + Int64.ofInt d1y) (Int64.ofInt ((n : Int) * n * n))).toInt⟩ :
          FPt)) = (if m + 1 = n then p3 else bezAt n (m + 1) p0 p1 p2 p3) := by
      rw [ex, ey, roundDivW_bez n (m + 1) hn0 hn (by omega) _ _ _ _ a0 a1 a2 a3,
        roundDivW_bez n (m + 1) hn0 hn (by omega) _ _ _ _ b0 b1 b2 b3]
      rfl
    rw [hq, ex, ey,
      ofInt_add_eq (Z := bezNum n (m + 1 + 1) p0.x p1.x p2.x p3.x -
        bezNum n (m + 1) p0.x p1.x p2.x p3.x) (by simp only [Nat.add_assoc, Nat.reduceAdd]; omega),
      ofInt_add_eq (Z := bezNum n (m + 1 + 2) p0.x p1.x p2.x p3.x -
        2 * bezNum n (m + 1 + 1) p0.x p1.x p2.x p3.x + bezNum n (m + 1) p0.x p1.x p2.x p3.x)
        (by simp only [Nat.add_assoc, Nat.reduceAdd]; omega),
      ofInt_add_eq (Z := bezNum n (m + 1 + 1) p0.y p1.y p2.y p3.y -
        bezNum n (m + 1) p0.y p1.y p2.y p3.y) (by simp only [Nat.add_assoc, Nat.reduceAdd]; omega),
      ofInt_add_eq (Z := bezNum n (m + 1 + 2) p0.y p1.y p2.y p3.y -
        2 * bezNum n (m + 1 + 1) p0.y p1.y p2.y p3.y + bezNum n (m + 1) p0.y p1.y p2.y p3.y)
        (by simp only [Nat.add_assoc, Nat.reduceAdd]; omega)]
    exact cubicLoopFDW_eq n p0 p1 p2 p3 hok fuel (m + 1) _ _ _ _ _ _ _ _ (by omega) rfl rfl rfl
      rfl rfl rfl

/-- `cubicFD` in 64-bit arithmetic under `bezOk`, else `cubicFD` (`cubicFD_eq_cubicFDW`). -/
def cubicFDW (n : Nat) (p0 p1 p2 p3 : FPt) (es : Array Edge) : Array Edge :=
  if bezOk n p0 p1 p2 p3 then
    let N : Int64 := (n : Int).toInt64
    let x0 := p0.x.toInt64
    let x1 := p1.x.toInt64
    let x2 := p2.x.toInt64
    let x3 := p3.x.toInt64
    let y0 := p0.y.toInt64
    let y1 := p1.y.toInt64
    let y2 := p2.y.toInt64
    let y3 := p3.y.toInt64
    let ax := x0 - 2 * x1 + x2
    let cx := x3 - x0 + 3 * (x1 - x2)
    let ay := y0 - 2 * y1 + y2
    let cy := y3 - y0 + 3 * (y1 - y2)
    cubicLoopFDW n p3 (N * N * N) n 1 p0
      (N * N * N * x0) (3 * (N * N) * (x1 - x0) + 3 * N * ax + cx) (6 * N * ax + 6 * cx) (6 * cx)
      (N * N * N * y0) (3 * (N * N) * (y1 - y0) + 3 * N * ay + cy) (6 * N * ay + 6 * cy) (6 * cy)
      es
  else cubicFD n p0 p1 p2 p3 es

/-- **The compiler runs `cubicFD` as `cubicFDW`**: they are equal. -/
@[csimp] theorem cubicFD_eq_cubicFDW : @cubicFD = @cubicFDW := by
  funext n p0 p1 p2 p3 es
  unfold cubicFDW
  split
  · next hok =>
    rw [cubicFD_eq]
    have hx := bezNum_fd0 n p0.x p1.x p2.x p3.x
    have hy := bezNum_fd0 n p0.y p1.y p2.y p3.y
    have h := cubicLoopFDW_eq n p0 p1 p2 p3 hok n 0 p0 es
      ((n : Int) * n * n * p0.x)
      (3 * ((n : Int) * n) * (p1.x - p0.x) + 3 * (n : Int) * (p0.x - 2 * p1.x + p2.x) +
        (p3.x - p0.x + 3 * (p1.x - p2.x)))
      (6 * (n : Int) * (p0.x - 2 * p1.x + p2.x) + 6 * (p3.x - p0.x + 3 * (p1.x - p2.x)))
      ((n : Int) * n * n * p0.y)
      (3 * ((n : Int) * n) * (p1.y - p0.y) + 3 * (n : Int) * (p0.y - 2 * p1.y + p2.y) +
        (p3.y - p0.y + 3 * (p1.y - p2.y)))
      (6 * (n : Int) * (p0.y - 2 * p1.y + p2.y) + 6 * (p3.y - p0.y + 3 * (p1.y - p2.y)))
      (by omega) (by omega) (by simp only [Nat.zero_add]; omega)
      (by simp only [Nat.zero_add]; omega) (by omega) (by simp only [Nat.zero_add]; omega)
      (by simp only [Nat.zero_add]; omega)
    rw [Nat.zero_add] at h
    rw [← h]
    simp only [Int64.ofInt_add, Int64.ofInt_mul, Int64.ofInt_sub]
    rfl
  · rfl

/-- Flatten one cubic into at most `cfg.segCap` edges. -/
def flattenCubic (cfg : Config) (clip : IRect) (es : Array Edge) (p0 p1 p2 p3 : FPt) :
    Array Edge :=
  if hullOutside (clip.x0 * subUnit) (clip.y0 * subUnit) (clip.x1 * subUnit)
      (clip.y1 * subUnit) p0 p1 p2 p3 then
    pushLine es p0 p3
  else
    let n := segCount cfg.segCap (flatness p0 p1 p2 p3) cfg.tol
    cubicFD n p0 p1 p2 p3 es

/-- A cubic adds at most `cfg.segCap` edges. -/
theorem flattenCubic_size (cfg : Config) (clip : IRect) (es : Array Edge) (p0 p1 p2 p3 : FPt) :
    (flattenCubic cfg clip es p0 p1 p2 p3).size ≤ es.size + cfg.segCap := by
  unfold flattenCubic; split
  · have := pushLine_size es p0 p3
    have := cfg.one_le_segCap
    omega
  · dsimp only
    rw [cubicFD_eq]
    have h1 := cubicLoop_size (segCount cfg.segCap (flatness p0 p1 p2 p3) cfg.tol) p0 p1 p2 p3
      (segCount cfg.segCap (flatness p0 p1 p2 p3) cfg.tol) 1 p0 es
    have h2 := (segCount_spec cfg.segCap (flatness p0 p1 p2 p3) cfg.tol cfg.one_le_segCap).2.1
    omega

/-- Flattening state: edges so far, subpath start, current point. -/
structure FState where
  /-- Edges emitted so far. -/
  edges : Array Edge := #[]
  /-- Start of the current subpath. -/
  start : FPt := ⟨0, 0⟩
  /-- Current point. -/
  cur : FPt := ⟨0, 0⟩
  deriving Inhabited

/-- Flatten one segment. Every subpath is closed for filling (ISO 32000-2 §8.5.3.1). -/
def flattenSeg (cfg : Config) (clip : IRect) (st : FState) : DSeg → FState
  | .moveTo p => { edges := pushLine st.edges st.cur st.start, start := p, cur := p }
  | .lineTo p => { st with edges := pushLine st.edges st.cur p, cur := p }
  | .curveTo c1 c2 p => { st with edges := flattenCubic cfg clip st.edges st.cur c1 c2 p, cur := p }
  | .closePath => { st with edges := pushLine st.edges st.cur st.start, cur := st.start }

private theorem flattenSeg_size (cfg : Config) (clip : IRect) (st : FState) (s : DSeg) :
    (flattenSeg cfg clip st s).edges.size ≤ st.edges.size + cfg.segCap := by
  have := cfg.one_le_segCap
  cases s with
  | moveTo p => have := pushLine_size st.edges st.cur st.start; simp only [flattenSeg]; omega
  | lineTo p => have := pushLine_size st.edges st.cur p; simp only [flattenSeg]; omega
  | curveTo c1 c2 p => exact flattenCubic_size cfg clip st.edges st.cur c1 c2 p
  | closePath => have := pushLine_size st.edges st.cur st.start; simp only [flattenSeg]; omega

/-- **Flattening.** The polygon edges of a device path (all subpaths closed). The window
`clip` only lets curves outside it be replaced by their chords. -/
def flatten (cfg : Config) (clip : IRect) (p : DPath) : Array Edge :=
  let st := p.foldl (flattenSeg cfg clip) {}
  pushLine st.edges st.cur st.start

private theorem foldl_flattenSeg_size (cfg : Config) (clip : IRect) :
    ∀ (l : List DSeg) (st : FState),
      (l.foldl (flattenSeg cfg clip) st).edges.size ≤ st.edges.size + cfg.segCap * l.length
  | [], st => by simp
  | s :: l, st => by
    simp only [List.foldl_cons, List.length_cons]
    have h1 := foldl_flattenSeg_size cfg clip l (flattenSeg cfg clip st s)
    have h2 := flattenSeg_size cfg clip st s
    rw [Nat.mul_succ]; omega

/-- **S3, edge count.** A path of `s` segments flattens to at most `cfg.segCap · s + 1`
edges (`cfg.segCap = max 1 cfg.curveSegCap`). -/
theorem flatten_size_le (cfg : Config) (clip : IRect) (p : DPath) :
    (flatten cfg clip p).size ≤ cfg.segCap * p.size + 1 := by
  simp only [flatten]
  rw [← Array.foldl_toList]
  have h1 := foldl_flattenSeg_size cfg clip p.toList {}
  have h2 := pushLine_size (p.toList.foldl (flattenSeg cfg clip) {}).edges
    (p.toList.foldl (flattenSeg cfg clip) {}).cur (p.toList.foldl (flattenSeg cfg clip) {}).start
  simp only [Array.length_toList] at h1
  have : ({} : FState).edges.size = 0 := rfl
  rw [this] at h1
  omega

/-! ## 5. Paths to device paths (lean-gtk) -/

/-- One coordinate of the quadratic Bézier curve with control values `p0`, `p1`, `p2` at
parameter `t` (Bernstein form). -/
def quadBez (p0 p1 p2 t : Rat) : Rat :=
  (1 - t) * (1 - t) * p0 + 2 * (1 - t) * t * p1 + t * t * p2

/-- **Degree elevation is exact**: the cubic with controls `p0`, `elevate1 p0 c`,
`elevate1 p2 c`, `p2` has the same point as the quadratic `p0, c, p2` at every parameter. -/
theorem quad_elevate_exact (p0 c p2 t : Rat) :
    bez p0 (elevate1 p0 c) (elevate1 p2 c) p2 t = quadBez p0 c p2 t := by
  simp only [bez, quadBez, elevate1]
  grind

/-- A point in device pixels (exact) in subpixel units clamped to `±lim`. -/
def devPt (lim : Int) (q : Pt) : FPt := FPt.ofPt q lim

/-- State of `DPath.ofPath`: subpath start and current point (device pixels, exact `Rat`, before
rounding), segments so far. As in safe-pdf's flattener, a path that draws before its first
`moveTo` starts at the device origin. -/
structure PState where
  /-- Start of the current subpath. -/
  start : Pt := ⟨0, 0⟩
  /-- Current point. -/
  cur : Pt := ⟨0, 0⟩
  /-- Device segments emitted so far. -/
  segs : DPath := #[]
  deriving Inhabited

/-- One path command as one device segment. Points go through `t` exactly; a quadratic is
elevated to a cubic in `Rat` after the transform and before the rounding (affine maps commute
with elevation, which is exact). -/
def PState.step (lim : Int) (t : Aff) (st : PState) : PathCmd → PState
  | .moveTo p =>
    let q := t.apply p
    { start := q, cur := q, segs := st.segs.push (.moveTo (devPt lim q)) }
  | .lineTo p =>
    let q := t.apply p
    { st with cur := q, segs := st.segs.push (.lineTo (devPt lim q)) }
  | .quadTo c p =>
    let q := t.apply p
    let e := elevate st.cur (t.apply c) q
    { st with cur := q,
              segs := st.segs.push (.curveTo (devPt lim e.1) (devPt lim e.2) (devPt lim q)) }
  | .cubicTo c1 c2 p =>
    let q := t.apply p
    { st with cur := q,
              segs := st.segs.push (.curveTo (devPt lim (t.apply c1)) (devPt lim (t.apply c2))
                (devPt lim q)) }
  | .close => { st with cur := st.start, segs := st.segs.push .closePath }

/-- The device path of `p` under `t` (source → device pixels), points rounded to subpixels and
clamped to `±lim`: one device segment per command. -/
def DPath.ofPath (lim : Int) (t : Aff) (p : Path) : DPath :=
  (p.cmds.foldl (PState.step lim t) {}).segs

private theorem foldl_step_size (lim : Int) (t : Aff) :
    ∀ (l : List PathCmd) (st : PState),
      (l.foldl (PState.step lim t) st).segs.size = st.segs.size + l.length
  | [], st => by simp
  | c :: l, st => by
    simp only [List.foldl_cons, List.length_cons]
    rw [foldl_step_size lim t l]
    have : (PState.step lim t st c).segs.size = st.segs.size + 1 := by
      cases c <;> simp [PState.step]
    omega

/-- `DPath.ofPath` emits exactly one device segment per command. -/
theorem DPath.ofPath_size (lim : Int) (t : Aff) (p : Path) :
    (DPath.ofPath lim t p).size = p.cmds.size := by
  simp only [DPath.ofPath]
  rw [← Array.foldl_toList, foldl_step_size]
  simp

/-- **Flattening a path**: `p` through `t` (source → device pixels) as polygon edges in subpixel
units, every subpath closed. Curves outside `clip` (device pixels) become chords. -/
def flattenPath (cfg : Config) (clip : IRect) (t : Aff) (p : Path) : Array Edge :=
  flatten cfg clip (DPath.ofPath cfg.coordLimit t p)

/-- **Size bound (G-5).** A path of `s` commands flattens to at most `cfg.segCap · s + 1`
edges. -/
theorem flattenPath_size_le (cfg : Config) (clip : IRect) (t : Aff) (p : Path) :
    (flattenPath cfg clip t p).size ≤ cfg.segCap * p.cmds.size + 1 := by
  have h := flatten_size_le cfg clip (DPath.ofPath cfg.coordLimit t p)
  rw [DPath.ofPath_size] at h
  exact h

/-! ## 6. The flattening guarantee for a device cubic (G-5) -/

/-- The deviation, at parameter `t`, of one coordinate of the cubic `p0 … p3` from the chord of
its `k`-th of `n` uniform parameter steps, at the same parameter: `B(t)` minus the chord
`B(k/n) → B((k+1)/n)` at `n·t − k`. -/
def chordDev (p0 p1 p2 p3 : Rat) (n k : Nat) (t : Rat) : Rat :=
  bez p0 p1 p2 p3 t -
    lerp (bez p0 p1 p2 p3 ((k : Rat) / n)) (bez p0 p1 p2 p3 (((k : Rat) + 1) / n)) (n * t - k)

/-- A second difference bounded by `M` (on `natAbs`) is within `±M` over `ℚ`. -/
theorem dd2_bounds (a b c : Int) (M : Nat) (h : dd2 a b c ≤ M) :
    -(M : Rat) ≤ (a : Rat) - 2 * b + c ∧ (a : Rat) - 2 * b + c ≤ M := by
  simp only [dd2] at h
  have h1 : -(M : Int) ≤ a - 2 * b + c := by omega
  have h2 : a - 2 * b + c ≤ (M : Int) := by omega
  have c1 : ((-(M : Int) : Int) : Rat) ≤ ((a - 2 * b + c : Int) : Rat) := Rat.intCast_le_intCast.mpr h1
  have c2 : ((a - 2 * b + c : Int) : Rat) ≤ (((M : Int)) : Rat) := Rat.intCast_le_intCast.mpr h2
  simp only [Rat.intCast_add, Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_neg,
    Rat.intCast_natCast, Rat.intCast_ofNat] at c1 c2
  exact ⟨c1, c2⟩

/-- **Flattening error of a device cubic, for every curve.** With `n` chords chosen by
`segCount` for the cubic's flatness `M`, as `flattenCubic` does, every curve point on step `k`
lies within `3·M/(4·n²)` of the chord point at the same parameter, in both coordinates. Nothing
is assumed about the cap. -/
theorem cubic_flatten_dev (cfg : Config) (p0 p1 p2 p3 : FPt)
    (k : Nat) (hk : k < segCount cfg.segCap (flatness p0 p1 p2 p3) cfg.tol) (t : Rat)
    (ht0 : (k : Rat) / (segCount cfg.segCap (flatness p0 p1 p2 p3) cfg.tol : Nat) ≤ t)
    (ht1 : t ≤ ((k : Rat) + 1) / (segCount cfg.segCap (flatness p0 p1 p2 p3) cfg.tol : Nat)) :
    let n := segCount cfg.segCap (flatness p0 p1 p2 p3) cfg.tol
    let e := 3 * (flatness p0 p1 p2 p3 : Rat) / (4 * ((n : Rat) * n))
    (-e ≤ chordDev p0.x p1.x p2.x p3.x n k t ∧ chordDev p0.x p1.x p2.x p3.x n k t ≤ e) ∧
      (-e ≤ chordDev p0.y p1.y p2.y p3.y n k t ∧ chordDev p0.y p1.y p2.y p3.y n k t ≤ e) := by
  intro n e
  have b1 : dd2 p0.x p1.x p2.x ≤ flatness p0 p1 p2 p3 := by
    simp only [flatness]; omega
  have b2 : dd2 p1.x p2.x p3.x ≤ flatness p0 p1 p2 p3 := by
    simp only [flatness]; omega
  have b3 : dd2 p0.y p1.y p2.y ≤ flatness p0 p1 p2 p3 := by
    simp only [flatness]; omega
  have b4 : dd2 p1.y p2.y p3.y ≤ flatness p0 p1 p2 p3 := by
    simp only [flatness]; omega
  have x1 := dd2_bounds _ _ _ _ b1
  have x2 := dd2_bounds _ _ _ _ b2
  have y1 := dd2_bounds _ _ _ _ b3
  have y2 := dd2_bounds _ _ _ _ b4
  exact ⟨flatten_err (p0.x : Rat) p1.x p2.x p3.x (flatness p0 p1 p2 p3 : Rat) n k hk t ht0 ht1
      x1.1 x1.2 x2.1 x2.2,
    flatten_err (p0.y : Rat) p1.y p2.y p3.y (flatness p0 p1 p2 p3 : Rat) n k hk t ht0 ht1
      y1.1 y1.2 y2.1 y2.2⟩

/-- **Flattening error of a device cubic within the tolerance.** If the cap is fine enough for
the curve (`3·M ≤ 4·tol·segCap²`), the bound of `cubic_flatten_dev` is at most `tol` (subpixel
units). -/
theorem cubic_flatten_err (cfg : Config) (p0 p1 p2 p3 : FPt)
    (hfine : 3 * flatness p0 p1 p2 p3 ≤ 4 * cfg.tol * (cfg.segCap * cfg.segCap))
    (k : Nat) (hk : k < segCount cfg.segCap (flatness p0 p1 p2 p3) cfg.tol) (t : Rat)
    (ht0 : (k : Rat) / (segCount cfg.segCap (flatness p0 p1 p2 p3) cfg.tol : Nat) ≤ t)
    (ht1 : t ≤ ((k : Rat) + 1) / (segCount cfg.segCap (flatness p0 p1 p2 p3) cfg.tol : Nat)) :
    let n := segCount cfg.segCap (flatness p0 p1 p2 p3) cfg.tol
    let e := 3 * (flatness p0 p1 p2 p3 : Rat) / (4 * ((n : Rat) * n))
    (-e ≤ chordDev p0.x p1.x p2.x p3.x n k t ∧ chordDev p0.x p1.x p2.x p3.x n k t ≤ e) ∧
      (-e ≤ chordDev p0.y p1.y p2.y p3.y n k t ∧ chordDev p0.y p1.y p2.y p3.y n k t ≤ e) ∧
      e ≤ (cfg.tol : Rat) := by
  intro n e
  obtain ⟨ex,ey⟩ := cubic_flatten_dev cfg p0 p1 p2 p3 k hk t ht0 ht1
  have hn := (segCount_spec cfg.segCap (flatness p0 p1 p2 p3) cfg.tol cfg.one_le_segCap).1
  have hnat := segCount_tol_of_cap cfg.segCap (flatness p0 p1 p2 p3) cfg.tol cfg.one_le_segCap
    hfine
  have hrat : 3 * (flatness p0 p1 p2 p3 : Rat) ≤ 4 * (cfg.tol : Rat) * ((n : Rat) * n) := by
    have := Rat.natCast_le_natCast.mpr hnat
    simpa only [Rat.natCast_mul, Rat.natCast_ofNat] using this
  exact ⟨ex, ey, flatten_err_tol _ _ n hn hrat⟩

/-- A curve too large for the tolerance is cut into exactly the capped number of chords. -/
theorem segCount_capped (cap m tol : Nat) (hcap : 1 ≤ cap)
    (large : 4 * tol * (cap * cap) < 3 * m) : segCount cap m tol = cap := by
  rcases segCount_spec cap m tol hcap with ⟨_, le, met | eq⟩
  · have := Nat.mul_le_mul_left (4 * tol) (Nat.mul_le_mul le le)
    omega
  · exact eq

/-- For such a curve the error bound with `cap` chords is above the tolerance. -/
theorem flatten_err_large (cap m tol : Nat) (hcap : 1 ≤ cap)
    (large : 4 * tol * (cap * cap) < 3 * m) :
    (tol : Rat) < 3 * (m : Rat) / (4 * ((cap : Rat) * cap)) := by
  have pos : (0 : Rat) < cap := by
    have : ((0 : Nat) : Rat) < (cap : Rat) := Rat.natCast_lt_natCast.mpr hcap
    simpa using this
  have all : (0 : Rat) < 4 * ((cap : Rat) * cap) := by
    have := Rat.mul_pos pos pos; grind
  have := Rat.natCast_lt_natCast.mpr large
  simp only [Rat.natCast_mul, Rat.natCast_ofNat] at this
  rw [Rat.lt_div_iff all]
  grind

/-- The vertex `k` of `n` that `cubicLoop` emits: the end point `p3` itself for `k = n`, else
the rounded subdivision point `bezAt n k`. -/
def cubicVertex (n k : Nat) (p0 p1 p2 p3 : FPt) : FPt :=
  if k = n then p3 else bezAt n k p0 p1 p2 p3

/-- From `roundDivI_err`: the rounded quotient is within ½ of the exact one. -/
theorem roundDivI_near (a d : Int) (hd : 0 < d) :
    -(1 / 2 : Rat) < (roundDivI a d : Rat) - (a : Rat) / d ∧
      (roundDivI a d : Rat) - (a : Rat) / d ≤ 1 / 2 := by
  have h := roundDivI_err a d hd
  generalize roundDivI a d = q at *
  have hD : (0 : Rat) < (d : Rat) := by
    have := Rat.intCast_lt_intCast.mpr hd; simpa using this
  have h1 : ((-d : Int) : Rat) < ((2 * (q * d - a) : Int) : Rat) := Rat.intCast_lt_intCast.mpr h.1
  have h2 : ((2 * (q * d - a) : Int) : Rat) ≤ ((d : Int) : Rat) := Rat.intCast_le_intCast.mpr h.2
  simp only [Rat.intCast_mul, Rat.intCast_sub, Rat.intCast_neg, Rat.intCast_ofNat] at h1 h2
  have hne : (d : Rat) ≠ 0 := by grind
  have e : (q : Rat) - (a : Rat) / d = ((q : Rat) * d - a) / d := by grind
  rw [e]
  constructor
  · rw [Rat.lt_div_iff hD]; grind
  · apply Rat.not_lt.mp; rw [Rat.lt_div_iff hD]; grind

/-- **Rounded vertices.** For `0 < n`, the vertex `bezAt n k` is within ½ subpixel unit of the
exact curve point `B(k/n)` in each coordinate. -/
theorem bezAt_near (n k : Nat) (hn : 0 < n) (p0 p1 p2 p3 : FPt) :
    (-(1 / 2 : Rat) < ((bezAt n k p0 p1 p2 p3).x : Rat) - bez p0.x p1.x p2.x p3.x ((k : Rat) / n) ∧
      ((bezAt n k p0 p1 p2 p3).x : Rat) - bez p0.x p1.x p2.x p3.x ((k : Rat) / n) ≤ 1 / 2) ∧
    (-(1 / 2 : Rat) < ((bezAt n k p0 p1 p2 p3).y : Rat) - bez p0.y p1.y p2.y p3.y ((k : Rat) / n) ∧
      ((bezAt n k p0 p1 p2 p3).y : Rat) - bez p0.y p1.y p2.y p3.y ((k : Rat) / n) ≤ 1 / 2) := by
  have hd : (0 : Int) < (n : Int) * n * n := by
    have : (0 : Int) < n := by omega
    exact Int.mul_pos (Int.mul_pos this this) this
  have cast : (((n : Int) * n * n : Int) : Rat) = (n : Rat) * n * n := by
    simp only [Rat.intCast_mul, Rat.intCast_natCast]
  have rx := roundDivI_near (bezNum n k p0.x p1.x p2.x p3.x) _ hd
  have ry := roundDivI_near (bezNum n k p0.y p1.y p2.y p3.y) _ hd
  rw [cast, bezNum_eq n k hn] at rx ry
  exact ⟨rx, ry⟩

/-- `toSub` is the project's rounding `roundHalf` (nearest, halves up) of the coordinate in
subpixels, so it agrees with `Scale.toSubpx` (G-4). -/
theorem toSub_eq_roundHalf (q : Rat) : toSub q = roundHalf (q * (subpxPerPx : Rat)) := by
  have hd : (0 : Int) < (q.den : Int) := by have := q.den_pos; omega
  have h := roundDivI_near (q.num * subUnit) q.den hd
  have e : (((q.num * subUnit : Int) : Rat)) / (((q.den : Int) : Rat)) =
      q * (subpxPerPx : Rat) := by
    have hq : (q.num : Rat) / (q.den : Rat) = q := by rw [← Rat.mkRat_eq_div, Rat.mkRat_self]
    have hne : (q.den : Rat) ≠ 0 := by
      have := Rat.natCast_lt_natCast.mpr q.den_pos; simp at this; grind
    simp only [Rat.intCast_mul, Rat.intCast_natCast, subUnit, subpxPerPx] at hq ⊢
    rw [← hq]; grind
  rw [e] at h
  symm; rw [roundHalf_eq_iff]
  unfold toSub
  constructor <;> grind

end LeanGtk.Raster
