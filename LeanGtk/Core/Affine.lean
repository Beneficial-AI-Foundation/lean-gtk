import LeanGtk.Core.Len

/-!
# Affine maps over ℚ (Plan.md §3.5, §4.2 G-2)

The reference geometry for transforms: points `Pt` with exact rational coordinates and affine
maps `Aff` with six rational entries. Ported from safe-pdf `SafePdf/Core/Raster/Geom.lean` at
commit `c5e694d63eff613103037b9c273ecb072ad8a8ba` (MIT, same organisation; recorded in
`docs/ported-code.md`). The definitions and proofs of `Pt`, `Aff`, `apply`, `mul`, `det`,
`inv`, `translate`, `scale` and their lemmas are safe-pdf's, with the namespace changed.

## Conventions (as in safe-pdf, which follows ISO 32000-2 §8.3.4 and Cairo)

* **Row vectors.** `Aff` `⟨a, b, c, d, e, f⟩` is the 3×3 matrix `[[a, b, 0], [c, d, 0], [e, f, 1]]`
  acting on the row vector `[x y 1]`: `apply t (x, y) = (a·x + c·y + e, b·x + d·y + f)`.
* **Composition order.** `t₁ ≫ t₂` (also written `t₁ * t₂`, `Aff.mul`) is the matrix
  product `t₁ × t₂`, and **`t₁` acts first**: `apply (t₁ ≫ t₂) p = apply t₂ (apply t₁ p)`
  (`Aff.apply_mul`). Composition is associative with unit `Aff.id` (`Aff.mul_assoc`,
  `Aff.id_mul`, `Aff.mul_id`).
* **Inverse.** `Aff.inv` (also `t⁻¹`) is the total inverse formula with `(det t)⁻¹`; it is an
  inverse when `det t ≠ 0` (`Aff.inv_apply_apply`, `Aff.apply_inv_apply`). Over core `Rat`,
  `0⁻¹ = 0`, so for a singular map `inv` is the zero map; `Aff.inv?` returns `none` instead.

## Differences from the safe-pdf source

* Not ported: safe-pdf's 64-bit fast path for `Aff.mul` (`qmulW`, `qaddW`, `Aff.mulW` and the
  `@[csimp]` lemma `mul_eq_mulW`, safe-pdf task 13.20) and its conversions from the PDF
  interpreter's `Fixed`/`Decimal` and the page↔screen view transform. A fast path arrives here
  with its own `fast = ref` theorem when profiling asks for it (Plan.md §3.6).
* Added: the notations `≫` and `⁻¹`, `Aff.inv?`, `Aff.rotate` (by a rational cosine and sine),
  `Pt.ofLen` (from `Len`), and small lemmas about the helpers.
-/

namespace LeanGtk

/-- A point in the plane, exact rational coordinates (logical pixels in lean-gtk). -/
structure Pt where
  /-- Horizontal coordinate. -/
  x : Rat
  /-- Vertical coordinate. -/
  y : Rat
  deriving DecidableEq, Repr, Inhabited

/-- The exact point of two lengths, in logical pixels. -/
def Pt.ofLen (x y : Len) : Pt := ⟨x.toRat, y.toRat⟩

/-- An affine matrix `[a b c d e f]` (ISO 32000-2 §8.3.4, Cairo's `cairo_matrix_t` with
`xx = a`, `yx = b`, `xy = c`, `yy = d`, `x0 = e`, `y0 = f`), the 3×3 matrix
`[[a, b, 0], [c, d, 0], [e, f, 1]]` acting on row vectors `[x y 1]`. -/
structure Aff where
  /-- Entry `a` (row 1, column 1). -/
  a : Rat
  /-- Entry `b` (row 1, column 2). -/
  b : Rat
  /-- Entry `c` (row 2, column 1). -/
  c : Rat
  /-- Entry `d` (row 2, column 2). -/
  d : Rat
  /-- Entry `e` (horizontal translation). -/
  e : Rat
  /-- Entry `f` (vertical translation). -/
  f : Rat
  deriving DecidableEq, Repr, Inhabited

namespace Aff

/-- Two matrices are equal when their six entries are. -/
theorem ext' {m n : Aff} (ha : m.a = n.a) (hb : m.b = n.b) (hc : m.c = n.c) (hd : m.d = n.d)
    (he : m.e = n.e) (hf : m.f = n.f) : m = n := by
  cases m; cases n; simp_all

/-- The identity matrix `[1 0 0 1 0 0]`. -/
def id : Aff := ⟨1, 0, 0, 1, 0, 0⟩

/-- `p × m` with the row-vector convention: `(a·x + c·y + e, b·x + d·y + f)`. -/
def apply (m : Aff) (p : Pt) : Pt :=
  ⟨m.a * p.x + m.c * p.y + m.e, m.b * p.x + m.d * p.y + m.f⟩

/-- The product `m × n` (3×3 matrix product); `m` acts first (`apply_mul`). -/
def mul (m n : Aff) : Aff where
  a := m.a * n.a + m.b * n.c
  b := m.a * n.b + m.b * n.d
  c := m.c * n.a + m.d * n.c
  d := m.c * n.b + m.d * n.d
  e := m.e * n.a + m.f * n.c + n.e
  f := m.e * n.b + m.f * n.d + n.f

instance : Mul Aff := ⟨mul⟩

/-- `m * n` unfolds to `mul m n`. -/
theorem mul_def (m n : Aff) : m * n = mul m n := rfl

/-- The determinant of the linear part, `a·d − b·c`. -/
def det (m : Aff) : Rat := m.a * m.d - m.b * m.c

/-- The inverse matrix; meaningful when `det m ≠ 0` (`inv_mul`, `mul_inv`). -/
def inv (m : Aff) : Aff :=
  let k := (det m)⁻¹
  ⟨m.d * k, -m.b * k, -m.c * k, m.a * k, (m.c * m.f - m.d * m.e) * k,
    (m.b * m.e - m.a * m.f) * k⟩

instance : Inv Aff := ⟨inv⟩

/-- `m⁻¹` unfolds to `inv m`. -/
theorem inv_def (m : Aff) : m⁻¹ = inv m := rfl

/-- The inverse of an invertible matrix, `none` when `det m = 0`. -/
def inv? (m : Aff) : Option Aff := if det m = 0 then none else some (inv m)

/-- A translation by `(tx, ty)`. -/
def translate (tx ty : Rat) : Aff := ⟨1, 0, 0, 1, tx, ty⟩

/-- A scaling by `(sx, sy)`. -/
def scale (sx sy : Rat) : Aff := ⟨sx, 0, 0, sy, 0, 0⟩

/-- A rotation given its cosine `c` and sine `s` (for example `c = 3/5`, `s = 4/5`):
`(x, y) ↦ (c·x − s·y, s·x + c·y)`, the PDF/Cairo matrix `[c s −s c 0 0]`. With `y` pointing
down (screen space) a positive `s` turns clockwise. A true rotation needs `c² + s² = 1`; the
map is invertible whenever `(c, s) ≠ (0, 0)` (`det_rotate`). -/
def rotate (c s : Rat) : Aff := ⟨c, s, -s, c, 0, 0⟩

/-- **Composition law** (row-vector convention): the left factor acts first. -/
theorem apply_mul (m n : Aff) (p : Pt) : apply (m * n) p = apply n (apply m p) := by
  simp only [mul_def, apply, mul, Pt.mk.injEq]; constructor <;> grind

/-- Matrix product over ℚ is associative. -/
theorem mul_assoc (l m n : Aff) : l * m * n = l * (m * n) := by
  simp only [mul_def, mul]; apply ext' <;> dsimp only <;> grind

/-- The identity is a left unit. -/
theorem id_mul (m : Aff) : id * m = m := by
  simp only [mul_def, mul, id]; apply ext' <;> dsimp only <;> grind

/-- The identity is a right unit. -/
theorem mul_id (m : Aff) : m * id = m := by
  simp only [mul_def, mul, id]; apply ext' <;> dsimp only <;> grind

/-- The identity fixes every point. -/
theorem apply_id (p : Pt) : apply id p = p := by
  simp only [apply, id]; cases p; simp only [Pt.mk.injEq]; constructor <;> grind

/-- The determinant is multiplicative. -/
theorem det_mul (m n : Aff) : det (m * n) = det m * det n := by
  simp only [det, mul_def, mul]; grind

/-- **Left inverse.** -/
theorem inv_mul (m : Aff) (h : det m ≠ 0) : inv m * m = id := by
  simp only [det] at h
  simp only [mul_def, mul, inv, det, id]; apply ext' <;> dsimp only <;> grind

/-- **Right inverse.** -/
theorem mul_inv (m : Aff) (h : det m ≠ 0) : m * inv m = id := by
  simp only [det] at h
  simp only [mul_def, mul, inv, det, id]; apply ext' <;> dsimp only <;> grind

/-- Applying `m` then its inverse is the identity. -/
theorem inv_apply_apply (m : Aff) (h : det m ≠ 0) (p : Pt) : apply (inv m) (apply m p) = p := by
  rw [← apply_mul, mul_inv m h, apply_id]

/-- Applying the inverse then `m` is the identity. -/
theorem apply_inv_apply (m : Aff) (h : det m ≠ 0) (q : Pt) : apply m (apply (inv m) q) = q := by
  rw [← apply_mul, inv_mul m h, apply_id]

/-- An invertible matrix is injective on points. -/
theorem apply_injective (m : Aff) (h : det m ≠ 0) {p q : Pt} (hpq : apply m p = apply m q) :
    p = q := by
  rw [← inv_apply_apply m h p, hpq, inv_apply_apply m h q]

/-- `inv?` succeeds exactly on invertible matrices, with `inv`. -/
theorem inv?_eq_some {m n : Aff} : inv? m = some n ↔ det m ≠ 0 ∧ inv m = n := by
  unfold inv?
  by_cases h : det m = 0 <;> simp [h]

/-- Whatever `inv?` returns undoes `m`. -/
theorem inv?_apply_apply {m n : Aff} (h : inv? m = some n) (p : Pt) : apply n (apply m p) = p := by
  obtain ⟨hd, rfl⟩ := inv?_eq_some.mp h
  exact inv_apply_apply m hd p

/-- A translation moves every point by `(tx, ty)`. -/
theorem apply_translate (tx ty : Rat) (p : Pt) :
    apply (translate tx ty) p = ⟨p.x + tx, p.y + ty⟩ := by
  simp only [apply, translate, Pt.mk.injEq]; constructor <;> grind

/-- A scaling multiplies the coordinates. -/
theorem apply_scale (sx sy : Rat) (p : Pt) : apply (scale sx sy) p = ⟨sx * p.x, sy * p.y⟩ := by
  simp only [apply, scale, Pt.mk.injEq]; constructor <;> grind

/-- A rotation maps `(x, y)` to `(c·x − s·y, s·x + c·y)`. -/
theorem apply_rotate (c s : Rat) (p : Pt) :
    apply (rotate c s) p = ⟨c * p.x - s * p.y, s * p.x + c * p.y⟩ := by
  simp only [apply, rotate, Pt.mk.injEq]; constructor <;> grind

/-- A translation has determinant 1. -/
theorem det_translate (tx ty : Rat) : det (translate tx ty) = 1 := by
  simp only [det, translate]; grind

/-- A scaling has determinant `sx·sy`. -/
theorem det_scale (sx sy : Rat) : det (scale sx sy) = sx * sy := by
  simp only [det, scale]; grind

/-- A rotation has determinant `c² + s²`. -/
theorem det_rotate (c s : Rat) : det (rotate c s) = c * c + s * s := by
  simp only [det, rotate]; grind

end Aff

/-- Composition in diagram order: `t₁ ≫ t₂` applies `t₁` first, then `t₂` (`Aff.apply_mul`). It
is the matrix product `t₁ * t₂` (`Aff.mul`). Local: a file of the library that uses it repeats this line, and
`Graphics/Notation.lean` has it for programs. -/
local infixl:70 " ≫ " => LeanGtk.Aff.mul

end LeanGtk
