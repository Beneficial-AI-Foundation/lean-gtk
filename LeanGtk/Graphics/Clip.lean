import LeanGtk.Graphics.Mask

/-!
# Clips: rectangles, masks and their intersection (Plan.md §3.2 paint/render, §4.3 R-0, R-1; task 2.6)

A `Clip` restricts where drawing may change pixels. It is a **rectangle clip** (a device
`IRect`, half-open), a **mask clip** (a coverage `Mask`, positioned by its own origin
`x0, y0`, values `0 … 255`) or the **intersection** of two clips. Its meaning is the
coverage function `Clip.cov c x y : Nat` (`0 … 255`) of device pixel `(x, y)`:

* rectangle: `255` inside, `0` outside (`cov_rect`);
* mask: the mask byte (`0` outside the mask, `Mask.get`);
* intersection: the **coverage product** `covMul a b = div255 (a · b)` = `round (a·b / 255)`,
  with the project's rounding (`div255`, Core/Color.lean: half up; ties cannot occur). It is
  exact on `0` and `255` (`covMul_zero_left`, `covMul_255_left`, …), so it agrees with `min`
  on pixels that are fully inside or outside either clip.

`c ∩ d` (`Clip.inter`) is a smart constructor: two rectangle clips intersect to the rectangle
clip of the geometric intersection (`rect_inter_rect`, by `rfl`); anything else becomes the raw
product node `both`. The raw product of two rectangles has the same coverage as the rectangle
of their intersection (`cov_both_rect`), so the shortcut changes nothing observable.

`Clip.bounds c : IRect` (normal form) contains every pixel with non-zero coverage. It is what
the renderer uses for clip confinement (R-0/R-1, tasks 2.8/2.9): `cov_eq_zero_of_not_contains`.

## What is proved (all here, next to the code)

* range: `cov_le_255`;
* commutativity: `cov_inter_comm` (`cov (c ∩ d) = cov (d ∩ c)` pointwise);
* monotonicity: `cov_inter_le_left`, `cov_inter_le_right` (`cov (c ∩ d) ≤ cov c`, `≤ cov d`),
  `cov_inter_mono_left`/`_right` (a larger operand gives a larger product);
* rectangles: `rect_inter_rect` (`rect a ∩ rect b = rect (a ∩ b)`), `cov_both_rect` (the raw
  product of two rectangle clips is exactly the rectangle clip of the intersection);
* full clip is the identity: `cov_rect_inter` (inside `r`, `rect r ∩ c` is `c`; outside it is
  `0`), `cov_rect_inter_of_subset`, `cov_inter_rect_of_subset` (a rectangle containing
  `c.bounds`, e.g. the whole surface, does not change `c`);
* confinement: `cov_eq_zero_of_not_contains` (coverage `0` outside `bounds`), `bounds_inter`
  (`bounds (c ∩ d) = bounds c ∩ bounds d`, hence `bounds_inter_subset_left`/`_right`),
  `bounds_isNormal`;
* associativity — **not exact** with rounding: `covMul (covMul 1 128) 128 = 1` but
  `covMul 1 (covMul 128 128) = 0`. What holds: `cov_inter_assoc_le` (the two groupings differ
  by at most 1 at every pixel) and `cov_inter_assoc_of_hard` (exact at a pixel where any of
  the three coverages is `0` or `255`), hence `cov_inter_assoc_of_Hard` for hard clips (every
  pixel `0` or `255`), e.g. any clip built from rectangles only (`Hard.rect`, `Hard.inter`);
* `applyMask`: a coverage mask multiplied by the clip; `applyMask_get` (each byte is the
  product), `applyMask_get_le_mask`, `applyMask_get_le_cov`, `applyMask_bounds_subset`.

**Ported** (design and the coverage-product lemmas) from safe-pdf
`SafePdf/Core/Raster/Clip.lean` §1–2 (`mul255`, `mul255_le_left`/`_right`/`_le_255`,
`mul255_255_left`, `mul255_zero_left`, `Mask.inter`, `covAt`) at commit
`c5e694d63eff613103037b9c273ecb072ad8a8ba` (MIT, same organisation), adapted: the product is
`div255 (a·b)` (equal to safe-pdf's `(a·b + 127) / 255`, as no ties occur), clips are a tree
(`Clip`) instead of a list of filled clip paths, rectangles use `LeanGtk.IRect` (normal form,
`∩`), masks use `LeanGtk.Mask` (`ofFn`). The clip cache, the counted fills and compositing of
that file are not ported (they belong to tasks 2.3/2.8 and the performance phases).
-/

namespace LeanGtk

/-- A clip: where drawing may change pixels, with a coverage `0 … 255` per device pixel. -/
inductive Clip where
  /-- A rectangle clip (half-open device pixels): coverage 255 inside, 0 outside. -/
  | rect (r : IRect)
  /-- A mask clip: the coverage bytes of a mask, at the mask's own origin (0 outside it). -/
  | mask (m : Mask)
  /-- The raw intersection of two clips: the coverage product. Prefer `c ∩ d`. -/
  | both (a b : Clip)

namespace Clip

instance : Inhabited Clip := ⟨rect GRect.empty⟩

/-! ## The coverage product -/

/-- Product of two coverages in `0 … 255`: `round (a · b / 255)` (`div255`, half up; ties
cannot occur). -/
def covMul (a b : Nat) : Nat := div255 (a * b)

/-- The coverage product is commutative. -/
theorem covMul_comm (a b : Nat) : covMul a b = covMul b a := by
  unfold covMul; rw [Nat.mul_comm]

/-- Zero coverage absorbs (left). -/
@[simp] theorem covMul_zero_left (b : Nat) : covMul 0 b = 0 := by
  unfold covMul div255; simp

/-- Zero coverage absorbs (right). -/
@[simp] theorem covMul_zero_right (a : Nat) : covMul a 0 = 0 := by
  unfold covMul div255; simp

/-- Full coverage is the unit (left). -/
@[simp] theorem covMul_255_left (b : Nat) : covMul 255 b = b := by
  unfold covMul div255; omega

/-- Full coverage is the unit (right). -/
@[simp] theorem covMul_255_right (a : Nat) : covMul a 255 = a := by
  unfold covMul div255; omega

/-- The product does not exceed the left factor. -/
theorem covMul_le_left (a : Nat) {b : Nat} (hb : b ≤ 255) : covMul a b ≤ a := by
  unfold covMul div255
  have : a * b ≤ a * 255 := Nat.mul_le_mul_left a hb
  omega

/-- The product does not exceed the right factor. -/
theorem covMul_le_right {a : Nat} (b : Nat) (ha : a ≤ 255) : covMul a b ≤ b := by
  rw [covMul_comm]; exact covMul_le_left b ha

/-- The product is monotone in both factors. -/
theorem covMul_mono {a a' b b' : Nat} (ha : a ≤ a') (hb : b ≤ b') :
    covMul a b ≤ covMul a' b' :=
  div255_mono (Nat.mul_le_mul ha hb)

/-- The two bounds of `div255 x` that the associativity estimate needs. -/
theorem div255_bounds (x : Nat) : 510 * div255 x ≤ 2 * x + 255 ∧
    2 * x + 256 ≤ 510 * div255 x + 510 := by
  unfold div255; omega

/-- **Associativity within 1.** The two groupings of three coverages (`a, c ≤ 255`) differ by
at most 1 (one direction; `covMul_assoc_le'` is the other). Exact associativity fails:
`covMul (covMul 1 128) 128 = 1`, `covMul 1 (covMul 128 128) = 0`. -/
theorem covMul_assoc_le {a b c : Nat} (ha : a ≤ 255) (hc : c ≤ 255) :
    covMul (covMul a b) c ≤ covMul a (covMul b c) + 1 := by
  unfold covMul
  have hq := div255_bounds (a * b)
  have hs := div255_bounds (b * c)
  generalize div255 (a * b) = q at hq
  generalize div255 (b * c) = s at hs
  have f1 := Nat.mul_le_mul_right c hq.1
  have f2 := Nat.mul_le_mul_right c hq.2
  have g1 := Nat.mul_le_mul_left a hs.1
  have g2 := Nat.mul_le_mul_left a hs.2
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm a 510,
    Nat.mul_left_comm a 2] at f1 f2 g1 g2
  have h255 : 255 * c ≤ 255 * 255 := Nat.mul_le_mul_left 255 hc
  have h255' : a * 255 ≤ 255 * 255 := Nat.mul_le_mul_right 255 ha
  unfold div255
  omega

/-- **Associativity within 1**, the other direction. -/
theorem covMul_assoc_le' {a b c : Nat} (ha : a ≤ 255) (hc : c ≤ 255) :
    covMul a (covMul b c) ≤ covMul (covMul a b) c + 1 := by
  unfold covMul
  have hq := div255_bounds (a * b)
  have hs := div255_bounds (b * c)
  generalize div255 (a * b) = q at hq
  generalize div255 (b * c) = s at hs
  have f1 := Nat.mul_le_mul_right c hq.1
  have f2 := Nat.mul_le_mul_right c hq.2
  have g1 := Nat.mul_le_mul_left a hs.1
  have g2 := Nat.mul_le_mul_left a hs.2
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm a 510,
    Nat.mul_left_comm a 2] at f1 f2 g1 g2
  have h255 : 255 * c ≤ 255 * 255 := Nat.mul_le_mul_left 255 hc
  have h255' : a * 255 ≤ 255 * 255 := Nat.mul_le_mul_right 255 ha
  unfold div255
  omega

/-- A coverage is **hard** when it is `0` or `255`. -/
def HardVal (v : Nat) : Prop := v = 0 ∨ v = 255

/-- **Exact associativity** when any one of the three coverages is `0` or `255`. -/
theorem covMul_assoc_of_hard {a b c : Nat} (h : HardVal a ∨ HardVal b ∨ HardVal c) :
    covMul (covMul a b) c = covMul a (covMul b c) := by
  rcases h with (h | h) | (h | h) | (h | h) <;> subst h <;> simp

/-! ## Coverage and bounds -/

/-- Coverage of device pixel `(x, y)` under the clip, `0 … 255`. -/
def cov : Clip → Int → Int → Nat
  | rect r, x, y => if r.contains (⟨x, y⟩ : IPoint) then 255 else 0
  | mask m, x, y => (m.get x y).toNat
  | both a b, x, y => covMul (a.cov x y) (b.cov x y)

/-- A rectangle (normal form) holding every pixel of non-zero coverage
(`cov_eq_zero_of_not_contains`). -/
def bounds : Clip → IRect
  | rect r => r.normalize
  | mask m => m.bounds.normalize
  | both a b => a.bounds ∩ b.bounds

/-- Intersection of clips: the coverage product, with two rectangle clips intersected
geometrically (`rect_inter_rect`). -/
def inter : Clip → Clip → Clip
  | rect a, rect b => rect (a ∩ b)
  | c, d => both c d

instance : Inter Clip := ⟨inter⟩

/-- Rectangle clip coverage: 255 inside, 0 outside. -/
theorem cov_rect (r : IRect) (x y : Int) :
    (rect r).cov x y = if r.contains (⟨x, y⟩ : IPoint) then 255 else 0 := rfl

/-- Mask clip coverage: the mask byte. -/
theorem cov_mask (m : Mask) (x y : Int) : (mask m).cov x y = (m.get x y).toNat := rfl

/-- Raw intersection coverage: the product. -/
theorem cov_both (a b : Clip) (x y : Int) :
    (both a b).cov x y = covMul (a.cov x y) (b.cov x y) := rfl

/-- **Rect ∩ rect is the rectangle of the geometric intersection** (as clips, exactly). -/
theorem rect_inter_rect (a b : IRect) : rect a ∩ rect b = rect (a ∩ b) := rfl

/-- **The raw product of two rectangle clips** has exactly the coverage of the rectangle clip
of their geometric intersection. -/
theorem cov_both_rect (a b : IRect) (x y : Int) :
    (both (rect a) (rect b)).cov x y = (rect (a ∩ b)).cov x y := by
  simp only [cov_both, cov_rect]
  by_cases ha : a.contains (⟨x, y⟩ : IPoint) <;> by_cases hb : b.contains (⟨x, y⟩ : IPoint) <;>
    simp [ha, hb, GRect.contains_inter]

/-- **Intersection coverage is the product** of the coverages. -/
theorem cov_inter (c d : Clip) (x y : Int) :
    (c ∩ d).cov x y = covMul (c.cov x y) (d.cov x y) := by
  show (inter c d).cov x y = _
  cases c <;> cases d <;> first | exact cov_both_rect _ _ x y |>.symm | rfl

/-- Coverage is at most 255. -/
theorem cov_le_255 (c : Clip) (x y : Int) : c.cov x y ≤ 255 := by
  induction c with
  | rect r => rw [cov_rect]; split <;> omega
  | mask m => rw [cov_mask]; have := (m.get x y).toNat_lt; omega
  | both a b iha _ => rw [cov_both]; exact Nat.le_trans (covMul_le_left _ (by assumption)) iha

/-- **Commutativity** of intersection, pointwise. -/
theorem cov_inter_comm (c d : Clip) (x y : Int) : (c ∩ d).cov x y = (d ∩ c).cov x y := by
  rw [cov_inter, cov_inter, covMul_comm]

/-- **Monotone:** intersecting never increases coverage (left operand). -/
theorem cov_inter_le_left (c d : Clip) (x y : Int) : (c ∩ d).cov x y ≤ c.cov x y := by
  rw [cov_inter]; exact covMul_le_left _ (cov_le_255 d x y)

/-- **Monotone:** intersecting never increases coverage (right operand). -/
theorem cov_inter_le_right (c d : Clip) (x y : Int) : (c ∩ d).cov x y ≤ d.cov x y := by
  rw [cov_inter]; exact covMul_le_right _ (cov_le_255 c x y)

/-- A larger left operand gives a larger intersection. -/
theorem cov_inter_mono_left {c c' : Clip} (d : Clip) {x y : Int}
    (h : c.cov x y ≤ c'.cov x y) : (c ∩ d).cov x y ≤ (c' ∩ d).cov x y := by
  rw [cov_inter, cov_inter]; exact covMul_mono h (Nat.le_refl _)

/-- A larger right operand gives a larger intersection. -/
theorem cov_inter_mono_right (c : Clip) {d d' : Clip} {x y : Int}
    (h : d.cov x y ≤ d'.cov x y) : (c ∩ d).cov x y ≤ (c ∩ d').cov x y := by
  rw [cov_inter, cov_inter]; exact covMul_mono (Nat.le_refl _) h

/-- **Confinement:** outside `bounds` the coverage is 0. -/
theorem cov_eq_zero_of_not_contains {c : Clip} {x y : Int}
    (h : ¬ c.bounds.contains (⟨x, y⟩ : IPoint)) : c.cov x y = 0 := by
  induction c with
  | rect r =>
    simp only [bounds, GRect.contains_normalize] at h
    simp [cov_rect, h]
  | mask m =>
    simp only [bounds, GRect.contains_normalize] at h
    rw [cov_mask, Mask.get_of_not_contains h]; rfl
  | both a b iha ihb =>
    simp only [bounds, GRect.contains_inter, Classical.not_and_iff_not_or_not] at h
    rw [cov_both]
    rcases h with h | h
    · rw [iha h]; simp
    · rw [ihb h]; simp

/-- `bounds` is in normal form. -/
theorem bounds_isNormal (c : Clip) : c.bounds.IsNormal := by
  cases c with
  | rect r => exact GRect.normalize_isNormal r
  | mask m => exact GRect.normalize_isNormal _
  | both a b => exact GRect.inter_isNormal _ _

/-- **Bounds of an intersection** are the intersection of the bounds. -/
theorem bounds_inter (c d : Clip) : (c ∩ d).bounds = c.bounds ∩ d.bounds := by
  show (inter c d).bounds = _
  cases c <;> cases d <;> try rfl
  rename_i a b
  show (a ∩ b).normalize = a.normalize ∩ b.normalize
  rw [GRect.normalize_of_isNormal (GRect.inter_isNormal a b)]
  apply GRect.eq_of_contains_iff (GRect.inter_isNormal a b) (GRect.inter_isNormal _ _)
  intro p
  simp only [GRect.contains_inter, GRect.contains_normalize]

/-- The bounds of `c ∩ d` lie inside the bounds of `c`. -/
theorem bounds_inter_subset_left (c d : Clip) : (c ∩ d).bounds ⊆ c.bounds := by
  rw [bounds_inter]; intro p hp; exact ((GRect.contains_inter _ _ p).mp hp).1

/-- The bounds of `c ∩ d` lie inside the bounds of `d`. -/
theorem bounds_inter_subset_right (c d : Clip) : (c ∩ d).bounds ⊆ d.bounds := by
  rw [bounds_inter]; intro p hp; exact ((GRect.contains_inter _ _ p).mp hp).2

/-- **A rectangle clip is the identity inside it** and 0 outside. -/
theorem cov_rect_inter (r : IRect) (c : Clip) (x y : Int) :
    (rect r ∩ c).cov x y = if r.contains (⟨x, y⟩ : IPoint) then c.cov x y else 0 := by
  rw [cov_inter, cov_rect]
  by_cases h : r.contains (⟨x, y⟩ : IPoint) <;> simp [h]

/-- **Full clip is the identity:** a rectangle containing `c.bounds` (e.g. the surface) does
not change `c` (left operand). -/
theorem cov_rect_inter_of_subset {r : IRect} {c : Clip} (h : c.bounds ⊆ r) (x y : Int) :
    (rect r ∩ c).cov x y = c.cov x y := by
  rw [cov_rect_inter]
  by_cases hr : r.contains (⟨x, y⟩ : IPoint)
  · simp [hr]
  · simp only [hr, ite_false]
    exact (cov_eq_zero_of_not_contains fun hc => hr (h _ hc)).symm

/-- **Full clip is the identity** (right operand). -/
theorem cov_inter_rect_of_subset {r : IRect} {c : Clip} (h : c.bounds ⊆ r) (x y : Int) :
    (c ∩ rect r).cov x y = c.cov x y := by
  rw [cov_inter_comm]; exact cov_rect_inter_of_subset h x y

/-! ## Associativity -/

/-- **Associativity within 1:** the two groupings of an intersection of three clips differ by
at most 1 at every pixel. -/
theorem cov_inter_assoc_le (a b c : Clip) (x y : Int) :
    (a ∩ b ∩ c).cov x y ≤ (a ∩ (b ∩ c)).cov x y + 1 ∧
      (a ∩ (b ∩ c)).cov x y ≤ (a ∩ b ∩ c).cov x y + 1 := by
  simp only [cov_inter]
  exact ⟨covMul_assoc_le (cov_le_255 a x y) (cov_le_255 c x y),
    covMul_assoc_le' (cov_le_255 a x y) (cov_le_255 c x y)⟩

/-- **Exact associativity** at a pixel where any of the three coverages is 0 or 255. -/
theorem cov_inter_assoc_of_hard {a b c : Clip} {x y : Int}
    (h : HardVal (a.cov x y) ∨ HardVal (b.cov x y) ∨ HardVal (c.cov x y)) :
    (a ∩ b ∩ c).cov x y = (a ∩ (b ∩ c)).cov x y := by
  simp only [cov_inter]; exact covMul_assoc_of_hard h

/-- A clip is **hard** when every pixel has coverage 0 or 255. -/
def Hard (c : Clip) : Prop := ∀ x y, HardVal (c.cov x y)

/-- Rectangle clips are hard. -/
theorem Hard.rect (r : IRect) : (Clip.rect r).Hard := by
  intro x y; unfold HardVal; rw [cov_rect]; split <;> simp

/-- The intersection of hard clips is hard. -/
theorem Hard.inter {c d : Clip} (hc : c.Hard) (hd : d.Hard) : (c ∩ d).Hard := by
  intro x y; unfold HardVal; rw [cov_inter]
  rcases hc x y with h | h <;> rcases hd x y with h' | h' <;> rw [h, h'] <;> simp

/-- **Exact associativity** when any of the three clips is hard (e.g. built from rectangles
only). -/
theorem cov_inter_assoc_of_Hard {a b c : Clip} (h : a.Hard ∨ b.Hard ∨ c.Hard) (x y : Int) :
    (a ∩ b ∩ c).cov x y = (a ∩ (b ∩ c)).cov x y := by
  apply cov_inter_assoc_of_hard
  rcases h with h | h | h
  · exact Or.inl (h x y)
  · exact Or.inr (Or.inl (h x y))
  · exact Or.inr (Or.inr (h x y))

/-! ## Applying a clip to a coverage mask -/

/-- The coverage mask `m` multiplied by the clip: pixel `(x, y)` is
`covMul (m.get x y) (c.cov x y)` (`applyMask_get`), stored over `m.bounds ∩ c.bounds`. -/
def applyMask (c : Clip) (m : Mask) : Mask :=
  let r := m.bounds ∩ c.bounds
  Mask.ofFn r.x0 r.y0 (r.x1 - r.x0).toNat (r.y1 - r.y0).toNat
    (fun x y => UInt8.ofNat (covMul (m.get x y).toNat (c.cov x y)))

/-- The mask of `applyMask` lies inside `m.bounds ∩ c.bounds`. -/
theorem applyMask_bounds_subset (c : Clip) (m : Mask) :
    (c.applyMask m).bounds ⊆ m.bounds ∩ c.bounds := by
  intro p hp
  simp only [applyMask, Mask.ofFn, Mask.bounds, GRect.contains] at hp ⊢
  omega

/-- **Each byte of `applyMask` is the product** of the mask byte and the clip coverage. -/
theorem applyMask_get (c : Clip) (m : Mask) (x y : Int) :
    ((c.applyMask m).get x y).toNat = covMul (m.get x y).toNat (c.cov x y) := by
  unfold applyMask
  rw [Mask.get_ofFn]
  by_cases hin : (m.bounds ∩ c.bounds).contains (⟨x, y⟩ : IPoint)
  · have hc : (m.bounds ∩ c.bounds).x0 ≤ x ∧
        x < (m.bounds ∩ c.bounds).x0 + ((m.bounds ∩ c.bounds).x1 - (m.bounds ∩ c.bounds).x0).toNat ∧
        (m.bounds ∩ c.bounds).y0 ≤ y ∧
        y < (m.bounds ∩ c.bounds).y0 + ((m.bounds ∩ c.bounds).y1 - (m.bounds ∩ c.bounds).y0).toNat := by
      simp only [GRect.contains] at hin; omega
    rw [Buf.ite_pos hc, UInt8.toNat_ofNat']
    exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le
      (Nat.le_trans (covMul_le_right _ (Nat.le_of_lt_succ (m.get x y).toNat_lt))
        (cov_le_255 c x y)))
  · have hc : ¬ ((m.bounds ∩ c.bounds).x0 ≤ x ∧
        x < (m.bounds ∩ c.bounds).x0 + ((m.bounds ∩ c.bounds).x1 - (m.bounds ∩ c.bounds).x0).toNat ∧
        (m.bounds ∩ c.bounds).y0 ≤ y ∧
        y < (m.bounds ∩ c.bounds).y0 + ((m.bounds ∩ c.bounds).y1 - (m.bounds ∩ c.bounds).y0).toNat) := by
      simp only [GRect.contains] at hin; omega
    rw [Buf.ite_neg hc]
    rw [GRect.contains_inter, Classical.not_and_iff_not_or_not] at hin
    rcases hin with h | h
    · rw [Mask.get_of_not_contains h]; simp
    · rw [cov_eq_zero_of_not_contains h]; simp

/-- Clipping a mask never increases its coverage. -/
theorem applyMask_get_le_mask (c : Clip) (m : Mask) (x y : Int) :
    ((c.applyMask m).get x y).toNat ≤ (m.get x y).toNat := by
  rw [applyMask_get]; exact covMul_le_left _ (cov_le_255 c x y)

/-- A clipped mask is at most the clip coverage (in particular 0 outside `c.bounds`). -/
theorem applyMask_get_le_cov (c : Clip) (m : Mask) (x y : Int) :
    ((c.applyMask m).get x y).toNat ≤ c.cov x y := by
  rw [applyMask_get]; exact covMul_le_right _ (Nat.le_of_lt_succ (m.get x y).toNat_lt)

end Clip

end LeanGtk
