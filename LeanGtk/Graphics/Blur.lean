import LeanGtk.Graphics.Mask
import LeanGtk.Core.Len

/-!
# Box blur and box shadows (Plan.md §4.3 R-11, §5.5; task 2.7)

A box shadow is a coverage `Mask` blurred by **three exact box filters**, offset, and paired
with a colour; compositing it is the renderer's job (tasks 2.8, 2.9).

## The box filter

A horizontal box pass of radius `r` replaces each pixel by the mean of the `2r + 1` pixels
`x - r … x + r` of its row (`Mask.get`, so coverage `0` outside the mask), **rounded half up**:
`mean r s = (s + r) / (2r + 1)` (`Nat` division) for the window sum `s`. That is exactly
`roundHalf (s / (2r + 1))` (`mean_eq_roundHalf`); ties cannot occur because the window is odd.
The mean of bytes is at most `255` (`mean_le_255`), so the stored byte is the mean itself, with
no wrap-around or clamping. A vertical pass is the same along a column. The output of a pass
grows by `r` on both sides of its direction, so nothing is truncated:

* `hRef r m`, `vRef r m` — the reference passes, defined pixel by pixel (`Mask.ofFn` of the
  rounded window mean); `boxRef r = vRef r ∘ hRef r` is one two-dimensional box filter;
* `blurRef r₁ r₂ r₃ = boxRef r₃ ∘ boxRef r₂ ∘ boxRef r₁` — three box filters (the usual
  approximation of a Gaussian); the result covers the input's bounds grown by `r₁ + r₂ + r₃`
  on every side (`blur_bounds`) and is zero outside them (`blur_get_outside`).

## The fast passes

`hBox` computes a horizontal pass with a **sliding window**: one tail-recursive fold per row
keeps the running window sum (add the pixel entering, subtract the one leaving) and pushes
each output byte into one pre-sized buffer, so a pass costs `O(1)` per pixel whatever the
radius. `vBox` transposes, runs `hBox` and transposes back. Both are proved equal to the
references (`hBox_eq`, `vBox_eq`), and the references carry `@[csimp]` so compiled code that
names them runs the fast passes. `blur` is built from the fast passes and equals `blurRef`
(`blur_eq`).

## Blur radius and shadows

`blurR R` splits a blur radius `R` into the three box radii `⌈R/3⌉, ⌊(R+1)/3⌋, ⌊R/3⌋`, which
add up to `R` (`split_sum`), so the shadow of a mask is zero outside its bounds grown by `R`.
`Shadow` (offset, radius, colour) and `Shadow.ofMask` / `Shadow.ofRect` give the blurred,
offset mask and the colour; a blurred side larger than `Limits.side` is refused with
`Error.limitExceeded .side`.
-/

namespace LeanGtk

namespace Blur

/-! ## Window sums and the rounded mean -/

/-- The sum of `f` over the window `c - r, …, c + r` (`2r + 1` values). -/
def windowSum (f : Int → Nat) (c : Int) (r : Nat) : Nat :=
  ((List.range (2 * r + 1)).map fun (k : Nat) => f (c - r + k)).sum

/-- The mean of a window sum `s` over `2r + 1` values, rounded half up (exact `Nat` division;
equals `roundHalf (s / (2r + 1))`, `mean_eq_roundHalf`). -/
def mean (r s : Nat) : Nat := (s + r) / (2 * r + 1)

/-- A window of zeros sums to zero. -/
theorem windowSum_eq_zero {f : Int → Nat} {c : Int} {r : Nat}
    (h : ∀ k : Nat, k < 2 * r + 1 → f (c - r + k) = 0) : windowSum f c r = 0 := by
  unfold windowSum
  suffices ∀ n, n ≤ 2 * r + 1 → ((List.range n).map fun (k : Nat) => f (c - r + k)).sum = 0 from
    this _ (Nat.le_refl _)
  intro n
  induction n with
  | zero => intro; rfl
  | succ n ih =>
    intro hn
    rw [List.range_succ, List.map_append, List.sum_append, ih (by omega)]
    simp [h n (by omega)]

/-- Sliding the window one step: the new sum plus the value leaving equals the old sum plus
the value entering. -/
theorem windowSum_succ (f : Int → Nat) (c : Int) (r : Nat) :
    windowSum f (c + 1) r + f (c - r) = windowSum f c r + f (c + r + 1) := by
  unfold windowSum
  conv => rhs; rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
  rw [List.range_succ, List.map_append, List.sum_append]
  have e : ((List.range (2 * r)).map fun (k : Nat) => f (c + 1 - r + k)) =
      (List.range (2 * r)).map ((fun k : Nat => f (c - r + k)) ∘ Nat.succ) := by
    apply List.map_congr_left
    intro k _
    simp only [Function.comp]
    congr 1; omega
  rw [e]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have e1 : f (c + 1 - r + ((2 * r : Nat) : Int)) = f (c + r + 1) := by congr 1; omega
  have e2 : f (c - r + ((0 : Nat) : Int)) = f (c - r) := by congr 1; omega
  rw [e1, e2]
  omega

/-- A window of values `≤ B` sums to at most `(2r + 1) · B`. -/
theorem windowSum_le {f : Int → Nat} {B : Nat} (h : ∀ x, f x ≤ B) (c : Int) (r : Nat) :
    windowSum f c r ≤ (2 * r + 1) * B := by
  unfold windowSum
  suffices ∀ n, ((List.range n).map fun (k : Nat) => f (c - r + k)).sum ≤ n * B from this _
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, Nat.succ_mul]
    have := h (c - r + n)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega

/-- The rounded mean of bytes is a byte: if every value is at most 255, so is the mean. -/
theorem mean_le_255 {f : Int → Nat} (h : ∀ x, f x ≤ 255) (c : Int) (r : Nat) :
    mean r (windowSum f c r) ≤ 255 := by
  have hs := windowSum_le h c r
  unfold mean
  have : (windowSum f c r + r) / (2 * r + 1) < 256 :=
    (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
  omega

/-- The mean of zero is zero. -/
theorem mean_zero (r : Nat) : mean r 0 = 0 := by
  unfold mean; exact Nat.div_eq_of_lt (by omega)

/-- `mean` is the exact mean rounded half up: `mean r s = roundHalf (s / (2r + 1))`. -/
theorem mean_eq_roundHalf (r s : Nat) :
    (mean r s : Int) = roundHalf ((s : Rat) / ((2 * r + 1 : Nat) : Rat)) := by
  symm
  rw [roundHalf_eq_iff]
  have hd : (0 : Rat) < ((2 * r + 1 : Nat) : Rat) := by
    exact_mod_cast (show 0 < 2 * r + 1 by omega)
  have hdm := Nat.div_add_mod (s + r) (2 * r + 1)
  have hml := Nat.mod_lt (s + r) (show 2 * r + 1 > 0 by omega)
  generalize hq : (s + r) / (2 * r + 1) = q at hdm
  generalize hm : (s + r) % (2 * r + 1) = t at hdm hml
  have hc : (s : Rat) = ((2 * r + 1 : Nat) : Rat) * (q : Rat) + (t : Rat) - (r : Rat) := by
    have : ((s + r : Nat) : Rat) = (((2 * r + 1) * q + t : Nat) : Rat) := by rw [hdm]
    push_cast at this ⊢
    grind
  have hmean : ((mean r s : Nat) : Int) = (q : Int) := by unfold mean; rw [hq]
  rw [hmean]
  simp only [Rat.intCast_natCast]
  have ht : (t : Rat) + 1 ≤ ((2 * r + 1 : Nat) : Rat) := by
    have : ((t + 1 : Nat) : Rat) ≤ ((2 * r + 1 : Nat) : Rat) :=
      Rat.natCast_le_natCast.mpr (by omega)
    push_cast at this ⊢; exact this
  push_cast at hd ht hc ⊢
  constructor
  · apply Rat.not_lt.mp
    intro hlt
    rw [Rat.div_lt_iff hd] at hlt
    rw [hc] at hlt
    have h0 : (0 : Rat) ≤ (t : Rat) := by exact_mod_cast Nat.zero_le t
    grind
  · rw [Rat.div_lt_iff hd, hc]
    grind

/-! ## Reference passes -/

/-- The window sum of the horizontal pass of radius `r` at pixel `(x, y)`: coverage of
`x - r … x + r` in row `y`. -/
def hSum (r : Nat) (m : Mask) (x y : Int) : Nat :=
  windowSum (fun x' => (m.get x' y).toNat) x r

/-- The window sum of the vertical pass of radius `r` at pixel `(x, y)`: coverage of
`y - r … y + r` in column `x`. -/
def vSum (r : Nat) (m : Mask) (x y : Int) : Nat :=
  windowSum (fun y' => (m.get x y').toNat) y r

/-- The reference horizontal box pass of radius `r`: every pixel of `m`'s rows, widened by
`r` on both sides, is the rounded mean of its window. -/
def hRef (r : Nat) (m : Mask) : Mask :=
  Mask.ofFn (m.x0 - r) m.y0 (m.w + 2 * r) m.h fun x y => UInt8.ofNat (mean r (hSum r m x y))

/-- The reference vertical box pass of radius `r`: every pixel of `m`'s columns, lengthened by
`r` at both ends, is the rounded mean of its window. -/
def vRef (r : Nat) (m : Mask) : Mask :=
  Mask.ofFn m.x0 (m.y0 - r) m.w (m.h + 2 * r) fun x y => UInt8.ofNat (mean r (vSum r m x y))

/-- One reference two-dimensional box filter of radius `r`: horizontal, then vertical. -/
def boxRef (r : Nat) (m : Mask) : Mask := vRef r (hRef r m)

/-- The reference blur: three box filters of radii `r₁`, `r₂`, `r₃`, in that order. -/
def blurRef (r₁ r₂ r₃ : Nat) (m : Mask) : Mask := boxRef r₃ (boxRef r₂ (boxRef r₁ m))

/-- A coverage byte as a number is at most 255. -/
theorem get_toNat_le (m : Mask) (x y : Int) : (m.get x y).toNat ≤ 255 := by
  have := (m.get x y).toNat_lt; omega

/-- Every pixel of the horizontal pass, inside or outside its rectangle, is the rounded mean
of its window (outside, the window holds only zeros). -/
theorem hRef_get (r : Nat) (m : Mask) (x y : Int) :
    (hRef r m).get x y = UInt8.ofNat (mean r (hSum r m x y)) := by
  unfold hRef
  rw [Mask.get_ofFn]
  by_cases hc : m.x0 - r ≤ x ∧ x < m.x0 - r + (m.w + 2 * r : Nat) ∧ m.y0 ≤ y ∧ y < m.y0 + m.h
  · rw [Buf.ite_pos hc]
  · rw [Buf.ite_neg hc]
    have h0 : hSum r m x y = 0 := by
      apply windowSum_eq_zero
      intro k hk
      rw [Mask.get_of_not_contains]; · rfl
      simp only [Mask.bounds, GRect.contains]; omega
    rw [h0, mean_zero]; rfl

/-- Every pixel of the vertical pass is the rounded mean of its window. -/
theorem vRef_get (r : Nat) (m : Mask) (x y : Int) :
    (vRef r m).get x y = UInt8.ofNat (mean r (vSum r m x y)) := by
  unfold vRef
  rw [Mask.get_ofFn]
  by_cases hc : m.x0 ≤ x ∧ x < m.x0 + m.w ∧ m.y0 - r ≤ y ∧ y < m.y0 - r + (m.h + 2 * r : Nat)
  · rw [Buf.ite_pos hc]
  · rw [Buf.ite_neg hc]
    have h0 : vSum r m x y = 0 := by
      apply windowSum_eq_zero
      intro k hk
      rw [Mask.get_of_not_contains]; · rfl
      simp only [Mask.bounds, GRect.contains]; omega
    rw [h0, mean_zero]; rfl

/-- The byte of a horizontal-pass pixel is exactly its rounded mean (no wrap-around). -/
theorem hRef_get_toNat (r : Nat) (m : Mask) (x y : Int) :
    ((hRef r m).get x y).toNat = mean r (hSum r m x y) := by
  rw [hRef_get, UInt8.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by have := mean_le_255 (get_toNat_le m · y) x r; unfold hSum; omega)

/-- The byte of a vertical-pass pixel is exactly its rounded mean (no wrap-around). -/
theorem vRef_get_toNat (r : Nat) (m : Mask) (x y : Int) :
    ((vRef r m).get x y).toNat = mean r (vSum r m x y) := by
  rw [vRef_get, UInt8.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by have := mean_le_255 (get_toNat_le m x ·) y r; unfold vSum; omega)

/-! ## Masks are determined by their position, size and pixels -/

/-- An in-bounds buffer read is the pixel. -/
theorem rd_eq_get (m : Mask) {i j : Nat} (hi : i < m.w) (hj : j < m.h) :
    Buf.rd m.data (j * m.w + i) = m.get (m.x0 + i) (m.y0 + j) := by
  rw [Mask.get_eq_getIdx m i j hi hj]
  unfold Buf.rd Mask.getIdx
  simp [m.idx_lt hi hj]

/-- Two masks with the same rectangle and the same pixels are equal. -/
theorem mask_ext {m n : Mask} (hx : m.x0 = n.x0) (hy : m.y0 = n.y0) (hw : m.w = n.w)
    (hh : m.h = n.h) (hg : ∀ x y, m.get x y = n.get x y) : m = n := by
  have hd : m.data = n.data := by
    apply Buf.ext_rd (by rw [m.size_eq, n.size_eq, hw, hh])
    intro t ht
    rw [m.size_eq] at ht
    have hw0 : 0 < m.w := Nat.pos_of_ne_zero (by intro e; rw [e, Nat.zero_mul] at ht; omega)
    have hi : t % m.w < m.w := Nat.mod_lt _ hw0
    have hj : t / m.w < m.h := (Nat.div_lt_iff_lt_mul hw0).mpr (by rw [Nat.mul_comm]; exact ht)
    have ht' : t = t / m.w * m.w + t % m.w := by
      have := Nat.div_add_mod t m.w; rw [Nat.mul_comm] at this; omega
    have h1 := rd_eq_get m hi hj
    have h2 := rd_eq_get n (i := t % m.w) (j := t / m.w) (by omega) (by omega)
    rw [← ht'] at h1
    rw [← hw, ← ht', ← hx, ← hy] at h2
    rw [h1, h2, hg]
  cases m; cases n
  simp only at hx hy hw hh hd
  subst hx hy hw hh hd
  rfl

/-! ## The fast horizontal pass: a sliding window -/

/-- Pixel `(i, j)` of `m` (column `i`, row `j`, counted from the mask's corner) as a number;
`0` past the right edge or below the last row. -/
@[inline] def rowIn (m : Mask) (j i : Nat) : Nat :=
  if i < m.w then (Buf.rd m.data (j * m.w + i)).toNat else 0

/-- `rowIn` reads the pixel. -/
theorem rowIn_eq (m : Mask) (j i : Nat) : rowIn m j i = (m.get (m.x0 + i) (m.y0 + j)).toNat := by
  unfold rowIn
  by_cases hi : i < m.w
  · rw [Buf.ite_pos hi]
    by_cases hj : j < m.h
    · rw [rd_eq_get m hi hj]
    · have hm := Nat.mul_le_mul_right m.w (Nat.not_lt.mp hj)
      have hr : Buf.rd m.data (j * m.w + i) = 0 := by
        have hn : ¬ (j * m.w + i < m.data.size) := by
          rw [m.size_eq, Nat.mul_comm m.w m.h]; omega
        unfold Buf.rd
        simp only [hn, dite_false]
      rw [hr, Mask.get_of_not_contains]
      simp only [Mask.bounds, GRect.contains]; omega
  · rw [Buf.ite_neg hi, Mask.get_of_not_contains]; · rfl
    simp only [Mask.bounds, GRect.contains]; omega

/-- One step of a row: the running sum `st.2` of the window ending at column `c - 1` (input
columns, counted from the mask's corner) gains column `c` and loses column `c - 2r - 1`; the
new window's rounded mean is pushed. -/
@[inline] def hStep (m : Mask) (r j : Nat) (st : ByteArray × Nat) (c : Nat) : ByteArray × Nat :=
  let s := st.2 + rowIn m j c - (if 2 * r + 1 ≤ c then rowIn m j (c - (2 * r + 1)) else 0)
  (st.1.push (UInt8.ofNat (mean r s)), s)

/-- Row `j` of the horizontal pass, pushed after `b`: `m.w + 2r` bytes. -/
def hRow (m : Mask) (r j : Nat) (b : ByteArray) : ByteArray :=
  (Fold.range 0 (m.w + 2 * r) (b, 0) (hStep m r j)).1

/-- The bytes of the horizontal pass: every row through `hRow`, into one pre-sized buffer. -/
def hData (r : Nat) (m : Mask) : ByteArray :=
  Fold.range 0 m.h (ByteArray.emptyWithCapacity (m.h * (m.w + 2 * r))) fun b j => hRow m r j b

/-- Simulation: a fold over pairs whose second component follows `S` and whose first
component follows `g` is the pair of the fold of `g` and `S hi`. -/
theorem range_sim {β γ : Type} (f : β × γ → Nat → β × γ) (g : β → Nat → β) (S : Nat → γ)
    {lo hi : Nat} (hle : lo ≤ hi)
    (h : ∀ i b, lo ≤ i → i < hi → f (b, S i) i = (g b i, S (i + 1))) (b : β) :
    Fold.range lo hi (b, S lo) f = (Fold.range lo hi b g, S hi) := by
  suffices ∀ n i (b : β), hi - i = n → lo ≤ i → i ≤ hi →
      Fold.range i hi (b, S i) f = (Fold.range i hi b g, S hi) from
    this _ lo b rfl (Nat.le_refl _) hle
  intro n
  induction n with
  | zero =>
    intro i b hn _ hih
    have : i = hi := by omega
    subst this
    rw [Fold.range_ge (Nat.le_refl _), Fold.range_ge (Nat.le_refl _)]
  | succ n ih =>
    intro i b hn hli hih
    rw [Fold.range_lt (lo := i) (hi := hi) (by omega), Fold.range_lt (lo := i) (hi := hi) (by omega),
      h i b hli (by omega)]
    exact ih (i + 1) _ (by omega) (by omega) (by omega)

/-- The value pixel `(c, j)` of the horizontal pass gets (counted from its corner). -/
def hVal (r : Nat) (m : Mask) (j c : Nat) : UInt8 :=
  UInt8.ofNat (mean r (hSum r m (m.x0 - r + c) (m.y0 + j)))

/-- The running sum before column `c` of row `j`: the window sum ending at input column
`c - 1` (centred at output column `c - 1`). -/
def hT (r : Nat) (m : Mask) (j c : Nat) : Nat := hSum r m (m.x0 - r + c - 1) (m.y0 + j)

/-- Before the first column the running sum is zero. -/
theorem hT_zero (r : Nat) (m : Mask) (j : Nat) : hT r m j 0 = 0 := by
  unfold hT hSum
  apply windowSum_eq_zero
  intro k hk
  rw [Mask.get_of_not_contains]; · rfl
  simp only [Mask.bounds, GRect.contains]; omega

/-- Sliding the running sum by one column. -/
theorem hT_succ (r : Nat) (m : Mask) (j c : Nat) :
    hT r m j (c + 1) = hT r m j c + rowIn m j c -
      (if 2 * r + 1 ≤ c then rowIn m j (c - (2 * r + 1)) else 0) := by
  have hw := windowSum_succ (fun x' => (m.get x' (m.y0 + j)).toNat) (m.x0 - r + c - 1) r
  have e1 : m.x0 - ↑r + ↑c - 1 + 1 = m.x0 - r + ((c + 1 : Nat) : Int) - 1 := by omega
  have e2 : m.x0 - ↑r + ↑c - 1 + ↑r + 1 = m.x0 + (c : Int) := by omega
  rw [e1, e2] at hw
  have hin : (m.get (m.x0 + (c : Int)) (m.y0 + j)).toNat = rowIn m j c :=
    (rowIn_eq m j c).symm
  have hout : (m.get (m.x0 - ↑r + ↑c - 1 - ↑r) (m.y0 + j)).toNat =
      (if 2 * r + 1 ≤ c then rowIn m j (c - (2 * r + 1)) else 0) := by
    by_cases hc : 2 * r + 1 ≤ c
    · rw [Buf.ite_pos hc, rowIn_eq]
      have e : m.x0 - ↑r + ↑c - 1 - ↑r = m.x0 + ((c - (2 * r + 1) : Nat) : Int) := by omega
      rw [e]
    · rw [Buf.ite_neg hc, Mask.get_of_not_contains]; · rfl
      simp only [Mask.bounds, GRect.contains]; omega
  rw [hin, hout] at hw
  unfold hT hSum
  omega

/-- One step of the sliding window from the right running sum pushes the reference value and
moves the running sum on. -/
theorem hStep_hT (m : Mask) (r j c : Nat) (b : ByteArray) :
    hStep m r j (b, hT r m j c) c = (b.push (hVal r m j c), hT r m j (c + 1)) := by
  have hv : hVal r m j c = UInt8.ofNat (mean r (hT r m j (c + 1))) := by
    unfold hVal hT
    have e : m.x0 - ↑r + ((c + 1 : Nat) : Int) - 1 = m.x0 - ↑r + ↑c := by omega
    rw [e]
  rw [hv, hT_succ]
  rfl

/-- A row of the sliding window pushes exactly the reference values. -/
theorem hRow_eq (m : Mask) (r j : Nat) (b : ByteArray) :
    hRow m r j b = Fold.range 0 (m.w + 2 * r) b fun b c => b.push (hVal r m j c) := by
  have key := range_sim (hStep m r j) (fun b c => b.push (hVal r m j c)) (hT r m j) (lo := 0)
    (hi := m.w + 2 * r) (Nat.zero_le _) (fun c b _ _ => hStep_hT m r j c b) b
  unfold hRow
  have h0 : ((b, 0) : ByteArray × Nat) = (b, hT r m j 0) := by rw [hT_zero]
  rw [h0, key]

/-- The sliding-window bytes are the reference bytes (row-major `buildRows` of `hVal`). -/
theorem hData_eq (r : Nat) (m : Mask) :
    hData r m = Buf.buildRows m.h (m.w + 2 * r) (hVal r m) := by
  unfold hData Buf.buildRows
  congr 1
  funext b j
  exact hRow_eq m r j b

/-- The sliding-window buffer has one byte per pixel of the widened mask. -/
theorem hData_size (r : Nat) (m : Mask) : (hData r m).size = (m.w + 2 * r) * m.h := by
  rw [hData_eq, (Buf.buildRows_spec _ _ _).1, Nat.mul_comm]

/-- The fast horizontal box pass of radius `r` (sliding window, `O(1)` per pixel). -/
def hBox (r : Nat) (m : Mask) : Mask :=
  ⟨m.x0 - r, m.y0, m.w + 2 * r, m.h, hData r m, hData_size r m⟩

/-- The sliding-window pass equals the reference pass. -/
theorem hBox_eq (r : Nat) (m : Mask) : hBox r m = hRef r m := by
  unfold hBox hRef Mask.ofFn
  simp only [Mask.mk.injEq, true_and]
  rw [hData_eq]
  rfl

/-- Compiled code that names the reference horizontal pass runs the sliding window. -/
@[csimp] theorem hRef_eq_hBox : @hRef = @hBox := by
  funext r m; exact (hBox_eq r m).symm

/-! ## The fast vertical pass: transpose, slide, transpose back -/

/-- The transposed mask: pixel `(x, y)` of the result is pixel `(y, x)` of `m`. -/
def transpose (m : Mask) : Mask := Mask.ofFn m.y0 m.x0 m.h m.w fun x y => m.get y x

/-- Reading the transposed mask. -/
theorem transpose_get (m : Mask) (x y : Int) : (transpose m).get x y = m.get y x := by
  unfold transpose
  rw [Mask.get_ofFn]
  by_cases hc : m.y0 ≤ x ∧ x < m.y0 + m.h ∧ m.x0 ≤ y ∧ y < m.x0 + m.w
  · rw [Buf.ite_pos hc]
  · rw [Buf.ite_neg hc, Mask.get_of_not_contains]
    simp only [Mask.bounds, GRect.contains]; omega

/-- The fast vertical box pass of radius `r`: the sliding window on the transposed mask. -/
def vBox (r : Nat) (m : Mask) : Mask := transpose (hBox r (transpose m))

/-- The fast vertical pass equals the reference pass. -/
theorem vBox_eq (r : Nat) (m : Mask) : vBox r m = vRef r m := by
  refine mask_ext (m := vBox r m) (n := vRef r m) rfl rfl rfl rfl ?_
  intro x y
  unfold vBox
  rw [transpose_get, hBox_eq, hRef_get, vRef_get]
  congr 3
  unfold hSum vSum
  congr 1
  funext y'
  rw [transpose_get]

/-- Compiled code that names the reference vertical pass runs the fast one. -/
@[csimp] theorem vRef_eq_vBox : @vRef = @vBox := by
  funext r m; exact (vBox_eq r m).symm

/-! ## The blur -/

/-- One fast two-dimensional box filter of radius `r`. -/
def box (r : Nat) (m : Mask) : Mask := vBox r (hBox r m)

/-- The blur: three fast box filters of radii `r₁`, `r₂`, `r₃`. -/
def blur (r₁ r₂ r₃ : Nat) (m : Mask) : Mask := box r₃ (box r₂ (box r₁ m))

/-- The fast box filter equals the reference one. -/
theorem box_eq (r : Nat) (m : Mask) : box r m = boxRef r m := by
  unfold box boxRef; rw [hBox_eq, vBox_eq]

/-- The fast blur equals three reference box filters. -/
theorem blur_eq (r₁ r₂ r₃ : Nat) (m : Mask) : blur r₁ r₂ r₃ m = blurRef r₁ r₂ r₃ m := by
  unfold blur blurRef; rw [box_eq, box_eq, box_eq]

/-- The input's bounds grown by `g` pixels on every side. -/
def grow (b : IRect) (g : Nat) : IRect := ⟨b.x0 - g, b.y0 - g, b.x1 + g, b.y1 + g⟩

/-- A box filter grows the mask by `r` on every side. -/
theorem box_bounds (r : Nat) (m : Mask) :
    (box r m).x0 = m.x0 - r ∧ (box r m).y0 = m.y0 - r ∧
      (box r m).w = m.w + 2 * r ∧ (box r m).h = m.h + 2 * r := by
  rw [box_eq]
  refine ⟨rfl, rfl, rfl, rfl⟩

/-- The blurred mask covers exactly the input's bounds grown by `r₁ + r₂ + r₃`. -/
theorem blur_bounds (r₁ r₂ r₃ : Nat) (m : Mask) :
    (blur r₁ r₂ r₃ m).bounds = grow m.bounds (r₁ + r₂ + r₃) := by
  have ⟨a1, b1, c1, d1⟩ := box_bounds r₁ m
  have ⟨a2, b2, c2, d2⟩ := box_bounds r₂ (box r₁ m)
  have ⟨a3, b3, c3, d3⟩ := box_bounds r₃ (box r₂ (box r₁ m))
  unfold blur Mask.bounds grow
  simp only [GRect.mk.injEq]
  omega

/-- The blurred mask is zero outside the input's bounds grown by `r₁ + r₂ + r₃`. -/
theorem blur_get_outside (r₁ r₂ r₃ : Nat) (m : Mask) (x y : Int)
    (h : ¬ (grow m.bounds (r₁ + r₂ + r₃)).contains ⟨x, y⟩) : (blur r₁ r₂ r₃ m).get x y = 0 := by
  apply Mask.get_of_not_contains
  rw [blur_bounds]; exact h

/-! ## Blur radius and box shadows -/

/-- The three box radii for a blur radius `R`: `⌈R/3⌉, ⌊(R+1)/3⌋, ⌊R/3⌋`. -/
def split (R : Nat) : Nat × Nat × Nat := ((R + 2) / 3, (R + 1) / 3, R / 3)

/-- The three box radii add up to the blur radius. -/
theorem split_sum (R : Nat) : (split R).1 + (split R).2.1 + (split R).2.2 = R := by
  unfold split; simp only; omega

/-- The blur of radius `R`: three box filters whose radii add up to `R`. -/
def blurR (R : Nat) (m : Mask) : Mask := blur (split R).1 (split R).2.1 (split R).2.2 m

/-- The blur of radius `R` is zero outside the input's bounds grown by `R`. -/
theorem blurR_get_outside (R : Nat) (m : Mask) (x y : Int)
    (h : ¬ (grow m.bounds R).contains ⟨x, y⟩) : (blurR R m).get x y = 0 := by
  apply blur_get_outside
  rw [split_sum]; exact h

end Blur

namespace Mask

/-- The mask moved by `(dx, dy)` device pixels. -/
def shift (m : Mask) (dx dy : Int) : Mask := { m with x0 := m.x0 + dx, y0 := m.y0 + dy }

/-- Reading a moved mask. -/
theorem shift_get (m : Mask) (dx dy x y : Int) : (m.shift dx dy).get x y = m.get (x - dx) (y - dy) := by
  unfold get shift bounds
  simp only [GRect.contains]
  by_cases hc : m.x0 ≤ x - dx ∧ x - dx < m.x0 + m.w ∧ m.y0 ≤ y - dy ∧ y - dy < m.y0 + m.h
  · rw [Buf.ite_pos (by omega), Buf.ite_pos hc]
    have e1 : y - (m.y0 + dy) = y - dy - m.y0 := by omega
    have e2 : x - (m.x0 + dx) = x - dx - m.x0 := by omega
    rw [e1, e2]
  · rw [Buf.ite_neg (by omega), Buf.ite_neg hc]

/-- The mask of a device rectangle: coverage 255 on its pixels, 0 elsewhere. -/
def ofRect (r : IRect) : Mask := ofFn r.x0 r.y0 (r.x1 - r.x0).toNat (r.y1 - r.y0).toNat fun _ _ => 255

end Mask

/-- A box shadow (Plan.md §5.5): offset `(dx, dy)` in device pixels, blur radius `radius`
(three box filters whose radii add up to it) and colour. -/
structure Shadow where
  /-- Horizontal offset, device pixels. -/
  dx : Int
  /-- Vertical offset, device pixels. -/
  dy : Int
  /-- Blur radius, device pixels: the shadow spreads this far beyond the shape. -/
  radius : Nat
  /-- The shadow's colour. -/
  color : Rgba

namespace Shadow

/-- The shadow of a shape given by its coverage mask: the mask blurred by `s.radius`, moved
by `(s.dx, s.dy)`, with the colour (compositing is the renderer's). A blurred side larger than
`lim.side` is refused. -/
def ofMask (lim : Limits) (s : Shadow) (m : Mask) : Result (Mask × Rgba) := do
  lim.check .side (m.w + 2 * s.radius)
  lim.check .side (m.h + 2 * s.radius)
  pure ((Blur.blurR s.radius m).shift s.dx s.dy, s.color)

/-- The shadow of a device rectangle. -/
def ofRect (lim : Limits) (s : Shadow) (r : IRect) : Result (Mask × Rgba) :=
  s.ofMask lim (Mask.ofRect r)

end Shadow

end LeanGtk
