import LeanGtk.Graphics.Surface

/-!
# Images and image sampling (Plan.md §3.5, §4.3 R-8, task 2.5)

An `Image` is a premultiplied RGBA8 `Surface` (Graphics/Surface.lean): this module decodes
nothing (PNG decoding is task 2.12); it builds images pixel by pixel and resamples them.

* `Image.ofFn w h f` is the `w × h` image whose pixel `(x, y)` is `f x y`, built in one
  pre-sized buffer by two nested tail-recursive folds (`Buf.buildRows`). It is always
  premultiplied (`ofFn_premul`) and `get` reads back `f` (`get_ofFn`). `Image.generate`
  is the same behind the side limit (`Limits.side`, S-7): an oversized result is an error,
  never an allocation.
* **Nearest-neighbour scaling** by an integer factor `k ≥ 1`: `scaleNearest lim k img` is
  `k·w × k·h` and `(scaleNearest k img)[x, y] = img[x / k, y / k]` for **every** integer
  pixel `(x, y)` (Euclidean division, so pixels outside both images agree too; R-8).
* **Letterbox**: `letterbox lim img tw th border` fits the image into a `tw × th` target,
  preserving its aspect ratio, centred, nearest sampling. `fitBox` gives the displayed box
  `(ox, oy, dw, dh)`: when `tw·h ≤ th·w` the width is filled (`dw = tw`,
  `dh = ⌊tw·h / w⌋`), otherwise the height (`dh = th`, `dw = ⌊th·w / h⌋`); the free space is
  split in two (`ox = (tw - dw) / 2`, `oy = (th - dh) / 2`, the odd pixel going after the
  image). `letterboxMap` sends an output pixel inside the box to the source pixel
  `((x - ox)·w / dw, (y - oy)·h / dh)` and every other pixel to `none` (the border). R-8:
  every output pixel shows exactly one in-range source pixel or the border colour
  (`letterbox_spec`), and the box lies inside the target (`fitBox_spec`).
* **Bilinear sampling** with 8-bit fixed-point weights. Along each axis the two taps get
  the weights `256 - f` and `f` (`f ∈ [0, 256]`), which sum to exactly 256; the four taps
  get the products, which sum to exactly `256² = 65536` (`bilinWeights_sum`). A channel is
  `⌊(Σ wᵢ·cᵢ + 32768) / 65536⌋`, the weighted mean rounded half up
  (`bilinChan_eq_weighted`), so it lies between the minimum and the maximum of its four
  taps (`bilinChan_bounds`, R-8); being monotone in the taps it keeps colour ≤ alpha, so
  `bilerp` returns a premultiplied `Rgba` by construction. Coordinates are in 1/256 source
  pixel (the device subpixel unit, Plan.md §3.5); pixel `i`'s centre is `256·i + 128`, and
  sampling exactly at a centre returns that pixel (`sampleBilinear_centre`). Taps outside
  the image are clamped to the edge (pad). `scaleBilinear` resamples to `tw × th`
  through the output pixel centres.

Nothing is ported from safe-pdf: its `Image.lean` resamples PDF image space (unit square,
straight colour, 12-bit weights, MuPDF's grid fitting), which does not fit an image API
over premultiplied surfaces; the definitions here are new.
-/

namespace LeanGtk

/-- An image: a premultiplied RGBA8 surface (`Surface`; see its module doc for the layout). -/
abbrev Image := Surface

namespace Image

open Surface

/-! ## Building an image pixel by pixel -/

/-- Byte `c` of row `y` of the image `f` (`c / 4` is the column, `c % 4` the channel). -/
def genByte (f : Nat → Nat → Rgba) (y c : Nat) : UInt8 := (f (c / 4) y).chan (c % 4)

/-- `h·(4·w) = 4·w·h`. -/
theorem rows_size (w h : Nat) : h * (4 * w) = 4 * w * h := Nat.mul_comm _ _

/-- The `w × h` image whose pixel `(x, y)` is `f x y`: one pre-sized buffer filled by two
nested tail-recursive folds. -/
def ofFn (w h : Nat) (f : Nat → Nat → Rgba) : Image :=
  ⟨w, h, Buf.buildRows h (4 * w) (genByte f), by
    rw [(Buf.buildRows_spec _ _ _).1]; exact rows_size w h⟩

/-- `ofFn` has the requested width. -/
@[simp] theorem ofFn_w (w h : Nat) (f : Nat → Nat → Rgba) : (ofFn w h f).w = w := rfl

/-- `ofFn` has the requested height. -/
@[simp] theorem ofFn_h (w h : Nat) (f : Nat → Nat → Rgba) : (ofFn w h f).h = h := rfl

/-- The raw bytes of an in-range pixel of `ofFn` are the channels of `f`. -/
theorem chanAt_ofFn {w h : Nat} (f : Nat → Nat → Rgba) {x y : Nat} (hx : x < w) (hy : y < h)
    {k : Nat} (hk : k < 4) : (ofFn w h f).chanAt x y k = (f x y).chan k := by
  have hin : (ofFn w h f).InB (x : Int) (y : Int) := by
    simp only [InB, ofFn_w, ofFn_h]; omega
  rw [chanAt_of_inB hin]
  simp only [ofFn, Int.toNat_natCast]
  have e : off w x y + k = y * (4 * w) + (4 * x + k) := by
    unfold off; rw [Nat.mul_left_comm]; omega
  rw [e, (Buf.buildRows_spec h (4 * w) (genByte f)).2 y (4 * x + k) hy (by omega)]
  unfold genByte
  have e1 : (4 * x + k) / 4 = x := by omega
  have e2 : (4 * x + k) % 4 = k := by omega
  rw [e1, e2]

/-- Reading `ofFn`: pixel `(x, y)` is `f x y` inside, transparent outside. -/
theorem get_ofFn (w h : Nat) (f : Nat → Nat → Rgba) (x y : Int) :
    (ofFn w h f).get x y =
      if 0 ≤ x ∧ x < w ∧ 0 ≤ y ∧ y < h then f x.toNat y.toNat else Rgba.transparent := by
  by_cases hin : 0 ≤ x ∧ x < w ∧ 0 ≤ y ∧ y < h
  · rw [Buf.ite_pos hin]
    obtain ⟨x0, x1, y0, y1⟩ := hin
    have ex : x = (x.toNat : Int) := (Int.toNat_of_nonneg x0).symm
    have ey : y = (y.toNat : Int) := (Int.toNat_of_nonneg y0).symm
    apply get_eq_of_chan
    intro k hk
    rw [ex, ey]
    exact chanAt_ofFn f (by omega) (by omega) hk
  · rw [Buf.ite_neg hin]
    exact get_of_not_inB (by simp only [InB, ofFn_w, ofFn_h]; exact hin)

/-- `ofFn` is premultiplied: every colour byte is at most the alpha byte. -/
theorem ofFn_premul (w h : Nat) (f : Nat → Nat → Rgba) : (ofFn w h f).Premul := by
  intro x y k hk
  by_cases hin : (ofFn w h f).InB x y
  · obtain ⟨x0, x1, y0, y1⟩ := hin
    have ex : x = (x.toNat : Int) := (Int.toNat_of_nonneg x0).symm
    have ey : y = (y.toNat : Int) := (Int.toNat_of_nonneg y0).symm
    simp only [ofFn_w, ofFn_h] at x1 y1
    rw [ex, ey, chanAt_ofFn f (by omega) (by omega) (by omega),
      chanAt_ofFn f (by omega) (by omega) (by omega)]
    exact Rgba.chan_le _ _
  · rw [chanAt_of_not_inB hin, chanAt_of_not_inB hin]; exact Nat.le_refl _

/-- The `w × h` image `f`, or `Error.limitExceeded .side` when a side exceeds `lim.side`
(S-7: an oversized image is refused before anything is allocated). -/
def generate (lim : Limits) (w h : Nat) (f : Nat → Nat → Rgba) : Result Image :=
  if w ≤ lim.side then
    if h ≤ lim.side then .ok (ofFn w h f)
    else .error (.limitExceeded .side h lim.side)
  else .error (.limitExceeded .side w lim.side)

/-- `generate` succeeds exactly with `ofFn`. -/
theorem generate_eq_ok {lim : Limits} {w h : Nat} {f : Nat → Nat → Rgba} {s : Image}
    (hs : generate lim w h f = .ok s) : s = ofFn w h f ∧ w ≤ lim.side ∧ h ≤ lim.side := by
  unfold generate at hs
  by_cases hw : w ≤ lim.side
  · by_cases hh : h ≤ lim.side
    · simp only [hw, hh, ite_true, Except.ok.injEq] at hs
      exact ⟨hs.symm, hw, hh⟩
    · simp [hw, hh] at hs
  · simp [hw] at hs

/-- `generate` succeeds when both sides are within the limit. -/
theorem generate_isOk {lim : Limits} {w h : Nat} (f : Nat → Nat → Rgba) (hw : w ≤ lim.side)
    (hh : h ≤ lim.side) : generate lim w h f = .ok (ofFn w h f) := by
  unfold generate; simp [hw, hh]

/-! ## Nearest-neighbour scaling by an integer factor (R-8) -/

/-- `img` scaled up by the integer factor `k` (nearest neighbour): output pixel `(x, y)` is
source pixel `(x / k, y / k)`. Fails when `k·w` or `k·h` exceeds `lim.side`. -/
def scaleNearest (lim : Limits) (k : Nat) (img : Image) : Result Image :=
  generate lim (k * img.w) (k * img.h) fun x y => img.get (x / k : Nat) (y / k : Nat)

/-- `x / k` lies in `[0, n)` exactly when `x` lies in `[0, k·n)` (`k > 0`, Euclidean
division). -/
theorem ediv_range {x : Int} {k n : Nat} (hk : 0 < k) :
    (0 ≤ x / k ∧ x / k < n) ↔ (0 ≤ x ∧ x < ((k * n : Nat) : Int)) := by
  have hk' : (0 : Int) < k := by omega
  have a := Int.ediv_lt_iff_lt_mul (a := x) (b := 0) hk'
  have b := Int.ediv_lt_iff_lt_mul (a := x) (b := n) hk'
  rw [Int.zero_mul] at a
  have e : ((k * n : Nat) : Int) = (n : Int) * k := by
    rw [Int.natCast_mul, Int.mul_comm]
  rw [e]
  constructor
  · intro ⟨h1, h2⟩
    exact ⟨Classical.byContradiction fun h => by have := a.mpr (by omega); omega, b.mp h2⟩
  · intro ⟨h1, h2⟩
    exact ⟨Classical.byContradiction fun h => by have := a.mp (by omega); omega, b.mpr h2⟩

/-- **R-8, nearest neighbour.** For `k ≥ 1`, `scaleNearest` succeeds exactly when
`k·w, k·h ≤ lim.side`; its result is `k·w × k·h`, premultiplied, and
`(scaleNearest k img)[x, y] = img[x / k, y / k]` at every integer pixel. -/
theorem scaleNearest_spec {lim : Limits} {k : Nat} {img s : Image} (hk : 1 ≤ k)
    (hs : scaleNearest lim k img = .ok s) :
    s.w = k * img.w ∧ s.h = k * img.h ∧ s.Premul ∧
      ∀ x y : Int, s.get x y = img.get (x / k) (y / k) := by
  obtain ⟨rfl, -, -⟩ := generate_eq_ok hs
  refine ⟨rfl, rfl, ofFn_premul _ _ _, fun x y => ?_⟩
  rw [get_ofFn]
  by_cases hin : 0 ≤ x ∧ x < ((k * img.w : Nat) : Int) ∧ 0 ≤ y ∧ y < ((k * img.h : Nat) : Int)
  · rw [Buf.ite_pos hin]
    rw [Int.natCast_ediv, Int.natCast_ediv, Int.toNat_of_nonneg hin.1,
      Int.toNat_of_nonneg hin.2.2.1]
  · rw [Buf.ite_neg hin]
    symm
    apply get_of_not_inB
    intro ⟨h1, h2, h3, h4⟩
    have ex := (ediv_range (x := x) (n := img.w) hk).mp ⟨h1, h2⟩
    have ey := (ediv_range (x := y) (n := img.h) hk).mp ⟨h3, h4⟩
    exact hin ⟨ex.1, ex.2, ey.1, ey.2⟩

/-- `scaleNearest` succeeds when the scaled sides are within the limit. -/
theorem scaleNearest_isOk {lim : Limits} {k : Nat} {img : Image}
    (hw : k * img.w ≤ lim.side) (hh : k * img.h ≤ lim.side) :
    ∃ s, scaleNearest lim k img = .ok s :=
  ⟨_, generate_isOk _ hw hh⟩

/-! ## Letterbox (R-8) -/

/-- The box `(ox, oy, dw, dh)` that a `w × h` image occupies when fitted into `tw × th`
preserving its aspect ratio and centred (see the module doc). -/
def fitBox (w h tw th : Nat) : Nat × Nat × Nat × Nat :=
  if tw * h ≤ th * w then
    let dh := tw * h / w
    (0, (th - dh) / 2, tw, dh)
  else
    let dw := th * w / h
    ((tw - dw) / 2, 0, dw, th)

/-- The source pixel output pixel `(x, y)` shows, or `none` for the border. -/
def letterboxMap (w h tw th x y : Nat) : Option (Nat × Nat) :=
  match fitBox w h tw th with
  | (ox, oy, dw, dh) =>
    if 0 < w ∧ 0 < h ∧ ox ≤ x ∧ x < ox + dw ∧ oy ≤ y ∧ y < oy + dh then
      some ((x - ox) * w / dw, (y - oy) * h / dh)
    else none

/-- `img` fitted into a `tw × th` target with aspect ratio preserved, centred, nearest
sampling, `border` around it. Fails when `tw` or `th` exceeds `lim.side`. -/
def letterbox (lim : Limits) (img : Image) (tw th : Nat) (border : Rgba) : Result Image :=
  generate lim tw th fun x y =>
    match letterboxMap img.w img.h tw th x y with
    | some (sx, sy) => img.get sx sy
    | none => border

/-- The displayed box lies inside the target, fills its width or its height, and keeps the
aspect ratio up to rounding down the other side; the free space is split evenly. -/
theorem fitBox_spec (w h tw th : Nat) :
    match fitBox w h tw th with
    | (ox, oy, dw, dh) =>
      ox + dw ≤ tw ∧ oy + dh ≤ th ∧ ox = (tw - dw) / 2 ∧ oy = (th - dh) / 2 ∧
        ((dw = tw ∧ dh = tw * h / w) ∨ (dh = th ∧ dw = th * w / h)) := by
  unfold fitBox
  by_cases hc : tw * h ≤ th * w
  · simp only [hc, ite_true]
    have : tw * h / w ≤ th := Nat.div_le_of_le_mul (by rw [Nat.mul_comm w]; exact hc)
    refine ⟨by omega, by omega, by omega, by simp, by simp⟩
  · simp only [hc, ite_false]
    have : th * w / h ≤ tw :=
      Nat.div_le_of_le_mul (by rw [Nat.mul_comm h]; exact Nat.le_of_lt (Nat.lt_of_not_le hc))
    refine ⟨by omega, by omega, by simp, by omega, by simp⟩

/-- A pixel inside the box maps to a source pixel inside the image. -/
theorem letterboxMap_lt {w h tw th x y sx sy : Nat}
    (hm : letterboxMap w h tw th x y = some (sx, sy)) : sx < w ∧ sy < h := by
  unfold letterboxMap at hm
  split at hm
  next ox oy dw dh _ =>
  by_cases hc : 0 < w ∧ 0 < h ∧ ox ≤ x ∧ x < ox + dw ∧ oy ≤ y ∧ y < oy + dh
  · rw [Buf.ite_pos hc, Option.some.injEq, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    obtain ⟨hw, hh, _, hx, _, hy⟩ := hc
    constructor
    · apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
      rw [Nat.mul_comm w]
      exact Nat.mul_lt_mul_of_pos_right (by omega) hw
    · apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
      rw [Nat.mul_comm h]
      exact Nat.mul_lt_mul_of_pos_right (by omega) hh
  · rw [Buf.ite_neg hc] at hm; exact absurd hm (by simp)

/-- **R-8, letterbox.** On success the result is `tw × th`, premultiplied, and every output
pixel shows exactly one source pixel, inside the image, or the border colour. -/
theorem letterbox_spec {lim : Limits} {img : Image} {tw th : Nat} {border : Rgba} {s : Image}
    (hs : letterbox lim img tw th border = .ok s) :
    s.w = tw ∧ s.h = th ∧ s.Premul ∧
      ∀ x y : Nat, x < tw → y < th →
        (∃ sx sy, letterboxMap img.w img.h tw th x y = some (sx, sy) ∧ sx < img.w ∧
            sy < img.h ∧ s.get x y = img.get sx sy) ∨
          (letterboxMap img.w img.h tw th x y = none ∧ s.get x y = border) := by
  obtain ⟨rfl, -, -⟩ := generate_eq_ok hs
  refine ⟨rfl, rfl, ofFn_premul _ _ _, fun x y hx hy => ?_⟩
  rw [get_ofFn, Buf.ite_pos (by omega)]
  simp only [Int.toNat_natCast]
  cases hm : letterboxMap img.w img.h tw th x y with
  | none => exact Or.inr ⟨rfl, rfl⟩
  | some p =>
    obtain ⟨sx, sy⟩ := p
    have := letterboxMap_lt hm
    exact Or.inl ⟨sx, sy, rfl, this.1, this.2, rfl⟩

/-! ## Bilinear sampling (R-8) -/

/-- One axis of bilinear interpolation, scaled by 256: `a·(256 - f) + b·f`. -/
def lerpW (a b f : Nat) : Nat := a * (256 - f) + b * f

/-- A channel interpolated from its four taps `a = (x₀, y₀)`, `b = (x₀+1, y₀)`,
`c = (x₀, y₀+1)`, `d = (x₀+1, y₀+1)` with fractions `fx`, `fy` in 1/256: horizontal then
vertical `lerpW`, divided by `65536` rounding half up. -/
def bilinChan (fx fy a b c d : Nat) : Nat := (lerpW (lerpW a b fx) (lerpW c d fx) fy + 32768) / 65536

/-- The four tap weights `(256 - fx)(256 - fy)`, `fx(256 - fy)`, `(256 - fx)fy`, `fx·fy`. -/
def bilinWeights (fx fy : Nat) : Nat × Nat × Nat × Nat :=
  ((256 - fx) * (256 - fy), fx * (256 - fy), (256 - fx) * fy, fx * fy)

/-- The weights of each axis sum to exactly 256 and the four tap weights to exactly
`256 · 256`. -/
theorem bilinWeights_sum {fx fy : Nat} (hx : fx ≤ 256) (hy : fy ≤ 256) :
    (256 - fx) + fx = 256 ∧ (256 - fy) + fy = 256 ∧
      (bilinWeights fx fy).1 + (bilinWeights fx fy).2.1 + (bilinWeights fx fy).2.2.1 +
        (bilinWeights fx fy).2.2.2 = 256 * 256 := by
  have ex : (256 - fx) + fx = 256 := by omega
  have ey : (256 - fy) + fy = 256 := by omega
  refine ⟨ex, ey, ?_⟩
  simp only [bilinWeights]
  generalize 256 - fx = X at ex
  generalize 256 - fy = Y at ey
  grind

/-- A bilinear channel is the weighted sum of its taps over `65536`, rounded half up. -/
theorem bilinChan_eq_weighted (fx fy a b c d : Nat) :
    bilinChan fx fy a b c d =
      (a * (bilinWeights fx fy).1 + b * (bilinWeights fx fy).2.1 +
        c * (bilinWeights fx fy).2.2.1 + d * (bilinWeights fx fy).2.2.2 + 32768) / 65536 := by
  simp only [bilinChan, lerpW, bilinWeights]
  generalize 256 - fx = X
  generalize 256 - fy = Y
  have e : (a * X + b * fx) * Y + (c * X + d * fx) * fy =
      a * (X * Y) + b * (fx * Y) + c * (X * fy) + d * (fx * fy) := by grind
  rw [e]

/-- `lerpW` stays between `lo·256` and `hi·256` when both taps lie in `[lo, hi]`. -/
theorem lerpW_bounds {a b f lo hi : Nat} (hf : f ≤ 256) (ha : lo ≤ a ∧ a ≤ hi)
    (hb : lo ≤ b ∧ b ≤ hi) : lo * 256 ≤ lerpW a b f ∧ lerpW a b f ≤ hi * 256 := by
  unfold lerpW
  have e1 : lo * 256 = lo * (256 - f) + lo * f := by rw [← Nat.mul_add]; congr 1; omega
  have e2 : hi * 256 = hi * (256 - f) + hi * f := by rw [← Nat.mul_add]; congr 1; omega
  have := Nat.mul_le_mul_right (256 - f) ha.1
  have := Nat.mul_le_mul_right (256 - f) ha.2
  have := Nat.mul_le_mul_right f hb.1
  have := Nat.mul_le_mul_right f hb.2
  omega

/-- `lerpW` is monotone in both taps. -/
theorem lerpW_mono {a b a' b' f : Nat} (ha : a ≤ a') (hb : b ≤ b') : lerpW a b f ≤ lerpW a' b' f :=
  Nat.add_le_add (Nat.mul_le_mul_right _ ha) (Nat.mul_le_mul_right _ hb)

/-- `bilinChan` is monotone in its four taps. -/
theorem bilinChan_mono {fx fy a b c d a' b' c' d' : Nat} (ha : a ≤ a') (hb : b ≤ b')
    (hc : c ≤ c') (hd : d ≤ d') : bilinChan fx fy a b c d ≤ bilinChan fx fy a' b' c' d' :=
  Nat.div_le_div_right (Nat.add_le_add_right
    (lerpW_mono (lerpW_mono ha hb) (lerpW_mono hc hd)) _)

/-- If all four taps lie in `[lo, hi]` so does the interpolated channel. -/
theorem bilinChan_bounds_of {fx fy a b c d lo hi : Nat} (hx : fx ≤ 256) (hy : fy ≤ 256)
    (ha : lo ≤ a ∧ a ≤ hi) (hb : lo ≤ b ∧ b ≤ hi) (hc : lo ≤ c ∧ c ≤ hi)
    (hd : lo ≤ d ∧ d ≤ hi) : lo ≤ bilinChan fx fy a b c d ∧ bilinChan fx fy a b c d ≤ hi := by
  have h0 := lerpW_bounds hx ha hb
  have h1 := lerpW_bounds hx hc hd
  have h2 := lerpW_bounds (lo := lo * 256) (hi := hi * 256) hy h0 h1
  unfold bilinChan
  generalize lerpW (lerpW a b fx) (lerpW c d fx) fy = v at h2
  omega

/-- **R-8, bilinear.** An interpolated channel lies between the minimum and the maximum of
its four taps. -/
theorem bilinChan_bounds {fx fy : Nat} (hx : fx ≤ 256) (hy : fy ≤ 256) (a b c d : Nat) :
    min (min a b) (min c d) ≤ bilinChan fx fy a b c d ∧
      bilinChan fx fy a b c d ≤ max (max a b) (max c d) :=
  bilinChan_bounds_of hx hy ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    ⟨by omega, by omega⟩

/-- At fraction `0` on both axes the channel is the first tap. -/
theorem bilinChan_zero (a b c d : Nat) : bilinChan 0 0 a b c d = a := by
  simp only [bilinChan, lerpW, Nat.sub_zero, Nat.mul_zero, Nat.add_zero]
  omega

/-- Channel `k` of the bilinear interpolation of four colours (fractions clamped to 256). -/
def bilerpChan (fx fy : Nat) (c00 c10 c01 c11 : Rgba) (k : Nat) : Nat :=
  bilinChan (min fx 256) (min fy 256) (c00.chan k).toNat (c10.chan k).toNat (c01.chan k).toNat
    (c11.chan k).toNat

/-- An interpolated channel is at most 255. -/
theorem bilerpChan_le (fx fy : Nat) (c00 c10 c01 c11 : Rgba) (k : Nat) :
    bilerpChan fx fy c00 c10 c01 c11 k ≤ 255 := by
  have := (c00.chan k).toNat_lt; have := (c10.chan k).toNat_lt
  have := (c01.chan k).toNat_lt; have := (c11.chan k).toNat_lt
  exact (bilinChan_bounds_of (lo := 0) (hi := 255) (Nat.min_le_right _ _)
    (Nat.min_le_right _ _) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    ⟨by omega, by omega⟩).2

/-- An interpolated colour channel is at most the interpolated alpha. -/
theorem bilerpChan_le_alpha (fx fy : Nat) (c00 c10 c01 c11 : Rgba) (k : Nat) :
    bilerpChan fx fy c00 c10 c01 c11 k ≤ bilerpChan fx fy c00 c10 c01 c11 3 :=
  bilinChan_mono (Rgba.chan_le _ _) (Rgba.chan_le _ _) (Rgba.chan_le _ _) (Rgba.chan_le _ _)

/-- `UInt8.ofNat n` reads back as `n` when `n ≤ 255`. -/
theorem toNat_ofNat_le {n : Nat} (h : n ≤ 255) : (UInt8.ofNat n).toNat = n := by
  rw [UInt8.toNat_ofNat']; omega

/-- Bilinear interpolation of four premultiplied colours with fractions `fx`, `fy` in 1/256
(clamped to `[0, 256]`); premultiplied by construction. -/
def bilerp (fx fy : Nat) (c00 c10 c01 c11 : Rgba) : Rgba :=
  let ch := bilerpChan fx fy c00 c10 c01 c11
  ⟨UInt8.ofNat (ch 0), UInt8.ofNat (ch 1), UInt8.ofNat (ch 2), UInt8.ofNat (ch 3),
    by rw [toNat_ofNat_le (bilerpChan_le ..), toNat_ofNat_le (bilerpChan_le ..)]
       exact bilerpChan_le_alpha ..,
    by rw [toNat_ofNat_le (bilerpChan_le ..), toNat_ofNat_le (bilerpChan_le ..)]
       exact bilerpChan_le_alpha ..,
    by rw [toNat_ofNat_le (bilerpChan_le ..), toNat_ofNat_le (bilerpChan_le ..)]
       exact bilerpChan_le_alpha ..⟩

/-- Channel `k < 4` of `bilerp` is `bilerpChan … k`. -/
theorem bilerp_chan (fx fy : Nat) (c00 c10 c01 c11 : Rgba) {k : Nat} (hk : k < 4) :
    ((bilerp fx fy c00 c10 c01 c11).chan k).toNat = bilerpChan fx fy c00 c10 c01 c11 k := by
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ => exact toNat_ofNat_le (bilerpChan_le ..)

/-- **R-8, bilinear, on colours.** For fractions `fx, fy ≤ 256` each channel of `bilerp` is
the rounded weighted mean of the four taps (weights `bilinWeights`, summing to `256²`), and
lies between the minimum and the maximum of the four taps' channels. -/
theorem bilerp_spec {fx fy : Nat} (hx : fx ≤ 256) (hy : fy ≤ 256) (c00 c10 c01 c11 : Rgba)
    {k : Nat} (hk : k < 4) :
    let r := ((bilerp fx fy c00 c10 c01 c11).chan k).toNat
    let a := (c00.chan k).toNat; let b := (c10.chan k).toNat
    let c := (c01.chan k).toNat; let d := (c11.chan k).toNat
    r = (a * (bilinWeights fx fy).1 + b * (bilinWeights fx fy).2.1 +
        c * (bilinWeights fx fy).2.2.1 + d * (bilinWeights fx fy).2.2.2 + 32768) / 65536 ∧
      min (min a b) (min c d) ≤ r ∧ r ≤ max (max a b) (max c d) := by
  intro r a b c d
  have hr : r = bilinChan fx fy a b c d := by
    show ((bilerp fx fy c00 c10 c01 c11).chan k).toNat = _
    rw [bilerp_chan _ _ _ _ _ _ hk]
    simp only [bilerpChan, Nat.min_eq_left hx, Nat.min_eq_left hy]; rfl
  rw [hr]
  exact ⟨bilinChan_eq_weighted .., bilinChan_bounds hx hy a b c d⟩

/-- At fraction `0` on both axes `bilerp` is the first tap. -/
theorem bilerp_zero (c00 c10 c01 c11 : Rgba) : bilerp 0 0 c00 c10 c01 c11 = c00 := by
  apply Rgba.ext_chan
  intro k hk
  apply UInt8.toNat_inj.mp
  rw [bilerp_chan _ _ _ _ _ _ hk]
  simp only [bilerpChan, Nat.zero_min]
  exact bilinChan_zero ..

/-- `i` clamped to a valid index `[0, n - 1]` (`0` when `n = 0`). -/
def clampIdx (i : Int) (n : Nat) : Int := max 0 (min i ((n : Int) - 1))

/-- The integer part of a subpixel coordinate relative to the pixel centres:
`⌊(u - 128) / 256⌋`, the left (upper) tap. -/
def tap0 (u : Int) : Int := (u - 128) / 256

/-- The fraction of a subpixel coordinate past the left (upper) tap, in `[0, 256)`. -/
def frac (u : Int) : Nat := ((u - 128) % 256).toNat

/-- The four taps of a bilinear sample at `(u, v)` (1/256 source pixel), clamped to the
image: `(x₀, y₀)`, `(x₀+1, y₀)`, `(x₀, y₀+1)`, `(x₀+1, y₀+1)`. -/
def taps (img : Image) (u v : Int) : Rgba × Rgba × Rgba × Rgba :=
  let x0 := tap0 u; let y0 := tap0 v
  let xa := clampIdx x0 img.w; let xb := clampIdx (x0 + 1) img.w
  let ya := clampIdx y0 img.h; let yb := clampIdx (y0 + 1) img.h
  (img.get xa ya, img.get xb ya, img.get xa yb, img.get xb yb)

/-- The bilinear sample of `img` at `(u, v)` in 1/256 source pixel (pixel `i`'s centre is
`256·i + 128`); taps outside the image are clamped to its edge. -/
def sampleBilinear (img : Image) (u v : Int) : Rgba :=
  match taps img u v with
  | (c00, c10, c01, c11) => bilerp (frac u) (frac v) c00 c10 c01 c11

/-- The fraction is below 256. -/
theorem frac_lt (u : Int) : frac u < 256 := by unfold frac; omega

/-- **R-8 on images.** Every channel of a bilinear sample lies between the minimum and the
maximum of that channel over its four taps. -/
theorem sampleBilinear_bounds (img : Image) (u v : Int) {k : Nat} (hk : k < 4) :
    match taps img u v with
    | (c00, c10, c01, c11) =>
      min (min (c00.chan k).toNat (c10.chan k).toNat) (min (c01.chan k).toNat (c11.chan k).toNat)
          ≤ ((sampleBilinear img u v).chan k).toNat ∧
        ((sampleBilinear img u v).chan k).toNat ≤
          max (max (c00.chan k).toNat (c10.chan k).toNat)
            (max (c01.chan k).toNat (c11.chan k).toNat) := by
  unfold sampleBilinear
  split
  next c00 c10 c01 c11 _ =>
  exact (bilerp_spec (Nat.le_of_lt (frac_lt u)) (Nat.le_of_lt (frac_lt v)) c00 c10 c01 c11 hk).2

/-- Sampling exactly at the centre of an image pixel returns that pixel. -/
theorem sampleBilinear_centre (img : Image) {i j : Nat} (hi : i < img.w) (hj : j < img.h) :
    sampleBilinear img (256 * i + 128) (256 * j + 128) = img.get i j := by
  have f0 : ∀ n : Nat, frac (256 * n + 128) = 0 := by intro n; unfold frac; omega
  have t0 : ∀ n : Nat, tap0 (256 * n + 128) = n := by intro n; unfold tap0; omega
  have c0 : ∀ n m : Nat, n < m → clampIdx n m = n := by intro n m h; unfold clampIdx; omega
  unfold sampleBilinear taps
  simp only [f0, t0, c0 i img.w hi, c0 j img.h hj]
  exact bilerp_zero ..

/-- `img` resampled bilinearly to `tw × th`: output pixel `(x, y)` samples the source at
the image of its centre, `((2x + 1)·w·128 / tw, (2y + 1)·h·128 / th)` in 1/256 source pixel.
Fails when `tw` or `th` exceeds `lim.side`. -/
def scaleBilinear (lim : Limits) (img : Image) (tw th : Nat) : Result Image :=
  generate lim tw th fun x y =>
    sampleBilinear img (((2 * x + 1) * img.w * 128 / tw : Nat))
      (((2 * y + 1) * img.h * 128 / th : Nat))

/-- `scaleBilinear` gives a premultiplied `tw × th` image whose pixels are the bilinear
samples at the output pixel centres. -/
theorem scaleBilinear_spec {lim : Limits} {img s : Image} {tw th : Nat}
    (hs : scaleBilinear lim img tw th = .ok s) :
    s.w = tw ∧ s.h = th ∧ s.Premul ∧
      ∀ x y : Nat, x < tw → y < th →
        s.get x y = sampleBilinear img (((2 * x + 1) * img.w * 128 / tw : Nat))
          (((2 * y + 1) * img.h * 128 / th : Nat)) := by
  obtain ⟨rfl, -, -⟩ := generate_eq_ok hs
  refine ⟨rfl, rfl, ofFn_premul _ _ _, fun x y hx hy => ?_⟩
  rw [get_ofFn, Buf.ite_pos (by omega)]
  simp only [Int.toNat_natCast]

end Image

end LeanGtk
