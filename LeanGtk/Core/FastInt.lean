import LeanGtk.Core.Limits

/-! # Checked machine arithmetic for raster kernels (Plan.md §3.5, §3.7, §8.4, G-4, P-1)

A kernel can check `Fits` once at its boundary and use the word operations
inside a bounded loop. The total functions also handle callers with larger
limits, invalid coordinates or empty images using the unbounded definitions.
No compiler substitutions are installed here.
-/

namespace LeanGtk.FastInt

/-- Width and height are in pixels. The signed coordinate limit is in subpixels. -/
abbrev Fits (lim : Limits) : Prop :=
  lim.side ≤ 16384 ∧ lim.imageSide ≤ 16384 ∧ lim.coordLimit ≤ 1073741824

/-- The default resource policy admits the fixed-width kernels. -/
theorem fits_default : Fits .default := by decide

/-- Row-major byte index of a pixel, including the exclusive right edge. -/
def offsetRef (_lim : Limits) (w x y : Nat) : Nat := 4 * (y*w + x)

/-- A half-open row span as its first byte and byte length. -/
def spanRef (lim : Limits) (w y lo hi : Nat) : Nat × Nat :=
  (offsetRef lim w lo y,4 * (hi-lo))

/-- Map an output pixel centre into the source image in 1/256 pixel units. -/
def sampleRef (_lim : Limits) (x src dst : Nat) : Nat := (2*x+1)*src*128/dst

/-- Signed displacement between two device coordinates. -/
def deltaRef (_lim : Limits) (a b : Int) : Int := a-b

/-- RGBA8 byte offset. Use `offset32_exact` for its range conditions. -/
@[inline] def offset32 (w x y : UInt32) : UInt32 := 4 * (y*w + x)

/-- Byte length from ordered pixel endpoints. -/
@[inline] def length32 (lo hi : UInt32) : UInt32 := 4 * (hi-lo)

/-- The subpixel numerator can exceed 32 bits even for default images. -/
@[inline] def sample64 (x src dst : UInt64) : UInt64 := (2*x+1)*src*128/dst

/-- Widen before subtraction because opposing extremes can differ by +2³¹. -/
@[inline] def delta64 (a b : Int32) : Int64 := a.toInt64-b.toInt64

/-- A surface offset at the end of the last row fits, including a sentinel row. -/
theorem offset_bound {lim : Limits} (h : Fits lim) {w x y : Nat}
    (hw : w ≤ lim.side) (hx : x ≤ w) (hy : y ≤ lim.side) :
    4 * (y*w+x) < 2^32 := by
  have := Nat.mul_le_mul (Nat.le_trans hy h.1) (Nat.le_trans hw h.1)
  have := Nat.le_trans hw h.1
  omega

/-- Every input conversion, product and sum in the offset is exact. -/
theorem offset32_exact {lim : Limits} (h : Fits lim) {w x y : Nat}
    (hw : w ≤ lim.side) (hx : x ≤ w) (hy : y ≤ lim.side) :
    (offset32 w.toUInt32 x.toUInt32 y.toUInt32).toNat = offsetRef lim w x y := by
  have bound := offset_bound h hw hx hy
  have cap := h.1
  simp only [offset32, offsetRef, UInt32.toNat_mul, UInt32.toNat_add,
    Nat.toUInt32, UInt32.toNat_ofNat', show (4 : UInt32).toNat = 4 by rfl]
  rw [Nat.mod_eq_of_lt (show y < 2^32 by omega), Nat.mod_eq_of_lt (show w < 2^32 by omega),
      Nat.mod_eq_of_lt (show x < 2^32 by omega), Nat.mod_eq_of_lt (show y*w < 2^32 by omega),
      Nat.mod_eq_of_lt (show y*w+x < 2^32 by omega), Nat.mod_eq_of_lt bound]

/-- Ordered endpoints avoid unsigned underflow and the byte count fits. -/
theorem length32_exact {lim : Limits} (h : Fits lim) {lo hi : Nat}
    (order : lo ≤ hi) (cap : hi ≤ lim.side) :
    (length32 lo.toUInt32 hi.toUInt32).toNat = 4*(hi-lo) := by
  have := Nat.le_trans cap h.1
  have a : lo.toUInt32.toNat = lo := Nat.mod_eq_of_lt (by omega : lo < 2^32)
  have b : hi.toUInt32.toNat = hi := Nat.mod_eq_of_lt (by omega : hi < 2^32)
  rw [length32, UInt32.toNat_mul, UInt32.toNat_sub_of_le _ _ (by
    rw [UInt32.le_iff_toNat_le,a,b]; exact order), a,b,show (4 : UInt32).toNat = 4 by rfl]
  exact Nat.mod_eq_of_lt (by omega)

/-- All intermediate image-coordinate products fit the wider word. -/
theorem sample_bound {lim : Limits} (h : Fits lim) {x src : Nat}
    (hx : x < lim.side) (hs : src ≤ lim.imageSide) :
    (2*x+1)*src*128 < 2^64 := by
  have := h.1
  have := Nat.mul_le_mul (show 2*x+1 ≤ 32767 by omega) (Nat.le_trans hs h.2.1)
  omega

/-- The exact floor of the source centre is preserved at every allowed scale. -/
theorem sample64_exact {lim : Limits} (h : Fits lim) {x src dst : Nat}
    (hx : x < dst) (hs : src ≤ lim.imageSide) (hd : dst ≤ lim.side) :
    (sample64 x.toUInt64 src.toUInt64 dst.toUInt64).toNat = sampleRef lim x src dst := by
  have cap := Nat.le_trans hd h.1
  have srcCap := Nat.le_trans hs h.2.1
  have bound := sample_bound h (Nat.lt_of_lt_of_le hx hd) hs
  simp only [sample64, sampleRef, UInt64.toNat_div, UInt64.toNat_mul, UInt64.toNat_add,
    Nat.toUInt64, UInt64.toNat_ofNat', show (2 : UInt64).toNat = 2 by rfl,
    show (1 : UInt64).toNat = 1 by rfl, show (128 : UInt64).toNat = 128 by rfl]
  rw [Nat.mod_eq_of_lt (show x < 2^64 by omega), Nat.mod_eq_of_lt (show src < 2^64 by omega),
      Nat.mod_eq_of_lt (show dst < 2^64 by omega), Nat.mod_eq_of_lt (show 2*x < 2^64 by omega),
      Nat.mod_eq_of_lt (show 2*x+1 < 2^64 by omega),
      Nat.mod_eq_of_lt (show (2*x+1)*src < 2^64 by omega), Nat.mod_eq_of_lt bound]

/-- Even the two signed endpoints of the coordinate limit survive narrowing. -/
theorem coord_exact {lim : Limits} (h : Fits lim) {x : Int} (hx : x.natAbs ≤ lim.coordLimit) :
    x.toInt32.toInt = x := by
  have := Nat.le_trans hx h.2.2
  show (Int32.ofInt x).toInt = x
  rw [Int32.toInt_ofInt]
  change x.bmod (2^32) = x
  exact Int.bmod_eq_of_le (by omega) (by omega)

/-- The signed subtraction has no wrap at either endpoint. -/
theorem delta64_exact {lim : Limits} (h : Fits lim) {a b : Int}
    (ha : a.natAbs ≤ lim.coordLimit) (hb : b.natAbs ≤ lim.coordLimit) :
    (delta64 a.toInt32 b.toInt32).toInt = deltaRef lim a b := by
  have := h.2.2
  rw [delta64, Int64.toInt_sub, Int32.toInt_toInt64, Int32.toInt_toInt64,
    coord_exact h ha, coord_exact h hb]
  exact Int.bmod_eq_of_le (by omega) (by omega)

/-- Adding a valid span length to the first byte reaches the exclusive
right endpoint exactly, including an empty span at the row end. -/
theorem span_end {lim : Limits} (h : Fits lim) {w y lo hi : Nat}
    (hw : w ≤ lim.side) (hy : y ≤ lim.side) (order : lo ≤ hi) (last : hi ≤ w) :
    (offset32 w.toUInt32 lo.toUInt32 y.toUInt32 +
      length32 lo.toUInt32 hi.toUInt32).toNat = offsetRef lim w hi y := by
  rw [UInt32.toNat_add, offset32_exact h hw (Nat.le_trans order last) hy,
    length32_exact h order (Nat.le_trans last hw)]
  have bound := offset_bound h hw last hy
  unfold offsetRef
  rw [show 4 * (y*w+lo) + 4*(hi-lo) = 4 * (y*w+hi) by omega]
  exact Nat.mod_eq_of_lt bound

/-- Checked byte index. Oversized policies and coordinates use natural arithmetic. -/
def offset (lim : Limits) (w x y : Nat) : Nat :=
  if Fits lim ∧ w ≤ lim.side ∧ x ≤ w ∧ y ≤ lim.side then
    (offset32 w.toUInt32 x.toUInt32 y.toUInt32).toNat
  else offsetRef lim w x y

/-- Checked first byte and byte count. Inverted spans retain saturating subtraction. -/
def span (lim : Limits) (w y lo hi : Nat) : Nat × Nat :=
  if Fits lim ∧ w ≤ lim.side ∧ y ≤ lim.side ∧ lo ≤ hi ∧ hi ≤ w then
    ((offset32 w.toUInt32 lo.toUInt32 y.toUInt32).toNat,
     (length32 lo.toUInt32 hi.toUInt32).toNat)
  else spanRef lim w y lo hi

/-- Checked source position. A zero destination never enters machine division. -/
def sample (lim : Limits) (x src dst : Nat) : Nat :=
  if Fits lim ∧ x < dst ∧ src ≤ lim.imageSide ∧ dst ≤ lim.side then
    (sample64 x.toUInt64 src.toUInt64 dst.toUInt64).toNat
  else sampleRef lim x src dst

/-- Checked signed difference of two device subpixel coordinates. -/
def delta (lim : Limits) (a b : Int) : Int :=
  if Fits lim ∧ a.natAbs ≤ lim.coordLimit ∧ b.natAbs ≤ lim.coordLimit then
    (delta64 a.toInt32 b.toInt32).toInt
  else deltaRef lim a b

/-- Unconditional equality, including a policy above the supported bounds. -/
theorem offset_eq : offset = offsetRef := by
  funext lim w x y
  unfold offset
  split
  · rename_i check
    exact offset32_exact check.1 check.2.1 check.2.2.1 check.2.2.2
  · rfl

/-- Both components match for arbitrary input endpoints. -/
theorem span_eq : span = spanRef := by
  funext lim w y lo hi
  unfold span
  split
  · rename_i check
    obtain ⟨h,hw,hy,order,last⟩ := check
    rw [offset32_exact h hw (Nat.le_trans order last) hy,
      length32_exact h order (Nat.le_trans last hw)]
    rfl
  · rfl

/-- Pixel-centre evaluation agrees for all inputs, even a zero destination. -/
theorem sample_eq : sample = sampleRef := by
  funext lim x src dst
  unfold sample
  split
  · rename_i check
    exact sample64_exact check.1 check.2.1 check.2.2.1 check.2.2.2
  · rfl

/-- The checked subtraction has unbounded signed semantics. -/
theorem delta_eq : delta = deltaRef := by
  funext lim a b
  unfold delta
  split
  · rename_i check
    exact delta64_exact check.1 check.2.1 check.2.2
  · rfl

end LeanGtk.FastInt
