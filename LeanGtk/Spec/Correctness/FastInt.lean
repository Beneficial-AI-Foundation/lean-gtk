import LeanGtk.Core.FastInt

/-! # Fixed-width raster arithmetic (Plan.md §3.5, §3.7, §8.4, G-4, P-1) -/

namespace LeanGtk.Spec

open FastInt

/-- PRIMARY SPEC
The default limits admit machine arithmetic. Under any supported limits a
row's exclusive endpoint fits in 32 bits and adding the byte length to the
first offset reaches that endpoint without wrapping (G-4). -/
def fast_int_row_range : Prop :=
  Fits .default ∧ ∀ (lim : Limits) (w y lo hi : Nat), Fits lim →
    w ≤ lim.side → y ≤ lim.side → lo ≤ hi → hi ≤ w →
    4 * (y*w+hi) < 2^32 ∧
    (offset32 w.toUInt32 lo.toUInt32 y.toUInt32 +
      length32 lo.toUInt32 hi.toUInt32).toNat = 4 * (y*w+hi)

/-- PRIMARY SPEC
Under supported limits each bilinear sample numerator fits in 64 bits
and division gives the exact source subpixel coordinate (G-4). -/
def fast_int_sample_range : Prop :=
  ∀ (lim : Limits) (x src dst : Nat), Fits lim → x < dst → src ≤ lim.imageSide → dst ≤ lim.side →
    (2*x+1)*src*128 < 2^64 ∧
    (sample64 x.toUInt64 src.toUInt64 dst.toUInt64).toNat = (2*x+1)*src*128/dst

/-- PRIMARY SPEC
Under supported limits every device coordinate fits in a signed 32-bit
word and subtracting after widening is exact at both extremes (G-4). -/
def fast_int_coord_range : Prop :=
  ∀ (lim : Limits) (a b : Int), Fits lim → a.natAbs ≤ lim.coordLimit → b.natAbs ≤ lim.coordLimit →
    a.toInt32.toInt = a ∧ b.toInt32.toInt = b ∧
    (delta64 a.toInt32 b.toInt32).toInt = a-b

/-- PRIMARY SPEC
Checked RGBA byte offsets equal the natural-number reference for all limits (P-1). -/
def fast_int_offset : Prop := FastInt.offset = offsetRef

/-- PRIMARY SPEC
Checked row spans preserve both start and length, even for inverted spans (P-1). -/
def fast_int_span : Prop := FastInt.span = spanRef

/-- PRIMARY SPEC
Checked image sampling gives the reference position for any dimensions (P-1). -/
def fast_int_sample : Prop := FastInt.sample = sampleRef

/-- PRIMARY SPEC
Checked coordinate differences equal unbounded signed subtraction for all inputs (P-1). -/
def fast_int_delta : Prop := FastInt.delta = deltaRef

end LeanGtk.Spec
