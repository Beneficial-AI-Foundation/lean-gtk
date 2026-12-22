import LeanGtk.Graphics.Composite

/-!
# Packed source-over (Plan.md §4.3 R-6, §4.12 P-1, §8.4)

Two 32-bit lanes share each UInt64 multiply and add. For a destination
product x in 0…65025, the high bits of (x + 128) * 257 give div255 x.
Adding the source at bit 16 of each lane leaves room even for two
unconstrained byte inputs. The low lane cannot carry into the high one.

These are explicit candidates. The scalar compiler substitution remains
in Composite until the §8.2 experiment.
-/

namespace LeanGtk.Blend

@[inline] private def pack (lo hi : UInt8) : UInt64 :=
  lo.toUInt64 + 0x100000000 * hi.toUInt64

@[inline] private def word (s0 s1 d0 d1 alpha : UInt8) : UInt64 :=
  let dst := pack d0 d1
  let src := pack s0 s1
  (dst * (255 - alpha.toUInt64) + 0x8000000080) * 257 + src * 65536

@[inline] private def lower (x : UInt64) : UInt8 := (x >>> 16).toUInt8
@[inline] private def upper (x : UInt64) : UInt8 := (x >>> 48).toUInt8

private def lane (s d alpha : UInt8) : Nat :=
  (d.toNat * (255 - alpha.toNat) + 128) * 257 + s.toNat * 65536

private theorem product_bound (d alpha : UInt8) :
    d.toNat * (255 - alpha.toNat) ≤ 65025 :=
  Nat.mul_le_mul (Nat.le_of_lt_succ d.toNat_lt) (Nat.sub_le 255 _)

private theorem lane_bound (s d alpha : UInt8) : lane s d alpha < 2^25 := by
  have := product_bound d alpha
  have := s.toNat_lt
  unfold lane
  omega

private theorem pack_exact (lo hi : UInt8) :
    (pack lo hi).toNat = lo.toNat + 4294967296 * hi.toNat := by
  have := lo.toNat_lt
  have := hi.toNat_lt
  simp only [pack, UInt64.toNat_add, UInt64.toNat_mul, UInt8.toNat_toUInt64,
    UInt64.reduceToNat]
  omega

private theorem word_exact (s0 s1 d0 d1 a : UInt8) :
    (word s0 s1 d0 d1 a).toNat = lane s0 d0 a + 4294967296 * lane s1 d1 a := by
  have := s0.toNat_lt
  have := s1.toNat_lt
  have := a.toNat_lt
  have := product_bound d0 a
  have := product_bound d1 a
  simp only [word, UInt64.toNat_add, UInt64.toNat_mul, pack_exact]
  rw [UInt64.toNat_sub_of_le _ _ (by simp [UInt64.le_iff_toNat_le]; omega)]
  simp only [UInt8.toNat_toUInt64, UInt64.reduceToNat, Nat.add_mul, Nat.mul_assoc]
  unfold lane
  omega

private theorem lane_round (s d a : UInt8) :
    lane s d a / 65536 = overChan s.toNat d.toNat a.toNat := by
  have := product_bound d a
  unfold lane overChan div255
  omega

private theorem lower_eq (s0 s1 d0 d1 a : UInt8) :
    lower (word s0 s1 d0 d1 a) = UInt8.ofNat (overChan s0.toNat d0.toNat a.toNat) := by
  apply UInt8.toNat_inj.mp
  rw [lower, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
    word_exact, UInt8.toNat_ofNat', ← lane_round]
  simp only [UInt64.reduceToNat, Nat.reduceMod, Nat.reducePow]
  omega

private theorem upper_eq (s0 s1 d0 d1 a : UInt8) :
    upper (word s0 s1 d0 d1 a) = UInt8.ofNat (overChan s1.toNat d1.toNat a.toNat) := by
  have := lane_bound s0 d0 a
  apply UInt8.toNat_inj.mp
  rw [upper, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
    word_exact, UInt8.toNat_ofNat', ← lane_round]
  simp only [UInt64.reduceToNat, Nat.reduceMod, Nat.reducePow]
  omega

/-- Blend red and blue together, and green and alpha together. -/
@[inline] def packed (s d : Rgba) : Rgba :=
  let rb := word s.r s.b d.r d.b s.a
  let ga := word s.g s.a d.g d.a s.a
  { r := lower rb
    g := lower ga
    b := upper rb
    a := upper ga
    r_le := by simp only [rb, ga, lower_eq, upper_eq]; exact (over₈ s d).r_le
    g_le := by simp only [ga, lower_eq, upper_eq]; exact (over₈ s d).g_le
    b_le := by simp only [rb, ga, upper_eq]; exact (over₈ s d).b_le }

/-- Both packed lane pairs preserve the reference's rounded channel values. -/
theorem packed_eq (s d : Rgba) : packed s d = over₈ s d := by
  ext <;> simp only [packed, lower_eq, upper_eq, over₈]

/-- Bypass all arithmetic at both endpoints of source alpha. -/
@[inline] def over (s d : Rgba) : Rgba :=
  if s.a == 0 then d else if s.a == 255 then s else packed s d

/-- The endpoint shortcuts preserve full premultiplied source-over. -/
theorem over_eq (s d : Rgba) : over s d = over₈ s d := by
  unfold over
  split
  · rename_i h
    exact (over₈_transparent s d (eq_of_beq h)).symm
  split
  · rename_i h
    exact (over₈_opaque s d (eq_of_beq h)).symm
  exact packed_eq s d

end LeanGtk.Blend
