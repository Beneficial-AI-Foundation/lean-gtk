import LeanGtk.Core.Color

/-!
# Source-over compositing on premultiplied 8-bit colours

Plan.md §4.3 R-6 (a)–(c), §3.5, §6.3 (the triple), task 1.5.

* `overQ sc dc sa = sc + dc · (255 − sa) / 255` is the exact rational source-over of one
  channel, in [0, 255]-scaled units; `roundQ q = ⌊q + 1/2⌋` rounds to nearest, half up.
* `overChan sc dc sa = sc + div255 (dc · (255 − sa))` is the reference channel on `Nat`.
  Since `sc` is an integer, `roundQ (overQ …) = overChan …` (`roundQ_overQ`). No tie can occur
  (see `LeanGtk.Core.Color`), so the result is also the round-to-nearest-even value.
* `over₈` builds a premultiplied colour from `overChan` (the specification); `over₈Fast` uses
  the classic shift formula `(x + 128 + ((x + 128) >>> 8)) >>> 8` on `UInt32`, proved equal to
  `div255 x` for every `x ≤ 255²` (`div255Fast_eq`). `over₈_eq_fast` is `@[csimp]`, so
  compiled code runs the fast version.
-/

namespace LeanGtk

/-- Round a rational to the nearest integer, halves upward: `⌊q + 1/2⌋`. -/
def roundQ (q : Rat) : Int := (q + 1 / 2).floor

/-- Exact source-over of one channel in [0, 255]-scaled rationals:
`sc + dc · (255 − sa) / 255`, for source channel `sc`, destination channel `dc` and source
alpha `sa`. -/
def overQ (sc dc sa : Nat) : Rat := (sc : Rat) + (dc : Rat) * (255 - (sa : Rat)) / 255

/-- Reference source-over of one channel on natural numbers:
`sc + round (dc · (255 − sa) / 255)`. -/
def overChan (sc dc sa : Nat) : Nat := sc + div255 (dc * (255 - sa))

/-- `roundQ (k + x / 255) = k + div255 x`. -/
theorem roundQ_add_div255 (k x : Nat) :
    roundQ ((k : Rat) + (x : Rat) / 255) = ((k + div255 x : Nat) : Int) := by
  unfold div255
  have h1 := Nat.div_mul_le_self (2 * x + 255) 510
  have h2 := Nat.lt_div_mul_add (a := 2 * x + 255) (b := 510) (by decide)
  generalize (2 * x + 255) / 510 = m at *
  apply Int.le_antisymm
  · have : roundQ ((k : Rat) + (x : Rat) / 255) < ((k + m : Nat) : Int) + 1 := by
      unfold roundQ
      rw [Rat.floor_lt_iff]
      have : (2 * x + 255 : Nat) < (m * 510 + 510 : Nat) := by omega
      have h := Rat.natCast_lt_natCast.mpr this
      push_cast at h ⊢
      grind
    omega
  · unfold roundQ
    rw [Rat.le_floor_iff]
    have h := Rat.natCast_le_natCast.mpr h1
    push_cast at h ⊢
    grind

/-- The reference channel is the correctly rounded rational source-over (for `sa ≤ 255`). -/
theorem roundQ_overQ (sc dc sa : Nat) (h : sa ≤ 255) :
    roundQ (overQ sc dc sa) = (overChan sc dc sa : Int) := by
  have e : dc * (255 - sa) + dc * sa = dc * 255 := by
    rw [← Nat.mul_add]; congr 1; omega
  have ec : ((dc * (255 - sa) : Nat) : Rat) = (dc : Rat) * (255 - (sa : Rat)) := by
    have := congrArg (fun n : Nat => (n : Rat)) e
    simp only [Rat.natCast_add, Rat.natCast_mul] at this
    push_cast at this
    grind
  unfold overQ overChan
  rw [← ec, roundQ_add_div255]

/-- Source-over keeps a premultiplied channel below the composited alpha: if `sc ≤ sa` and
`dc ≤ da` then `overChan sc dc sa ≤ overChan sa da sa`. -/
theorem overChan_le_alpha {sc sa dc da : Nat} (hs : sc ≤ sa) (hd : dc ≤ da) :
    overChan sc dc sa ≤ overChan sa da sa := by
  unfold overChan
  have := div255_mono (Nat.mul_le_mul_right (255 - sa) hd)
  omega

/-- The composited alpha is at most 255. -/
theorem overChan_alpha_le {sa da : Nat} (hs : sa ≤ 255) (hd : da ≤ 255) :
    overChan sa da sa ≤ 255 := by
  unfold overChan
  have h := div255_mono (Nat.mul_le_mul_right (255 - sa) hd)
  rw [Nat.mul_comm 255, div255_mul255] at h
  omega

/-- A channel value known to be at most 255, as a byte. -/
theorem toNat_ofNat_of_le {n : Nat} (h : n ≤ 255) : (UInt8.ofNat n).toNat = n := by
  simp; omega

/-- The source-over channels of two premultiplied colours, as numbers. -/
private theorem over_bounds (s d : Rgba) :
    overChan s.a.toNat d.a.toNat s.a.toNat ≤ 255 ∧
    overChan s.r.toNat d.r.toNat s.a.toNat ≤ overChan s.a.toNat d.a.toNat s.a.toNat ∧
    overChan s.g.toNat d.g.toNat s.a.toNat ≤ overChan s.a.toNat d.a.toNat s.a.toNat ∧
    overChan s.b.toNat d.b.toNat s.a.toNat ≤ overChan s.a.toNat d.a.toNat s.a.toNat :=
  ⟨overChan_alpha_le (Nat.le_of_lt_succ s.a.toNat_lt) (Nat.le_of_lt_succ d.a.toNat_lt),
   overChan_le_alpha s.r_le d.r_le, overChan_le_alpha s.g_le d.g_le,
   overChan_le_alpha s.b_le d.b_le⟩

/-- Source-over of premultiplied 8-bit colours (reference definition): every channel is
`overChan`, the correctly rounded rational source-over. -/
def over₈ (s d : Rgba) : Rgba :=
  have hb := over_bounds s d
  { r := UInt8.ofNat (overChan s.r.toNat d.r.toNat s.a.toNat)
    g := UInt8.ofNat (overChan s.g.toNat d.g.toNat s.a.toNat)
    b := UInt8.ofNat (overChan s.b.toNat d.b.toNat s.a.toNat)
    a := UInt8.ofNat (overChan s.a.toNat d.a.toNat s.a.toNat)
    r_le := by
      rw [toNat_ofNat_of_le hb.1, toNat_ofNat_of_le (Nat.le_trans hb.2.1 hb.1)]; exact hb.2.1
    g_le := by
      rw [toNat_ofNat_of_le hb.1, toNat_ofNat_of_le (Nat.le_trans hb.2.2.1 hb.1)]
      exact hb.2.2.1
    b_le := by
      rw [toNat_ofNat_of_le hb.1, toNat_ofNat_of_le (Nat.le_trans hb.2.2.2 hb.1)]
      exact hb.2.2.2 }

/-- The fast rounded division by 255 on `UInt32`: `(x + 128 + ((x + 128) >>> 8)) >>> 8`. -/
def div255Fast (x : UInt32) : UInt32 :=
  (x + 128 + ((x + 128) >>> (8 : UInt32))) >>> (8 : UInt32)

/-- The shift formula equals the rounded division for every `x ≤ 255²`. -/
theorem div255Fast_eq (x : UInt32) (h : x.toNat ≤ 65025) :
    (div255Fast x).toNat = div255 x.toNat := by
  unfold div255Fast div255
  simp only [UInt32.toNat_shiftRight, UInt32.toNat_add, UInt32.reduceToNat]
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  simp only [Nat.reducePow, Nat.reduceMod]
  rw [Nat.mod_eq_of_lt (a := x.toNat + 128) (by omega)]
  rw [Nat.mod_eq_of_lt (a := x.toNat + 128 + (x.toNat + 128) / 256) (by omega)]
  omega

/-- Fast source-over of one channel on bytes. -/
def overChanFast (sc dc sa : UInt8) : UInt8 :=
  (sc.toUInt32 + div255Fast (dc.toUInt32 * (255 - sa.toUInt32))).toUInt8

/-- The fast channel is the reference channel reduced to a byte. -/
theorem overChanFast_eq (sc dc sa : UInt8) :
    overChanFast sc dc sa = UInt8.ofNat (overChan sc.toNat dc.toNat sa.toNat) := by
  have hs := sc.toNat_lt
  have hd := dc.toNat_lt
  have ha := sa.toNat_lt
  have hm : dc.toNat * (255 - sa.toNat) ≤ 65025 :=
    Nat.mul_le_mul (Nat.le_of_lt_succ hd) (Nat.sub_le 255 _)
  have hx : (dc.toUInt32 * (255 - sa.toUInt32)).toNat = dc.toNat * (255 - sa.toNat) := by
    simp only [UInt32.toNat_mul, UInt8.toNat_toUInt32]
    rw [UInt32.toNat_sub_of_le _ _ (by simp [UInt32.le_iff_toNat_le]; omega)]
    simp only [UInt8.toNat_toUInt32, UInt32.reduceToNat]
    omega
  have hf := div255Fast_eq (dc.toUInt32 * (255 - sa.toUInt32)) (by omega)
  rw [hx] at hf
  have hq : div255 (dc.toNat * (255 - sa.toNat)) ≤ 255 := by
    have := div255_mono hm
    have h2 : div255 65025 = 255 := by decide
    omega
  apply UInt8.toNat_inj.mp
  simp only [overChanFast, overChan, UInt32.toNat_toUInt8, UInt32.toNat_add,
    UInt8.toNat_toUInt32, hf, UInt8.toNat_ofNat']
  omega

/-- Source-over of premultiplied 8-bit colours, fast version (shift formula on `UInt32`). -/
def over₈Fast (s d : Rgba) : Rgba :=
  { r := overChanFast s.r d.r s.a
    g := overChanFast s.g d.g s.a
    b := overChanFast s.b d.b s.a
    a := overChanFast s.a d.a s.a
    r_le := by simp only [overChanFast_eq]; exact (over₈ s d).r_le
    g_le := by simp only [overChanFast_eq]; exact (over₈ s d).g_le
    b_le := by simp only [overChanFast_eq]; exact (over₈ s d).b_le }

/-- The fast compositor equals the reference; compiled code uses the fast one. -/
@[csimp] theorem over₈_eq_fast : @over₈ = @over₈Fast := by
  funext s d
  ext <;> simp only [over₈, over₈Fast, overChanFast_eq]

/-- (R-6 a) Every channel of `over₈` is the correctly rounded rational source-over. -/
theorem over₈_round (s d : Rgba) :
    ((over₈ s d).r.toNat : Int) = roundQ (overQ s.r.toNat d.r.toNat s.a.toNat) ∧
    ((over₈ s d).g.toNat : Int) = roundQ (overQ s.g.toNat d.g.toNat s.a.toNat) ∧
    ((over₈ s d).b.toNat : Int) = roundQ (overQ s.b.toNat d.b.toNat s.a.toNat) ∧
    ((over₈ s d).a.toNat : Int) = roundQ (overQ s.a.toNat d.a.toNat s.a.toNat) := by
  have hb := over_bounds s d
  have ha := Nat.le_of_lt_succ s.a.toNat_lt
  simp only [over₈, roundQ_overQ _ _ _ ha]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> congr 1 <;> apply toNat_ofNat_of_le <;> omega

/-- (R-6 c) A transparent source leaves the destination unchanged. -/
theorem over₈_transparent (s d : Rgba) (h : s.a = 0) : over₈ s d = d := by
  have hr := s.r_le
  have hg := s.g_le
  have hb := s.b_le
  have h0 : s.a.toNat = 0 := by simp [h]
  rw [h0] at hr hg hb
  have e : ∀ (c : Nat) (x : UInt8), c = 0 → UInt8.ofNat (overChan c x.toNat 0) = x := by
    intro c x hc
    subst hc
    apply UInt8.toNat_inj.mp
    have := x.toNat_lt
    rw [toNat_ofNat_of_le] <;> simp only [overChan, Nat.sub_zero, Nat.zero_add] <;>
      rw [div255_mul255] <;> omega
  ext <;> simp only [over₈, h0] <;> rw [e] <;> omega

/-- (R-6 c) An opaque source replaces the destination. -/
theorem over₈_opaque (s d : Rgba) (h : s.a = 255) : over₈ s d = s := by
  have h0 : s.a.toNat = 255 := by simp [h]
  have e : ∀ (x : UInt8) (c sa : Nat), sa = 255 → UInt8.ofNat (overChan x.toNat c sa) = x := by
    intro x c sa hsa
    subst hsa
    apply UInt8.toNat_inj.mp
    have := x.toNat_lt
    simp only [overChan, Nat.sub_self, Nat.mul_zero]
    have : div255 0 = 0 := by decide
    rw [this, Nat.add_zero]; simp
  ext <;> simp only [over₈] <;> rw [e _ _ _ h0]

end LeanGtk
