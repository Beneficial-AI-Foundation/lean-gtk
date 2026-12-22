/-!
# Colours: premultiplied 8-bit RGBA

Plan.md §3.5 (numbers: "premultiplied RGBA, 8 bits per channel, sRGB-encoded"), task 1.5.

* `Rgba` is a premultiplied colour. The invariant `channel ≤ alpha` is carried as proof
  fields; proofs are erased, so at run time an `Rgba` is four `UInt8` scalars. `alpha ≤ 255`
  holds by the type `UInt8`. Channels are `UInt8` rather than `Nat < 256` so that the fast
  paths (surfaces, SWAR blending of task P-1) need no conversion; every statement about them
  goes through `UInt8.toNat`.
* `Straight` is a non-premultiplied (straight-alpha) colour, the form colours are written in.
* `Rgba.ofStraight` premultiplies: `c' = round (c · a / 255)`; `Rgba.toStraight` divides back:
  `c = round (c' · 255 / a)` (`0` when `a = 0`).

**Rounding.** `div255 x = (2x + 255) / 510 = ⌊x/255 + 1/2⌋` is "round half up". For a
division by 255 a tie cannot occur (`x/255 = k + 1/2` would need `2x = 255·(2k+1)`, an odd
number), so it is also round-to-nearest-even and every other round-to-nearest rule.
`toStraight` divides by `a`, where ties can occur; it rounds half up.

No floating point anywhere (Plan.md §6.2).
-/

namespace LeanGtk

/-- `x / 255` rounded to the nearest integer (half up; ties cannot occur, see the module doc):
`⌊(2x + 255) / 510⌋`. The reference rounding used by premultiplication and compositing. -/
def div255 (x : Nat) : Nat := (2 * x + 255) / 510

/-- `div255` is monotone. -/
theorem div255_mono {x y : Nat} (h : x ≤ y) : div255 x ≤ div255 y := by
  unfold div255; exact Nat.div_le_div_right (by omega)

/-- Exact multiples of 255 divide exactly. -/
theorem div255_mul255 (k : Nat) : div255 (k * 255) = k := by
  unfold div255; omega

/-- `div255 (c · a) ≤ a` when `c ≤ 255`: premultiplying never exceeds alpha. -/
theorem div255_mul_le {c a : Nat} (hc : c ≤ 255) : div255 (c * a) ≤ a := by
  have : c * a ≤ a * 255 := by
    rw [Nat.mul_comm]; exact Nat.mul_le_mul_left a hc
  have := div255_mono this
  rw [div255_mul255] at this
  exact this

/-- A straight-alpha (non-premultiplied) colour, 8 bits per channel, sRGB-encoded. -/
structure Straight where
  /-- Red. -/
  r : UInt8
  /-- Green. -/
  g : UInt8
  /-- Blue. -/
  b : UInt8
  /-- Alpha (`0` transparent, `255` opaque). -/
  a : UInt8
  deriving DecidableEq, Repr, Inhabited

/-- A premultiplied colour, 8 bits per channel, sRGB-encoded: every colour channel is at most
alpha (and alpha is at most 255 by its type). -/
@[ext] structure Rgba where
  /-- Red, premultiplied. -/
  r : UInt8
  /-- Green, premultiplied. -/
  g : UInt8
  /-- Blue, premultiplied. -/
  b : UInt8
  /-- Alpha (`0` transparent, `255` opaque). -/
  a : UInt8
  /-- Premultiplied invariant for red. -/
  r_le : r.toNat ≤ a.toNat
  /-- Premultiplied invariant for green. -/
  g_le : g.toNat ≤ a.toNat
  /-- Premultiplied invariant for blue. -/
  b_le : b.toNat ≤ a.toNat

namespace Rgba

instance : DecidableEq Rgba := fun x y =>
  if h : x.r = y.r ∧ x.g = y.g ∧ x.b = y.b ∧ x.a = y.a then
    isTrue (Rgba.ext h.1 h.2.1 h.2.2.1 h.2.2.2)
  else
    isFalse (fun e => h (by subst e; exact ⟨rfl, rfl, rfl, rfl⟩))

instance : ToString Rgba where
  toString c := s!"rgba({c.r}, {c.g}, {c.b}, {c.a})"

instance : Repr Rgba where
  reprPrec c _ := toString c

/-- Fully transparent black, the clear colour. -/
def transparent : Rgba := ⟨0, 0, 0, 0, by decide, by decide, by decide⟩

instance : Inhabited Rgba := ⟨transparent⟩

/-- An opaque colour from its three channels. -/
def ofRgb (r g b : UInt8) : Rgba :=
  ⟨r, g, b, 255, by have := r.toNat_lt; simp; omega, by have := g.toNat_lt; simp; omega,
    by have := b.toNat_lt; simp; omega⟩

/-- A premultiplied colour from raw channels, if they satisfy the invariant. -/
def mk? (r g b a : UInt8) : Option Rgba :=
  if h : r.toNat ≤ a.toNat ∧ g.toNat ≤ a.toNat ∧ b.toNat ≤ a.toNat then
    some ⟨r, g, b, a, h.1, h.2.1, h.2.2⟩
  else none

/-- One premultiplied channel: `round (c · a / 255)`. -/
def premulChan (c a : UInt8) : UInt8 := UInt8.ofNat (div255 (c.toNat * a.toNat))

/-- The premultiplied channel, as a number, is `div255 (c · a)` and at most `a`. -/
theorem premulChan_toNat (c a : UInt8) :
    (premulChan c a).toNat = div255 (c.toNat * a.toNat) := by
  have := div255_mul_le (a := a.toNat) (Nat.le_of_lt_succ c.toNat_lt)
  have := a.toNat_lt
  unfold premulChan; simp; omega

/-- A premultiplied channel is at most alpha. -/
theorem premulChan_le (c a : UInt8) : (premulChan c a).toNat ≤ a.toNat := by
  rw [premulChan_toNat]; exact div255_mul_le (Nat.le_of_lt_succ c.toNat_lt)

/-- Premultiplies a straight colour (each channel `round (c · a / 255)`, half up). -/
def ofStraight (c : Straight) : Rgba :=
  ⟨premulChan c.r c.a, premulChan c.g c.a, premulChan c.b c.a, c.a,
    premulChan_le _ _, premulChan_le _ _, premulChan_le _ _⟩

/-- One straight channel from a premultiplied one: `round (c · 255 / a)` (half up), `0`
when `a = 0`. -/
def unpremulChan (c a : UInt8) : UInt8 :=
  if a.toNat = 0 then 0 else UInt8.ofNat ((2 * c.toNat * 255 + a.toNat) / (2 * a.toNat))

/-- Divides out alpha. Transparent colours become transparent black. -/
def toStraight (c : Rgba) : Straight :=
  ⟨unpremulChan c.r c.a, unpremulChan c.g c.a, unpremulChan c.b c.a, c.a⟩

/-- Converting a valid premultiplied channel to straight alpha and back recovers its byte. -/
theorem premulChan_unpremulChan (c a : UInt8) (hc : c.toNat ≤ a.toNat) :
    premulChan (unpremulChan c a) a = c := by
  apply UInt8.toNat_inj.mp
  rw [premulChan_toNat]
  by_cases ha : a.toNat = 0
  · simp [unpremulChan, ha, div255, show c.toNat = 0 by omega]
  · let n := 2 * c.toNat * 255 + a.toNat
    let q := n / (2 * a.toNat)
    have hd : 0 < 2 * a.toNat := by omega
    have hq : q < 256 := (Nat.div_lt_iff_lt_mul hd).mpr (by dsimp [n]; omega)
    have hlo : q * (2 * a.toNat) ≤ n := Nat.div_mul_le_self _ _
    have hhi : n < q * (2 * a.toNat) + 2 * a.toNat := Nat.lt_div_mul_add hd
    have hmul : q * (2 * a.toNat) = 2 * (q * a.toNat) := by
      rw [Nat.mul_left_comm]
    rw [hmul] at hlo hhi
    have hbyte : (unpremulChan c a).toNat = q := by
      simp only [unpremulChan, ha, ↓reduceIte, UInt8.toNat_ofNat']
      exact Nat.mod_eq_of_lt hq
    rw [hbyte]
    unfold div255
    dsimp only [n] at hlo hhi
    have := a.toNat_lt
    omega

/-- PNG's straight RGBA8 representation retains every valid premultiplied colour exactly. -/
theorem ofStraight_toStraight (c : Rgba) : ofStraight (toStraight c) = c :=
  Rgba.ext (premulChan_unpremulChan _ _ c.r_le) (premulChan_unpremulChan _ _ c.g_le)
    (premulChan_unpremulChan _ _ c.b_le) rfl

/-- On an opaque colour premultiplying changes nothing. -/
theorem premulChan_opaque (c : UInt8) : premulChan c 255 = c := by
  apply UInt8.toNat_inj.mp
  rw [premulChan_toNat]
  show div255 (c.toNat * 255) = c.toNat
  exact div255_mul255 _

/-- On an opaque colour dividing out alpha changes nothing. -/
theorem unpremulChan_opaque (c : UInt8) : unpremulChan c 255 = c := by
  have := c.toNat_lt
  apply UInt8.toNat_inj.mp
  simp [unpremulChan, UInt8.toNat_ofNat]
  omega

/-- Straight → premultiplied → straight is the identity on opaque colours. -/
theorem toStraight_ofStraight_opaque (c : Straight) (h : c.a = 255) :
    toStraight (ofStraight c) = c := by
  cases c with
  | mk r g b a =>
    subst h
    simp [toStraight, ofStraight, premulChan_opaque, unpremulChan_opaque]

end Rgba
end LeanGtk
