/-!
# Logical lengths

`Len` is a logical length stored as an `Int` count of 1/64 logical pixel (Plan.md §3.5).
Arithmetic on `Len` is exact (G-4): `Len.toRat` turns a length into its exact value in
logical pixels and commutes with `+`, `-`, negation and multiplication by an `Int`.

Literals: `(12 : Len)` is twelve logical pixels (`OfNat`); `(12.5 : Len)` goes through
`OfScientific` and is exact whenever the decimal is a multiple of 1/64 px, otherwise it is
rounded to the nearest 1/64 px, halves upwards (`Len.ofRat`, error ≤ 1/128 px).

`roundHalf` (round to nearest, halves towards +∞) is the one rounding function of the numeric
layer; the device stage (`Core/Scale.lean`) reuses it. Halves go upwards, not away from zero,
so that rounding commutes with adding whole numbers (G-3).
-/

namespace LeanGtk

/-- Rounds a rational number to the nearest integer, halves upwards: `⌊q + 1/2⌋`. -/
def roundHalf (q : Rat) : Int := (q + 1 / 2).floor

/-- Characterises `roundHalf`: it is the integer `n` with `n - 1/2 ≤ q < n + 1/2`. -/
theorem roundHalf_eq_iff (q : Rat) (n : Int) :
    roundHalf q = n ↔ ((n : Rat) - 1 / 2 ≤ q ∧ q < (n : Rat) + 1 / 2) := by
  unfold roundHalf
  constructor
  · intro h
    have h1 := Rat.floor_le (q + 1 / 2)
    have h2 := Rat.lt_floor_add_one (q + 1 / 2)
    rw [h] at h1 h2
    rw [Rat.intCast_add] at h2
    constructor <;> grind
  · intro ⟨h1, h2⟩
    apply Int.le_antisymm
    · have : (q + 1 / 2).floor < n + 1 := by
        rw [Rat.floor_lt_iff, Rat.intCast_add]; grind
      omega
    · rw [Rat.le_floor_iff]; grind

/-- `roundHalf` errs by at most one half: `-1/2 ≤ roundHalf q - q ≤ 1/2`. -/
theorem roundHalf_error (q : Rat) :
    -(1 / 2 : Rat) ≤ (roundHalf q : Rat) - q ∧ (roundHalf q : Rat) - q ≤ 1 / 2 := by
  have h := (roundHalf_eq_iff q (roundHalf q)).mp rfl
  constructor <;> grind

/-- `roundHalf` is monotone. -/
theorem roundHalf_mono {x y : Rat} (h : x ≤ y) : roundHalf x ≤ roundHalf y := by
  unfold roundHalf
  apply Rat.floor_monotone
  grind

/-- `roundHalf` commutes with adding an integer. -/
theorem roundHalf_add_int (x : Rat) (n : Int) : roundHalf (x + n) = roundHalf x + n := by
  unfold roundHalf
  have : x + (n : Rat) + 1 / 2 = (x + 1 / 2) + n := by grind
  rw [this, Rat.floor_add_intCast]

/-- `roundHalf` of an integer is that integer. -/
theorem roundHalf_intCast (n : Int) : roundHalf (n : Rat) = n := by
  rw [roundHalf_eq_iff]; constructor <;> grind

/-- A logical length: `units` counts 1/64 logical pixel (Plan.md §3.5). -/
structure Len where
  /-- The length in 1/64 logical pixel. -/
  units : Int
  deriving DecidableEq, Hashable, Repr, Inhabited, Ord

namespace Len

/-- Units per logical pixel. -/
def unitsPerPx : Nat := 64

/-- Whole logical pixels as a length. -/
def ofPx (n : Int) : Len := ⟨n * 64⟩

/-- The exact value of a length in logical pixels. -/
def toRat (x : Len) : Rat := (x.units : Rat) / 64

/-- The nearest length to `q` logical pixels (nearest 1/64 px, halves upwards). -/
def ofRat (q : Rat) : Len := ⟨roundHalf (q * 64)⟩

instance {n : Nat} : OfNat Len n := ⟨ofPx n⟩

instance : OfScientific Len where
  ofScientific m s e := ofRat (OfScientific.ofScientific m s e : Rat)

instance : Zero Len := ⟨⟨0⟩⟩
instance : Add Len := ⟨fun a b => ⟨a.units + b.units⟩⟩
instance : Sub Len := ⟨fun a b => ⟨a.units - b.units⟩⟩
instance : Neg Len := ⟨fun a => ⟨-a.units⟩⟩
/-- Scaling a length by a whole number. -/
instance : HMul Int Len Len := ⟨fun k a => ⟨k * a.units⟩⟩
instance : LE Len := ⟨fun a b => a.units ≤ b.units⟩
instance : LT Len := ⟨fun a b => a.units < b.units⟩
instance (a b : Len) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.units ≤ b.units))
instance (a b : Len) : Decidable (a < b) := inferInstanceAs (Decidable (a.units < b.units))
instance : Min Len := ⟨fun a b => if a ≤ b then a else b⟩
instance : Max Len := ⟨fun a b => if a ≤ b then b else a⟩

/-- Decimal rendering in logical pixels, exact (1/64 = 0.015625), e.g. `12.5px`. -/
protected def toString (x : Len) : String :=
  let n := x.units.natAbs
  let sign := if x.units < 0 then "-" else ""
  let whole := toString (n / 64)
  let frac := (n % 64) * 15625
  if frac == 0 then s!"{sign}{whole}px"
  else
    let digits := toString frac
    let padded := String.ofList (List.replicate (6 - digits.length) '0') ++ digits
    let trimmed := String.ofList ((padded.toList.reverse.dropWhile (· == '0')).reverse)
    s!"{sign}{whole}.{trimmed}px"

instance : ToString Len := ⟨Len.toString⟩

/-- Units of a sum. -/
@[simp] theorem units_add (a b : Len) : (a + b).units = a.units + b.units := rfl
/-- Units of a difference. -/
@[simp] theorem units_sub (a b : Len) : (a - b).units = a.units - b.units := rfl
/-- Units of a negation. -/
@[simp] theorem units_neg (a : Len) : (-a).units = -a.units := rfl
/-- Units of an integer multiple. -/
@[simp] theorem units_smul (k : Int) (a : Len) : (k * a).units = k * a.units := rfl
/-- `≤` compares units. -/
theorem le_iff (a b : Len) : a ≤ b ↔ a.units ≤ b.units := Iff.rfl
/-- `<` compares units. -/
theorem lt_iff (a b : Len) : a < b ↔ a.units < b.units := Iff.rfl

/-- `toRat` is additive. -/
theorem toRat_add (a b : Len) : (a + b).toRat = a.toRat + b.toRat := by
  simp only [toRat, units_add, Rat.intCast_add]; grind

/-- `toRat` commutes with subtraction. -/
theorem toRat_sub (a b : Len) : (a - b).toRat = a.toRat - b.toRat := by
  simp only [toRat, units_sub, Rat.intCast_sub]; grind

/-- `toRat` commutes with negation. -/
theorem toRat_neg (a : Len) : (-a).toRat = -a.toRat := by
  simp only [toRat, units_neg, Rat.intCast_neg]; grind

/-- `toRat` commutes with multiplication by an integer. -/
theorem toRat_smul (k : Int) (a : Len) : (k * a).toRat = (k : Rat) * a.toRat := by
  simp only [toRat, units_smul, Rat.intCast_mul]; grind

/-- The order on `Len` is the order of the exact values. -/
theorem le_iff_toRat_le (a b : Len) : a ≤ b ↔ a.toRat ≤ b.toRat := by
  simp only [le_iff, toRat]
  rw [← Rat.intCast_le_intCast]
  constructor <;> intro h <;> grind

/-- `toRat` is injective. -/
theorem toRat_inj (a b : Len) : a.toRat = b.toRat ↔ a = b := by
  constructor
  · intro h
    have h' : (a.units : Rat) = b.units := by simp only [toRat] at h; grind
    rw [Rat.intCast_inj] at h'
    cases a; cases b; simp_all
  · intro h; rw [h]

/-- Rounding an exact length gives it back. -/
theorem ofRat_toRat (a : Len) : ofRat a.toRat = a := by
  have : a.toRat * 64 = (a.units : Rat) := by simp only [toRat]; grind
  simp only [ofRat, this, roundHalf_intCast]

/-- `ofRat q` is within 1/128 logical px of `q`. -/
theorem ofRat_error (q : Rat) :
    -(1 / 128 : Rat) ≤ (ofRat q).toRat - q ∧ (ofRat q).toRat - q ≤ 1 / 128 := by
  have h := roundHalf_error (q * 64)
  simp only [ofRat, toRat]
  constructor <;> grind

/-- `ofPx n` is exactly `n` logical pixels. -/
theorem toRat_ofPx (n : Int) : (ofPx n).toRat = n := by
  simp only [ofPx, toRat, Rat.intCast_mul]; grind

end Len

end LeanGtk
