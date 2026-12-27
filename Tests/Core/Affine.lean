import LeanGtk.Core.Affine
import Tests.Kit.Suite
import Tests.Kit.Gen
import Tests.Kit.Prop

/-!
# Affine suite (task 1.4; Plan.md §3.5, G-2)

Property tests for `Aff` on random rational affine maps and points, all compared by exact
equality, plus fixed examples for the helpers (`translate`, `scale`, `rotate`, `inv?`,
`Pt.ofLen`). The properties are proved in `LeanGtk/Proofs/Correctness/Affine.lean`; these
tests exercise the compiled code.
-/

local infixl:70 " ≫ " => LeanGtk.Aff.mul

namespace Tests.Core.Affine

open LeanGtk Tests.Kit

/-- A rational from two integers: numerator `n`, denominator `|d| % 100 + 1`. -/
def mkRat (n d : Int) : Rat := (n : Rat) / ((d.natAbs % 100 + 1 : Nat) : Rat)

/-- The `i`-th rational of a list of integer pairs (missing entries read as `0`). -/
def ratAt (xs : List Int) (i : Nat) : Rat := mkRat (xs.getD (2 * i) 0) (xs.getD (2 * i + 1) 0)

/-- An affine map from 12 integers (six numerator/denominator pairs). -/
def affOf (xs : List Int) : Aff :=
  ⟨ratAt xs 0, ratAt xs 1, ratAt xs 2, ratAt xs 3, ratAt xs 4, ratAt xs 5⟩

/-- A point from 4 integers (two numerator/denominator pairs). -/
def ptOf (xs : List Int) : Pt := ⟨ratAt xs 0, ratAt xs 1⟩

/-- Raw material for an affine map. Small numerators make singular maps occur now and then. -/
def genAff : Gen (List Int) := Gen.vector 12 (Gen.int 20)

/-- Raw material for a point. -/
def genPt : Gen (List Int) := Gen.vector 4 (Gen.int 1000)

/-- Property checks. -/
def props : IO Nat := do
  let mut fails := 0
  fails := fails + (← check "apply (t₁ ≫ t₂) p = apply t₂ (apply t₁ p)"
    (Gen.pair (Gen.pair genAff genAff) genPt)
    fun ((a, b), p) =>
      let t₁ := affOf a; let t₂ := affOf b; let q := ptOf p
      (t₁ ≫ t₂).apply q == t₂.apply (t₁.apply q))
  fails := fails + (← check "composition associative" (Gen.pair (Gen.pair genAff genAff) genAff)
    fun ((a, b), c) =>
      let t₁ := affOf a; let t₂ := affOf b; let t₃ := affOf c
      (t₁ ≫ t₂) ≫ t₃ == t₁ ≫ (t₂ ≫ t₃))
  fails := fails + (← check "identity is a unit" genAff
    fun a => let t := affOf a; Aff.id ≫ t == t && t ≫ Aff.id == t)
  fails := fails + (← check "identity fixes points" genPt
    fun p => Aff.id.apply (ptOf p) == ptOf p)
  fails := fails + (← check "inverse undoes the map (det ≠ 0)" (Gen.pair genAff genPt)
    fun (a, p) =>
      let t := affOf a; let q := ptOf p
      decide (t.det ≠ 0) →
        (t⁻¹.apply (t.apply q) == q && t.apply (t⁻¹.apply q) == q &&
          t⁻¹ ≫ t == Aff.id && t ≫ t⁻¹ == Aff.id))
  fails := fails + (← check "inv? is none exactly when det = 0, else the inverse" genAff
    fun a =>
      let t := affOf a
      match t.inv? with
      | none => t.det == 0
      | some u => t.det != 0 && u == t⁻¹)
  fails := fails + (← check "inv? is none on singular maps (second row k × first row)"
    (Gen.pair genAff (Gen.vector 2 (Gen.int 20)))
    fun (a, k) =>
      let t := affOf a; let m := mkRat (k.getD 0 0) (k.getD 1 0)
      let s : Aff := ⟨t.a, t.b, m * t.a, m * t.b, t.e, t.f⟩
      s.det == 0 && s.inv?.isNone)
  fails := fails + (← check "det multiplicative" (Gen.pair genAff genAff)
    fun (a, b) => let t₁ := affOf a; let t₂ := affOf b; (t₁ ≫ t₂).det == t₁.det * t₂.det)
  fails := fails + (← check "translations compose by adding" (Gen.pair genPt genPt)
    fun (a, b) =>
      let u := ptOf a; let v := ptOf b
      Aff.translate u.x u.y ≫ Aff.translate v.x v.y == Aff.translate (u.x + v.x) (u.y + v.y))
  fails := fails + (← check "scalings compose by multiplying" (Gen.pair genPt genPt)
    fun (a, b) =>
      let u := ptOf a; let v := ptOf b
      Aff.scale u.x u.y ≫ Aff.scale v.x v.y == Aff.scale (u.x * v.x) (u.y * v.y))
  return fails

/-- Fixed examples for the helpers. -/
def examples : IO Nat := do
  let mut fails := 0
  let r := Aff.rotate (3 / 5) (4 / 5)
  fails := fails + (← expect "rotate (3/5, 4/5) maps (1, 0) to (3/5, 4/5)"
    (r.apply ⟨1, 0⟩ == ⟨3 / 5, 4 / 5⟩))
  fails := fails + (← expect "rotate (3/5, 4/5) maps (0, 1) to (-4/5, 3/5)"
    (r.apply ⟨0, 1⟩ == ⟨-4 / 5, 3 / 5⟩))
  fails := fails + (← expect "rotation by a Pythagorean angle has det 1" (r.det == 1))
  fails := fails + (← expect "inverse of a rotation is the opposite rotation"
    (r⁻¹ == Aff.rotate (3 / 5) (-4 / 5)))
  fails := fails + (← expect "quarter turn four times is the identity"
    (let q := Aff.rotate 0 1; q ≫ q ≫ q ≫ q == Aff.id))
  fails := fails + (← expect "translate (2, -3) moves (1, 1) to (3, -2)"
    ((Aff.translate 2 (-3)).apply ⟨1, 1⟩ == ⟨3, -2⟩))
  fails := fails + (← expect "scale then translate: (1, 1) ↦ (2, 3) ↦ (12, 13)"
    ((Aff.scale 2 3 ≫ Aff.translate 10 10).apply ⟨1, 1⟩ == ⟨12, 13⟩))
  fails := fails + (← expect "translate then scale: (1, 1) ↦ (11, 11) ↦ (22, 33)"
    ((Aff.translate 10 10 ≫ Aff.scale 2 3).apply ⟨1, 1⟩ == ⟨22, 33⟩))
  fails := fails + (← expect "inv? of a singular scaling is none" ((Aff.scale 0 1).inv?.isNone))
  fails := fails + (← expect "inv? of scale (2, 4) is scale (1/2, 1/4)"
    ((Aff.scale 2 4).inv? == some (Aff.scale (1 / 2) (1 / 4))))
  fails := fails + (← expect "inverse of a translation"
    ((Aff.translate 5 (-7))⁻¹ == Aff.translate (-5) 7))
  fails := fails + (← expect "a general map: [1 2 3 4 5 6] maps (1, 1) to (9, 12)"
    ((⟨1, 2, 3, 4, 5, 6⟩ : Aff).apply ⟨1, 1⟩ == ⟨9, 12⟩))
  fails := fails + (← expect "Pt.ofLen 12.5px 1/64px = (25/2, 1/64)"
    (Pt.ofLen 12.5 ⟨1⟩ == ⟨25 / 2, 1 / 64⟩))
  return fails

/-- The affine suite. -/
def suite : Suite where
  name := "core.affine"
  run := do
    return (← props) + (← examples)

end Tests.Core.Affine
