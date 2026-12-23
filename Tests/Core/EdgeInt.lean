import LeanGtk.Core.Fast.EdgeInt
import LeanGtk.Layout.Snap
import Tests.Kit.Prop
import Tests.Kit.Suite

/-! # Integer edges against the rational reference (Plan.md §4.1 G-4, §4.2 G-3, §4.12 P-1, §9)

The equations are `@[csimp]`, so a call of `Scale.edge` here would compile to the fast version. The
references are copies of the definitions, tied to them by `rfl`, which keep the `Rat` arithmetic.
-/

namespace Tests.Core.EdgeInt
open LeanGtk Tests.Kit

private def refRound (q : Rat) : Int := (q + 1 / 2).floor
private def refOfRat (q : Rat) : Len := ⟨refRound (q * 64)⟩
private def refEdge (s : Scale) (x : Len) : Int := refRound ((x.units : Rat) / 64 * s.factor)

example : refRound = roundHalf := rfl
example : refOfRat = Len.ofRat := rfl
example : refEdge = Scale.edge := rfl

private def ratOf (n d : Int) : Rat := (n : Rat) / (d.natAbs + 1 : Nat)

private def rounds (q : Rat) : Bool :=
  EdgeInt.roundHalf q == refRound q && EdgeInt.ofRat q == refOfRat q

private def edges (f : Rat) (units : List Int) : Bool :=
  match Scale.ofRat? f with
  | none => true
  | some s => units.all fun u =>
      EdgeInt.edge s ⟨u⟩ == refEdge s ⟨u⟩ && s.edge ⟨u⟩ == refEdge s ⟨u⟩

/-- A factor beyond the small integers, by name so that the generated C builds it once. -/
@[noinline] private def huge : Int := 2 ^ 63 - 1

/-- Ranges from a few units to far beyond 64 bits, so both number representations are used. -/
private def genWild (n : Nat) : Gen (List Int) := do
  let r ← Gen.frequency (Gen.pure 9) [(2, Gen.pure 9), (2, Gen.pure 300000),
    (1, Gen.pure 2147483649), (1, Gen.pure 9223372036854775807)]
  let k ← Gen.frequency (Gen.pure 1) [(3, Gen.pure 1), (1, Gen.pure huge)]
  return (← Gen.vector n (Gen.int r)).map (· * k)

private def usual : List Rat := [1, 5/4, 3/2, 7/4, 2, 3, 4/3, 1/2, 1/1000, 1001/1000]

/-- Every unit of a few pixels on both sides of zero, with all the midpoints, at usual scales. -/
private def exhaustive : Bool :=
  usual.all fun f => edges f ((List.range 1025).map fun (i : Nat) => (i : Int) - 512)

/-- Halves go upwards on both signs. -/
private def halves : Bool :=
  EdgeInt.roundHalf (1 / 2) == 1 && EdgeInt.roundHalf (-1 / 2) == 0 &&
    EdgeInt.roundHalf (-3 / 2) == -1 && EdgeInt.ofRat (1 / 128) == ⟨1⟩ &&
    EdgeInt.ofRat (-1 / 128) == ⟨0⟩ && EdgeInt.edge .one ⟨32⟩ == 1 &&
    EdgeInt.edge .one ⟨-32⟩ == 0 && EdgeInt.edge .one ⟨-33⟩ == -1

/-- The four edges as layout uses them, at an accumulated origin. -/
private def rects (f : Rat) (xs : List Int) : Bool :=
  match Scale.ofRat? f with
  | none => true
  | some s =>
    let l := fun i => (⟨xs.getD i 0⟩ : Len)
    s.snapRectAt ⟨l 0, l 1⟩ ⟨l 2, l 3, l 4, l 5⟩ ==
      ⟨refEdge s (l 0 + l 2), refEdge s (l 1 + l 3), refEdge s (l 0 + l 4), refEdge s (l 1 + l 5)⟩

/-- Differential checks of the integer edges. -/
def suite : Suite where
  name := "core.edgeInt"
  run := do
    let mut n ← check "rounding of wild fractions" (Gen.pair (genWild 4) (genWild 4))
      (fun (a, b) => (a.zip b).all fun (x, y) => rounds (ratOf x y))
    n := n + (← check "edges at wild scales" (Gen.pair (genWild 2) (genWild 6))
      (fun (f, xs) => edges (ratOf (f.getD 0 1).natAbs (f.getD 1 0)) xs))
    n := n + (← check "snapped rectangles at usual scales" (genWild 6)
      (fun xs => usual.all (rects · xs)))
    n := n + (← expect "every unit near zero at usual scales" exhaustive)
    n := n + (← expect "halves round upwards" halves)
    return n

end Tests.Core.EdgeInt
