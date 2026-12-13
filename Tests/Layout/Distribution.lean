import LeanGtk.Layout.Distribute
import Tests.Kit.Prop
import Tests.Kit.Suite

/-! # Stack main-axis distribution (Plan.md §4.5 L-4) -/

namespace Tests.Layout.Distribution

open LeanGtk LeanGtk.Distribute Tests.Kit

private def proposalSizes : Bool :=
  let xs : Array Intrinsics := #[
    {minimum := ⟨1,2⟩, natural := ⟨5,4⟩, priority := -1},
    {minimum := ⟨1,3⟩, natural := ⟨6,7⟩, priority := 1},
    {minimum := ⟨1,1⟩, natural := ⟨2,8⟩, priority := 1}]
  sizes xs (·.w) 9 1 == #[1,5,1] &&
    sizes xs (·.h) 13 1 == #[2,7,2] &&
    sizes xs (·.w) 40 1 == #[5,6,2] &&
    sizes xs (·.h) 2 1 == #[2,3,1]

private def prop (values : Nat × Nat × Nat × Nat) : Bool :=
  let (a,g,x,y) := values
  let xs : List Demand := [⟨⟨3⟩,⟨17⟩,x,-1⟩, ⟨⟨5⟩,⟨11⟩,y,1⟩, ⟨⟨7⟩,⟨19⟩,0,0⟩]
  let gs := allocate xs ⟨a⟩ ⟨g⟩
  let target := if x + y == 0 then min a (47 + 2*g) else a
  gs.map Grant.item == xs.zipIdx &&
    (gs.map Grant.units).sum + 2*g == max (15 + 2*g) target

/-- Priority pressure, rigid overflow, source order and weighted subpixel shares. -/
def suite : Suite where
  name := "layout.distribution"
  run := do
    let mut fails := 0
    fails := fails + (← expect "intrinsics, both axes, stable priorities, overflow" proposalSizes)
    let child : Demand := {flex := 1}
    fails := fails + (← expect "carry remainder through equal and weighted shares"
      ((allocate [child,child,child] ⟨10⟩ 0).map Grant.units == [3,3,4] &&
       (allocate [child,{child with flex := 3},child] ⟨11⟩ 0).map Grant.units == [2,6,3]))
    fails := fails + (← expect "empty and invalid extents"
      (allocate [] 10 4 == [] &&
       (allocate [⟨-1,-2,0,0⟩,⟨3,1,0,0⟩] (-1) (-1)).map Grant.size == [0,3]))
    fails := fails + (← checkWith "sizes and gaps sum to independent target"
      (do return (← Gen.natRange 0 200, ← Gen.natRange 0 16,
        ← Gen.natRange 0 8, ← Gen.natRange 0 8))
      (fun _ => []) prop 1024)
    return fails

end Tests.Layout.Distribution
