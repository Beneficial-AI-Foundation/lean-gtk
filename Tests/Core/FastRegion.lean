import LeanGtk.Core.Fast.Region
import Tests.Core.Geometry

/-! # Banded region comparisons on signed coordinates (Plan.md §4.2 G-1, §8.4 P-2) -/

namespace Tests.Core.FastRegion
open LeanGtk Tests.Kit Geometry

private def agrees (a : LeanGtk.FastRegion Int) (r : IRegion) : Bool :=
  let decoded := a.toRegion
  a.isEmpty == r.isEmpty && regionGrid.all fun pt =>
    let p := ipt pt
    let expected := decide (r.contains p)
    a.contains p == expected && decide (decoded.contains p) == expected

private def comparePair (r s : IRegion) : Bool :=
  let a := FastRegion.ofRegion r
  let b := FastRegion.ofRegion s
  agrees a r && agrees (a ∪ b) (r ∪ s) && agrees (a ∩ b) (r ∩ s) &&
    agrees (a \ b) (r \ s) && agrees (a.translate ⟨-1,1⟩) (r.translate ⟨-1,1⟩)

private def touching : Bool :=
  let r : IRegion := ⟨[⟨0,-4,3,4⟩,⟨-6,-4,0,4⟩,⟨0,-4,3,4⟩,⟨-3,-4,2,4⟩]⟩
  let s : IRegion := ⟨[⟨-4,-2,-1,1⟩,⟨0,-2,1,1⟩]⟩
  let a := FastRegion.ofRegion r
  let b := FastRegion.ofRegion s
  comparePair r s && a.bands == [⟨⟨-4,4⟩,[⟨-6,3⟩]⟩] &&
    (a \ b).bands == [⟨⟨-4,-2⟩,[⟨-6,3⟩]⟩,
      ⟨⟨-2,1⟩,[⟨-6,-4⟩,⟨-1,0⟩,⟨1,3⟩]⟩,⟨⟨1,4⟩,[⟨-6,3⟩]⟩] &&
    (a \ a).isEmpty

private def degenerates : Bool :=
  let r : IRegion := ⟨[⟨-3,0,-3,2⟩,⟨5,6,5,6⟩,⟨3,2,-4,4⟩,⟨1,7,2,-7⟩]⟩
  let s : IRegion := ⟨[⟨1,2,3,4⟩,⟨-3,-7,3,-5⟩]⟩
  (FastRegion.ofRegion r).isEmpty && comparePair r s && comparePair s r &&
    comparePair .empty .empty

private def huge : Bool :=
  let m : Int := 2^100
  let r : Region := ⟨[lrect ((-m,-m),(0,m)),lrect ((0,-m),(m,m))]⟩
  let a := FastRegion.ofRegion r
  a.bands == [⟨⟨-m,m⟩,[⟨-m,m⟩]⟩] && a.contains (lpt (-m,-m)) &&
    !a.contains (lpt (0,m)) && !a.contains (lpt (m,0)) &&
    (a.translate (lpt (-m,-m))).contains (lpt (-1,-1))

/-- Check compiled sweeps, canonical horizontal runs, holes and unbounded signed keys. -/
def suite : Suite where
  name := "core.fastRegion"
  run := do
    let gen := Gen.listOf 5 (genRect 8)
    let mut fails ← check "banded operations match lists over the signed grid" (Gen.pair gen gen)
      fun (r,s) => comparePair ⟨r.map irect⟩ ⟨s.map irect⟩
    fails := fails + (← expect "touching runs, duplicates and two holes" touching)
    fails := fails + (← expect "zero width, inverted bounds, gaps and empty inputs" degenerates)
    fails := fails + (← expect "logical extremes use endpoint bands" huge)
    return fails

end Tests.Core.FastRegion
