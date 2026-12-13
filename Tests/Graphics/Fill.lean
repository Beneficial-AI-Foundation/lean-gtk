import LeanGtk.Graphics.Fill
import Tests.Kit.Suite
import Tests.Kit.Gen
import Tests.Kit.Prop

/-!
# Scanline filler tests (task 2.3; Plan.md §4.3 R-7, §4.1 S-6)

Seeded property tests of the filler `Raster.fill` (`Graphics/Fill.lean`) against the coverage
specification `Raster.Coverage.spec` on random polygons (random vertices in subpixel units,
both fill rules, random clips, 1–5 sample lines): every pixel of a grid larger than the clip
and the polygon must be exactly equal (`fill = spec` is also proved:
`LeanGtk.Proofs.fill_eq_coverage_spec`), the counted twin's mask must be the same and its
work within `h · (S · E + w + 1)` (`LeanGtk.Proofs.fill_work_bound`). Plus fixed examples:
a pixel-aligned rectangle, the empty polygon, a clip disjoint from the shape.
-/

namespace Tests.Graphics.Fill

open LeanGtk LeanGtk.Raster LeanGtk.Raster.Coverage Tests.Kit

/-- Vertices from a flat list of coordinates (pairs; a trailing odd entry is dropped). -/
def ptsOf : List Int → List FPt
  | x :: y :: rest => ⟨x, y⟩ :: ptsOf rest
  | _ => []

/-- A test case: polygon coordinates and parameters `[rule, cx0, cy0, cx1, cy1, vSamples]`. -/
abbrev Case := List Int × List Int

/-- Parameter `i` of a case (0 when missing). -/
def par (c : Case) (i : Nat) : Int := c.2.getD i 0

/-- The polygon of a case. -/
def edgesOf (c : Case) : Array Edge := polygonEdges (ptsOf c.1).toArray

/-- The fill rule of a case. -/
def ruleOf (c : Case) : FillRule := if par c 0 % 2 == 0 then .nonzero else .evenOdd

/-- The clip of a case. -/
def clipOf (c : Case) : IRect := ⟨par c 1, par c 2, par c 3, par c 4⟩

/-- The configuration of a case. -/
def cfgOf (c : Case) : Config := { vSamples := (par c 5).toNat }

/-- Random polygons of 3–8 vertices in `[-3, 9]` pixels (subpixel coordinates), random
clips in `[-4, 12]`, random rules and sample counts. -/
def genCase : Gen Case := do
  let n ← Gen.natRange 3 8
  let coords ← Gen.vector (2 * n) (Gen.intRange (-768) 2304)
  let rule ← Gen.intRange 0 1
  let cx0 ← Gen.intRange (-4) 6
  let cy0 ← Gen.intRange (-4) 6
  let cx1 ← Gen.intRange (-2) 12
  let cy1 ← Gen.intRange (-2) 12
  let vs ← Gen.intRange 1 5
  return (coords, [rule, cx0, cy0, cx1, cy1, vs])

/-- Every pixel of `[-6, 14)²` has the specified coverage. -/
def fillMatches (c : Case) : Bool :=
  let m := fill (edgesOf c) (ruleOf c) (clipOf c) (cfgOf c)
  (List.range 20).all fun j => (List.range 20).all fun i =>
    let x : Int := -6 + i
    let y : Int := -6 + j
    m.get x y == spec (edgesOf c) (ruleOf c) (clipOf c) (cfgOf c) x y

/-- The counted twin computes the same mask within the S-6 bound. -/
def workBounded (c : Case) : Bool :=
  let es := edgesOf c
  let r := fillCounted es (ruleOf c) (clipOf c) (cfgOf c)
  let m := fill es (ruleOf c) (clipOf c) (cfgOf c)
  r.1.data == m.data && r.1.w == m.w && r.1.h == m.h &&
    decide (r.2 ≤ m.h * ((cfgOf c).samples * es.size + m.w + 1))

/-- The property tests. -/
def props : IO Nat := do
  let mut fails := 0
  fails := fails + (← checkWith "fill equals the coverage specification" genCase (fun _ => [])
    fillMatches (trials := 60))
  fails := fails + (← checkWith "counted twin: same mask, work within h·(S·E + w + 1)" genCase
    (fun _ => []) workBounded (trials := 60))
  return fails

/-- Fixed examples. -/
def examples : IO Nat := do
  let mut fails := 0
  let big : IRect := ⟨-100, -100, 100, 100⟩
  let sq := rectEdges ⟨1, 1, 4, 3⟩ false
  let m := fill sq .nonzero big {}
  fails := fails + (← expect "rectangle: mask is the rectangle" (m.x0 == 1 && m.y0 == 1 &&
    m.w == 3 && m.h == 2))
  fails := fails + (← expect "rectangle: 255 everywhere inside" (m.data.toList.all (· == 255)))
  fails := fails + (← expect "rectangle: total" (m.total == 6 * 255))
  let e := fill #[] .nonzero big {}
  fails := fails + (← expect "empty polygon: empty mask" (e.w * e.h == 0 && e.get 0 0 == 0))
  let d := fill sq .evenOdd ⟨10, 10, 20, 20⟩ {}
  fails := fails + (← expect "disjoint clip: empty mask" (d.w * d.h == 0))
  let half := polygonEdges #[⟨0, 0⟩, ⟨128, 0⟩, ⟨128, 256⟩, ⟨0, 256⟩]
  fails := fails + (← expect "half pixel: 128" ((fill half .nonzero big {}).get 0 0 == 128))
  return fails

/-- The filler suite. -/
def suite : Suite where
  name := "graphics.fill"
  run := do
    return (← props) + (← examples)

end Tests.Graphics.Fill
