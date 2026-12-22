import LeanGtk.Core.Geom
import LeanGtk.Core.Region
import Tests.Kit.Suite
import Tests.Kit.Gen
import Tests.Kit.Prop

/-!
# Geometry suite (task 1.3; Plan.md §4.2 G-1)

Property tests of the rectangle and region algebra on random device rectangles (`IRect`),
logical rectangles (`Rect`) and regions, against a brute-force reference: membership is
recomputed from the corner numbers directly, and region laws are checked at every point of a
grid covering the generated coordinates. The theorems are in
`LeanGtk/Proofs/Correctness/Geometry.lean`; these tests exercise the compiled code.
-/

namespace Tests.Core.Geometry

open LeanGtk Tests.Kit

/-- Raw rectangle: `((x0, y0), (x1, y1))`. -/
abbrev RawRect := (Int × Int) × (Int × Int)

/-- Raw point. -/
abbrev RawPt := Int × Int

/-- The device rectangle of raw numbers. -/
def irect (r : RawRect) : IRect := ⟨r.1.1, r.1.2, r.2.1, r.2.2⟩

/-- The device point of raw numbers. -/
def ipt (p : RawPt) : IPoint := ⟨p.1, p.2⟩

/-- The logical rectangle of raw numbers, read as 1/64 px units. -/
def lrect (r : RawRect) : Rect := ⟨⟨r.1.1⟩, ⟨r.1.2⟩, ⟨r.2.1⟩, ⟨r.2.2⟩⟩

/-- The logical point of raw numbers (1/64 px units). -/
def lpt (p : RawPt) : Point := ⟨⟨p.1⟩, ⟨p.2⟩⟩

/-- Brute-force membership: half-open on raw numbers. -/
def bf (r : RawRect) (p : RawPt) : Bool :=
  decide (r.1.1 ≤ p.1) && decide (p.1 < r.2.1) && decide (r.1.2 ≤ p.2) && decide (p.2 < r.2.2)

/-- Brute-force membership in a list of raw rectangles. -/
def bfAny (rs : List RawRect) (p : RawPt) : Bool := rs.any (bf · p)

/-- Coordinates in `[-bound, bound]`. -/
def genPt (bound : Nat) : Gen RawPt := Gen.pair (Gen.int bound) (Gen.int bound)

/-- A raw rectangle with corners in `[-bound, bound]` (often inverted or empty). -/
def genRect (bound : Nat) : Gen RawRect := Gen.pair (genPt bound) (genPt bound)

/-- Every point of the grid `[-n, n]²`. -/
def grid (n : Nat) : List RawPt :=
  let xs : List Int := (List.range (2 * n + 1)).map fun (i : Nat) => (i : Int) - (n : Int)
  xs.flatMap fun x => xs.map fun y => (x, y)

/-- The grid used for region checks (covers coordinates in `[-9, 9]`). -/
def regionGrid : List RawPt := grid 9

/-- Decides `r.IsNormal`. -/
def isNormal (r : IRect) : Bool := !decide r.IsEmpty || r == GRect.empty

/-- Rectangle properties on device rectangles. -/
def rectProps : IO Nat := do
  let mut fails := 0
  fails := fails + (← check "rect ∩ membership = both" (Gen.pair (Gen.pair (genRect 50) (genRect 50)) (genPt 60))
    fun ((a, b), p) => decide ((irect a ∩ irect b).contains (ipt p)) == (bf a p && bf b p))
  fails := fails + (← check "rect ∩ commutative" (Gen.pair (genRect 50) (genRect 50))
    fun (a, b) => irect a ∩ irect b == irect b ∩ irect a)
  fails := fails + (← check "rect ∩ associative" (Gen.pair (genRect 50) (Gen.pair (genRect 50) (genRect 50)))
    fun (a, b, c) => irect a ∩ irect b ∩ irect c == irect a ∩ (irect b ∩ irect c))
  fails := fails + (← check "rect ∩ idempotent" (genRect 50)
    fun a => irect a ∩ irect a == (irect a).normalize &&
      (!isNormal (irect a) || irect a ∩ irect a == irect a))
  fails := fails + (← check "rect a, b ⊆ a ∪ b (points)" (Gen.pair (Gen.pair (genRect 50) (genRect 50)) (genPt 60))
    fun ((a, b), p) =>
      let h := irect a ∪ irect b
      (!bf a p || decide (h.contains (ipt p))) && (!bf b p || decide (h.contains (ipt p))))
  fails := fails + (← check "rect ∪ is the brute-force bounding box" (Gen.pair (genRect 20) (genRect 20))
    fun (a, b) =>
      -- the smallest box holding every grid point of a or b, recomputed point by point
      let pts := (grid 21).filter fun p => bf a p || bf b p
      let h := irect a ∪ irect b
      match pts with
      | [] => h == GRect.empty
      | _ =>
        let xs := pts.map (·.1); let ys := pts.map (·.2)
        h == ⟨xs.foldl min 100, ys.foldl min 100, xs.foldl max (-100) + 1, ys.foldl max (-100) + 1⟩)
  fails := fails + (← check "empty rectangles normalise to one form" (Gen.pair (genRect 50) (genRect 50))
    fun (a, b) =>
      (!decide (irect a).IsEmpty || !decide (irect b).IsEmpty ||
        ((irect a).normalize == GRect.empty && (irect b).normalize == GRect.empty)) &&
      isNormal (irect a ∩ irect b) && isNormal (irect a ∪ irect b) && isNormal (irect a).normalize)
  fails := fails + (← check "normalize keeps points" (Gen.pair (genRect 50) (genPt 60))
    fun (a, p) => decide ((irect a).normalize.contains (ipt p)) == bf a p)
  fails := fails + (← check "translate keeps membership" (Gen.pair (Gen.pair (genRect 50) (genPt 60)) (genPt 100))
    fun ((a, p), d) =>
      decide (((irect a).translate (ipt d)).contains (ipt p + ipt d)) == bf a p &&
      decide (((irect a).translate (ipt d)).contains (ipt p)) == bf a (p.1 - d.1, p.2 - d.2))
  fails := fails + (← check "non-negative insets stay inside" (Gen.pair (Gen.pair (genRect 50) (genPt 60))
      (Gen.pair (genPt 20) (genPt 20)))
    fun ((a, p), (t, b)) =>
      let i : IInsets := ⟨t.1.natAbs, t.2.natAbs, b.1.natAbs, b.2.natAbs⟩
      !decide (((irect a).inset i).contains (ipt p)) || bf a p)
  return fails

/-- Rectangle properties on logical (`Len`) rectangles. -/
def lenProps : IO Nat := do
  let mut fails := 0
  fails := fails + (← check "Len rect ∩ membership = both" (Gen.pair (Gen.pair (genRect 5000) (genRect 5000)) (genPt 6000))
    fun ((a, b), p) => decide ((lrect a ∩ lrect b).contains (lpt p)) == (bf a p && bf b p))
  fails := fails + (← check "Len rect ∩ commutative, associative" (Gen.pair (genRect 5000) (Gen.pair (genRect 5000) (genRect 5000)))
    fun (a, b, c) => lrect a ∩ lrect b == lrect b ∩ lrect a &&
      lrect a ∩ lrect b ∩ lrect c == lrect a ∩ (lrect b ∩ lrect c))
  fails := fails + (← check "Len rect ⊆ ∪" (Gen.pair (Gen.pair (genRect 5000) (genRect 5000)) (genPt 6000))
    fun ((a, b), p) => !bf a p || decide ((lrect a ∪ lrect b).contains (lpt p)))
  return fails

/-- Region properties: every grid point is checked against the brute-force reference. -/
def regionProps : IO Nat := do
  let mut fails := 0
  let genReg := Gen.listOf 5 (genRect 8)
  fails := fails + (← check "region ∪ membership (grid)" (Gen.pair genReg genReg)
    fun (r, s) =>
      let u := (⟨r.map irect⟩ : IRegion) ∪ ⟨s.map irect⟩
      regionGrid.all fun p => decide (u.contains (ipt p)) == (bfAny r p || bfAny s p))
  fails := fails + (← check "region ∩ membership (grid)" (Gen.pair genReg genReg)
    fun (r, s) =>
      let u := (⟨r.map irect⟩ : IRegion) ∩ ⟨s.map irect⟩
      regionGrid.all fun p => decide (u.contains (ipt p)) == (bfAny r p && bfAny s p))
  fails := fails + (← check "region \\ membership (grid)" (Gen.pair genReg genReg)
    fun (r, s) =>
      let u := (⟨r.map irect⟩ : IRegion) \ ⟨s.map irect⟩
      regionGrid.all fun p => decide (u.contains (ipt p)) == (bfAny r p && !bfAny s p))
  fails := fails + (← check "region \\ pieces are non-empty and disjoint from s" (Gen.pair genReg genReg)
    fun (r, s) =>
      let u := (⟨r.map irect⟩ : IRegion) \ ⟨s.map irect⟩
      u.rects.all (fun q => !decide q.IsEmpty) &&
        regionGrid.all fun p => !(u.rects.any fun q => decide (q.contains (ipt p))) || !bfAny s p)
  fails := fails + (← check "region bounds contain the region (grid)" genReg
    fun r =>
      let g : IRegion := ⟨r.map irect⟩
      regionGrid.all fun p => !bfAny r p || decide (g.bounds.contains (ipt p)))
  fails := fails + (← check "region isEmpty (grid)" genReg
    fun r =>
      let g : IRegion := ⟨r.map irect⟩
      !g.isEmpty || regionGrid.all fun p => !bfAny r p)
  return fails

/-- Fixed examples. -/
def examples : IO Nat := do
  let mut fails := 0
  let a : IRect := ⟨0, 0, 10, 10⟩
  let b : IRect := ⟨3, 3, 5, 12⟩
  fails := fails + (← expect "a ∩ b" (a ∩ b == ⟨3, 3, 5, 10⟩))
  fails := fails + (← expect "a ∪ b" (a ∪ b == ⟨0, 0, 10, 12⟩))
  fails := fails + (← expect "a minus b: 3 pieces" ((a.sub b).length == 3))
  fails := fails + (← expect "a minus centre: 4 pieces" ((a.sub ⟨2, 2, 4, 4⟩).length == 4))
  fails := fails + (← expect "a minus disjoint: itself" (a.sub ⟨20, 20, 30, 30⟩ == [a]))
  fails := fails + (← expect "a minus cover: nothing" (a.sub ⟨-1, -1, 11, 11⟩ == []))
  fails := fails + (← expect "disjoint ∩ is empty" (a ∩ ⟨10, 0, 20, 10⟩ == GRect.empty))
  fails := fails + (← expect "inverted normalises" ((⟨5, 5, 1, 9⟩ : IRect).normalize == GRect.empty))
  fails := fails + (← expect "half-open right edge" (!decide (a.contains ⟨10, 0⟩) && decide (a.contains ⟨9, 9⟩)))
  let c : Rect := ⟨0, 0, 10.5, 3⟩
  fails := fails + (← expect "Len ∩" (c ∩ ⟨1, 1, 20, 2⟩ == ⟨1, 1, 10.5, 2⟩))
  fails := fails + (← expect "Len contains 10.25" (decide (c.contains ⟨10.25, 1⟩)))
  fails := fails + (← expect "Len ofOriginSize" (GRect.ofOriginSize (⟨1, 2⟩ : Point) ⟨3, 4⟩ == ⟨1, 2, 4, 6⟩))
  fails := fails + (← expect "Len inset" (c.inset (GInsets.uniform 1) == ⟨1, 1, 9.5, 2⟩))
  let g : IRegion := GRegion.ofRect a \ GRegion.ofRect b
  fails := fails + (← expect "region diff has the hole" (!decide (g.contains ⟨4, 4⟩) && decide (g.contains ⟨4, 2⟩)))
  fails := fails + (← expect "region bounds" (g.bounds == a))
  return fails

/-- The geometry suite. -/
def suite : Suite where
  name := "core.geometry"
  run := do
    return (← rectProps) + (← lenProps) + (← regionProps) + (← examples)

end Tests.Core.Geometry
