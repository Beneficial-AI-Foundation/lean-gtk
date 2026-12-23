import LeanGtk.Text.Font.Outline
import Tests.Kit.Suite
import Tests.Kit.Prop

/-! # Integer glyph contours against the rational reference (Plan.md §4.4 T-5, §4.12 P-1, §9)

`contourSegs_eq_fast` is `@[csimp]`, so a call of `contourSegs` would compile to the fast version.
The reference here is a copy of its definition, tied to it by `rfl`, which keeps the `Rat`
arithmetic.
-/

namespace Tests.Font.OutlineInt
open LeanGtk LeanGtk.Sfnt LeanGtk.Sfnt.Glyf Tests.Kit

private def refSegs (c : Contour) : Array PathCmd :=
  match c[0]? with
  | none => #[]
  | some p0 =>
    let start : Pt × Nat :=
      match c.findIdx? (·.onCurve) with
      | some i => ((c.getD i p0).toPt, i + 1)
      | none => (midPt p0.toPt (c.getD 1 p0).toPt, 1)
    let n := c.size
    let st := (List.range n).foldl (fun (acc : Array PathCmd × Option Pt) k =>
      let p := c.getD ((start.2 + k) % n) p0
      if p.onCurve && k + 1 == n && start.1 == p.toPt then acc
      else
        match p.onCurve, acc.2 with
        | true, none => (acc.1.push (.lineTo p.toPt), none)
        | true, some q => (acc.1.push (.quadTo q p.toPt), none)
        | false, none => (acc.1, some p.toPt)
        | false, some q =>
          let m := midPt q p.toPt
          (acc.1.push (.quadTo q m), some p.toPt)) (#[PathCmd.moveTo start.1], none)
    let segs := match st.2 with
      | some q => st.1.push (.quadTo q start.1)
      | none => st.1
    segs.push .close

example : refSegs = contourSegs := rfl

private def agrees (c : Contour) : Bool := OutlineInt.contourSegs c == refSegs c

/-- Lowest terms with denominator 1 or 2, checked on the stored fields. -/
private def reduced (q : Rat) : Bool :=
  (q.den == 1 || q.den == 2) && q.num.natAbs.gcd q.den == 1

/-- Three integers per point. The third decides whether the point is on the curve. -/
private def contourOf (xs : List Int) (on : Int → Bool) : Contour :=
  ((List.range (xs.length / 3)).map fun i =>
    (⟨xs.getD (3*i) 0, xs.getD (3*i+1) 0, on (xs.getD (3*i+2) 0)⟩ : Glyf.Point)).toArray

/-- Each list as a mixed contour, with controls only, without controls, and with one point on
the curve at the end. -/
private def every (xs : List Int) : Bool :=
  let off := contourOf xs fun _ => false
  agrees (contourOf xs (· % 2 == 0)) && agrees (contourOf xs (· % 5 == 0)) && agrees off &&
    agrees (contourOf xs fun _ => true) && agrees (off.push ⟨3, -4, true⟩)

private def genPoints (r : Nat) : Gen (List Int) := do
  let n ← Gen.frequency (Gen.pure 12) [(1, Gen.pure 1), (1, Gen.pure 2), (1, Gen.pure 3),
    (3, Gen.pure 12), (1, Gen.pure 40)]
  Gen.vector (3 * n) (Gen.int r)

/-- More than 64 bits. -/
@[noinline] private def huge : Nat := 2 ^ 80

private def props : IO Nat := do
  let mut n ← check "contours in font units" (genPoints 32768) every
  -- Few different values: repeated points and contours that end where they start.
  n := n + (← check "coincident points" (genPoints 2) every)
  n := n + (← check "coordinates beyond 64 bits" (genPoints huge) every)
  n := n + (← check "midpoints in lowest terms" (Gen.vector 4 (Gen.int huge)) fun xs =>
    let p : Glyf.Point := ⟨xs.getD 0 0, xs.getD 1 0, false⟩
    let q : Glyf.Point := ⟨xs.getD 2 0, xs.getD 3 0, false⟩
    let m := OutlineInt.mid p q
    m == midPt p.toPt q.toPt && reduced m.x && reduced m.y)
  return n

/-- All contours of up to four points on a grid of 2 × 1, both kinds of point. -/
private def exhaustive : Bool :=
  let pts : List Glyf.Point := [⟨0,0,true⟩, ⟨1,0,true⟩, ⟨0,0,false⟩, ⟨1,0,false⟩]
  let grow := fun (cs : List Contour) => cs.flatMap fun c => pts.map c.push
  let one := grow [#[]]
  let two := grow one
  let three := grow two
  (#[] :: one ++ two ++ three ++ grow three).all agrees

/-- Small integers of both signs, where parity and sign meet. -/
private def halves : Bool :=
  (List.range 41).all fun k =>
    let n : Int := (k : Int) - 20
    OutlineInt.half n == (n : Rat) / 2 && reduced (OutlineInt.half n)

/-- Differential checks of the integer contour walk. -/
def suite : Suite where
  name := "font.outlineInt"
  run := do
    let mut n ← props
    n := n + (← expect "every short contour on a small grid" exhaustive)
    n := n + (← expect "halves of both signs" halves)
    return n

end Tests.Font.OutlineInt
