import LeanGtk.Graphics.Fast.PathIntRect
import Tests.Graphics.Flatten

/-! # Integer path conversion against the rational reference (Plan.md §4.2 G-5, §4.12 P-1, §9)

`ofPath_eq_fast` is `@[csimp]`, so a call of `DPath.ofPath` would compile to the fast version. The
reference here is a copy of its definition, tied to it by `rfl`, which keeps the `Rat` arithmetic.
-/

namespace Tests.Graphics.PathInt
open LeanGtk LeanGtk.Raster Tests.Kit
open Tests.Graphics.Flatten (genPath genAff pathOf affOf qAt)

private def refStep (lim : Int) (t : Aff) (st : PState) : PathCmd → PState
  | .moveTo p =>
    let q := t.apply p
    { start := q, cur := q, segs := st.segs.push (.moveTo (devPt lim q)) }
  | .lineTo p =>
    let q := t.apply p
    { st with cur := q, segs := st.segs.push (.lineTo (devPt lim q)) }
  | .quadTo c p =>
    let q := t.apply p
    let e := elevate st.cur (t.apply c) q
    { st with cur := q,
              segs := st.segs.push (.curveTo (devPt lim e.1) (devPt lim e.2) (devPt lim q)) }
  | .cubicTo c1 c2 p =>
    let q := t.apply p
    { st with cur := q,
              segs := st.segs.push (.curveTo (devPt lim (t.apply c1)) (devPt lim (t.apply c2))
                (devPt lim q)) }
  | .close => { st with cur := st.start, segs := st.segs.push .closePath }

private def refPath (lim : Int) (t : Aff) (p : Path) : DPath :=
  (p.cmds.foldl (refStep lim t) {}).segs

example : refStep = PState.step := by funext lim t st c; cases c <;> rfl
example : refPath = DPath.ofPath := by
  have h : refStep = PState.step := by funext lim t st c; cases c <;> rfl
  funext lim t p; rw [refPath, h]; rfl

private def agrees (t : Aff) (p : Path) (lim : Int := 1073741824) : Bool :=
  PathInt.ofPath lim t p == refPath lim t p

/-- With a leading move the path takes the integer route, without one the reference. -/
private def both (t : Aff) (p : Path) : Bool :=
  agrees t p && agrees t ⟨#[.moveTo ⟨-7 / 3, 5 / 64⟩] ++ p.cmds⟩ &&
    agrees t ⟨#[.moveTo ⟨3, -5⟩] ++ p.cmds⟩ 1000

/-- A TrueType-like outline: integer points, lines and quadratics. -/
private def glyphOf (xs : List Int) : Path :=
  let at' := fun i => if xs.getD (i + 1) 0 % 4 == 0 then (xs.getD i 0 : Rat) / 2 else xs.getD i 0
  ⟨#[.moveTo ⟨at' 0, at' 1⟩] ++ ((List.range (xs.length / 5)).map fun j =>
    let k := 5 * j
    if xs.getD k 0 % 7 == 0 then PathCmd.close
    else if xs.getD k 0 % 3 == 0 then .lineTo ⟨at' (k + 1), at' (k + 2)⟩
    else .quadTo ⟨at' (k + 1), at' (k + 2)⟩ ⟨at' (k + 3), at' (k + 4)⟩).toArray⟩

/-- A glyph placement: size and pen in 1/64 px, 1000 or 2048 units per em. -/
private def placeOf (xs : List Int) : Aff :=
  let em : Rat := if xs.getD 3 0 % 2 == 0 then 1000 else 2048
  let s := (xs.getD 0 0 : Rat) / 64 / em
  ⟨s, 0, 0, -s, (xs.getD 1 0 : Rat) / 64, (xs.getD 2 0 : Rat) / 64⟩

/-- Six wild entries: huge or tiny numerators over denominators up to `10¹²`. -/
private def wildAff (xs : List Int) : Aff :=
  let q := fun i => (xs.getD (2 * i) 0 : Rat) / ((xs.getD (2 * i + 1) 0).natAbs + 1 : Nat)
  ⟨q 0, q 1, q 2, q 3, q 4, q 5⟩

private def genWild (n : Nat) : Gen (List Int) := do
  let r ← Gen.frequency (Gen.pure 7) [(1, Gen.pure 7), (1, Gen.pure 2147483648),
    (1, Gen.pure 1000000000000), (1, Gen.pure 9223372036854775807)]
  Gen.vector n (Gen.int r)

/-- A path whose coordinates are quotients of wild integers. -/
private def wildPath (xs : List Int) : Path :=
  let q := fun i => (xs.getD (2 * i) 0 : Rat) / ((xs.getD (2 * i + 1) 0).natAbs + 1 : Nat)
  let pt := fun i => (⟨q (2 * i), q (2 * i + 1)⟩ : Pt)
  ⟨#[.moveTo (pt 0), .quadTo (pt 1) (pt 2), .cubicTo (pt 3) (pt 1) (pt 0), .lineTo (pt 2), .close,
    .quadTo (pt 3) (pt 3)]⟩

/-- `Path.ofRoundedRect`, copied for the same reason as `refPath`. -/
private def refRounded (r : Rect) (radius : Len) : Path :=
  Path.roundedRect (r.x0.units / 64 : Rat) (r.y0.units / 64 : Rat) ((r.x1 - r.x0).units / 64 : Rat)
    ((r.y1 - r.y0).units / 64 : Rat) (radius.units / 64 : Rat)

example : refRounded = Path.ofRoundedRect := rfl

private def refMul (m n : Aff) : Aff :=
  ⟨m.a * n.a + m.b * n.c, m.a * n.b + m.b * n.d, m.c * n.a + m.d * n.c, m.c * n.b + m.d * n.d,
    m.e * n.a + m.f * n.c + n.e, m.e * n.b + m.f * n.d + n.f⟩

example : refMul = Aff.mul := rfl

private def genRect : Gen (List Int) := do
  let r ← Gen.frequency (Gen.pure 640) [(2, Gen.pure 640), (1, Gen.pure 262144),
    (1, Gen.pure 9223372036854775807)]
  let k ← Gen.frequency (Gen.pure 1) [(1, Gen.pure 1), (1, Gen.pure 64), (1, Gen.pure 8)]
  return (← Gen.vector 5 (Gen.int r)).map (· * k)

/-- The path itself, then its device form. Radii of all signs, inverted and empty rectangles. -/
private def rounded (xs : List Int) : Bool :=
  let l := fun i => (⟨xs.getD i 0⟩ : Len)
  let r : Rect := ⟨l 0, l 1, l 2, l 3⟩
  [l 4, 0, ⟨xs.getD 4 0 % 65⟩].all fun radius =>
    PathInt.ofRoundedRect r radius == refRounded r radius && both Aff.id (refRounded r radius)

private def props : IO Nat := do
  let mut n ← check "random paths through random maps"
    (Gen.pair genPath genAff) (fun (p, a) => both (affOf a) (pathOf p))
  n := n + (← check "random paths through the identity" genPath (fun p => both Aff.id (pathOf p)))
  n := n + (← check "outlines under a text placement"
    (Gen.pair (Gen.vector 60 (Gen.int 2500)) (Gen.vector 4 (Gen.int 200000)))
    (fun (p, a) => both (placeOf a) (glyphOf p)))
  n := n + (← check "integer outlines under rotations and shears"
    (Gen.pair (Gen.vector 40 (Gen.int 2500)) genAff) (fun (p, a) => both (affOf a) (glyphOf p)))
  n := n + (← check "rounded rectangles in 1/64 px" genRect rounded)
  n := n + (← check "affine products, also with the identity" (Gen.pair (genWild 12) genAff)
    (fun (a, b) => PathInt.mulId (wildAff a) (affOf b) == refMul (wildAff a) (affOf b) &&
      PathInt.mulId (wildAff a) Aff.id == refMul (wildAff a) Aff.id))
  n := n + (← check "numerators and denominators beyond 64 bits"
    (Gen.pair (genWild 16) (genWild 12)) (fun (p, a) =>
      both (wildAff a) (wildPath p) && both Aff.id (wildPath p) &&
        both (wildAff a) (glyphOf (p.map (· % 4096)))))
  return n

/-- One coordinate on each side of the identity's limit, where the fast path hands over. -/
private def limits : Bool :=
  let row := PathInt.Row.make 1 0 0
  let l : Int := row.lim
  row.lim == PathInt.budget &&
    [l - 1, l, l + 1, -l, -l - 1].all fun k =>
      [1, 3, 1000003].all fun d => agrees Aff.id ((Path.empty.moveTo ⟨k / d, d / k⟩).quadTo
        ⟨1 / k, k⟩ ⟨k / 3, 1 / 3⟩) (2 ^ 70)

/-- Halves round upwards on both signs, as in the reference. -/
private def halves : Bool :=
  PathInt.ofPath 1000 Aff.id (Path.line ⟨1 / 512, -1 / 512⟩ ⟨3 / 512, -3 / 512⟩) ==
    #[.moveTo ⟨1, 0⟩, .lineTo ⟨2, -1⟩]

/-- Text placements and the identity must stay on the integer route. -/
private def inRange : Bool :=
  let t := placeOf [16 * 64 + 1, 3840 * 64 + 1, 2160 * 64 + 1, 1]
  let r := PathInt.Rows.make t
  decide (3 * 4096 ≤ r.x.lim) && decide (3 * 4096 ≤ r.y.lim)

/-- Degenerate maps and paths. -/
private def degenerate : Bool :=
  let p := ((Path.empty.moveTo ⟨1 / 3, 2⟩).quadTo ⟨5, 1 / 7⟩ ⟨2, 2⟩).close
  both (Aff.scale 0 0) p && both ⟨0, 1, 1, 0, 1 / 3, 1 / 7⟩ p && both Aff.id Path.empty &&
    both (Aff.translate (1 / 3) 5) ⟨#[.quadTo ⟨1, 1⟩ ⟨2, 0⟩, .close, .lineTo ⟨1, 1⟩]⟩ &&
    both (Aff.scale (1 / 3) (-5 / 7)) p

/-- Differential checks of the integer conversion. -/
def suite : Suite where
  name := "graphics.pathInt"
  run := do
    let mut n ← props
    n := n + (← expect "both sides of the 64-bit limit" limits)
    n := n + (← expect "halves round upwards" halves)
    n := n + (← expect "text at 4K stays within the limit" inRange)
    n := n + (← expect "degenerate maps, empty and unopened paths" degenerate)
    return n

end Tests.Graphics.PathInt
