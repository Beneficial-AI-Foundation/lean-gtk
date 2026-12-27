import LeanGtk.Graphics.Flatten
import Tests.Kit.Suite
import Tests.Kit.Gen
import Tests.Kit.Prop

/-!
# Path and flattening tests (task 2.1; Plan.md §4.2 G-5)

Seeded property tests of the flattener (`Graphics/Flatten.lean`, ported from safe-pdf) and the
path builders (`Graphics/Path.lean`), all exact (`Rat` and `Int`):

* every curve point at sampled parameters of each step lies within `3M/(4n²)` of its chord,
  and within `tol` when the chord cap is fine enough (G-5); the drawn polyline, through the
  rounded vertices, within `tol + ½`;
* the compiled vertices and edges (64-bit kernels and forward differences, swapped in by
  `@[csimp]`) equal an independent `Rat` computation (`roundHalf` of the exact curve point),
  also for coordinates beyond the 64-bit guard;
* chord counts are within their bounds and minimal; edge counts within `segCap · s + 1`;
* degree elevation of quadratics is exact; transforming then flattening equals flattening
  through the transform; the builders give closed subpaths.

The theorems are in `LeanGtk.Proofs.Correctness.Flatten`.
-/

local infixl:70 " ≫ " => LeanGtk.Aff.mul

namespace Tests.Graphics.Flatten

open LeanGtk LeanGtk.Raster Tests.Kit

/-- Absolute value of a rational. -/
def absQ (q : Rat) : Rat := if q < 0 then -q else q

/-- A device cubic from eight integers (missing entries read as `0`). -/
def cubicOf (xs : List Int) : FPt × FPt × FPt × FPt :=
  let g := fun i => xs.getD i 0
  (⟨g 0, g 1⟩, ⟨g 2, g 3⟩, ⟨g 4, g 5⟩, ⟨g 6, g 7⟩)

/-- Raw material for a cubic: eight coordinates at one of several scales (subpixel units). -/
def genCubic : Gen (List Int) := do
  let r ← Gen.frequency (Gen.pure 2000)
    [(1, Gen.pure 30), (2, Gen.pure 2000), (2, Gen.pure 20000)]
  Gen.vector 8 (Gen.int r)

/-- Raw material for the tolerance and the cap: `(tol, cap)`. Small caps hit the cap. -/
def genTolCap : Gen (Nat × Nat) := do
  let tol ← Gen.natRange 1 60
  let cap ← Gen.frequency (Gen.pure 512) [(3, Gen.pure 512), (1, Gen.natRange 0 12)]
  return (tol, cap)

/-- Parameters sampled in step `k` of `n`: both ends, a third and a half. -/
def samples (n k : Nat) : List Rat :=
  [(k : Rat) / n, ((k : Rat) + 1 / 3) / n, ((k : Rat) + 1 / 2) / n, ((k : Rat) + 1) / n]

/-- G-5 on one cubic: every sampled deviation is within `3M/(4n²)`; when the cap is fine
enough, that bound is `≤ tol`. -/
def errOk (raw : List Int) (tc : Nat × Nat) : Bool :=
  let (p0, p1, p2, p3) := cubicOf raw
  let cfg : Config := { tol := tc.1, curveSegCap := tc.2 }
  let M := flatness p0 p1 p2 p3
  let n := segCount cfg.segCap M cfg.tol
  let e : Rat := 3 * (M : Rat) / (4 * ((n : Rat) * n))
  let fine := decide (3 * M ≤ 4 * cfg.tol * (cfg.segCap * cfg.segCap))
  (!fine || decide (e ≤ (cfg.tol : Rat))) &&
    (List.range n).all fun k => (samples n k).all fun t =>
      decide (absQ (chordDev p0.x p1.x p2.x p3.x n k t) ≤ e) &&
        decide (absQ (chordDev p0.y p1.y p2.y p3.y n k t) ≤ e)

/-- The drawn polyline (rounded vertices) is within `3M/(4n²) + ½` of the curve at the sampled
parameters, per coordinate. -/
def polylineOk (raw : List Int) (tc : Nat × Nat) : Bool :=
  let (p0, p1, p2, p3) := cubicOf raw
  let cfg : Config := { tol := tc.1, curveSegCap := tc.2 }
  let M := flatness p0 p1 p2 p3
  let n := segCount cfg.segCap M cfg.tol
  let e : Rat := 3 * (M : Rat) / (4 * ((n : Rat) * n)) + 1 / 2
  (List.range n).all fun k =>
    let a := cubicVertex n k p0 p1 p2 p3
    let b := cubicVertex n (k + 1) p0 p1 p2 p3
    (samples n k).all fun t =>
      let s := (n : Rat) * t - k
      decide (absQ (bez p0.x p1.x p2.x p3.x t - lerp a.x b.x s) ≤ e) &&
        decide (absQ (bez p0.y p1.y p2.y p3.y t - lerp a.y b.y s) ≤ e)

/-- The vertices of the exact `Rat` reference: `roundHalf (B(k/n))`, `p3` at `k = n`. -/
def refVertex (n k : Nat) (p0 p1 p2 p3 : FPt) : FPt :=
  if k = n then p3 else
    ⟨roundHalf (bez p0.x p1.x p2.x p3.x ((k : Rat) / n)),
      roundHalf (bez p0.y p1.y p2.y p3.y ((k : Rat) / n))⟩

/-- The edges of the chords through the reference vertices. -/
def refEdges (n : Nat) (p0 p1 p2 p3 : FPt) : Array Edge :=
  ((List.range n).foldl (fun (acc : Array Edge × FPt) k =>
    let q := refVertex n (k + 1) p0 p1 p2 p3
    (pushLine acc.1 acc.2 q, q)) (#[], p0)).1

/-- Compiled vertices (`bezAt`, 64-bit under its guard) and compiled forward differences
(`cubicFD`, 64-bit under its guard) equal the `Rat` reference. -/
def fastOk (raw : List Int) (nn : Nat) : Bool :=
  let (p0, p1, p2, p3) := cubicOf raw
  let n := nn % 40 + 1
  (List.range (n + 1)).all (fun k => cubicVertex n k p0 p1 p2 p3 == refVertex n k p0 p1 p2 p3) &&
    cubicFD n p0 p1 p2 p3 #[] == refEdges n p0 p1 p2 p3

/-- Coordinates beyond the 64-bit guard (`|v| > 2³⁰`) or near it. -/
def genHuge : Gen (List Int) := do
  let r ← Gen.frequency (Gen.pure 1073741824)
    [(1, Gen.pure 1073741824), (1, Gen.pure 4294967296), (1, Gen.pure 1000000000000)]
  Gen.vector 8 (Gen.int r)

/-- `segCount`: within `1 … cap`, meets the bound or hits the cap, and is the least such. -/
def segCountOk (x : (Nat × Nat) × Nat) : Bool :=
  let ((cap0, m), tol) := x
  let cap := cap0 % 600 + 1
  let n := segCount cap m tol
  1 ≤ n && n ≤ cap && (3 * m ≤ 4 * tol * (n * n) || n == cap) &&
    (n == 1 || !(3 * m ≤ 4 * tol * ((n - 1) * (n - 1))))

/-- A rational from two integers: numerator `n`, denominator `|d| % 50 + 1`. -/
def mkQ (n d : Int) : Rat := (n : Rat) / ((d.natAbs % 50 + 1 : Nat) : Rat)

/-- The `i`-th rational of a list of numerator/denominator pairs. -/
def qAt (xs : List Int) (i : Nat) : Rat := mkQ (xs.getD (2 * i) 0) (xs.getD (2 * i + 1) 0)

/-- A rational point from a list (pair index `i`). -/
def ptAt (xs : List Int) (i : Nat) : Pt := ⟨qAt xs (2 * i), qAt xs (2 * i + 1)⟩

/-- A path of random commands from a list of integer seeds (each command reads 13 entries). -/
def pathOf (xs : List Int) : Path :=
  let cmdAt := fun (j : Nat) =>
    let w := xs.drop (13 * j)
    let pt := fun i => ptAt (w.drop 1) i
    match (w.getD 0 0).natAbs % 6 with
    | 0 => PathCmd.moveTo (pt 0)
    | 1 => .lineTo (pt 0)
    | 2 => .quadTo (pt 0) (pt 1)
    | 3 => .cubicTo (pt 0) (pt 1) (pt 2)
    | 4 => .cubicTo (pt 0) (pt 1) (pt 2)
    | _ => .close
  ⟨((List.range (xs.length / 13)).map cmdAt).toArray⟩

/-- Raw material for a path of up to 8 commands, coordinates up to 400 logical px. -/
def genPath : Gen (List Int) := do
  let k ← Gen.nat 8
  Gen.vector (13 * k) (Gen.int 20000)

/-- Raw material for an affine map (six numerator/denominator pairs). -/
def genAff : Gen (List Int) := Gen.vector 12 (Gen.int 8)

/-- An affine map from 12 integers. -/
def affOf (xs : List Int) : Aff := ⟨qAt xs 0, qAt xs 1, qAt xs 2, qAt xs 3, qAt xs 4, qAt xs 5⟩

/-- A clip window that sometimes excludes curves (hull test). -/
def clipOf (xs : List Int) : IRect :=
  let a := xs.getD 0 0 % 300
  let b := xs.getD 1 0 % 300
  ⟨a, b, a + 50 + (xs.getD 2 0).natAbs % 300, b + 50 + (xs.getD 3 0).natAbs % 300⟩

/-- Property checks. -/
def props : IO Nat := do
  let mut fails := 0
  fails := fails + (← check "G-5: curve within 3M/(4n²) of its chords, ≤ tol unless capped"
    (Gen.pair genCubic genTolCap) (fun (r, tc) => errOk r tc))
  fails := fails + (← check "drawn polyline within 3M/(4n²) + 1/2 of the curve"
    (Gen.pair genCubic genTolCap) (fun (r, tc) => polylineOk r tc))
  fails := fails + (← check "compiled vertices and forward differences equal the Rat reference"
    (Gen.pair genCubic (Gen.nat 200)) (fun (r, n) => fastOk r n))
  fails := fails + (← check "… also beyond the 64-bit guard"
    (Gen.pair genHuge (Gen.nat 200)) (fun (r, n) => fastOk r n) (trials := 40))
  fails := fails + (← check "segCount within 1 … cap, meets the bound or the cap, least"
    (Gen.pair (Gen.pair (Gen.nat 10000) (Gen.nat 10000000)) (Gen.nat 100)) segCountOk
    (trials := 300))
  fails := fails + (← check "edge count ≤ segCap · #commands + 1"
    (Gen.pair (Gen.pair genPath genAff) (Gen.pair (Gen.nat 20) (Gen.vector 4 (Gen.int 400))))
    (fun ((p, a), (cap, c)) =>
      let cfg : Config := { curveSegCap := cap, tol := 4 }
      let path := pathOf p
      decide ((flattenPath cfg (clipOf c) (affOf a) path).size ≤
        cfg.segCap * path.cmds.size + 1)))
  fails := fails + (← check "flatten through t = flatten of the transformed path"
    (Gen.pair (Gen.pair genPath genAff) (Gen.vector 4 (Gen.int 400)))
    (fun ((p, a), c) =>
      let path := pathOf p
      let t := affOf a
      flattenPath {} (clipOf c) t path == flattenPath {} (clipOf c) Aff.id (path.transform t))
    (trials := 50))
  fails := fails + (← check "quadratic = its degree-elevated cubic at sampled parameters"
    (Gen.vector 8 (Gen.int 1000))
    (fun xs =>
      let p0 := qAt xs 0; let c := qAt xs 1; let p2 := qAt xs 2; let t := qAt xs 3
      [t, 0, 1, 1 / 2, 1 / 3].all fun t =>
        bez p0 (elevate1 p0 c) (elevate1 p2 c) p2 t == quadBez p0 c p2 t))
  fails := fails + (← check "toSub = roundHalf (q · 256), fast and slow ranges"
    (Gen.pair (Gen.int 1000000000000) (Gen.nat 5000000000))
    (fun (n, d) =>
      let q : Rat := (n : Rat) / ((d + 1 : Nat) : Rat)
      toSub q == roundHalf (q * 256)))
  return fails

/-- Exactly one `moveTo`, first, and a final `close`. -/
def closedSubpath (p : Path) : Bool :=
  match p.cmds.toList with
  | .moveTo _ :: rest =>
    rest.getLast? == some .close &&
      rest.all fun c => match c with | .moveTo _ => false | _ => true
  | _ => false

/-- The end point of the last drawing command before the final `close` is the start. -/
def endsAtStart (p : Path) : Bool :=
  match p.cmds.toList with
  | .moveTo s :: rest =>
    match (rest.dropLast).getLast? with
    | some c => c.endPt? == some s
    | none => false
  | _ => false

/-- Fixed examples (several from safe-pdf's `#guard`s). -/
def examples : IO Nat := do
  let mut fails := 0
  let win : IRect := ⟨0, 0, 20, 20⟩
  fails := fails + (← expect "B(1/2) of (0, 0, 256, 256) is 128"
    (bezNum 2 1 0 0 256 256 == 1024 &&
      (bezAt 2 1 ⟨0, 0⟩ ⟨0, 0⟩ ⟨256, 256⟩ ⟨256, 256⟩).x == 128))
  fails := fails + (← expect "segCount examples"
    (segCount 512 0 51 == 1 && segCount 512 1000000 51 ≤ 512 && segCount 0 5 1 == 1))
  fails := fails + (← expect "a 16-chord cap gives at most 17 edges per cubic"
    (let p : DPath :=
       #[.moveTo ⟨0, 0⟩, .curveTo ⟨0, 100000⟩ ⟨100000, 100000⟩ ⟨100000, 0⟩]
     (flatten { curveSegCap := 16 } win p).size ≤ 17 && (flatten {} win p).size > 17))
  fails := fails + (← expect "rect (1, 2, 3, 4) flattens to its two vertical edges"
    (flattenPath {} win Aff.id (Path.rect 1 2 3 4) ==
      #[⟨1024, 512, 1024, 1536, 1⟩, ⟨256, 512, 256, 1536, -1⟩]))
  fails := fails + (← expect "scale 2 doubles the rect's edges"
    (flattenPath {} win (Aff.scale 2 2) (Path.rect 1 2 3 4) ==
      #[⟨2048, 1024, 2048, 3072, 1⟩, ⟨512, 1024, 512, 3072, -1⟩]))
  fails := fails + (← expect "builders give one closed subpath each"
    ([Path.rect 0 0 10 5, Path.roundedRect 0 0 10 5 2, Path.roundedRect 1 1 4 4 9,
      Path.ellipse 5 5 3 2, Path.circle 0 0 1, Path.ofRect ⟨0, 0, 64, 32⟩,
      Path.ofRoundedRect ⟨0, 0, 64, 32⟩ 8].all closedSubpath))
  fails := fails + (← expect "rounded rectangles and ellipses end at their start"
    ([Path.roundedRect 0 0 10 5 2, Path.roundedRect 1 1 4 4 9, Path.roundedRect 0 0 3 3 0,
      Path.ellipse 5 5 3 2, Path.circle 0 0 1].all endsAtStart))
  fails := fails + (← expect "line is an open subpath p → q"
    ((Path.line ⟨0, 0⟩ ⟨3, 4⟩).cmds == #[.moveTo ⟨0, 0⟩, .lineTo ⟨3, 4⟩]))
  fails := fails + (← expect "roundedRect clamps the radius to half the shorter side"
    (Path.clampRadius 10 4 9 == 2 && Path.clampRadius 10 4 (-1) == 0 &&
      Path.clampRadius (-3) 4 1 == 0))
  -- The quarter-arc midpoint of a circle of radius 1000 lies within 0.03% of the radius.
  fails := fails + (← expect "circle midpoints within 0.03% of the radius"
    (let r : Rat := 1000
     let x := bez r r (Path.kappa * r) 0 (1 / 2)
     let y := bez 0 (Path.kappa * r) r r (1 / 2)
     let d := x * x + y * y
     decide (d ≤ r * r * (10006 / 10000)) && decide (r * r * (9994 / 10000) ≤ d)))
  fails := fails + (← expect "a circle flattens to closed edges with winding sum 0"
    (let es := flattenPath {} ⟨0, 0, 100, 100⟩ Aff.id (Path.circle 50 50 40)
     es.size > 8 && es.foldl (fun s e => s + e.wind * (e.y1 - e.y0)) 0 == 0))
  fails := fails + (← expect "transform composition and identity"
    (let p := Path.ellipse 1 2 3 4
     (p.transform (Aff.scale 2 3)).transform (Aff.translate 1 1) ==
        p.transform (Aff.scale 2 3 ≫ Aff.translate 1 1) && p.transform Aff.id == p))
  fails := fails + (← expect "a quadratic path flattens like its elevated cubic"
    (let q := ((Path.empty.moveTo ⟨0, 0⟩).quadTo ⟨10, 20⟩ ⟨20, 0⟩).close
     let c :=
       ((Path.empty.moveTo ⟨0, 0⟩).cubicTo ⟨20 / 3, 40 / 3⟩ ⟨40 / 3, 40 / 3⟩ ⟨20, 0⟩).close
     flattenPath {} ⟨0, 0, 30, 30⟩ Aff.id q == flattenPath {} ⟨0, 0, 30, 30⟩ Aff.id c))
  return fails

/-- The flattening suite. -/
def suite : Suite where
  name := "graphics.flatten"
  run := do
    return (← props) + (← examples)

end Tests.Graphics.Flatten
