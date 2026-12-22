import LeanGtk.Graphics.StrokeLemmas
import Tests.Kit.Suite
import Tests.Kit.Gen
import Tests.Kit.Prop

/-!
# Stroker tests (task 2.4; Plan.md §4.1 S-6, S-7)

Fixed examples and seeded property tests of the stroker (`Graphics/Stroke.lean`, ported from
safe-pdf), all exact (`Rat` and `Int`). Painted points are read from the edges by their
non-zero winding number (`windAt`), so the tests do not depend on the filler:

* lines and rectangles: the bounding box of the edges is the path's outset by `width/2` (butt
  caps), extended by `width/2` along the line (square caps); mitre, bevel and round joins
  differ at a rectangle's corner; a stroked rectangle leaves its inside unpainted;
* dash patterns give the expected number of pieces (odd arrays doubled, offsets, zero-length
  dashes as dots), and patterns that are negative, all zero or too fine are stroked solid;
* degenerate inputs (zero-length segments, zero width, a singular map, huge dash arrays) are
  total and bounded;
* properties on random paths and styles: the size bound (S-7), the counted twin equals the
  stroker and stays within its step bound (S-6), every edge is well formed and every emitted
  polygon is closed (the signed vertical extents of its edges sum to zero).

The theorems are in `LeanGtk.Proofs.Stability.Stroke`.
-/

namespace Tests.Graphics.Stroke

open LeanGtk LeanGtk.Raster LeanGtk.Raster.Stroke Tests.Kit

/-- The bounding box `(xmin, ymin, xmax, ymax)` of a set of edges (subpixel units); `none` when
there are no edges. -/
def bbox (es : Array Edge) : Option (Int × Int × Int × Int) :=
  es.foldl (fun acc e =>
    let x0 := min e.x0 e.x1
    let x1 := max e.x0 e.x1
    match acc with
    | none => some (x0, e.y0, x1, e.y1)
    | some (a, b, c, d) => some (min a x0, min b e.y0, max c x1, max d e.y1)) none

/-- The winding number of the edges at the point `(px + ½, py + ½)` (subpixel units; the half
offset avoids vertices): the sum of the windings of the edges crossing the horizontal ray to
the right. -/
def windAt (es : Array Edge) (px py : Int) : Int :=
  es.foldl (fun w e =>
    -- the ray at y = py + ½ crosses the edge iff y0 ≤ py < y1
    if e.y0 ≤ py ∧ py < e.y1 then
      -- the crossing is right of px + ½ iff 2·x(y) > 2·px + 1, with
      -- x(y) = x0 + (x1 − x0)·(y − y0)/(y1 − y0) at y = py + ½
      let num := 2 * e.x0 * (e.y1 - e.y0) + (e.x1 - e.x0) * (2 * (py - e.y0) + 1)
      if num > (2 * px + 1) * (e.y1 - e.y0) then w + e.wind else w
    else w) 0

/-- The non-zero rule paints `(px + ½, py + ½)`. -/
def painted (es : Array Edge) (px py : Int) : Bool := windAt es px py != 0

/-- The number of painted runs along the row `y` for `x` from `x0` in steps of `dx`. -/
def runs (es : Array Edge) (y x0 dx : Int) (n : Nat) : Nat :=
  ((List.range n).foldl (fun (acc : Nat × Bool) (i : Nat) =>
    let p := painted es (x0 + dx * (i : Int)) y
    (if p && !acc.2 then acc.1 + 1 else acc.1, p)) (0, false)).1

/-- Stroke with the default configuration and the identity map (user units = device pixels). -/
def stroke (style : StrokeStyle) (p : Path) : Array Edge := strokePath {} Aff.id style p

/-- The horizontal line from `(0, 0)` to `(10, 0)` (pixels). -/
def hline : Path := Path.line ⟨0, 0⟩ ⟨10, 0⟩

/-- `a` and `b` are within `d` of each other. -/
def near (a b d : Int) : Bool := (a - b).natAbs ≤ d.natAbs

/-- Fixed examples. -/
def examples : IO Nat := do
  let mut fails := 0
  -- Lines and caps.
  fails := fails + (← expect "butt line of width 2 is the rectangle [0, 10] × [−1, 1]"
    (bbox (stroke { width := 2 } hline) == some (0, -256, 2560, 256)))
  fails := fails + (← expect "square caps extend the line by width/2 at both ends"
    (bbox (stroke { width := 2, cap := .square } hline) == some (-256, -256, 2816, 256)))
  fails := fails + (← expect "round caps: bbox within 2 subpixels of the square-cap box"
    (match bbox (stroke { width := 2, cap := .round } hline) with
     | some (a, b, c, d) => near a (-256) 2 && near b (-256) 2 && near c 2816 2 && near d 256 2
     | none => false))
  fails := fails + (← expect "round cap paints the half disc, not the square's corner"
    (let es := stroke { width := 2, cap := .round } hline
     painted es (-200) 0 && !painted es (-200) 200 && painted es (-150) 150 &&
       !painted es (-260) 0))
  fails := fails + (← expect "butt cap paints nothing before the start"
    (let es := stroke { width := 2 } hline
     painted es 10 0 && !painted es (-10) 0 && painted es 1280 250 && !painted es 1280 260))
  fails := fails + (← expect "a vertical line: width 4 outsets x by 2 px"
    (bbox (stroke { width := 4 } (Path.line ⟨5, 1⟩ ⟨5, 9⟩)) ==
      some (768, 256, 1792, 2304)))
  fails := fails + (← expect "a scaled map scales the pen: width 2 under ×3 is 6 px wide"
    (bbox (strokePath {} (Aff.scale 3 3) { width := 2 } hline) ==
      some (0, -768, 7680, 768)))
  fails := fails + (← expect "a non-uniform map gives an elliptic pen (x × 3: same thickness)"
    (bbox (strokePath {} (Aff.scale 3 1) { width := 2 } hline) ==
      some (0, -256, 7680, 256)))
  -- Rectangles and joins.
  let r := Path.rect 1 2 3 4
  fails := fails + (← expect "stroked rect (1, 2, 3, 4), width 2, mitre: bbox outset by 1 px"
    (bbox (stroke { width := 2 } r) == some (0, 256, 1280, 1792)))
  fails := fails + (← expect "the inside of a stroked rect stays unpainted, the frame is painted"
    (let es := stroke { width := 2 } r
     !painted es 640 1024 && painted es 100 1024 && painted es 640 300 &&
       painted es 1200 1024 && painted es 640 1700 && !painted es 1300 1024))
  fails := fails + (← expect "mitre joins fill the outer corner"
    (painted (stroke { width := 2 } r) 10 266))
  fails := fails + (← expect "bevel joins cut the outer corner"
    (let es := stroke { width := 2, join := .bevel } r
     !painted es 10 266 && painted es 150 400 && !painted es 100 400))
  fails := fails + (← expect "round joins round the outer corner"
    (let es := stroke { width := 2, join := .round } r
     !painted es 10 266 && painted es 100 400 && painted es 120 380))
  fails := fails + (← expect "a mitre limit of 1 turns right-angle mitres into bevels"
    (!painted (stroke { width := 2, miterLimit := 1 } r) 10 266))
  fails := fails + (← expect "a sharp angle exceeds the default mitre limit (bevel)"
    (let p := ((Path.empty.moveTo ⟨0, 0⟩).lineTo ⟨20, 1⟩).lineTo ⟨0, 2⟩
     match bbox (stroke { width := 2 } p), bbox (stroke { width := 2, miterLimit := 100 } p) with
     | some (_, _, x1, _), some (_, _, x2, _) => x1 < 20 * 256 + 512 && x2 > 20 * 256 + 2560
     | _, _ => false))
  fails := fails + (← expect "a circle stroke is a ring"
    (let es := stroke { width := 2 } (Path.circle 10 10 5)
     !painted es 2560 2560 && painted es 3840 2560 && !painted es 4200 2560))
  -- Dashes.
  fails := fails + (← expect "dash [2 2] on a 10 px line: 3 pieces"
    (runs (stroke { width := 2, dash := #[2, 2] } hline) 0 (-128) 32 100 == 3))
  fails := fails + (← expect "odd dash [1] = [1 1]: 5 pieces"
    (runs (stroke { width := 2, dash := #[1] } hline) 0 (-128) 32 100 == 5))
  fails := fails + (← expect "offset 1 on [2 2]: pieces [0,1], [3,5], [7,9]"
    (let es := stroke { width := 2, dash := #[2, 2], dashOffset := 1 } hline
     runs es 0 (-128) 32 100 == 3 && painted es 128 0 && !painted es 384 0 &&
       painted es 1024 0 && !painted es 2400 0))
  fails := fails + (← expect "negative offset wraps around the period"
    (stroke { width := 2, dash := #[2, 2], dashOffset := -3 } hline ==
      stroke { width := 2, dash := #[2, 2], dashOffset := 1 } hline))
  fails := fails + (← expect "dash [3 1 1 1] on 10 px: pieces [0,3], [4,5], [6,9]"
    (let es := stroke { width := 2, dash := #[3, 1, 1, 1] } hline
     runs es 0 (-128) 32 100 == 3 && painted es 1152 0 && !painted es 1408 0 &&
       painted es 2048 0 && !painted es 2400 0))
  fails := fails + (← expect "zero-length dashes with round caps are dots; with butt nothing"
    (let d := stroke { width := 2, cap := .round, dash := #[0, 4] } hline
     runs d 0 (-512) 32 120 == 3 && painted d 0 0 && painted d 1024 0 && !painted d 512 0 &&
       stroke { width := 2, dash := #[0, 4] } hline == #[]))
  fails := fails + (← expect "dashes follow corners: a dashed rect has pieces on every side"
    (let es := stroke { width := 1, dash := #[1, 1] } (Path.rect 0 0 8 8)
     runs es 0 (-128) 32 80 ≥ 3 && runs es 2048 (-128) 32 80 ≥ 3))
  fails := fails + (← expect "negative entries and all-zero patterns are solid"
    (stroke { width := 2, dash := #[2, -1] } hline == stroke { width := 2 } hline &&
      stroke { width := 2, dash := #[0, 0] } hline == stroke { width := 2 } hline))
  fails := fails + (← expect "a pattern too fine for maxDashSteps is stroked solid"
    (stroke { width := 2, dash := #[1 / 100000] } (Path.line ⟨0, 0⟩ ⟨100, 0⟩) ==
      stroke { width := 2 } (Path.line ⟨0, 0⟩ ⟨100, 0⟩)))
  fails := fails + (← expect "a huge dash array (20 000 entries) is total and bounded"
    (let arr := (Array.range 20000).map fun i => ((i % 3 : Nat) : Rat) / 7
     let es := stroke { width := 2, dash := arr } (Path.line ⟨0, 0⟩ ⟨100, 0⟩)
     es.size ≤ 3 * ({} : Config).polyCap * (2 * 512 + 100000 + 3)))
  -- Degenerate inputs.
  fails := fails + (← expect "a zero-length segment with round caps is a disc"
    (let es := stroke { width := 4, cap := .round } (Path.line ⟨5, 5⟩ ⟨5, 5⟩)
     painted es 1280 1280 && painted es 1280 1700 && !painted es 1280 1800))
  fails := fails + (← expect "a zero-length segment with butt or square caps paints nothing"
    (stroke { width := 4 } (Path.line ⟨5, 5⟩ ⟨5, 5⟩) == #[] &&
      stroke { width := 4, cap := .square } (Path.line ⟨5, 5⟩ ⟨5, 5⟩) == #[]))
  fails := fails + (← expect "a lone moveTo paints nothing"
    (stroke { width := 4, cap := .round } (Path.empty.moveTo ⟨5, 5⟩) == #[]))
  fails := fails + (← expect "zero width is a one-pixel hairline"
    (bbox (stroke { width := 0 } hline) == some (0, -128, 2560, 128)))
  fails := fails + (← expect "a negative width acts as its absolute value"
    (stroke { width := -2 } hline == stroke { width := 2 } hline))
  fails := fails + (← expect "a singular map gives a (solid) hairline"
    (bbox (strokePath {} (Aff.scale 1 0) { width := 2, dash := #[1, 1] } hline) ==
      some (0, -128, 2560, 128)))
  fails := fails + (← expect "the zero map collapses to a hairline dot or nothing"
    ((strokePath {} (Aff.scale 0 0) { width := 2 } hline).size ≤ 3 * ({} : Config).polyCap))
  fails := fails + (← expect "repeated points are dropped"
    (stroke { width := 2 } (((Path.empty.moveTo ⟨0, 0⟩).lineTo ⟨0, 0⟩).lineTo ⟨10, 0⟩) ==
      stroke { width := 2 } hline))
  fails := fails + (← expect "the empty path strokes to nothing"
    (stroke {} Path.empty == #[]))
  return fails

/-- A path from raw integers, in groups of 7: a kind (`moveTo`, `lineTo`, `cubicTo`, `close`,
a zero-length `lineTo`) and three points (quarter pixels). -/
def pathOf (xs : List Int) : Path :=
  let rec go : Nat → List Int → Path → Path
    | 0, _, p => p
    | fuel + 1, k :: a :: b :: c :: d :: e :: f :: rest, p =>
      let pt := fun (x y : Int) => (⟨(x : Rat) / 4, (y : Rat) / 4⟩ : Pt)
      let p := match k.natAbs % 5 with
        | 0 => p.moveTo (pt a b)
        | 1 => p.lineTo (pt a b)
        | 2 => p.cubicTo (pt a b) (pt c d) (pt e f)
        | 3 => p.close
        | _ => match p.cmds.back? >>= PathCmd.endPt? with
          | some q => p.lineTo q
          | none => p.lineTo (pt a b)
      go fuel rest p
    | _, _, p => p
  go xs.length xs Path.empty

/-- A style from raw integers: width (quarter pixels, may be 0 or negative), cap, join, mitre
limit, dash entries (thirds of a unit, may be zero, rarely negative) and offset. -/
def styleOf (xs : List Int) : StrokeStyle :=
  let g := fun i => xs.getD i 0
  let caps := #[LineCap.butt, .round, .square]
  let joins := #[LineJoin.miter, .round, .bevel]
  { width := (g 0 : Rat) / 4
    cap := caps[(g 1).natAbs % 3]?.getD .butt
    join := joins[(g 2).natAbs % 3]?.getD .miter
    miterLimit := (g 3 : Rat) / 2
    -- entries are non-negative unless `g 4 < -8` (a negative entry means solid)
    dash := ((xs.drop 5).take ((g 4).natAbs % 4)).toArray.map fun (x : Int) =>
      if g 4 < -8 then (x : Rat) / 3 else (x.natAbs : Rat) / 3
    dashOffset := (g 9 : Rat) / 5 }

/-- The map from a raw integer: identity, a scale, a rotation (3-4-5), a shear or a singular
map. -/
def mapOf (k : Int) : Aff :=
  match k.natAbs % 5 with
  | 0 => Aff.id
  | 1 => Aff.scale 2 (1 / 2)
  | 2 => Aff.rotate (3 / 5) (4 / 5)
  | 3 => ⟨1, 0, 1, 1, 3, -2⟩
  | _ => Aff.scale 1 0

/-- Raw material: a path, a style and a map. -/
def genCase : Gen (List Int × List Int) := do
  let n ← Gen.natRange 1 6
  let path ← Gen.vector (7 * n) (Gen.int 60)
  let style ← Gen.vector 11 (Gen.int 12)
  return (path, style)

/-- The configuration used by the properties (small caps keep them fast and make the caps
matter). -/
def propCfg : Config := { curveSegCap := 24, arcSegCap := 6, maxDashSteps := 400 }

/-- S-7 on one case: the edge count is within the bound. -/
def sizeOk (c : List Int × List Int) : Bool :=
  let p := pathOf c.1
  let cfg := propCfg
  (strokePath cfg (mapOf (c.2.getD 10 0)) (styleOf c.2) p).size ≤
    3 * cfg.polyCap * (max 2 cfg.segCap * p.cmds.size + cfg.maxDashSteps + p.cmds.size + 1)

/-- S-6 on one case: the counted twin gives the same edges within its step bound. -/
def workOk (c : List Int × List Int) : Bool :=
  let p := pathOf c.1
  let cfg := propCfg
  let t := mapOf (c.2.getD 10 0)
  let s := styleOf c.2
  let r := strokePathC cfg t s p
  r.1 == strokePath cfg t s p &&
    r.2 ≤ p.cmds.size + 3 * (max 2 cfg.segCap * p.cmds.size) + cfg.maxDashSteps +
      p.cmds.size + 1

/-- Every edge runs downwards with winding ±1, and the polygons are closed: the signed vertical
extents sum to zero. -/
def edgesOk (c : List Int × List Int) : Bool :=
  let es := strokePath propCfg (mapOf (c.2.getD 10 0)) (styleOf c.2) (pathOf c.1)
  es.all (fun e => e.y0 < e.y1 && (e.wind == 1 || e.wind == -1)) &&
    es.foldl (fun s e => s + e.wind * (e.y1 - e.y0)) 0 == 0

/-- Under the identity, a solid butt/bevel stroke of width `w` of a polyline stays within `w/2`
(plus one subpixel of rounding) of the bounding box of its points. -/
def bboxOk (c : List Int × List Int) : Bool :=
  -- curves become their chords: smooth vertices get mitres (limit 4), which may reach beyond w/2
  let p : Path := { cmds := (pathOf c.1).cmds.map fun
    | .cubicTo _ _ q => .lineTo q
    | cmd => cmd }
  let w : Rat := ((c.2.getD 0 0).natAbs : Rat) / 4 + 1
  let es := strokePath propCfg Aff.id { width := w, join := .bevel } p
  let pts := (subpaths propCfg (DPath.ofPath propCfg.coordLimit Aff.id p)).toList.flatMap
    fun s => s.pts.toList.map (·.1)
  let h : Int := (w * 128).ceil + 1
  match bbox es, pts with
  | none, _ => true
  | some (a, b, c', d), q :: qs =>
    let x0 := qs.foldl (fun m q => min m q.x) q.x
    let x1 := qs.foldl (fun m q => max m q.x) q.x
    let y0 := qs.foldl (fun m q => min m q.y) q.y
    let y1 := qs.foldl (fun m q => max m q.y) q.y
    x0 - h ≤ a && y0 - h ≤ b && c' ≤ x1 + h && d ≤ y1 + h
  | some _, [] => false

/-- Property checks. -/
def props : IO Nat := do
  let mut fails := 0
  fails := fails + (← check "S-7: edge count within 3·polyCap·(max 2 segCap·n + maxDash + n + 1)"
    genCase sizeOk (trials := 60))
  fails := fails + (← check "S-6: counted twin = stroker, steps within the bound"
    genCase workOk (trials := 60))
  fails := fails + (← check "edges well formed, polygons closed"
    genCase edgesOk (trials := 60))
  fails := fails + (← check "butt/bevel solid stroke within width/2 of the centre line's box"
    genCase bboxOk (trials := 60))
  return fails

/-- The stroker suite. -/
def suite : Suite where
  name := "graphics.stroke"
  run := do
    return (← props) + (← examples)

end Tests.Graphics.Stroke
