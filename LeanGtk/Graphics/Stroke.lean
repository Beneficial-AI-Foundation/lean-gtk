import LeanGtk.Core.Fold
import LeanGtk.Graphics.Fast.PathIntRect

/-!
# Stroking: path → outline polygons (Plan.md §3.5, §4.1 S-6, S-7; task 2.4)

A stroke (width, caps, joins, mitre limit, dash pattern: `StrokeStyle`) turns a `Path` into a
set of convex polygons in **device subpixel units** (`Raster.FPt`, 1/256 device pixel) whose
edges (`Raster.Edge`) are filled together with the **non-zero** rule.

**Ported** from safe-pdf `SafePdf/Core/Raster/Stroke.lean` at commit
`c5e694d63eff613103037b9c273ecb072ad8a8ba` (MIT, same organisation; recorded in
`docs/ported-code.md`): sections 1–8 here are safe-pdf's sections 1–8 (square roots over ℚ,
the frame grid, the pen, segments, emitting polygons, subpaths, solid and dashed subpaths, the
stroker); the proofs of section 9 (size bounds) are in `Graphics/StrokeLemmas.lean`. Changes:

* The content stage: safe-pdf's PDF `LineStyle` (`Fixed` numbers) and content paths are
  replaced by lean-gtk's `StrokeStyle` (exact `Rat`) and `Path` (`Rat` points) going through an
  exact `Aff` (source → device pixels) and `Raster.DPath.ofPath` (task 2.1).
* The chord geometry is safe-pdf's **reference** `mkSegSpec` (plain `Rat` arithmetic, rounded
  once to the frame grid). safe-pdf's faster paths for the same values (the exact
  common-denominator evaluation `mkSegExact`, the 64-bit kernels `mkSegW`, `isqrtW`, `mul128`,
  `rdiv36`, …, the `Int64` shortcuts of `offCoord`, `areaNeg`, `miterOK`, `tipPt` and the
  `Frame64` copy) are not ported: the code here is the specification they were tested against.
  They can be added later beside it with `@[csimp]` theorems (Plan.md §6.3).
* Not ported: safe-pdf's stroke geometry table (`GeoTable`), the outline built within a work
  allowance (`strokeDPathC`, section 9b) and the streamed strokers (`streamS`, `streamD`).
  lean-gtk's work bound is the counted twin of `StrokeLemmas.lean` instead.

## Pipeline

1. **Centre line.** `DPath.ofPath` maps the path into device subpixels; `subpaths` flattens it
   into subpaths of points with the flattener's chord count `segCount` and its exact
   subdivision points `bezAt` (G-5). Interior chord vertices of a curve are marked `smooth`;
   they get a mitre join with the small fixed limit `smoothMiterLimit` instead of the style's
   join.
2. **The pen.** Stroke geometry is defined in source (user) space: a circular pen of diameter
   `w` under the map `L` (user → device subpixels, linear part of `t × 256`) is an ellipse in
   device space. For a device chord `D` the user direction is `U = L⁻¹·D`; with
   `ℓ ≈ |U|` (`sqrtQ`) the device offsets are `A = (w/2)/ℓ · D` (along the chord) and
   `B = (w/2)/ℓ · L·J·U` (the user-space left normal, `J` = rotation by 90°). Every pen point is
   `c + α·A + β·B` with `α² + β² = 1`. **Zero width** and a **degenerate** `L` (`det = 0`) use
   a *hairline* pen, a device circle of diameter one pixel; with a degenerate `L` dashes are
   ignored (user space has no lengths).
3. **Dashes** are walked along the polyline in user-space lengths. An odd-length array is
   doubled (`[3] ≡ [3 3]`); the offset is reduced modulo the period and restarts at every
   subpath. A negative entry or a zero period means **solid**. A zero-length dash is a dot
   (round cap → disc, square cap → square along the path, butt → nothing). **Bound:** the
   number of dash steps of a path is estimated before walking (`dashEstimate`, exact over ℚ);
   above `Config.maxDashSteps` the path is stroked **solid** (as MuPDF ignores dash patterns
   that are too fine). The walk runs on fuel `#chords + estimate + 1`.
4. **Pieces.** Each (piece of a) chord is the parallelogram `p ± B … q ± B`; a square cap adds
   `[c − A ± B]`; a round cap and a round join add the pen polygon; a bevel join adds the
   triangle `v, v + σB₁, v + σB₂` on the outer side `σ`; a mitre join adds
   `v, v + σB₁, tip, v + σB₂` when `(1 + cos θ)·ML² ≥ 2` (⇔ `1/sin(φ/2) ≤ ML`), else the bevel.
   Closed subpaths get a join at the start vertex and no caps; open ones get caps. A degenerate
   subpath (all points equal, drawn) is painted only with round caps, as a disc.
5. **Integer frame.** Per chord, `A`, `B` and the pen-space unit tangent are rounded once to the
   frame grid (`gridQ`: multiples of `2⁻¹⁶`); so are the pen circle points and the dash centres.
   Everything after that is integer arithmetic.
6. **Fill.** The pen polygon samples the ellipse at exactly-on-circle rational points
   (`circleTable`, its grid rounding `circleTableI`), `m` chords per quarter with `m` the least
   value in `[1, Config.arcCap]` whose sagitta bound is within `tol`. All pieces are convex and
   every polygon is emitted with the same orientation (`emit`), so the non-zero rule paints
   exactly their union.

## Caps

`Config.maxDashSteps` (dash steps per path; above: solid), `Config.arcSegCap` (chords per quarter
of the pen ellipse), `Config.curveSegCap` and `Config.coordLimit` (as for filling); local
constants `smoothMiterLimit` (4), `sqrtBits` (20), `frameBits` (16). None raises an error: they
only coarsen absurd inputs. Every function is total (folds, structural recursion, fuel).
-/

namespace LeanGtk

/-- How an open subpath or a dash ends (Cairo `cairo_line_cap_t`, ISO 32000-2 §8.4.3.3). -/
inductive LineCap where
  /-- The stroke stops at the end point. -/
  | butt
  /-- A half disc of diameter `width` around the end point. -/
  | round
  /-- A half square of side `width` beyond the end point. -/
  | square
  deriving DecidableEq, Repr, Inhabited

/-- How two segments meet at a vertex (Cairo `cairo_line_join_t`, ISO 32000-2 §8.4.3.4). -/
inductive LineJoin where
  /-- Sharp corner, unless the mitre is longer than `miterLimit · width / 2`: then bevel. -/
  | miter
  /-- A disc of diameter `width` at the vertex. -/
  | round
  /-- The triangle cutting the corner. -/
  | bevel
  deriving DecidableEq, Repr, Inhabited

/-- The parameters of a stroke, in the path's own (user) units. Defaults: width 1, butt caps,
mitre joins with limit 10, solid. -/
structure StrokeStyle where
  /-- Line width (a negative width acts as its absolute value; 0 is a one-device-pixel
  hairline). -/
  width : Rat := 1
  /-- Cap at the ends of open subpaths and dashes. -/
  cap : LineCap := .butt
  /-- Join at the vertices. -/
  join : LineJoin := .miter
  /-- Mitre limit: the largest ratio of mitre length to line width before a mitre join becomes
  a bevel (values below 1 act as 1). -/
  miterLimit : Rat := 10
  /-- Dash pattern: alternating on and off lengths (empty: solid; an odd count is repeated; a
  negative entry or an all-zero pattern means solid). -/
  dash : Array Rat := #[]
  /-- Distance into the dash pattern at which each subpath starts. -/
  dashOffset : Rat := 0
  deriving DecidableEq, Repr, Inhabited

end LeanGtk

namespace LeanGtk.Raster.Stroke

open LeanGtk
open LeanGtk.Raster

/-! ## 1. Square roots over ℚ -/

/-- Bits of relative precision of `sqrtQ`. -/
def sqrtBits : Nat := 20

/-- The denominator `q.den · 2^sqrtBits` of `sqrtQ q`. -/
def sqrtDen (q : Rat) : Nat := q.den * 2 ^ sqrtBits

/-- `4^sqrtBits` (`2⁴⁰`), kept out of line so that the constant is built once (a literal of
`2³²` or more in a function body is parsed from a string on every call). -/
@[noinline] def sqrtScale : Nat := 4 ^ sqrtBits

/-- Lower approximation of `√q` (`0` for `q ≤ 0`): `⌊√(num · den · 4^K)⌋ / (den · 2^K)`. -/
def sqrtQ (q : Rat) : Rat :=
  ((q.num.toNat * q.den * sqrtScale).sqrt : Rat) / (sqrtDen q : Rat)

/-! ## 2. Vectors and the frame grid -/

/-- Componentwise sum. -/
def padd (u v : Pt) : Pt := ⟨u.x + v.x, u.y + v.y⟩

/-- Scalar multiple. -/
def psc (k : Rat) (v : Pt) : Pt := ⟨k * v.x, k * v.y⟩

/-- The linear part of `m` applied to the vector `v` (row-vector convention, no translation). -/
def lin (m : Aff) (v : Pt) : Pt := ⟨m.a * v.x + m.c * v.y, m.b * v.x + m.d * v.y⟩

/-- Squared Euclidean length. -/
def norm2 (v : Pt) : Rat := v.x * v.x + v.y * v.y

/-- Rotation by +90°: the left normal direction. -/
def perp (v : Pt) : Pt := ⟨-v.y, v.x⟩

/-- A device point as an exact point (subpixel units). -/
def toPt (p : FPt) : Pt := ⟨p.x, p.y⟩

/-- Fractional bits of the stroke frame grid: pen offsets, unit tangents, pen circle points and
dash centres are rounded to multiples of `2⁻¹⁶` before they are combined. -/
def frameBits : Nat := 16

/-- `2^frameBits`. -/
def fone : Int := 65536

/-- `round(q · 2¹⁶)`, halves up (the grid coordinate of `q`). -/
def gridQ (q : Rat) : Int := roundDivI (q.num * fone) (q.den : Int)

/-- `q` rounded to the frame grid, as a rational. -/
def gq (q : Rat) : Rat := (gridQ q : Rat) / (fone : Rat)

/-- A point rounded to the frame grid. -/
def gp (v : Pt) : Pt := ⟨gq v.x, gq v.y⟩

/-! ## 3. The pen -/

/-- Mitre limit used at the interior vertices of a flattened curve (where the true outline is
smooth); larger turns there (cusps) get a bevel. -/
def smoothMiterLimit : Rat := 4

/-- Search the least `m ∈ [m₀, m₀ + fuel]` with `r2 ≤ 4·tol²·m⁴`. -/
def arcCountGo (r2 : Rat) (tol : Nat) : Nat → Nat → Nat
  | m, 0 => m
  | m, fuel + 1 =>
    if r2 ≤ 4 * (tol : Rat) * tol * ((m : Rat) * m * m * m) then m
    else arcCountGo r2 tol (m + 1) fuel

/-- `arcCountGo` in integers: `r2 ≤ k` for an integer `k` is `r2.num ≤ k · r2.den`
(`arcCountGoI_eq`). -/
def arcCountGoI (n : Int) (d : Nat) (tol : Nat) : Nat → Nat → Nat
  | m, 0 => m
  | m, fuel + 1 =>
    if n ≤ ((4 * tol * tol * (m * m * m * m) * d : Nat) : Int) then m
    else arcCountGoI n d tol (m + 1) fuel

/-- Chords per quarter for a pen whose device radius squared is at most `r2` (subpixel units²):
the least `m ≥ 1` with sagitta bound `√r2 / (2m²) ≤ tol`, capped at `cap` (`Config.arcCap`). -/
def arcCount (cap : Nat) (r2 : Rat) (tol : Nat) : Nat :=
  min cap (arcCountGoI r2.num r2.den tol 1 (cap - 1))

/-- The `4·m` rational points on the unit circle used for the pen polygon, counter-clockwise
from `(1, 0)`: in each quarter, `((m² − j²)/(m² + j²), 2jm/(m² + j²))` for `j < m` (rotated by
the quarter), exactly on the circle. -/
def circleTable (m : Nat) : Array Pt :=
  Array.ofFn (n := 4 * m) fun i =>
    let q := i.val / m
    let j : Rat := (i.val % m : Nat)
    let mm : Rat := m
    let den := mm * mm + j * j
    let c := (mm * mm - j * j) / den
    let s := 2 * j * mm / den
    match q with
    | 0 => ⟨c, s⟩
    | 1 => ⟨-s, c⟩
    | 2 => ⟨-c, -s⟩
    | _ => ⟨s, -c⟩

/-- `circleTable m` on the frame grid, in integers: `gridQ (a / d) = roundDivI (a · 2¹⁶) d` for
the unreduced fraction (rounding the exact quotient does not depend on its representation). -/
def circleTableI (m : Nat) : Array (Int × Int) :=
  Array.ofFn (n := 4 * m) fun i =>
    let q := i.val / m
    let j : Int := (i.val % m : Nat)
    let mm : Int := m
    let den := mm * mm + j * j
    let g := fun (a : Int) => roundDivI (a * fone) den
    match q with
    | 0 => (g (mm * mm - j * j), g (2 * j * mm))
    | 1 => (g (-(2 * j * mm)), g (mm * mm - j * j))
    | 2 => (g (-(mm * mm - j * j)), g (-(2 * j * mm)))
    | _ => (g (2 * j * mm), g (-(mm * mm - j * j)))

/-- The pen: a linear map from pen space to device subpixel units with its inverse, the pen
radius in pen units, the sampled unit circle, and the caps it was made with. -/
structure Pen where
  /-- Pen space → device subpixel units (linear part only). -/
  map : Aff
  /-- The inverse of `map`. -/
  inv : Aff
  /-- Radius (half the line width) in pen units. -/
  r : Rat
  /-- Chords per quarter of the unit-circle samples (`circleTable circM`). -/
  circM : Nat
  /-- Upper bound on the vertices of an emitted polygon (`Config.polyCap`). -/
  polyCap : Nat := 4 * 64
  /-- Device points are clamped to `±lim` subpixel units (`Config.coordLimit`). -/
  lim : Int := (defaultCoordLimit : Int)
  /-- `0 < det map` (orientation of the pen map). -/
  detPos : Bool := true
  /-- The unit circle on the frame grid (`circleTableI circM`). -/
  circI : Array (Int × Int) := #[]
  deriving Inhabited

/-- How dash lengths are measured: in pen space (the usual case, pen = user space), through a
separate inverse map (zero-width lines with an invertible map), or not at all (degenerate map:
no dashes). -/
inductive Metric where
  /-- User space is the pen space. -/
  | pen
  /-- Device subpixel units → user space. -/
  | user (inv : Aff)
  /-- No user-space lengths: dashes are ignored. -/
  | none
  deriving Inhabited

/-- Unit-circle sample points of the pen. -/
def Pen.circle (p : Pen) : Array Pt := circleTable p.circM

/-- Make a pen from its map and radius (tolerance and caps from `cfg`). -/
def Pen.make (map : Aff) (r : Rat) (cfg : Config) : Pen :=
  let fro := map.a * map.a + map.b * map.b + map.c * map.c + map.d * map.d
  let circM := arcCount cfg.arcCap (r * r * fro) cfg.tol
  { map, inv := map.inv, r, circM, polyCap := cfg.polyCap, lim := cfg.coordLimit,
    detPos := decide (0 < map.det), circI := circleTableI circM }

/-- The hairline pen: a device circle of diameter one pixel. -/
def hairPen (cfg : Config) : Pen := Pen.make Aff.id ((subUnit / 2 : Int) : Rat) cfg

/-! ## 4. Segments -/

/-- A non-degenerate device chord with its stroke geometry. The pen frame (`A`, `B` of the module
doc) and the pen-space unit tangent are kept **on the frame grid** (`gridQ`): every later step is
exact integer arithmetic on them. -/
structure SegG where
  /-- Start (device subpixel units). -/
  p : FPt
  /-- End. -/
  q : FPt
  /-- `q − p`, exact. -/
  d : Pt
  /-- Approximate user-space length (for dashes). -/
  len : Rat
  /-- `gridQ` of the x part of the offset `A` (pen-space length `r` along the chord). -/
  ax : Int
  /-- `gridQ` of `A.y`. -/
  ay : Int
  /-- `gridQ` of the x part of the offset `B` (pen-space length `r` along the left normal). -/
  nx : Int
  /-- `gridQ` of `B.y`. -/
  ny : Int
  /-- `gridQ` of the pen-space unit tangent `u/|u|`, x part. -/
  tx : Int
  /-- `gridQ` of the pen-space unit tangent, y part. -/
  ty : Int
  /-- `p` is an interior vertex of a flattened curve. -/
  smooth : Bool
  /-- Clamp for device points (the pen's `lim`). -/
  lim : Int
  deriving Inhabited

/-- The geometry of the chord `p → q` (safe-pdf's reference `mkSegSpec`, plain `Rat`
arithmetic): with `L` the pen map, `u = L⁻¹·d`, `ℓ = sqrtQ |u|²`, `A = (r/ℓ)·d`,
`B = (r/ℓ)·L·J·u`, all exact, then rounded to the frame grid. -/
def mkSeg (pen : Pen) (metric : Metric) (p q : FPt) (smooth : Bool) : SegG :=
  let d : Pt := ⟨q.x - p.x, q.y - p.y⟩
  let u := lin pen.inv d
  let pl := sqrtQ (norm2 u)
  let h := pen.r / pl
  let len := match metric with
    | .pen => pl
    | .user inv => sqrtQ (norm2 (lin inv d))
    | .none => pl
  let a := psc h d
  let b := psc h (lin pen.map (perp u))
  { p, q, d, len, ax := gridQ a.x, ay := gridQ a.y, nx := gridQ b.x, ny := gridQ b.y,
    tx := gridQ (u.x / pl), ty := gridQ (u.y / pl), smooth, lim := pen.lim }

/-- The point at user length `s` along the segment. -/
def along (g : SegG) (s : Rat) : Pt := padd (toPt g.p) (psc (s / g.len) g.d)

/-- A centre point on the frame grid: `(x + fx/2¹⁶, y + fy/2¹⁶)` subpixel units, with
`0 ≤ fx, fy < 2¹⁶`. -/
structure Ctr where
  /-- Integer part of x. -/
  x : Int
  /-- Integer part of y. -/
  y : Int
  /-- Fractional part of x, in `2⁻¹⁶` units. -/
  fx : Int
  /-- Fractional part of y, in `2⁻¹⁶` units. -/
  fy : Int
  deriving Inhabited

/-- A device point as a centre (no fraction). -/
def Ctr.ofFPt (p : FPt) : Ctr := ⟨p.x, p.y, 0, 0⟩

/-- An exact point rounded to the frame grid (`gp`). -/
def Ctr.ofPt (c : Pt) : Ctr :=
  let gx := gridQ c.x
  let gy := gridQ c.y
  ⟨gx / fone, gy / fone, gx % fone, gy % fone⟩

/-- One coordinate of `c + fc/2¹⁶ + (α·a + β·n)/2³²` rounded to nearest (halves up) and clamped
to `±lim`. -/
def offCoord (lim c fc α β a n : Int) : Int :=
  clampCoord (c + roundDivI (fc * fone + α * a + β * n) (fone * fone)) lim

/-- `c + α·A + β·B` rounded, with the grid coefficients `α`, `β` (units of `2⁻¹⁶`). -/
def off (g : SegG) (c : Ctr) (α β : Int) : FPt :=
  ⟨offCoord g.lim c.x c.fx α β g.ax g.nx, offCoord g.lim c.y c.fy α β g.ay g.ny⟩

/-! ## 5. Emitting polygons -/

/-- Twice the signed (shoelace) area of a closed polygon. -/
def area2 (pts : Array FPt) : Int :=
  match pts.back? with
  | none => 0
  | some l =>
    (pts.foldl (fun (acc : Int × FPt) q => (acc.1 + (acc.2.x * q.y - q.x * acc.2.y), q))
      (0, l)).1

/-- `area2 pts < 0`. -/
def areaNeg (pts : Array FPt) : Bool := decide (area2 pts < 0)

/-- Append the edges of the closed polygon `pts`. -/
def pushPoly (es : Array Edge) (pts : Array FPt) : Array Edge :=
  match pts.back? with
  | none => es
  | some l => (pts.foldl (fun (acc : Array Edge × FPt) q => (pushLine acc.1 acc.2 q, q)) (es, l)).1

/-- Emit a polygon with the common orientation (non-negative shoelace area); polygons with more
than `pen.polyCap` vertices are dropped (never produced by this module). -/
def emit (pen : Pen) (es : Array Edge) (pts : Array FPt) : Array Edge :=
  if pts.size ≤ pen.polyCap then pushPoly es (if areaNeg pts then pts.reverse else pts) else es

/-- The parallelogram of the segment `g` between the centre points `c0` and `c1`. -/
def quadPts (g : SegG) (c0 c1 : Ctr) : Array FPt :=
  #[off g c0 0 fone, off g c1 0 fone, off g c1 0 (-fone), off g c0 0 (-fone)]

/-- The pen polygon centred at `c` (parametrised by the frame `A`, `B` of `g`). -/
def penPts (pen : Pen) (g : SegG) (c : Ctr) : Array FPt :=
  pen.circI.map fun cs => off g c cs.1 cs.2

/-- Cap at the start of a dash or open subpath (pointing backwards along `g`). -/
def capStart (cap : LineCap) (pen : Pen) (es : Array Edge) (g : SegG) (c : Ctr) : Array Edge :=
  match cap with
  | .butt => es
  | .round => emit pen es (penPts pen g c)
  | .square =>
    emit pen es #[off g c (-fone) (-fone), off g c (-fone) fone, off g c 0 fone, off g c 0 (-fone)]

/-- Cap at the end of a dash or open subpath. -/
def capEnd (cap : LineCap) (pen : Pen) (es : Array Edge) (g : SegG) (c : Ctr) : Array Edge :=
  match cap with
  | .butt => es
  | .round => emit pen es (penPts pen g c)
  | .square =>
    emit pen es #[off g c 0 (-fone), off g c 0 fone, off g c fone fone, off g c fone (-fone)]

/-- A zero-length dash (or degenerate subpath) at `c`, oriented along `g`. -/
def dot (cap : LineCap) (pen : Pen) (es : Array Edge) (g : SegG) (c : Ctr) : Array Edge :=
  match cap with
  | .butt => es
  | .round => emit pen es (penPts pen g c)
  | .square =>
    emit pen es #[off g c (-fone) (-fone), off g c (-fone) fone, off g c fone fone,
      off g c fone (-fone)]

/-- The mitre threshold of a mitre limit `ml ≥ 1`: `⌈2·2³²/ml²⌉`. With `D = 2³² + t₁·t₂` (grid
unit tangents), `dminOf ml ≤ D` iff `2 ≤ (1 + cos θ)·ml²` for the grid cosine
`cos θ = t₁·t₂ / 2³²`. -/
def dminOf (ml : Rat) : Int := max 1 ((2 * (fone : Rat) * fone / (ml * ml)).ceil)

/-- `dminOf smoothMiterLimit = 2²⁹`. -/
def smoothDmin : Int := 536870912

/-- The sign (`−1`, `0`, `1`) of `cross(d₁, d₂)`. -/
def crossSign (g1 g2 : SegG) : Int :=
  let c := (g1.q.x - g1.p.x) * (g2.q.y - g2.p.y) - (g1.q.y - g1.p.y) * (g2.q.x - g2.p.x)
  if c < 0 then -1 else if c = 0 then 0 else 1

/-- `dm ≤ 2³² + t₁·t₂` (the mitre test, see `dminOf`). -/
def miterOK (dm : Int) (g1 g2 : SegG) : Bool :=
  decide (dm ≤ fone * fone + g1.tx * g2.tx + g1.ty * g2.ty)

/-- The mitre tip at `v = g2.p`: `v + σ·s·(B₁ + B₂)` rounded, with
`s = round(2⁴⁸/D)/2¹⁶`, `D = 2³² + t₁·t₂`. -/
def tipPt (g1 g2 : SegG) (σ : Int) : FPt :=
  let v := g2.p
  let lim := g2.lim
  let D := fone * fone + g1.tx * g2.tx + g1.ty * g2.ty
  let si := roundDivI (fone * fone * fone) D
  ⟨clampCoord (v.x + roundDivI (σ * si * (g1.nx + g2.nx)) (fone * fone)) lim,
    clampCoord (v.y + roundDivI (σ * si * (g1.ny + g2.ny)) (fone * fone)) lim⟩

/-- The join at the vertex `g2.p` between `g1` and `g2` (`dm`: the style's mitre threshold,
`dminOf`). -/
def join (jn : LineJoin) (dm : Int) (pen : Pen) (es : Array Edge) (g1 g2 : SegG) : Array Edge :=
  let v := Ctr.ofFPt g2.p
  let jn := if g2.smooth then LineJoin.miter else jn
  let dm := if g2.smooth then smoothDmin else dm
  match jn with
  | .round => emit pen es (penPts pen g1 v)
  | _ =>
    let cs := crossSign g1 g2
    if cs = 0 then es
    else
      let σ : Int := if decide (0 < cs) = pen.detPos then -1 else 1
      let p1 := off g1 v 0 (σ * fone)
      let p2 := off g2 v 0 (σ * fone)
      let pv : FPt := ⟨clampCoord g2.p.x g2.lim, clampCoord g2.p.y g2.lim⟩
      if jn = .miter ∧ miterOK dm g1 g2 = true then
        emit pen es #[pv, p1, tipPt g1 g2 σ, p2]
      else emit pen es #[pv, p1, p2]

/-! ## 6. Centre line: subpaths of points -/

/-- A flattened subpath: its points (each with its `smooth` flag), whether it was closed (the
start point is then repeated at the end), and whether any drawing command touched it. -/
structure Sub where
  /-- Points with the "interior vertex of a curve" flag. -/
  pts : Array (FPt × Bool) := #[]
  /-- Closed by `closePath`. -/
  closed : Bool := false
  /-- A `lineTo`, `curveTo` or `closePath` belongs to it. -/
  drawn : Bool := false
  deriving Inhabited

/-- Subpath construction state. -/
structure SubState where
  /-- Finished subpaths. -/
  done : Array Sub := #[]
  /-- The current subpath. -/
  cur : Sub := {}
  /-- Start of the current subpath. -/
  start : FPt := ⟨0, 0⟩
  /-- Current point. -/
  last : FPt := ⟨0, 0⟩
  deriving Inhabited

/-- Append the subdivision points `B(k/n)` for `fuel` steps (the last is `p3` exactly); all but
the last are interior (`smooth`). -/
def cubicPts (n : Nat) (p0 p1 p2 p3 : FPt) : (fuel k : Nat) → Array (FPt × Bool) →
    Array (FPt × Bool)
  | 0, _, acc => acc
  | fuel + 1, k, acc =>
    let q := if k = n then (p3, false) else (bezAt n k p0 p1 p2 p3, true)
    cubicPts n p0 p1 p2 p3 fuel (k + 1) (acc.push q)

/-- One path segment. The last point of a curve is not smooth. -/
def pSeg (cfg : Config) (st : SubState) : DSeg → SubState
  | .moveTo p => ⟨st.done.push st.cur, ⟨#[(p, false)], false, false⟩, p, p⟩
  | .lineTo p => ⟨st.done, ⟨st.cur.pts.push (p, false), st.cur.closed, true⟩, st.start, p⟩
  | .curveTo c1 c2 p =>
    let n := segCount cfg.segCap (flatness st.last c1 c2 p) cfg.tol
    ⟨st.done, ⟨cubicPts n st.last c1 c2 p n 1 st.cur.pts, st.cur.closed, true⟩, st.start, p⟩
  | .closePath =>
    ⟨st.done.push ⟨st.cur.pts.push (st.start, false), true, true⟩,
      ⟨#[(st.start, false)], false, false⟩, st.start, st.start⟩

/-- The flattened subpaths of a device path. -/
def subpaths (cfg : Config) (p : DPath) : Array Sub :=
  let st := p.foldl (pSeg cfg) {}
  st.done.push st.cur

/-- The non-degenerate chords of a subpath (consecutive duplicate points dropped). -/
def mkSegs (pen : Pen) (metric : Metric) (pts : Array (FPt × Bool)) : Array SegG :=
  match pts[0]? with
  | none => #[]
  | some (p0, s0) =>
    (pts.foldl (fun (acc : Array SegG × FPt × Bool) (q : FPt × Bool) =>
      if q.1 = acc.2.1 then acc else (acc.1.push (mkSeg pen metric acc.2.1 q.1 acc.2.2), q))
      (#[], p0, s0)).1

/-! ## 7. Solid and dashed subpaths -/

/-- One chord of a solid subpath: the join with the previous chord (if any), then the chord's
parallelogram. -/
def solidStep (jn : LineJoin) (dm : Int) (pen : Pen) (acc : Array Edge × Option SegG)
    (g : SegG) : Array Edge × Option SegG :=
  (emit pen (match acc.2 with
    | none => acc.1
    | some g0 => join jn dm pen acc.1 g0 g) (quadPts g (.ofFPt g.p) (.ofFPt g.q)), some g)

/-- Stroke a subpath without dashes: parallelograms, joins at the vertices, then caps (open) or
the closing join (closed). -/
def solidSub (style : StrokeStyle) (dm : Int) (pen : Pen) (segs : Array SegG) (closed : Bool)
    (es : Array Edge) : Array Edge :=
  let r := segs.foldl (solidStep style.join dm pen) (es, none)
  match segs[0]?, segs.back? with
  | some g0, some gl =>
    if closed then join style.join dm pen r.1 gl g0
    else capEnd style.cap pen (capStart style.cap pen r.1 g0 (.ofFPt g0.p)) gl (.ofFPt gl.q)
  | _, _ => r.1

/-- Dash walking state. -/
structure DashSt where
  /-- Current segment. -/
  i : Nat := 0
  /-- User length already walked in segment `i`. -/
  s : Rat := 0
  /-- Current dash element (even: on, odd: off). -/
  idx : Nat := 0
  /-- Remaining user length of the element. -/
  rem : Rat := 0
  /-- The current "on" element has drawn nothing yet. -/
  fresh : Bool := true
  deriving Inhabited

/-- The current "on" element ends inside `g` at user length `s + rem`: its piece with caps, or a
dot for a zero-length dash. -/
def dashEnd (style : StrokeStyle) (pen : Pen) (es : Array Edge) (g : SegG) (d : DashSt) :
    Array Edge :=
  if d.fresh ∧ d.rem = 0 then dot style.cap pen es g (.ofPt (along g d.s))
  else
    let c0 := Ctr.ofPt (along g d.s)
    let c1 := Ctr.ofPt (along g (d.s + d.rem))
    let es1 := if d.fresh then capStart style.cap pen es g c0 else es
    capEnd style.cap pen (emit pen es1 (quadPts g c0 c1)) g c1

/-- The current "on" element runs past the end of `g`: the rest of `g`, then the join to the next
segment or the end cap. -/
def dashThrough (style : StrokeStyle) (dm : Int) (pen : Pen) (segs : Array SegG)
    (es : Array Edge) (g : SegG) (d : DashSt) : Array Edge :=
  let c0 := Ctr.ofPt (along g d.s)
  let es1 := if d.fresh then capStart style.cap pen es g c0 else es
  let es2 := emit pen es1 (quadPts g c0 (.ofFPt g.q))
  match segs[d.i + 1]? with
  | some g2 => join style.join dm pen es2 g g2
  | none => capEnd style.cap pen es2 g (.ofFPt g.q)

/-- Walk the dash pattern `arr` (even length, non-negative entries) along `segs`. -/
def dashLoop (style : StrokeStyle) (dm : Int) (pen : Pen) (segs : Array SegG) (arr : Array Rat) :
    Nat → DashSt → Array Edge → Array Edge
  | 0, _, es => es
  | fuel + 1, d, es =>
    match segs[d.i]? with
    | none => es
    | some g =>
      let left := g.len - d.s
      if d.rem ≤ left then
        let es' := if d.idx % 2 = 0 then dashEnd style pen es g d else es
        let idx' := if d.idx + 1 < arr.size then d.idx + 1 else 0
        dashLoop style dm pen segs arr fuel
          { d with s := d.s + d.rem, idx := idx', rem := arr[idx']?.getD 0, fresh := true } es'
      else if left ≤ 0 then
        dashLoop style dm pen segs arr fuel { d with i := d.i + 1, s := 0 } es
      else
        let es' := if d.idx % 2 = 0 then dashThrough style dm pen segs es g d else es
        dashLoop style dm pen segs arr fuel
          { d with i := d.i + 1, s := 0, rem := d.rem - left, fresh := false } es'

/-- A validated dash pattern: the element array (doubled when odd), its period and the offset
reduced to `[0, period)`; `none` means solid (empty array, a negative element, or a zero
period). -/
def dashSetup (style : StrokeStyle) : Option (Array Rat × Rat × Rat) :=
  let a := style.dash
  if a.isEmpty || a.any (fun x => decide (x < 0)) then none
  else
    let a := if a.size % 2 = 1 then a ++ a else a
    let per := a.foldl (· + ·) 0
    if per ≤ 0 then none
    else
      let ph := style.dashOffset
      some (a, per, ph - per * ((ph / per).floor : Rat))

/-- Locate the offset `ph ∈ [0, period)`: the element containing it and the length left in it.
A zero-length element exactly at `ph` is chosen (so offset 0 on `[0 …]` starts with a dot). -/
def dashStartGo (arr : Array Rat) (ph : Rat) : (fuel idx : Nat) → Rat → Nat × Rat
  | 0, _, _ => (0, arr[0]?.getD 0)
  | fuel + 1, idx, cum =>
    match arr[idx]? with
    | none => (0, arr[0]?.getD 0)
    | some a =>
      if ph < cum + a ∨ (a = 0 ∧ ph = cum) then (idx, cum + a - ph)
      else dashStartGo arr ph fuel (idx + 1) (cum + a)

/-- Total user length of a list of segments. -/
def totalLen (segs : Array SegG) : Rat := segs.foldl (fun t g => t + g.len) 0

/-- Upper estimate of the element steps of a dash walk over `segs`: every period of length `per`
consumes `arr.size` elements, and the walk touches at most `⌊T/per⌋ + 2` periods. -/
def dashEstimate (arr : Array Rat) (per : Rat) (segs : Array SegG) : Nat :=
  arr.size * (((totalLen segs / per).floor).toNat + 2) + 2

/-- Stroke one subpath. `est` is the dash step budget (unused when solid). -/
def strokeSub (style : StrokeStyle) (dm : Int) (pen : Pen)
    (dash : Option (Array Rat × Rat × Rat)) (segs : Array SegG) (sub : Sub) (est : Nat)
    (es : Array Edge) : Array Edge :=
  if segs.size = 0 then
    match sub.pts[0]?, style.cap with
    | some (p, _), .round =>
      if sub.drawn then dot .round pen es (mkSeg pen .pen p ⟨p.x + 1, p.y⟩ false) (.ofFPt p)
      else es
    | _, _ => es
  else
    match dash with
    | none => solidSub style dm pen segs sub.closed es
    | some (arr, _, ph) =>
      let st := dashStartGo arr ph arr.size 0 0
      dashLoop style dm pen segs arr (segs.size + est + 1) { idx := st.1, rem := st.2 } es

/-- Stroke all subpaths (with their chords and dash budgets). -/
def strokeSubs (style : StrokeStyle) (dm : Int) (pen : Pen)
    (dash : Option (Array Rat × Rat × Rat)) :
    List (Array SegG × Sub × Nat) → Array Edge → Array Edge
  | [], es => es
  | (segs, sub, est) :: rest, es =>
    strokeSubs style dm pen dash rest (strokeSub style dm pen dash segs sub est es)

/-! ## 8. The stroker -/

/-- Stroke geometry for a path: the pen and how dash lengths are measured. -/
structure Geo where
  /-- The pen. -/
  pen : Pen
  /-- Dash length metric. -/
  metric : Metric
  deriving Inhabited

/-- The stroke geometry for line width `w` (user units) and the user → device-subpixel map `L`
(only its linear part matters): the elliptic pen `L(disc of radius w/2)`, or the hairline pen
for `w = 0` or a degenerate `L`. -/
def Geo.make (L : Aff) (w : Rat) (cfg : Config := {}) : Geo :=
  let w := if w < 0 then -w else w
  if L.det = 0 then { pen := hairPen cfg, metric := .none }
  else if w = 0 then { pen := hairPen cfg, metric := .user L.inv }
  else { pen := Pen.make L (w / 2) cfg, metric := .pen }

/-- The mitre limit of a style, at least 1. -/
def miterOf (style : StrokeStyle) : Rat := max 1 style.miterLimit

/-- The dash pattern of a stroke: `dashSetup`, unless the geometry has no user-space lengths
(degenerate map). -/
def dashOf (geo : Geo) (style : StrokeStyle) : Option (Array Rat × Rat × Rat) :=
  match geo.metric with
  | .none => none
  | _ => dashSetup style

/-- **Stroke a device path** into polygon edges (for the non-zero rule). -/
def strokeDPath (cfg : Config) (geo : Geo) (style : StrokeStyle) (p : DPath) : Array Edge :=
  let subs := (subpaths cfg p).toList
  let sg := subs.map fun s => (mkSegs geo.pen geo.metric s.pts, s)
  let dm := dminOf (miterOf style)
  let dash := dashOf geo style
  match dash with
  | none => strokeSubs style dm geo.pen none (sg.map fun x => (x.1, x.2, 0)) #[]
  | some dp =>
    let ests := sg.map fun x => (x.1, x.2, dashEstimate dp.1 dp.2.1 x.1)
    -- One term for each subpath. `Fold.sum_eq` makes this a loop.
    if (ests.map (·.2.2)).sum ≤ cfg.maxDashSteps then
      strokeSubs style dm geo.pen (some dp) ests #[]
    else strokeSubs style dm geo.pen none (sg.map fun x => (x.1, x.2, 0)) #[]

/-- The user → device-subpixel map of a stroke: `t` (user → device pixels), then `× 256`. -/
def userToSub (t : Aff) : Aff := t * Aff.scale subUnit subUnit

/-- **Stroke a path**: `p` (user units) through `t` (user → device pixels) with `style`, as
polygon edges in device subpixel units, to be filled with the non-zero rule. -/
def strokePath (cfg : Config) (t : Aff) (style : StrokeStyle) (p : Path) : Array Edge :=
  strokeDPath cfg (Geo.make (userToSub t) style.width cfg) style
    (DPath.ofPath cfg.coordLimit t p)

end LeanGtk.Raster.Stroke
