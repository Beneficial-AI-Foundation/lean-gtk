import LeanGtk.Core.Affine
import LeanGtk.Core.Geom

/-!
# Paths (Plan.md §3.5, §4.2 G-5; task 2.1)

A `Path` is a list of drawing commands over exact rational points (`Pt`, logical pixels by
convention; any user space before a transform): `moveTo`, `lineTo`, `quadTo` (quadratic
Bézier), `cubicTo` (cubic Bézier) and `close`. Paths are the reference geometry of the
raster pipeline: they stay in `Rat` until `Graphics/Flatten.lean` maps them through an affine
map (`Aff`, logical → device pixels) and rounds them once to device subpixels (1/256 px).

* `Path.transform t` maps every point through `t`. Affine maps commute with Bézier curves (a
  curve's points are affine combinations of its control points), so this is exact.
  `transform_comp` and `transform_id` are the composition laws.
* **Builders:** `Path.line`, `Path.rect`, `Path.roundedRect`, `Path.ellipse` (and `Path.ofRect`,
  `Path.ofRoundedRect` for `Len` rectangles). Rectangles, rounded rectangles and ellipses are
  one closed subpath each, drawn clockwise on screen (y grows downwards), starting and ending
  at the same point. Quarter ellipses and rounded corners are cubic arcs with the standard
  constant `kappa ≈ 4·(√2 − 1)/3` (`Path.kappa`).
* **Quadratics** are kept as commands; flattening converts each one to the cubic with the
  same points by degree elevation (`elevate`, exact: `Flatten.quad_elevate_exact`).
-/

local infixl:70 " ≫ " => LeanGtk.Aff.mul

namespace LeanGtk

/-- One drawing command of a `Path`. -/
inductive PathCmd where
  /-- Start a new subpath at `p`. -/
  | moveTo (p : Pt)
  /-- Straight line from the current point to `p`. -/
  | lineTo (p : Pt)
  /-- Quadratic Bézier from the current point with control `c`, ending at `p`. -/
  | quadTo (c p : Pt)
  /-- Cubic Bézier from the current point with controls `c1`, `c2`, ending at `p`. -/
  | cubicTo (c1 c2 p : Pt)
  /-- Close the current subpath (line back to its start). -/
  | close
  deriving DecidableEq, Repr, Inhabited

namespace PathCmd

/-- Map every point of a command through `f`. -/
def mapPts (f : Pt → Pt) : PathCmd → PathCmd
  | moveTo p => moveTo (f p)
  | lineTo p => lineTo (f p)
  | quadTo c p => quadTo (f c) (f p)
  | cubicTo c1 c2 p => cubicTo (f c1) (f c2) (f p)
  | close => close

/-- Mapping by `g ∘ f` is mapping by `f`, then by `g`. -/
theorem mapPts_comp (f g : Pt → Pt) (c : PathCmd) :
    mapPts g (mapPts f c) = mapPts (fun p => g (f p)) c := by
  cases c <;> rfl

/-- Mapping by the identity changes nothing. -/
theorem mapPts_id (c : PathCmd) : mapPts (fun p => p) c = c := by
  cases c <;> rfl

/-- The end point of a command (`none` for `close`). -/
def endPt? : PathCmd → Option Pt
  | moveTo p => some p
  | lineTo p => some p
  | quadTo _ p => some p
  | cubicTo _ _ p => some p
  | close => none

end PathCmd

/-- A path: a sequence of drawing commands over exact rational points. -/
structure Path where
  /-- The commands, in drawing order. -/
  cmds : Array PathCmd := #[]
  deriving DecidableEq, Repr, Inhabited

/-- One coordinate of a degree-elevated control point: `a + 2/3·(b − a)`. -/
def elevate1 (a b : Rat) : Rat := a + 2 / 3 * (b - a)

/-- The cubic controls of the quadratic `p0 → (control c) → p2`: `p0 + 2/3·(c − p0)` and
`p2 + 2/3·(c − p2)` (degree elevation; the cubic has exactly the quadratic's points,
`Flatten.quad_elevate_exact`). -/
def elevate (p0 c p2 : Pt) : Pt × Pt :=
  (⟨elevate1 p0.x c.x, elevate1 p0.y c.y⟩, ⟨elevate1 p2.x c.x, elevate1 p2.y c.y⟩)

namespace Path

/-- The empty path. -/
def empty : Path := {}

/-- Append one command. -/
def push (p : Path) (c : PathCmd) : Path := ⟨p.cmds.push c⟩

/-- Start a new subpath at `q`. -/
def moveTo (p : Path) (q : Pt) : Path := p.push (.moveTo q)

/-- Line to `q`. -/
def lineTo (p : Path) (q : Pt) : Path := p.push (.lineTo q)

/-- Quadratic Bézier with control `c` to `q`. -/
def quadTo (p : Path) (c q : Pt) : Path := p.push (.quadTo c q)

/-- Cubic Bézier with controls `c1`, `c2` to `q`. -/
def cubicTo (p : Path) (c1 c2 q : Pt) : Path := p.push (.cubicTo c1 c2 q)

/-- Close the current subpath. -/
def close (p : Path) : Path := p.push .close

/-- The commands of `p` followed by those of `q`. -/
def append (p q : Path) : Path := ⟨p.cmds ++ q.cmds⟩

instance : Append Path := ⟨append⟩

/-- Map every point of the path through `f`. -/
def mapPts (f : Pt → Pt) (p : Path) : Path := ⟨p.cmds.map (PathCmd.mapPts f)⟩

/-- The path mapped through the affine map `t` (exact). -/
def transform (t : Aff) (p : Path) : Path := p.mapPts t.apply

/-- Transforming keeps the number of commands. -/
theorem transform_size (t : Aff) (p : Path) : (p.transform t).cmds.size = p.cmds.size := by
  simp [transform, mapPts]

/-- Transforming by `t₁`, then by `t₂`, is transforming by `t₁ ≫ t₂` (`Aff.apply_mul`). -/
theorem transform_comp (t₁ t₂ : Aff) (p : Path) :
    (p.transform t₁).transform t₂ = p.transform (t₁ ≫ t₂) := by
  simp only [transform, mapPts, Array.map_map, Path.mk.injEq]
  apply Array.map_congr_left
  intro c _
  have h : (fun q => t₂.apply (t₁.apply q)) = (t₁ ≫ t₂).apply :=
    funext fun q => (Aff.apply_mul t₁ t₂ q).symm
  simp only [Function.comp, PathCmd.mapPts_comp, h]

/-- Transforming by the identity changes nothing. -/
theorem transform_id (p : Path) : p.transform Aff.id = p := by
  cases p with
  | mk cmds =>
    simp only [transform, mapPts, Path.mk.injEq]
    have : (PathCmd.mapPts Aff.id.apply) = id := by
      funext c
      have h : Aff.id.apply = fun q => q := funext Aff.apply_id
      rw [h, PathCmd.mapPts_id]; rfl
    rw [this, Array.map_id]

/-! ## Builders -/

/-- The cubic-arc constant for a quarter circle, `4·(√2 − 1)/3 ≈ 0.5522847498` (the control
points of a quarter arc of radius `r` lie `kappa·r` from its end points along the tangents;
the largest radial error is about `2.7·10⁻⁴·r`, the usual choice of Cairo, Skia and PostScript
fonts). A rational truncation of the irrational constant, to ten decimals. -/
def kappa : Rat := 5522847498 / 10000000000

/-- The open path `p → q` (one `moveTo`, one `lineTo`; for stroking). -/
def line (p q : Pt) : Path := (empty.moveTo p).lineTo q

/-- The rectangle with top-left corner `(x, y)`, width `w` and height `h`: one closed
subpath, clockwise on screen. -/
def rect (x y w h : Rat) : Path :=
  empty
    |>.moveTo ⟨x, y⟩
    |>.lineTo ⟨x + w, y⟩
    |>.lineTo ⟨x + w, y + h⟩
    |>.lineTo ⟨x, y + h⟩
    |>.close

/-- The radius actually used by `roundedRect`: `r` clamped to `[0, min(w, h)/2]` (negative
sizes count as `0`). -/
def clampRadius (w h r : Rat) : Rat :=
  max 0 (min r (min (max 0 w) (max 0 h) / 2))

/-- The rectangle `(x, y, w, h)` with every corner rounded by a quarter-circle arc of radius
`r` (clamped by `clampRadius`), as one closed subpath, clockwise on screen, starting at the
end of the top-left arc. With radius `0` the arcs are degenerate (all their points coincide). -/
def roundedRect (x y w h r : Rat) : Path :=
  let r := clampRadius w h r
  let k := kappa * r
  let x1 := x + w
  let y1 := y + h
  empty
    |>.moveTo ⟨x + r, y⟩
    |>.lineTo ⟨x1 - r, y⟩
    |>.cubicTo ⟨x1 - r + k, y⟩ ⟨x1, y + r - k⟩ ⟨x1, y + r⟩
    |>.lineTo ⟨x1, y1 - r⟩
    |>.cubicTo ⟨x1, y1 - r + k⟩ ⟨x1 - r + k, y1⟩ ⟨x1 - r, y1⟩
    |>.lineTo ⟨x + r, y1⟩
    |>.cubicTo ⟨x + r - k, y1⟩ ⟨x, y1 - r + k⟩ ⟨x, y1 - r⟩
    |>.lineTo ⟨x, y + r⟩
    |>.cubicTo ⟨x, y + r - k⟩ ⟨x + r - k, y⟩ ⟨x + r, y⟩
    |>.close

/-- The ellipse with centre `(cx, cy)` and radii `rx`, `ry`: four cubic quarter arcs (constant
`kappa`), one closed subpath, clockwise on screen, starting and ending at `(cx + rx, cy)`. -/
def ellipse (cx cy rx ry : Rat) : Path :=
  let kx := kappa * rx
  let ky := kappa * ry
  empty
    |>.moveTo ⟨cx + rx, cy⟩
    |>.cubicTo ⟨cx + rx, cy + ky⟩ ⟨cx + kx, cy + ry⟩ ⟨cx, cy + ry⟩
    |>.cubicTo ⟨cx - kx, cy + ry⟩ ⟨cx - rx, cy + ky⟩ ⟨cx - rx, cy⟩
    |>.cubicTo ⟨cx - rx, cy - ky⟩ ⟨cx - kx, cy - ry⟩ ⟨cx, cy - ry⟩
    |>.cubicTo ⟨cx + kx, cy - ry⟩ ⟨cx + rx, cy - ky⟩ ⟨cx + rx, cy⟩
    |>.close

/-- The circle with centre `(cx, cy)` and radius `r` (`ellipse cx cy r r`). -/
def circle (cx cy r : Rat) : Path := ellipse cx cy r r

/-- The path of a logical (`Len`) rectangle, exact in logical pixels. -/
def ofRect (r : Rect) : Path :=
  rect r.x0.toRat r.y0.toRat (r.x1 - r.x0).toRat (r.y1 - r.y0).toRat

/-- The path of a logical (`Len`) rectangle with corners rounded by `radius`. -/
def ofRoundedRect (r : Rect) (radius : Len) : Path :=
  roundedRect r.x0.toRat r.y0.toRat (r.x1 - r.x0).toRat (r.y1 - r.y0).toRat radius.toRat

end Path

end LeanGtk
