import LeanGtk.Graphics.Stroke
import LeanGtk.Graphics.Coverage
import LeanGtk.Graphics.Blur
import LeanGtk.Graphics.Clip
import LeanGtk.Graphics.Image
import LeanGtk.Graphics.Paint

/-!
# Display lists (Plan.md §3.2–3.7, §4.1 S-4/S-7, §4.3 R-0/R-6)

Geometry, paint, clip masks, images and shadow masks live in the coordinate system of their
node. An enclosing transform maps that system into its parent's. Children paint in list order.
Validation bounds the tree before rendering and reports the first invalid payload or limit.
-/

namespace LeanGtk

/-- Reconstruction filter for decoded premultiplied image pixels. -/
inductive ImageFilter where
  /-- Take the pixel under the sample point. Enlarged pixels stay sharp squares. -/
  | nearest
  /-- Blend the four pixels around the sample point. Enlarged images look smooth. -/
  | bilinear
  deriving DecidableEq, Repr, Inhabited

/-- One glyph outline with its glyph-to-run placement (including the baseline offset). -/
structure OutlineGlyph where
  /-- Closed outline contours in glyph coordinates. -/
  outline : Path
  /-- Glyph coordinates to run coordinates. -/
  placement : Aff := Aff.id
  deriving DecidableEq, Repr, Inhabited

/-- Retained drawing commands. Leaves supply sources, and interior nodes scope drawing state. -/
inductive DisplayList where
  /-- Fill the path, closing open contours. -/
  | fill (path : Path) (rule : FillRule) (paint : Paint)
  /-- Fill the outline swept by the stroke pen. -/
  | stroke (path : Path) (style : StrokeStyle) (paint : Paint)
  /-- Fill a logical rectangle with circular corner arcs. -/
  | roundedRect (rect : Rect) (radius : Len) (paint : Paint)
  /-- A uniform inward border around a rounded rectangle. -/
  | border (rect : Rect) (radius width : Len) (paint : Paint)
  /-- Blur a shape's coverage in its own pixel grid, then offset and colour it. -/
  | shadow (shape : Mask) (style : Shadow)
  /-- Place a decoded image at its natural size, with its top left at the local origin. -/
  | image (source : Image) (filter : ImageFilter)
  /-- Paint positioned, nonzero-filled glyph outlines in run order. -/
  | glyphRun (glyphs : Array OutlineGlyph) (paint : Paint)
  /-- Intersect the current clip with a local rectangle, mask or intersection. -/
  | clip (region : Clip) (child : DisplayList)
  /-- Map the child's coordinates into the parent's. -/
  | transform (map : Aff) (child : DisplayList)
  /-- Composite the children on clear, then apply opacity to the result once. -/
  | opacityGroup (alpha : UInt8) (child : DisplayList)
  /-- Paint children from back to front. -/
  | container (children : List DisplayList)
  deriving Inhabited

namespace DisplayList

private def checkMask (lim : Limits) (m : Mask) (growth : Nat := 0) : Result Unit :=
  lim.check .side (max m.w m.h + growth)

private def checkClip (lim : Limits) (level used : Nat) (c : Clip) : Result Nat := do
  lim.check .treeDepth level
  lim.check .nodes (used + 1)
  match c with
  | .rect _ => return used + 1
  | .mask m => checkMask lim m; return used + 1
  | .both a b =>
    lim.check .children 2
    let n ← checkClip lim (level + 1) (used + 1) a
    checkClip lim (level + 1) n b

private def checkPaint : Paint → Result Unit
  | .solid _ => .ok ()
  | .gradient g => do
    if !(List.zipWith (fun a b : Rat × Rgba => decide (a.1 ≤ b.1)) g.stops g.stops.tail).all id then
      throw (.invalidArgument "gradient stops must be nondecreasing")

private def checkRound (radius : Len) (paint : Paint) : Result Unit := do
  if radius < 0 then throw (.invalidArgument "negative corner radius")
  checkPaint paint

private def outlinePoints (path : Path) : Nat :=
  path.cmds.foldl (fun n cmd => n + match cmd with
    | .moveTo _ | .lineTo _ => 1
    | .quadTo .. => 2
    | .cubicTo .. => 3
    | .close => 0) 0

mutual
private def checkNode (lim : Limits) (level used : Nat) (d : DisplayList) : Result Nat := do
  let n := used + 1
  lim.check .treeDepth level
  lim.check .nodes n
  match d with
  | .fill _ _ p | .stroke _ _ p => checkPaint p; return n
  | .roundedRect _ r p => checkRound r p; return n
  | .border _ r w p =>
    if w < 0 then throw (.invalidArgument "negative border width")
    checkRound r p
    return n
  | .shadow m s => checkMask lim m (2 * s.radius); return n
  | .image img _ => lim.check .imageSide (max img.w img.h); return n
  | .glyphRun gs p =>
    for g in gs do lim.check .glyphPoints (outlinePoints g.outline)
    checkPaint p
    return n
  | .clip c child =>
    lim.check .children 1
    let total ← checkClip lim (level + 1) n c
    checkNode lim (level + 1) total child
  | .transform _ child | .opacityGroup _ child =>
    lim.check .children 1
    checkNode lim (level + 1) n child
  | .container cs =>
    lim.check .children cs.length
    checkChildren lim (level + 1) n cs
termination_by structural d

private def checkChildren (lim : Limits) (level used : Nat) (cs : List DisplayList) : Result Nat :=
  match cs with
  | [] => .ok used
  | c :: rest => do
    let n ← checkNode lim level used c
    checkChildren lim level n rest
termination_by structural cs
end

/-- Check scene and clip-tree depth and size, fan-out, gradient ordering, dimensions of
raster payloads and glyph point counts. Scene and clip nodes share one node budget. -/
def validate (lim : Limits) (d : DisplayList) : Result Unit := do
  let _ ← checkNode lim 1 0 d
  pure ()

/-- One clipped group with at most one filled rectangle is within small limits. -/
theorem validate_fill {lim : Limits} (depth : 4 ≤ lim.treeDepth) (nodes : 5 ≤ lim.nodes)
    (children : 1 ≤ lim.children) (bounds : IRect) (ds : List DisplayList)
    (fill : ds = [] ∨ ∃ r c, ds = [.roundedRect r 0 (.solid c)]) :
    (DisplayList.clip (.rect bounds) (.container ds)).validate lim = .ok () ∧
    ∀ a, (DisplayList.clip (.rect bounds) (.opacityGroup a (.container ds))).validate lim = .ok () := by
  have level (n : Nat) (h : n ≤ 4) : lim.check .treeDepth n = .ok () :=
    (Limits.check_eq_ok_iff ..).mpr (Nat.le_trans h depth)
  have count (n : Nat) (h : n ≤ 5) : lim.check .nodes n = .ok () :=
    (Limits.check_eq_ok_iff ..).mpr (Nat.le_trans h nodes)
  have one (n : Nat) (h : n ≤ 1) : lim.check .children n = .ok () :=
    (Limits.check_eq_ok_iff ..).mpr (Nat.le_trans h children)
  have round (c : Rgba) : checkRound 0 (.solid c) = .ok () := rfl
  rcases fill with rfl | ⟨r,c,rfl⟩ <;> refine ⟨?_,fun a => ?_⟩ <;>
    simp [validate,checkNode,checkChildren,checkClip,level,count,one,round,bind,Except.bind,pure,
      Except.pure]

/-- A well-formed display list passes the executable validator under the given limits. -/
def WellFormed (lim : Limits) (d : DisplayList) : Prop := d.validate lim = .ok ()

instance (lim : Limits) (d : DisplayList) : Decidable (d.WellFormed lim) := by
  unfold WellFormed
  cases d.validate lim with
  | ok u => cases u; exact isTrue rfl
  | error e => exact isFalse (by intro h; cases h)

end DisplayList

end LeanGtk
