import LeanGtk.Text.Font.Glyf
import LeanGtk.Graphics.Path

/-!
# TrueType outlines (Plan.md §4.4 T-5)

Ported from SafePdf/Core/Font/TrueType.lean at
`c5e694d63eff613103037b9c273ecb072ad8a8ba`. Visit counts and decoded bytes accumulate
across siblings, including repeated and empty glyphs. Only ancestors are visited for cycle
detection. The depth counts component edges. Points are counted before inserting implicit
quadratic midpoints. The output uses font units with positive y up.
-/

namespace LeanGtk.Sfnt.Glyf

/-- Maximum number of visited records, including the root and empty records. -/
def maxOutlineCalls : Nat := 4096

private def roundDiv (p d : Int) : Int := (p + d / 2) / d

/-- Apply a component transform and offset to a point. -/
def Component.apply (cm : Component) (dx dy : Int) (p : Point) : Point :=
  { x := roundDiv (cm.a * p.x + cm.c * p.y) 16384 + dx,
    y := roundDiv (cm.b * p.x + cm.d * p.y) 16384 + dy, onCurve := p.onCurve }

/-- The offset of a component (`ARGS_ARE_XY_VALUES`, optionally scaled), or by point
matching parent point `arg1` against transformed child point `arg2`. -/
def Component.offset (cm : Component) (parent child : Array Point) : Option (Int × Int) :=
  if cm.flags &&& 2 != 0 then
    if cm.flags &&& 0x800 != 0 then
      let q := cm.apply 0 0 ⟨cm.arg1, cm.arg2, true⟩
      some (q.x, q.y)
    else some (cm.arg1, cm.arg2)
  else do
    let pp ← parent[cm.arg1.toNat]?
    let cp ← child[cm.arg2.toNat]?
    let q := cm.apply 0 0 cp
    some (pp.x - q.x, pp.y - q.y)

/-- Convert font units to exact path coordinates. -/
def Point.toPt (p : Point) : Pt := ⟨p.x, p.y⟩

/-- An implied on-curve point, preserving half units exactly. -/
def midPt (p q : Pt) : Pt := ⟨(p.x + q.x)/2, (p.y + q.y)/2⟩

/-- The segments of one closed quadratic contour (TrueType rules: two consecutive off-curve
points imply the on-curve point midway between them; a contour without on-curve points
starts at the midpoint of its first two points). At most `c.size + 2` segments. -/
def contourSegs (c : Contour) : Array PathCmd :=
  match c[0]? with
  | none => #[]
  | some p0 =>
    -- the start point and the index after it where the walk begins
    let start : Pt × Nat :=
      match c.findIdx? (·.onCurve) with
      | some i => ((c.getD i p0).toPt, i + 1)
      | none => (midPt p0.toPt (c.getD 1 p0).toPt, 1)
    let n := c.size
    -- walk `n` points cyclically from `start.2`, then close back to the start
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

/-- Shared expenditure, threaded left-to-right through the entire composite tree. -/
structure Work where
  calls : Nat := 0
  bytes : Nat := 0
  points : Nat := 0
  deriving Inhabited, Repr

/-- The flat index supports constant-time point attachment without rescanning siblings. -/
structure Expansion where
  contours : Array Contour
  flat : Array Point
  work : Work

private def attach (acc child : Expansion) (cm : Component) : Result Expansion := do
  let some (dx,dy) := cm.offset acc.flat child.flat
    | throw (.malformed "glyf" 0 "invalid point attachment")
  let placed := child.contours.map (·.map (cm.apply dx dy))
  return ⟨acc.contours ++ placed, placed.foldl (· ++ ·) acc.flat, child.work⟩

variable {lim : Limits} {n : Nat}

/-- Preflight component counts before allocating a component array. Each record has a
four-byte header, two or four argument bytes, and at most eight transform bytes. -/
def componentsFit (d : ByteArray) (stop : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | k + 1, pos =>
    if pos + 6 > stop then false else
    match u16At d pos with
    | none => false
    | some flags =>
      if flags &&& 0x20 == 0 then true else
      let args := if flags &&& 1 != 0 then 4 else 2
      let matrix := if flags &&& 8 != 0 then 2 else if flags &&& 0x40 != 0 then 4
        else if flags &&& 0x80 != 0 then 8 else 0
      componentsFit d stop k (pos + 4 + args + matrix)

/-- Expand one record. Check the budget before copying or decoding a glyph slice. -/
def outlineAux (f : Font lim n) : Nat → List Nat → Work → Nat → Result Expansion
  | 0, _, _, _ => .error (.limitExceeded .glyphDepth (lim.glyphDepth+1) lim.glyphDepth)
  | depth + 1, visited, spent, gid =>
    if gid ∈ visited then .error (.malformed "glyf" 0 "cyclic component") else
    if spent.calls ≥ maxOutlineCalls then .error (.malformed "glyf" 0 "visit budget exhausted")
    else do
      let some r := f.spans[gid]? | throw (.invalidArgument "glyph id out of range")
      let next := { spent with calls := spent.calls + 1, bytes := spent.bytes + (r.stop - r.start) }
      lim.check .fontBytes next.bytes
      if r.start + 2 ≤ r.stop && (i16At f.data r.start).getD 0 < 0 then
        if !componentsFit f.data r.stop (maxOutlineCalls - next.calls) (r.start + 10) then
          throw (.malformed "glyf" r.start "truncated components or visit budget exhausted")
      let g ← f.glyph gid
      match g.shape with
      | .empty => return ⟨#[], #[], next⟩
      | .simple cs =>
        let total := next.points + numPoints cs
        lim.check .glyphPoints total
        return ⟨cs, cs.flatMap id, {next with points := total}⟩
      | .composite comps =>
        comps.foldlM (init := (⟨#[], #[], next⟩ : Expansion)) fun acc cm => do
          let child ← outlineAux f depth (gid :: visited) acc.work cm.glyph
          attach acc child cm

/-- Depth exhaustion yields no outline. -/
theorem outlineAux_zero (f : Font lim n) (v : List Nat) (b : Work) (g : Nat) :
    outlineAux f 0 v b g = .error (.limitExceeded .glyphDepth (lim.glyphDepth+1) lim.glyphDepth) :=
  rfl

/-- A glyph already on the current composite path yields no outline. -/
theorem outlineAux_visited (f : Font lim n) (depth : Nat) (b : Work) (g : Nat)
    (v : List Nat) (h : g ∈ v) : (outlineAux f depth v b g).isOk = false := by
  cases depth with
  | zero => rfl
  | succ depth => simp only [outlineAux, h, ↓reduceIte]; rfl

/-- Exhausted visit budgets reject even empty glyphs. -/
theorem outlineAux_exhausted (f : Font lim n) (d : Nat) (v : List Nat) (b : Work)
    (g : Nat) (h : maxOutlineCalls ≤ b.calls) : (outlineAux f d v b g).isOk = false := by
  cases d with
  | zero => rfl
  | succ d => by_cases hv : g ∈ v <;> simp only [outlineAux, hv, h, ↓reduceIte] <;> rfl

/-- Validated, flattened contours and their closed quadratic path. -/
structure Outline (lim : Limits) (n gid : Nat) where
  contours : Array Contour
  work : Work
  path : Path
  validId : gid < n
  points : numPoints contours = work.points
  bounded : work.points ≤ lim.glyphPoints
  calls : 0 < work.calls ∧ work.calls ≤ maxOutlineCalls
  bytes : work.bytes ≤ lim.fontBytes
  exactPath : path.cmds = contours.flatMap contourSegs
  segments : path.cmds.size ≤ 3 * work.points

/-- Flatten one checked glyph into font units. Validate the output counts independently
of the recursive work checks and validate path size after adding implied points. -/
def Font.outline (f : Font lim n) (gid : Nat) : Result (Outline lim n gid) := do
  let e ← outlineAux f (lim.glyphDepth + 1) [] {} gid
  let w := e.work
  if h : gid < n ∧ numPoints e.contours = w.points ∧ w.points ≤ lim.glyphPoints ∧
      (0 < w.calls ∧ w.calls ≤ maxOutlineCalls) ∧ w.bytes ≤ lim.fontBytes then
    let path : Path := ⟨e.contours.flatMap contourSegs⟩
    if hs : path.cmds.size ≤ 3 * w.points then
      return ⟨e.contours, w, path, h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2,rfl,hs⟩
    else throw (.malformed "glyf" 0 "segment count mismatch")
  else throw (.malformed "glyf" 0 "outline count mismatch")

/-- Resolve a glyph directly to a quadratic path in font units. -/
def Font.glyphOutline (f : Font lim n) (gid : Nat) : Result Path := do
  return (← f.outline gid).path

end LeanGtk.Sfnt.Glyf
