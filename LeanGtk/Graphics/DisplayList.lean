import LeanGtk.Core.Depth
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

/-! ### The levels of an accepted drawing (Plan.md §4.1 S-4) -/

/-- What the check counts as one tree: the commands together with their clip regions. -/
instance : Nested (DisplayList ⊕ Clip) where
  kids
    | .inl (.clip c d) => [.inr c,.inl d]
    | .inl (.transform _ d) | .inl (.opacityGroup _ d) => [.inl d]
    | .inl (.container ds) => ds.map .inl
    | .inr (.both a b) => [.inr a,.inr b]
    | _ => []
  ends := ⟨sizeOf,fun t c mem => by
    rcases t with d | r
    · cases d with
      | clip r d =>
        rcases List.mem_cons.mp mem with rfl | mem
        · simp; omega
        · cases List.mem_singleton.mp mem; simp; omega
      | transform | opacityGroup => cases List.mem_singleton.mp mem; simp; omega
      | container ds =>
        obtain ⟨d,inside,rfl⟩ := List.mem_map.mp mem
        have := List.sizeOf_lt_of_mem inside
        simp; omega
      | _ => contradiction
    · cases r with
      | both a b =>
        rcases List.mem_cons.mp mem with rfl | mem
        · simp; omega
        · cases List.mem_singleton.mp mem; simp; omega
      | _ => contradiction⟩

/-- The number of levels of a drawing. A clip region is a level below its command. -/
def depth (d : DisplayList) : Nat := Nested.depth (.inl d : DisplayList ⊕ Clip)

/-- The number of commands and clip regions of a drawing. -/
def nodes (d : DisplayList) : Nat := Nested.nodes (.inl d : DisplayList ⊕ Clip)

private abbrev Within (lim : Limits) (level used total : Nat) (t : DisplayList ⊕ Clip) : Prop :=
  level + Nested.depth t ≤ lim.treeDepth + 1 ∧ used + Nested.nodes t = total ∧ total ≤ lim.nodes

private theorem within {lim : Limits} {level used total : Nat} {t : DisplayList ⊕ Clip}
    (here : level ≤ lim.treeDepth)
    (kids : ∀ c ∈ Nested.kids t, level + 1 + Nested.depth c ≤ lim.treeDepth + 1)
    (sum : used + 1 + ((Nested.kids t).map Nested.nodes).sum = total) (fit : total ≤ lim.nodes) :
    Within lim level used total t := by
  obtain ⟨room,eq⟩ : ∃ k, lim.treeDepth = level + k := ⟨lim.treeDepth - level,by omega⟩
  have : Nested.depth t ≤ room+1 := Nested.depth_le.mpr fun c mem => by have := kids c mem; omega
  refine ⟨by omega,?_,fit⟩
  rw [Nested.nodes_eq]; omega

private theorem checkClip_ok {lim : Limits} {level used total : Nat} {c : Clip}
    (ok : checkClip lim level used c = .ok total) : Within lim level used total (.inr c) := by
  induction c generalizing level used total with
  | rect | mask =>
    rw [checkClip.eq_def] at ok
    simp only [bind,Except.bind,pure,Except.pure] at ok
    split at ok <;> try contradiction
    rename_i h₁
    split at ok <;> try contradiction
    rename_i h₂
    have h₁ : level ≤ lim.treeDepth := (Limits.check_eq_ok_iff ..).mp h₁
    have h₂ : used + 1 ≤ lim.nodes := (Limits.check_eq_ok_iff ..).mp h₂
    repeat' split at ok
    all_goals first | contradiction | skip
    all_goals
      cases ok
      exact within h₁ (fun _ mem => (nomatch mem)) rfl h₂
  | both a b iha ihb =>
    rw [checkClip] at ok
    simp only [bind,Except.bind] at ok
    repeat' split at ok
    all_goals first | contradiction | skip
    rename_i h₁ _ _ h₂ _ _ _ _ _ one
    have h₁ : level ≤ lim.treeDepth := (Limits.check_eq_ok_iff ..).mp h₁
    have one := iha one
    have two := ihb ok
    refine within h₁ (fun c mem => ?_) ?_ two.2.2
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact one.1
      · cases List.mem_singleton.mp mem; exact two.1
    · simp only [Nested.kids,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      have := one.2.1; have := two.2.1; omega

mutual
private theorem checkNode_ok {lim : Limits} {level used total : Nat} (d : DisplayList)
    (ok : checkNode lim level used d = .ok total) : Within lim level used total (.inl d) := by
  rw [checkNode.eq_def] at ok
  simp only [bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i h₁
  split at ok <;> try contradiction
  rename_i h₂
  have h₁ : level ≤ lim.treeDepth := (Limits.check_eq_ok_iff ..).mp h₁
  have h₂ : used + 1 ≤ lim.nodes := (Limits.check_eq_ok_iff ..).mp h₂
  cases d with
  | clip c d =>
    dsimp only at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i one
    have one := checkClip_ok one
    have two := checkNode_ok d ok
    refine within h₁ (fun c mem => ?_) ?_ two.2.2
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact one.1
      · cases List.mem_singleton.mp mem; exact two.1
    · simp only [Nested.kids,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      have := one.2.1; have := two.2.1; omega
  | transform _ d | opacityGroup _ d =>
    dsimp only at ok
    split at ok <;> try contradiction
    have two := checkNode_ok d ok
    refine within h₁ (fun c mem => ?_) ?_ two.2.2
    · cases List.mem_singleton.mp mem; exact two.1
    · simp only [Nested.kids,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      have := two.2.1; omega
  | container ds =>
    dsimp only at ok
    split at ok <;> try contradiction
    have h := checkChildren_ok ds h₂ ok
    refine within h₁ (fun c mem => ?_) ?_ h.2.2
    · obtain ⟨d,inside,rfl⟩ := List.mem_map.mp mem
      exact h.1 d inside
    · simp only [Nested.kids,List.map_map]
      exact h.2.1
  | _ =>
    dsimp only at ok
    repeat' split at ok
    all_goals first | contradiction | skip
    all_goals
      cases ok
      exact within h₁ (fun _ mem => (nomatch mem)) rfl h₂
termination_by structural d

private theorem checkChildren_ok {lim : Limits} {level used total : Nat} (ds : List DisplayList)
    (fit : used ≤ lim.nodes) (ok : checkChildren lim level used ds = .ok total) :
    (∀ d ∈ ds, level + Nested.depth (.inl d : DisplayList ⊕ Clip) ≤ lim.treeDepth + 1) ∧
      used + (ds.map (Nested.nodes ∘ (Sum.inl : _ → DisplayList ⊕ Clip))).sum = total ∧ total ≤ lim.nodes := by
  match ds with
  | [] => rw [checkChildren] at ok; cases ok; exact ⟨fun _ mem => (nomatch mem),rfl,fit⟩
  | d :: rest =>
    rw [checkChildren] at ok
    simp only [bind,Except.bind] at ok
    split at ok <;> try contradiction
    rename_i one
    have one := checkNode_ok d one
    have two := checkChildren_ok rest one.2.2 ok
    refine ⟨fun c mem => ?_,?_,two.2.2⟩
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact one.1
      · exact two.1 c mem
    · have := one.2.1; have := two.2.1
      simp only [List.map_cons,List.sum_cons,Function.comp_apply] at *
      omega
termination_by structural ds
end

/-- An accepted drawing has at most `treeDepth` levels and `nodes` commands and clip regions. -/
theorem WellFormed.depth_le {lim : Limits} {d : DisplayList} (ok : d.WellFormed lim) :
    d.depth ≤ lim.treeDepth ∧ d.nodes ≤ lim.nodes := by
  simp only [WellFormed,validate,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · contradiction
  · rename_i done
    have := checkNode_ok d done
    unfold depth nodes
    omega

end DisplayList

end LeanGtk
