import LeanGtk.Layout.Viewport
import LeanGtk.Tree.Field
import LeanGtk.Style.Typography
import LeanGtk.Tree.Env
import LeanGtk.Tree.Cover
import LeanGtk.Tree.Composition
import LeanGtk.Layout.TextLeaf
import LeanGtk.Layout.Overlay
import LeanGtk.Layout.Target

/-! # Retained layout and presentation geometry (Plan.md §3.2, §4.5, §4.7 V-1, V-7)

Resolve each node's local environment before invoking the single-pass layout driver.
The retained tree remains the authority for identity, handlers and state. The output
uses absolute window coordinates, including the paragraph origin and inherited clip.
-/

namespace LeanGtk

/-- Retain the face selection independently of its semantic type size. -/
def Typography.font : Font → TypeStyle
  | .body => .body
  | .title => .title
  | .headline => .headline
  | .caption => .caption
  | .monospaced => .monospaced

/-- Parsed fonts are supplied by the caller, so measurement never depends on host fonts. -/
structure LayoutFonts (lim : Limits) where
  face : Font → Fallback lim
  size : Font → Len := fun f => Typography.base (Typography.font f)

variable {μ : Type} {lim : Limits}

/-- Use one parsed face for every semantic style. -/
def LayoutFonts.single (face : Face lim) : LayoutFonts lim :=
  { face := fun _ => { primary := face } }

/-- Inheritable view properties in effect at a node. Opacity is composited by the
painter at each group, while a zero-opacity ancestor makes the subtree invisible. -/
structure TreeStyle where
  font : Font := .body
  monospacedDigits : Bool := false
  foreground : Option Rgba := none
  foregroundToken : Option ColorToken := none
  tint : ColorToken := .accent
  buttonStyle : ButtonStyle := .standard
  hidden : Bool := false
  disabled : Bool := false
  deriving Inhabited

/-- Resolve local overrides, retaining the restrictions of all ancestors. -/
def TreeStyle.enter (s : TreeStyle) (p : NodeProps) : TreeStyle :=
  { font := p.font.getD s.font
    monospacedDigits := p.monospacedDigits || s.monospacedDigits
    foreground := if p.foregroundToken.isSome then none else p.foreground <|> s.foreground
    foregroundToken := if p.foreground.isSome then none else p.foregroundToken <|> s.foregroundToken
    tint := p.tint.getD s.tint
    buttonStyle := p.buttonStyle.getD s.buttonStyle
    hidden := s.hidden || p.hidden || p.opacity == 0
    disabled := s.disabled || p.disabled }

/-- One measured node per retained identity. The shaped leaf is reused after placement. -/
structure MeasuredTree (μ : Type) (lim : Limits) where
  source : Retained μ
  env : Env
  layoutEnv : LayoutEnv
  style : TreeStyle
  text : Option (TextLeaf lim)
  node : LayoutNode
  children : Array (MeasuredTree μ lim)

/-- A laid-out node with window-relative origin and text origin. A finite clip
includes every clipping ancestor and the node's own clip, if any. -/
structure LaidOut (μ : Type) (lim : Limits) where
  source : Retained μ
  env : Env
  style : TreeStyle
  box : Box
  origin : Point
  clip : Option Rect
  paragraph : Option (Paragraph lim)
  textOrigin : Point
  children : Array (LaidOut μ lim)
  /-- The picture that was drawn with this tree. A window puts it at the root of every view that it shows, so that the
  router of the pointer judges by what is really painted. Layout leaves it out. -/
  composition : Option Composition := none

/-- The already resolved identity, including any duplicate-key fallback. -/
def LaidOut.id (t : LaidOut μ lim) : NodeId := t.source.id

/-- Window-relative border box. -/
def LaidOut.frame (t : LaidOut μ lim) : Rect := .ofOriginSize t.origin t.box.size

/-- Portion of the frame inside all active clips, for hit testing. -/
def LaidOut.visibleFrame (t : LaidOut μ lim) : Rect :=
  match t.clip with
  | none => t.frame
  | some c => t.frame ∩ c

/-- Inspect a presented node by current child indices. -/
def LaidOut.locate (t : LaidOut μ lim) : List Nat → Option (LaidOut μ lim)
  | [] => some t
  | i :: rest => t.children[i]?.bind fun child => child.locate rest

/-- Check root identity and the full ordered identity sequence at every level. -/
def LaidOut.matchesTree (t : LaidOut μ lim) (r : Retained μ) : Bool := Id.run do
  if t.id != r.id || t.children.size != r.children.size then return false
  for child in t.children.attach, i in [:t.children.size] do
    let some src := r.children[i]? | return false
    if !child.val.matchesTree src then return false
  return true
termination_by sizeOf t
decreasing_by
  have h := Array.sizeOf_lt_of_mem child.property
  cases t
  simp at h ⊢
  omega

/-- The identity-bearing presentation and its original layout counters and diagnostics. -/
structure LayoutResult (μ : Type) (lim : Limits) where
  root : LaidOut μ lim
  pass : LayoutPass
  constraints : Constraints

namespace MeasuredTree

private def shapeText (fonts : LayoutFonts lim) (style : TreeStyle) (label : String) :
    Result (TextLeaf lim) := do
  let size := fonts.size style.font
  let leaf ← TextLeaf.ofString (fonts.face style.font) size label
  if !style.monospacedDigits || style.font == .monospaced then return leaf
  let mono ← shape (fonts.face .monospaced) size label
  let clusters := List.zipWith (fun a b =>
    ShapedCluster.mk (List.zipWith (fun x y => if x.char.isDigit then y else x)
      a.glyphs b.glyphs)) leaf.run.clusters mono.clusters
  return { leaf with run := { leaf.run with clusters } }

private def textFor (fonts : LayoutFonts lim) (style : TreeStyle) (r : Retained μ) :
    Result (Option (TextLeaf lim)) := do
  match r.kind with
  | .text => return some (← shapeText fonts style r.props.text)
  | .button =>
    let t ← shapeText fonts style r.props.label
    return some { t with alignment := .center }
  | .textField =>
    let label := if r.props.text.isEmpty then r.props.label else r.props.text
    return some (← shapeText fonts style (Field.singleLine label))
  | _ => return none

private def controlSize (s : Size) : Size :=
  ⟨max Target.minimum (s.w + 16), max Target.minimum (s.h + 8)⟩

private def textWidth (kind : NodeKind) (w : Len) : Len :=
  if kind == .text then w else max 0 (w - 16)

/-- The paragraph shared by measurement and placement of a button or field.
When the whole text fits, keep its natural hard breaks and align the block
inside any spare width, including the slack from the minimum target. -/
def controlParagraph (t : TextLeaf lim) (e : LayoutEnv) (field : Bool) (w : Len) :
    Paragraph lim :=
  let p := t.natural e
  let width := textWidth .button w
  if field || decide (p.contentWidth ≤ width) then p
  else Paragraph.layout p.run {p.style with width := some width}

/-- Origin of a control's text block relative to the actual target.
Wrapped lines already carry their own horizontal alignment. -/
def controlOffset (size : Size) (p : Paragraph lim) : Point :=
  let slack := max 0 (size.w - 16 - p.contentWidth)
  let dx := if p.style.width.isSome then 0 else
    match p.style.alignment with
    | .leading => 0
    | .center => Len.mk (slack.units / 2)
    | .trailing => slack
  ⟨8 + dx,max 0 (Len.mk ((size.h - p.size.h).units / 2))⟩

private def controlMeasure (t : TextLeaf lim) (field : Bool) (e : LayoutEnv)
    (c : Constraints) : Box :=
  let w := (c.constrain (controlSize (t.summary e).natural)).w
  let p := controlParagraph t e field w
  let size := c.constrain ⟨w, (controlSize p.size).h⟩
  let over := (!field && decide (textWidth .button w < p.contentWidth)) || decide (size.h < p.size.h)
  { size, overflow := over, clip := over,
    baseline := some ((controlOffset size p).y + p.metrics.baseline) }

/-- Label-bearing primitive used by buttons and both kinds of text field.
Composite widgets delegate their interactive labels to these same leaves. -/
def control (t : TextLeaf lim) (field : Bool) : LayoutNode :=
  .measured (fun e =>
    let xs := t.summary e
    { minimum := controlSize xs.minimum, natural := controlSize xs.natural })
    (controlMeasure t field)

private theorem control_layout (t : TextLeaf lim) (field : Bool) (e : LayoutEnv)
    (c : Constraints) :
    layout (control t field) e c = (controlMeasure t field e c).constrain c := by
  simp only [control, LayoutNode.measured, layout, layoutPass, LayoutNode.prepare,
    LayoutRule.prepare, LayoutPlan.checked]
  rfl

private theorem control_natural (t : TextLeaf lim) (field : Bool) (e : LayoutEnv) :
    ((control t field).intrinsic e).natural = controlSize (t.summary e).natural := by
  simp [control,LayoutNode.measured,LayoutNode.intrinsic,LayoutNode.prepare,LayoutRule.prepare]

private theorem max_units (x y : Len) : (max x y).units = max x.units y.units := by
  change (if x.units ≤ y.units then y else x).units = _
  split <;> omega

/-- At the measured natural size the label fits between all four padding
edges, even when the 24-pixel minimum adds slack. -/
theorem control_padding (t : TextLeaf lim) (field : Bool) (e : LayoutEnv) :
    let size := ((control t field).intrinsic e).natural
    let p := t.natural e
    let o := controlOffset size p
    8 ≤ o.x ∧ o.x + p.contentWidth + 8 ≤ size.w ∧
    4 ≤ o.y ∧ o.y + p.size.h + 4 ≤ size.h := by
  rw [control_natural]
  dsimp only [controlOffset,controlSize,TextLeaf.summary]
  have h₀ : (0 : Len).units = 0 := rfl
  have h₄ : (4 : Len).units = 256 := rfl
  have h₈ : (8 : Len).units = 512 := rfl
  have h₁₆ : (16 : Len).units = 1024 := rfl
  split
  · simp only [Len.le_iff,Len.units_add,Len.units_sub,max_units]; omega
  · split <;> simp only [Len.le_iff,Len.units_add,Len.units_sub,max_units] <;> omega

/-- At every scale, whenever the natural size fits, the actual layout uses
the entire natural paragraph with neither clipping nor overflow. -/
theorem control_fits (t : TextLeaf lim) (field : Bool) (e : LayoutEnv) (c : Constraints)
    (h : c.Fits ((control t field).intrinsic e).natural) :
    let b := layout (control t field) e c
    b.size = ((control t field).intrinsic e).natural ∧ b.clip = false ∧ b.overflow = false ∧
    controlParagraph t e field b.w = t.natural e := by
  rw [control_natural] at h
  rw [control_natural,control_layout]
  let size := controlSize (t.summary e).natural
  let p := t.natural e
  have width : p.contentWidth ≤ textWidth .button size.w := by
    dsimp [p,size,textWidth,controlSize,TextLeaf.summary]
    coord_omega Len
  have height : ¬size.h < p.size.h := by
    have h₈ : (8 : Len).units = 512 := rfl
    simp only [p,size,controlSize,TextLeaf.summary,Len.lt_iff,max_units,Len.units_add]
    omega
  have para : controlParagraph t e field size.w = p := by
    dsimp only [p] at width
    simp [controlParagraph,p,width]
  have same : c.constrain ⟨size.w,(controlSize p.size).h⟩ = size := c.constrain_eq h
  have enough : ¬textWidth .button size.w < p.contentWidth := by coord_omega Len
  dsimp only [size,p] at same para height enough
  simp only [controlMeasure,c.constrain_eq h,para,same,enough,height,decide_false,
    Bool.and_false,Bool.or_false,Box.constrain,Box.childrenFit,Box.w]
  simp

private theorem minimum_clamp (maxSize : MaxLen) (lo x : Len)
    (fits : maxSize.admits Target.minimum) (large : Target.minimum ≤ x) :
    Target.minimum ≤ maxSize.clamp lo x := by
  cases maxSize <;> simp only [MaxLen.admits,MaxLen.clamp,MaxLen.cap] at * <;> coord_omega Len

/-- L-9 for the actual label-bearing primitive under every feasible proposal.
Both the minimum and natural sizes account for the target before clamping. -/
theorem control_target (t : TextLeaf lim) (field : Bool) (e : LayoutEnv) (c : Constraints)
    (h : Target.Admits c) : Target.Meets (layout (control t field) e c).size := by
  rw [control_layout]
  change Target.Meets (c.constrain (controlMeasure t field e c).size)
  unfold controlMeasure
  dsimp only
  rw [Constraints.constrain_idem]
  constructor
  · apply minimum_clamp _ _ _ h.1
    apply minimum_clamp _ _ _ h.1
    dsimp only [controlSize]
    coord_omega Len
  · apply minimum_clamp _ _ _ h.2
    dsimp only [controlSize]
    coord_omega Len

/-- Every intrinsic natural size is itself a valid proposal, including empty
labels and very small scales for which the minimum target sets both axes. -/
theorem control_tight (t : TextLeaf lim) (field : Bool) (e : LayoutEnv) :
    let size := ((control t field).intrinsic e).natural
    (Constraints.tight size).Fits size := by
  have h : 0 ≤ Target.minimum := by decide
  rw [control_natural]
  simp only [controlSize,Constraints.tight,Constraints.Fits,MaxLen.admits]
  coord_omega Len

private def wrap (children : List LayoutNode) : LayoutNode :=
  match children with
  | [_] =>
    .mk ⟨fun _ xs => xs[0]?.getD {},
      fun _ xs c => LayoutPlan.checked xs c
        { proposals := xs.map fun _ => c
          finish := fun bs =>
            let b := bs[0]?.getD { size := ⟨0,0⟩ }
            { size := b.size, baseline := b.baseline } },
      fun _ _ _ => LayoutPlan.checked_sound _ _ _⟩ children
  | _ => .vstack children 0 .leading

-- The implicit grid has a single automatic column. Consecutive rows are
-- disjoint by construction, so they need no quadratic pairwise validation.
private def defaultGrid (n : Nat) : Grid where
  columns := #[.auto]
  rows := Array.replicate n .auto
  cells := ((List.range n).map fun i => GridCell.mk 0 i 1 1).toArray
  valid := by
    intro x hx
    simp only [List.mem_toArray, List.mem_map, List.mem_range] at hx
    obtain ⟨i,hi,rfl⟩ := hx
    simp [GridCell.Valid]
    omega
  apart := by
    rw [List.toList_toArray, List.pairwise_map]
    exact List.pairwise_lt_range.imp fun {_ _} h => Or.inr (.inr (.inl h))

private def policy (kind : NodeKind) (state : Value) (p : NodeProps) (text : Option (TextLeaf lim))
    (children : List LayoutNode) : Result LayoutNode := do
  match kind, children with
  | .text, [] | .button, [] | .textField, [] =>
    let some t := text | throw (.invalidArgument "missing text leaf")
    return if kind == .text then t.node else control t (kind == .textField)
  | .image, [] =>
    let some img := p.image | throw (.invalidArgument "missing image")
    let size : Size := ⟨.ofPx img.w,.ofPx img.h⟩
    return .leaf { natural := size, minimum := size }
  | .spacer, [] => return .spacer p.minimum p.flex
  | .padding, [child] => return child.insets p.padding
  | .frame, [child] => return .dynamic (fun e => { p.frame with rtl := e.rtl }) [child]
  | .overlay, [a,b] => return a.overlay b p.alignment
  | .background, [a,b] => return b.background a p.alignment
  | .hstack, _ => return .hstack children p.spacing p.alignment.vertical
  | .vstack, _ => return .vstack children p.spacing p.alignment.horizontal
  | .zstack, _ => return .zstack children p.alignment
  | .grid, _ =>
    if let some g := p.grid then return ← g.node children
    return ← (defaultGrid children.length).node children
  | .scrollView, _ =>
    let requested := match state with
      | .int units => Len.mk units
      | _ => 0
    return .scroll children requested
  | .custom _, [] =>
    if p.draw.isSome then return .leaf { natural := p.minimum }
    return wrap []
  | .group, _ | .stateful, _ | .environment, _ | .forEach, _ | .custom _, _ =>
    return wrap children
  | _, _ => throw (.invalidArgument "wrong number of children for view kind")

-- Only the local rule sees its override. Descendant policies have already captured
-- their own resolved contexts, so overrides cannot leak into later siblings.
private def localize (e : LayoutEnv) (clip : Bool) : LayoutNode → LayoutNode
  | .mk rule children =>
    .mk ⟨fun _ => rule.intrinsic e,
      fun _ xs c =>
        let plan := rule.plan e xs c
        { plan with finish := fun bs =>
          let b := plan.finish bs
          { b with clip := clip || b.clip } },
      fun _ xs c =>
        let h := rule.sound e xs c
        ⟨h.size_within, h.children_inside, h.each_child_once⟩⟩ children

/-- Measure a subtree with inherited style, depth and cumulative node budget. -/
def prepare (fonts : LayoutFonts lim) (r : Retained μ) (parent : Env)
    (inherited : TreeStyle) (level used : Nat) : Result (MeasuredTree μ lim × Nat) := do
  lim.check .treeDepth level
  lim.check .nodes (used + 1)
  lim.check .children r.children.size
  lim.check .paragraphBytes r.props.text.utf8ByteSize
  lim.check .paragraphBytes r.props.label.utf8ByteSize
  if let some img := r.props.image then lim.check .imageSide (max img.w img.h)
  let env := parent.enter r.props
  let layoutEnv ← env.toLayout
  let style := inherited.enter r.props
  let text ← textFor fonts style r
  let mut count := used + 1
  let mut children := #[]
  for child in r.children.attach do
    let (measured,n) ← prepare fonts child.val env style (level + 1) count
    children := children.push measured
    count := n
  let policyNode ← policy r.kind r.state r.props text (children.toList.map (·.node))
  let node := localize layoutEnv r.props.clipped policyNode
  return (⟨r,env,layoutEnv,style,text,node,children⟩,count)
termination_by sizeOf r
decreasing_by
  have h := Array.sizeOf_lt_of_mem child.property
  cases r
  simp at h ⊢
  omega

/-- Move an allocated origin once, before attaching the subtree and its clip. -/
def displace (t : MeasuredTree μ lim) (origin : Point) : Point :=
  origin + t.source.props.offset.getD ⟨0,0⟩

/-- Attach a measured node at its absolute presented origin without evaluating
handlers. Each child inherits this origin and then applies its own displacement.
The ancestor clip stays in window coordinates. -/
def attach (t : MeasuredTree μ lim) (box : Box) (origin : Point)
    (ancestor : Option Rect) : Result (LaidOut μ lim) := do
  if t.children.size != box.children.size then
    throw (.invalidArgument "layout changed child count")
  let frame := GRect.ofOriginSize origin box.size
  let clip := if box.clip then some ((ancestor.getD frame) ∩ frame) else ancestor
  let paragraph := t.text.map fun leaf =>
    if t.source.kind == .text then leaf.paragraph t.layoutEnv box.w
    else controlParagraph leaf t.layoutEnv (t.source.kind == .textField) box.w
  let offset := if t.source.kind == .text then ⟨0,0⟩ else
    (paragraph.map (controlOffset box.size)).getD ⟨0,0⟩
  let mut children := #[]
  for child in t.children.attach, p in box.children do
    let next ← attach child.val p.box (child.val.displace (origin + p.origin)) clip
    children := children.push next
  return ⟨t.source,t.env,t.style,box,origin,clip,paragraph,origin + offset,children,none⟩
termination_by sizeOf t
decreasing_by
  have h := Array.sizeOf_lt_of_mem child.property
  cases t
  simp at h ⊢
  omega

/-- Attachment preserves the allocated box and presented origin. The local
clip uses that displaced frame and the inherited clip. -/
theorem attach_geometry (t : MeasuredTree μ lim) (box : Box) (origin : Point)
    (ancestor : Option Rect) (out : LaidOut μ lim) (h : t.attach box origin ancestor = .ok out) :
    out.box = box ∧ out.origin = origin ∧
    out.clip = (if box.clip then some ((ancestor.getD out.frame) ∩ out.frame) else ancestor) := by
  rw [attach] at h
  simp only [bind,Except.bind,pure,Except.pure] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  exact ⟨rfl,rfl,rfl⟩

/-- Place the prepared tree once. Reject any mismatch between the retained and
presented identity trees before painting or dispatch. The optional initial clip
can restrict a window to its viewport without clipping other overflow by default. -/
def place (t : MeasuredTree μ lim) (c : Constraints) (origin : Point := ⟨0,0⟩)
    (clip : Option Rect := none) : Result (LayoutResult μ lim) := do
  let pass := layoutPass t.node t.layoutEnv c
  let root ← attach t pass.box (t.displace origin) clip
  if !root.matchesTree t.source then throw (.invalidArgument "layout changed identity order")
  return ⟨root,pass,c⟩

/-- Offsets affect the presented origin without modifying the layout pass
or any allocated child slot in its root box. -/
theorem place_geometry (t : MeasuredTree μ lim) (c : Constraints) (origin : Point)
    (clip : Option Rect) (out : LayoutResult μ lim) (h : t.place c origin clip = .ok out) :
    out.pass = layoutPass t.node t.layoutEnv c ∧ out.root.box = out.pass.box ∧
    out.root.origin = t.displace origin := by
  simp only [place,bind,Except.bind,pure,Except.pure] at h
  split at h
  · contradiction
  next root placed =>
    split at h
    · contradiction
    · cases h
      have g := t.attach_geometry _ _ _ root placed
      exact ⟨rfl,g.1,g.2.1⟩

/-- Every successful placement preserves the complete retained identity order. -/
theorem place_matches (t : MeasuredTree μ lim) (c : Constraints) (origin : Point)
    (clip : Option Rect) (out : LayoutResult μ lim)
    (h : t.place c origin clip = .ok out) : out.root.matchesTree t.source = true := by
  simp only [place, bind, Except.bind] at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · cases h
      simpa using (by assumption : (!LaidOut.matchesTree _ t.source) ≠ true)

end MeasuredTree

/-- What layout and paint need to know about a presented plain area (`Node.Area`). -/
structure LaidOut.Area (t : LaidOut μ lim) (r : Retained μ) (env : Env) : Prop where
  source : t.source = r
  env : t.env.bindings = env.bindings
  children : t.children = #[]
  paragraph : t.paragraph = none

/-- Convert a retained tree without rekeying it. Descendants see the nearest typed
environment and all inherited style overrides. The result can be resized repeatedly. -/
def Retained.toLayout (r : Retained μ) (fonts : LayoutFonts lim) (env : Env := {}) :
    Result (MeasuredTree μ lim) := do
  return (← MeasuredTree.prepare fonts r env {} 1 0).1

private theorem MeasuredTree.spacer_flat (size : Size) (weight : Nat) (e d : LayoutEnv) (cut : Bool)
    (c : Constraints) :
    (layoutPass (localize e cut (.spacer size weight)) d c).box.children = #[] := by
  unfold layoutPass
  simp only [localize,LayoutNode.spacer,LayoutNode.ofLayout,LayoutNode.dynamic]
  rw [LayoutNode.prepare]
  rfl

/-- A plain area can always be laid out where direction and text scale can be read. The fonts, the
constraints, the origin and the clip do not matter. -/
theorem Retained.area_placed (r : Retained μ) (area : r.shape.Area) (depth : 0 < lim.treeDepth)
    (nodes : 0 < lim.nodes) (fonts : LayoutFonts lim) (env : Env) {direction scale}
    (h₁ : env.read .layoutDirection = .ok direction) (h₂ : env.read .textScale = .ok scale)
    (c : Constraints) (origin : Point) (clip : Option Rect) :
    ∃ m out, r.toLayout fonts env = .ok m ∧ m.place c origin clip = .ok out ∧
      out.root.Area r env := by
  have depth : lim.check .treeDepth 1 = .ok () := (Limits.check_eq_ok_iff ..).mpr depth
  have nodes : lim.check .nodes (0+1) = .ok () := (Limits.check_eq_ok_iff ..).mpr nodes
  have zero (k : LimitKind) : lim.check k 0 = .ok () := (Limits.check_eq_ok_iff ..).mpr (Nat.zero_le _)
  have empty : "".utf8ByteSize = 0 := rfl
  have none : r.children = #[] := by
    have h := area.children
    rw [Retained.shape_children] at h
    exact Array.map_eq_empty_iff.mp h
  obtain ⟨kind,_,text,label,image,_,_,environment,_,_⟩ := area
  rw [Retained.shape] at kind text label image environment
  obtain ⟨id,props,handlers,key,initial,state,children⟩ := r
  obtain ⟨path,sort,tag⟩ := id
  dsimp only [Retained.kind] at kind text label image environment none
  subst kind none
  have same : env.enter props = env := by simp [Env.enter,environment]
  have layoutEnv : env.toLayout = .ok ⟨direction == .rtl,scale⟩ := by
    simp only [Env.toLayout,h₁,h₂,bind,Except.bind,pure,Except.pure]
  have prepared : ∃ m, Retained.toLayout ⟨⟨path,.spacer,tag⟩,props,handlers,key,initial,state,#[]⟩ fonts env =
      .ok m ∧ m.source = ⟨⟨path,.spacer,tag⟩,props,handlers,key,initial,state,#[]⟩ ∧ m.env = env ∧
        m.children = #[] ∧ m.text = none ∧ (layoutPass m.node m.layoutEnv c).box.children = #[] := by
    rw [Retained.toLayout,MeasuredTree.prepare]
    simp only [text,label,image,empty,depth,nodes,zero,same,layoutEnv,Array.size_empty,bind,Except.bind]
    exact ⟨_,rfl,rfl,rfl,rfl,rfl,MeasuredTree.spacer_flat ..⟩
  obtain ⟨⟨source,env',layoutEnv',style,words,node,children⟩,did,own,here,leaf,silent,flat⟩ := prepared
  dsimp only at own here leaf silent flat
  subst own here leaf silent
  have attached (m : MeasuredTree μ lim) (leaf : m.children = #[]) (silent : m.text = none)
      (bare : m.source.children = #[]) (box : Box) (flat : box.children = #[]) (at' : Point) :
      ∃ t : LaidOut μ lim, m.attach box at' clip = .ok t ∧ t.source = m.source ∧ t.env = m.env ∧
        t.children = #[] ∧ t.paragraph = none ∧ t.matchesTree m.source = true := by
    obtain ⟨source,env,layoutEnv,style,words,node,children⟩ := m
    obtain ⟨size,line,boxes,over,cut⟩ := box
    dsimp only at leaf silent bare flat
    subst leaf silent flat
    rw [MeasuredTree.attach]
    simp only [bind,Except.bind]
    refine ⟨_,rfl,rfl,rfl,rfl,rfl,?_⟩
    rw [LaidOut.matchesTree]
    simp [LaidOut.id,bare]
  let m : MeasuredTree μ lim :=
    ⟨⟨⟨path,.spacer,tag⟩,props,handlers,key,initial,state,#[]⟩,env',layoutEnv',style,.none,node,#[]⟩
  obtain ⟨t,put,a,b,x,y,fits⟩ := attached m rfl rfl rfl _ flat (m.displace origin)
  refine ⟨m,⟨t,layoutPass node layoutEnv' c,c⟩,did,?_,a,congrArg Env.bindings b,x,y⟩
  dsimp only [m] at put fits
  simp only [m,MeasuredTree.place,put,fits,bind,Except.bind]
  rfl

/-! ### The levels of a layout (Plan.md §4.1 S-4) -/

instance : Nested (MeasuredTree μ lim) where
  kids t := t.children.toList
  ends := ⟨sizeOf,fun t c mem => by
    have h := Array.sizeOf_lt_of_mem (Array.mem_toList_iff.mp mem)
    cases t
    simp at h ⊢
    omega⟩

instance : Nested (LaidOut μ lim) where
  kids t := t.children.toList
  ends := ⟨sizeOf,fun t c mem => by
    have h := Array.sizeOf_lt_of_mem (Array.mem_toList_iff.mp mem)
    cases t
    simp at h ⊢
    omega⟩

namespace MeasuredTree

-- A rule can drop its children or put another one first. It never nests them.
private theorem policy_kids {kind : NodeKind} {state : Value} {p : NodeProps}
    {text : Option (TextLeaf lim)} {children : List LayoutNode} {n : LayoutNode}
    (h : policy kind state p text children = .ok n) : ∀ c ∈ n.children, c ∈ children := by
  have wrapped (cs : List LayoutNode) : (wrap cs).children = cs := by
    unfold wrap
    split <;> rfl
  have grid {g : Grid} {cs : List LayoutNode} {n : LayoutNode} (h : g.node cs = .ok n) :
      n.children = cs := by
    unfold Grid.node at h
    split at h <;> cases h
    rfl
  unfold policy at h
  simp only [pure,Except.pure] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h
       first
        | (rw [wrapped]; exact fun _ mem => mem)
        | exact fun _ mem => mem
        | exact fun _ mem => (nomatch mem)
        | (intro c mem
           simp only [LayoutNode.children,LayoutNode.background,LayoutNode.dynamic,List.mem_cons,
             List.not_mem_nil,or_false] at mem ⊢
           exact mem.symm)
        | skip)
    | (rw [grid (by assumption)]; exact fun _ mem => mem)

private theorem localize_kids (e : LayoutEnv) (clip : Bool) (n : LayoutNode) :
    (localize e clip n).children = n.children := by cases n; rfl

private theorem prepare_depth {fonts : LayoutFonts lim} {r : Retained μ} {parent : Env}
    {inherited : TreeStyle} {level used total : Nat} {t : MeasuredTree μ lim}
    (h : prepare fonts r parent inherited level used = .ok (t,total)) :
    level + Nested.depth r ≤ lim.treeDepth + 1 ∧ used + Nested.nodes r = total ∧ total ≤ lim.nodes ∧
      Nested.depth t = Nested.depth r ∧ Nested.nodes t = Nested.nodes r ∧
      Nested.depth t.node ≤ Nested.depth r := by
  induction r using Nested.induct generalizing parent inherited level used total t with | step r ih =>
  rw [prepare] at h
  simp only [bind,Except.bind,pure,Except.pure] at h
  split at h <;> try contradiction
  rename_i deep
  split at h <;> try contradiction
  rename_i room
  have deep : level ≤ lim.treeDepth := (Limits.check_eq_ok_iff ..).mp deep
  have room : used + 1 ≤ lim.nodes := (Limits.check_eq_ok_iff ..).mp room
  repeat' split at h
  all_goals first | contradiction | skip
  all_goals
    rename_i loop _ node made
    cases h
    rw [← Array.forIn_toList] at loop
    have h := Nested.loop_ok (fun front (a : Nat × Array (MeasuredTree μ lim)) =>
        (∀ c ∈ front, level + 1 + Nested.depth c.val ≤ lim.treeDepth + 1) ∧
        used + 1 + (front.map fun c => Nested.nodes c.val).sum = a.1 ∧ a.1 ≤ lim.nodes ∧
        a.2.toList.map Nested.depth = front.map (fun c => Nested.depth c.val) ∧
        a.2.toList.map Nested.nodes = front.map (fun c => Nested.nodes c.val) ∧
        ∀ n ∈ a.2.toList, ∃ c ∈ front, Nested.depth n.node ≤ Nested.depth c.val)
      ⟨by simp,by simp,room,by simp,by simp,by simp⟩ (by
        intro front c a s _ h step
        split at step <;> cases step
        rename_i one
        have t := ih c.val (Array.mem_toList_iff.mpr c.property) one
        refine ⟨_,rfl,?_,?_,t.2.2.1,?_,?_,?_⟩
        · intro x mem
          rcases List.mem_append.mp mem with mem | mem
          · exact h.1 x mem
          · cases List.mem_singleton.mp mem
            exact t.1
        · simp only [List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil]
          omega
        · simp [h.2.2.2.1,t.2.2.2.1]
        · simp [h.2.2.2.2.1,t.2.2.2.2.1]
        · intro n mem
          rw [Array.toList_push] at mem
          rcases List.mem_append.mp mem with mem | mem
          · obtain ⟨c,mem,le⟩ := h.2.2.2.2.2 n mem
            exact ⟨c,List.mem_append_left _ mem,le⟩
          · cases List.mem_singleton.mp mem
            exact ⟨c,by simp,t.2.2.2.2.2⟩) loop
    have plain (f : Retained μ → Nat) :
        (r.children.attach.toList.map fun c => f c.val) = (Nested.kids r).map f := by simp [Nested.kids]
    rw [plain,plain] at h
    obtain ⟨k,eq⟩ : ∃ k, lim.treeDepth = level + k := ⟨lim.treeDepth - level,by omega⟩
    refine ⟨?_,?_,h.2.2.1,Nested.depth_congr h.2.2.2.1,Nested.nodes_congr h.2.2.2.2.1,?_⟩
    · have : Nested.depth r ≤ k+1 := Nested.depth_le.mpr fun c mem => by
        have : level + 1 + Nested.depth c ≤ lim.treeDepth + 1 :=
          h.1 ⟨c,Array.mem_toList_iff.mp mem⟩ (Array.mem_toList_iff.mpr (Array.mem_attach ..))
        omega
      omega
    · rw [Nested.nodes_eq]
      have := h.2.1
      omega
    · obtain ⟨d,eq⟩ : ∃ d, Nested.depth r = d+1 := ⟨Nested.depth r-1,by have := Nested.depth_pos r; omega⟩
      rw [eq]
      refine Nested.depth_le.mpr fun n mem => ?_
      have mem : n ∈ (localize _ _ node).children := mem
      rw [localize_kids] at mem
      obtain ⟨m,inside,rfl⟩ := List.mem_map.mp (policy_kids made n mem)
      obtain ⟨c,_,le⟩ := h.2.2.2.2.2 m inside
      have := Nested.depth_kid (t := r) (Array.mem_toList_iff.mpr c.property)
      omega

/-- Attachment follows the measured tree. It can add neither a level nor a node. -/
theorem attach_depth {t : MeasuredTree μ lim} {box : Box} {origin : Point} {ancestor : Option Rect}
    {out : LaidOut μ lim} (h : t.attach box origin ancestor = .ok out) :
    Nested.depth out ≤ Nested.depth t ∧ Nested.nodes out ≤ Nested.nodes t := by
  induction t using Nested.induct generalizing box origin ancestor out with | step t ih =>
  rw [attach] at h
  simp only [bind,Except.bind,pure,Except.pure] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i loop
  cases h
  rw [← Array.forIn_toList] at loop
  obtain ⟨front,rest,all,h⟩ := Nested.loop_front (fun (front : List {c // c ∈ t.children}) (a : Array (LaidOut μ lim) × Subarray (Placed Box)) =>
      (∀ n ∈ a.1.toList, ∃ c ∈ front, Nested.depth n ≤ Nested.depth c.val) ∧
      (a.1.toList.map Nested.nodes).sum ≤ (front.map fun c => Nested.nodes c.val).sum)
    ⟨by simp,by simp⟩ (by
      intro front c a s _ h step
      split at step
      · cases step; exact .inl rfl
      split at step <;> cases step
      rename_i one
      have t := ih c.val (Array.mem_toList_iff.mpr c.property) one
      refine .inr ⟨_,rfl,?_,?_⟩
      · intro n mem
        rw [Array.toList_push] at mem
        rcases List.mem_append.mp mem with mem | mem
        · obtain ⟨c,mem,le⟩ := h.1 n mem
          exact ⟨c,List.mem_append_left _ mem,le⟩
        · cases List.mem_singleton.mp mem
          exact ⟨c,by simp,t.1⟩
      · simp only [Array.toList_push,List.map_append,List.map_cons,List.map_nil,List.sum_append,
          List.sum_cons,List.sum_nil]
        have := h.2
        have := t.2
        omega) loop
  constructor
  · obtain ⟨d,eq⟩ : ∃ d, Nested.depth t = d+1 := ⟨Nested.depth t-1,by have := Nested.depth_pos t; omega⟩
    rw [eq]
    refine Nested.depth_le.mpr fun n mem => ?_
    obtain ⟨c,_,le⟩ := h.1 n mem
    have := Nested.depth_kid (t := t) (Array.mem_toList_iff.mpr c.property)
    omega
  · rw [Nested.nodes_eq,Nested.nodes_eq]
    have plain : (t.children.attach.toList.map fun c => Nested.nodes c.val) =
        (Nested.kids t).map Nested.nodes := by simp [Nested.kids]
    rw [← plain,all,List.map_append,List.sum_append]
    exact Nat.add_le_add_left (Nat.le_trans h.2 (Nat.le_add_right ..)) _

private theorem attach_source {t : MeasuredTree μ lim} {box : Box} {origin : Point}
    {ancestor : Option Rect} {out : LaidOut μ lim} (h : t.attach box origin ancestor = .ok out) :
    out.source = t.source := by
  rw [attach] at h
  simp only [bind,Except.bind,pure,Except.pure] at h
  split at h <;> try contradiction
  split at h <;> cases h
  rfl

private theorem prepare_source {fonts : LayoutFonts lim} {r : Retained μ} {parent : Env}
    {inherited : TreeStyle} {level used total : Nat} {t : MeasuredTree μ lim}
    (h : prepare fonts r parent inherited level used = .ok (t,total)) : t.source = r := by
  rw [prepare] at h
  simp only [bind,Except.bind,pure,Except.pure] at h
  repeat' split at h
  all_goals first | contradiction | (cases h; rfl)

/-- A placed tree has at most the levels and nodes of the measured one, and stands for the same retained
tree. -/
theorem place_depth {t : MeasuredTree μ lim} {c : Constraints} {origin : Point} {clip : Option Rect}
    {out : LayoutResult μ lim} (h : t.place c origin clip = .ok out) :
    out.root.source = t.source ∧
      Nested.depth out.root ≤ Nested.depth t ∧ Nested.nodes out.root ≤ Nested.nodes t := by
  simp only [place,bind,Except.bind,pure,Except.pure] at h
  split at h <;> try contradiction
  rename_i put
  split at h <;> cases h
  exact ⟨attach_source put,attach_depth put⟩

end MeasuredTree

/-- Layout accepts only a retained tree within `treeDepth` and `nodes`, whatever made it. The measured
tree has the same shape, and the nodes that the layout pass descends have at most as many levels: a
view kind adds none, not even an overlay, a background or a scroll view. -/
theorem Retained.toLayout_depth {r : Retained μ} {fonts : LayoutFonts lim} {env : Env}
    {out : MeasuredTree μ lim} (h : r.toLayout fonts env = .ok out) :
    Nested.Fits lim r ∧ out.source = r ∧
      Nested.depth out = Nested.depth r ∧ Nested.nodes out = Nested.nodes r ∧
      Nested.depth out.node ≤ Nested.depth r := by
  simp only [toLayout,bind,Except.bind,pure,Except.pure] at h
  split at h <;> try contradiction
  rename_i done
  cases h
  have := MeasuredTree.prepare_depth done
  exact ⟨⟨by omega,by omega⟩,MeasuredTree.prepare_source done,this.2.2.2⟩

/-! ### No place depends on a private text (review/PLAN.md §4b) -/

/-- A placed view with the private texts in it changed by `g`. -/
def LaidOut.cover (g : String → String) (t : LaidOut μ lim) : LaidOut μ lim :=
  {t with source := t.source.cover g,children := t.children.attach.map fun c => LaidOut.cover g c.val}
termination_by sizeOf t
decreasing_by
  have h := Array.sizeOf_lt_of_mem c.property
  cases t
  simp at h ⊢
  omega

theorem LaidOut.cover_eq (g : String → String) (t : LaidOut μ lim) :
    t.cover g = {t with source := t.source.cover g,children := t.children.map (LaidOut.cover g)} := by
  rw [LaidOut.cover]; simp

section
variable (g : String → String) (t : LaidOut μ lim)
@[simp] theorem LaidOut.cover_source : (t.cover g).source = t.source.cover g := by rw [LaidOut.cover_eq]
@[simp] theorem LaidOut.cover_id : (t.cover g).id = t.id := by simp [LaidOut.id]
@[simp] theorem LaidOut.cover_env : (t.cover g).env = t.env := by rw [LaidOut.cover_eq]
@[simp] theorem LaidOut.cover_style : (t.cover g).style = t.style := by rw [LaidOut.cover_eq]
@[simp] theorem LaidOut.cover_box : (t.cover g).box = t.box := by rw [LaidOut.cover_eq]
@[simp] theorem LaidOut.cover_origin : (t.cover g).origin = t.origin := by rw [LaidOut.cover_eq]
@[simp] theorem LaidOut.cover_clip : (t.cover g).clip = t.clip := by rw [LaidOut.cover_eq]
@[simp] theorem LaidOut.cover_textOrigin : (t.cover g).textOrigin = t.textOrigin := by rw [LaidOut.cover_eq]
@[simp] theorem LaidOut.cover_paragraph : (t.cover g).paragraph = t.paragraph := by rw [LaidOut.cover_eq]
/-- A composition changes no path and no identity. -/
theorem LaidOut.drawn_id (c : Option Composition) (path : List Nat) :
    (({t with composition := c} : LaidOut μ lim).locate path).map LaidOut.id = (t.locate path).map LaidOut.id := by
  cases path <;> rfl
/-- A composition adds no view. -/
theorem LaidOut.drawn_depth (c : Option Composition) :
    Nested.depth ({t with composition := c} : LaidOut μ lim) = Nested.depth t ∧
      Nested.nodes ({t with composition := c} : LaidOut μ lim) = Nested.nodes t :=
  ⟨Nested.depth_congr rfl,Nested.nodes_congr rfl⟩
/-- The composition of a view has no private text. -/
theorem LaidOut.cover_drawn (c : Option Composition) : ({t with composition := c} : LaidOut μ lim).cover g = {t.cover g with composition := c} := by
  rw [LaidOut.cover_eq,LaidOut.cover_eq]
@[simp] theorem LaidOut.cover_composition : (t.cover g).composition = t.composition := by rw [LaidOut.cover_eq]
@[simp] theorem LaidOut.cover_frame : (t.cover g).frame = t.frame := by simp [LaidOut.frame]
@[simp] theorem LaidOut.cover_visibleFrame : (t.cover g).visibleFrame = t.visibleFrame := by
  simp [LaidOut.visibleFrame]
@[simp] theorem LaidOut.cover_children : (t.cover g).children = t.children.map (LaidOut.cover g) := by
  rw [LaidOut.cover_eq]
end

namespace MeasuredTree

private def cover (g : String → String) (t : MeasuredTree μ lim) : MeasuredTree μ lim :=
  {t with source := t.source.cover g,children := t.children.attach.map fun c => cover g c.val}
termination_by sizeOf t
decreasing_by
  have h := Array.sizeOf_lt_of_mem c.property
  cases t
  simp at h ⊢
  omega

private theorem cover_eq (g : String → String) (t : MeasuredTree μ lim) :
    cover g t = {t with source := t.source.cover g,children := t.children.map (cover g)} := by
  rw [cover]; simp

section
variable (g : String → String) (t : MeasuredTree μ lim)
private theorem cover_source : (cover g t).source = t.source.cover g := by rw [cover_eq]
private theorem cover_env : (cover g t).env = t.env := by rw [cover_eq]
private theorem cover_layoutEnv : (cover g t).layoutEnv = t.layoutEnv := by rw [cover_eq]
private theorem cover_style : (cover g t).style = t.style := by rw [cover_eq]
private theorem cover_text : (cover g t).text = t.text := by rw [cover_eq]
private theorem cover_node : (cover g t).node = t.node := by rw [cover_eq]
private theorem cover_children : (cover g t).children = t.children.map (cover g) := by rw [cover_eq]
end

private theorem prepare_cover (g : String → String) (fonts : LayoutFonts lim) (r : Retained μ) (parent : Env)
    (inherited : TreeStyle) (level used : Nat) : prepare fonts (r.cover g) parent inherited level used =
      (prepare fonts r parent inherited level used).map fun x => (cover g x.1,x.2) := by
  induction r using Nested.induct generalizing parent inherited level used with | step r ih =>
  have words (style : TreeStyle) : textFor fonts style (r.cover g) = textFor fonts style r := by
    simp only [textFor,Retained.cover_kind,Retained.cover_props]
  rw [prepare,prepare]
  simp only [words,Retained.cover_kind,Retained.cover_props,Retained.cover_state,
    show (r.cover g).children.size = r.children.size by simp]
  refine bind_same fun _ => bind_same fun _ => bind_same fun _ => bind_same fun _ => bind_same fun _ => ?_
  have rest : ∀ (env : Env) (style : TreeStyle) (layoutEnv : LayoutEnv) (text : Option (TextLeaf lim)),
      (do
        let a ← forIn (r.cover g).children.attach (used+1,(#[] : Array (MeasuredTree μ lim))) fun child a => do
          let (measured,n) ← prepare fonts child.val env style (level + 1) a.1
          pure (.yield (n,a.2.push measured))
        let policyNode ← policy r.kind r.state r.props text (a.2.toList.map (·.node))
        pure ((⟨r.cover g,env,layoutEnv,style,text,localize layoutEnv r.props.clipped policyNode,a.2⟩ :
          MeasuredTree μ lim),a.1) : Result (MeasuredTree μ lim × Nat)) =
      Except.map (fun x => (cover g x.1,x.2)) (do
        let a ← forIn r.children.attach (used+1,(#[] : Array (MeasuredTree μ lim))) fun child a => do
          let (measured,n) ← prepare fonts child.val env style (level + 1) a.1
          pure (.yield (n,a.2.push measured))
        let policyNode ← policy r.kind r.state r.props text (a.2.toList.map (·.node))
        pure (⟨r,env,layoutEnv,style,text,localize layoutEnv r.props.clipped policyNode,a.2⟩,a.1)) := by
    intro env style layoutEnv text
    refine bind_cover (fun a : Nat × Array (MeasuredTree μ lim) => (a.1,a.2.map (cover g)))
      (loop_cover_of (c := Retained.cover g) (r.cover_children g) (by simp) fun x m _ a => ?_) fun a => ?_
    · simp only [ih x (Array.mem_toList_iff.mpr m)]
      cases prepare fonts x env style (level + 1) a.1 with
      | error => rfl
      | ok v => simp [Except.map,bind,Except.bind,pure,Except.pure,ForInStep.over]
    · have nodes : (a.2.map (cover g)).toList.map (·.node) = a.2.toList.map (·.node) := by simp [cover_node]
      simp only [nodes]
      refine bind_same fun _ => ?_
      simp only [pure,Except.pure,Except.map,cover_eq]
  split
  · refine bind_same fun _ => bind_same fun _ => bind_same fun _ => ?_
    exact rest ..
  · refine bind_same fun _ => bind_same fun _ => ?_
    exact rest ..

private theorem displace_cover (g : String → String) (t : MeasuredTree μ lim) (p : Point) :
    (cover g t).displace p = t.displace p := by simp [displace,cover_source]

private theorem attach_cover (g : String → String) (t : MeasuredTree μ lim) (box : Box) (origin : Point)
    (ancestor : Option Rect) : attach (cover g t) box origin ancestor =
      (attach t box origin ancestor).map (LaidOut.cover g) := by
  induction t using Nested.induct generalizing box origin ancestor with | step t ih =>
  rw [attach,attach]
  simp only [cover_source,cover_env,cover_layoutEnv,cover_style,cover_text,Retained.cover_kind,
    show (cover g t).children.size = t.children.size by simp [cover_children]]
  by_cases same : (t.children.size != box.children.size) = true
  · rw [ite_eq_left same,ite_eq_left same]; rfl
  rw [ite_eq_right same,ite_eq_right same]
  refine bind_cover (fun a : Array (LaidOut μ lim) × Subarray (Placed Box) => (a.1.map (LaidOut.cover g),a.2))
    (loop_cover_of (c := cover g) (cover_children g t) (by simp) fun x m _ a => ?_) fun a => ?_
  · dsimp only
    cases Std.Stream.next? a.2 with
    | none => rfl
    | some p =>
      simp only [ih x (Array.mem_toList_iff.mpr m),displace_cover]
      cases attach x p.1.box _ _ with
      | error => rfl
      | ok v => simp [Except.map,bind,Except.bind,pure,Except.pure,ForInStep.over]
  · simp only [pure,Except.pure,Except.map,LaidOut.cover_eq]

end MeasuredTree

/-- Which identities a placed view has does not depend on the private text. -/
theorem LaidOut.matches_cover (g : String → String) (t : LaidOut μ lim) (r : Retained μ) :
    (t.cover g).matchesTree (r.cover g) = t.matchesTree r := by
  induction t using Nested.induct generalizing r with | step t ih =>
  rw [LaidOut.matchesTree,LaidOut.matchesTree]
  simp only [LaidOut.cover_id,Retained.cover_id,
    show (t.cover g).children.size = t.children.size by simp,
    show (r.cover g).children.size = r.children.size by simp]
  split
  · rfl
  refine congrArg Id.run (congrArg (· >>= _)
    (loop_same (c := LaidOut.cover g) (t.cover_children g) fun x m _ a => ?_))
  cases Std.Stream.next? a.2 with
  | none => rfl
  | some p =>
    simp only [Retained.cover_children,Array.getElem?_map]
    cases r.children[p.1]? with
    | none => rfl
    | some src => simp only [Option.map_some,ih x (Array.mem_toList_iff.mpr m)]

/-- **A view is measured the same whatever its private text is.** -/
theorem Retained.toLayout_place_cover (g : String → String) (r : Retained μ) (fonts : LayoutFonts lim) (env : Env)
    (c : Constraints) (origin : Point) (clip : Option Rect) :
    ((r.cover g).toLayout fonts env >>= fun m => m.place c origin clip) =
      (r.toLayout fonts env >>= fun m => m.place c origin clip).map
        fun x => {x with root := x.root.cover g} := by
  simp only [Retained.toLayout,MeasuredTree.prepare_cover]
  cases MeasuredTree.prepare fonts r env {} 1 0 with
  | error => rfl
  | ok m =>
    simp only [Except.map,bind,Except.bind,pure,Except.pure,MeasuredTree.place,MeasuredTree.displace_cover,
      MeasuredTree.attach_cover,MeasuredTree.cover_node,MeasuredTree.cover_layoutEnv,MeasuredTree.cover_source]
    cases MeasuredTree.attach m.1 _ _ clip with
    | error => rfl
    | ok t =>
      simp only [LaidOut.matches_cover]
      split <;> rfl

/-! ## The text of every view (Plan.md §4.1 S-4, review/PLAN.md §7b) -/

/-- Each view of the tree has a paragraph within `paragraphBytes`, or none. -/
def LaidOut.Worded (t : LaidOut μ lim) : Prop :=
  ∀ u, Nested.Part t u → ∀ p, u.paragraph = some p → p.Few

/-- What is claimed for each node holds for the node itself and for the trees of its children. -/
private theorem part_cases {α : Type} [Nested α] {t u : α} (h : Nested.Part t u) :
    u = t ∨ ∃ c ∈ Nested.kids t, Nested.Part c u := by
  induction h with
  | self => exact .inl rfl
  | kid _ mem ih =>
    rcases ih with rfl | ⟨c,inside,part⟩
    · exact .inr ⟨_,mem,.self⟩
    · exact .inr ⟨c,inside,.kid part mem⟩

/-- The claim about a tree from the claim about its own paragraph and its children. -/
theorem LaidOut.Worded.node {t : LaidOut μ lim} (own : ∀ p, t.paragraph = some p → p.Few)
    (kids : ∀ c ∈ t.children, c.Worded) : t.Worded := by
  intro u part
  rcases part_cases part with rfl | ⟨c,mem,part⟩
  · exact own
  · exact kids c (Array.mem_toList_iff.mp mem) u part

/-- A child of such a tree is such a tree. -/
theorem LaidOut.Worded.child {t c : LaidOut μ lim} (h : t.Worded) (mem : c ∈ t.children) : c.Worded :=
  fun u part => h u (part.up (Array.mem_toList_iff.mpr mem))

/-- A composition changes no text. -/
theorem LaidOut.Worded.drawn {t : LaidOut μ lim} (few : t.Worded) (c : Option Composition) :
    ({t with composition := c} : LaidOut μ lim).Worded :=
  .node (fun p eq => few t .self p eq) fun _ mem => few.child mem

namespace MeasuredTree

private theorem controlParagraph_few {t : TextLeaf lim} (h : t.run.Few) (e : LayoutEnv) (field : Bool) (w : Len) :
    (controlParagraph t e field w).Few := by
  have natural : (t.natural e).Few := Paragraph.layout_few (TextLeaf.scaled_few h e) _
  unfold controlParagraph
  dsimp only
  split
  · exact natural
  · exact Paragraph.layout_few natural.run _

private theorem zip_records (f : ShapedGlyph lim → ShapedGlyph lim → ShapedGlyph lim)
    (xs ys : List (ShapedCluster lim)) :
    ((List.zipWith (fun a b => ShapedCluster.mk (List.zipWith f a.glyphs b.glyphs)) xs ys).flatMap
      ShapedCluster.glyphs).length ≤ (xs.flatMap ShapedCluster.glyphs).length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys =>
      have := ih ys
      simp only [List.zipWith_cons_cons,List.flatMap_cons,List.length_append,List.length_zipWith]
      omega

private theorem shapeText_few {fonts : LayoutFonts lim} {style : TreeStyle} {label : String} {t : TextLeaf lim}
    (h : shapeText fonts style label = .ok t) : t.run.Few := by
  have leaf {f : Fallback lim} {size : Len} {s : String} {t : TextLeaf lim}
      (h : TextLeaf.ofString f size s = .ok t) : t.run.Few := by
    simp only [TextLeaf.ofString,bind,Except.bind,pure,Except.pure] at h
    split at h <;> cases h
    exact shape_few (by assumption)
  simp only [shapeText,bind,Except.bind,pure,Except.pure] at h
  split at h <;> try contradiction
  rename_i first
  have first := leaf first
  split at h
  · cases h; exact first
  · split at h <;> cases h
    exact ⟨Nat.le_trans (zip_records ..) first.1,
      Nat.le_trans (by rw [List.length_zipWith]; exact Nat.min_le_left ..) first.2⟩

private theorem textFor_few {fonts : LayoutFonts lim} {style : TreeStyle} {r : Retained μ} {t : TextLeaf lim}
    (h : textFor fonts style r = .ok (some t)) : t.run.Few := by
  simp only [textFor,bind,Except.bind,pure,Except.pure] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h; done)
    | (rename_i shaped
       cases h
       exact (shapeText_few shaped :))

private theorem prepare_few {fonts : LayoutFonts lim} {r : Retained μ} {parent : Env}
    {inherited : TreeStyle} {level used total : Nat} {t : MeasuredTree μ lim}
    (h : prepare fonts r parent inherited level used = .ok (t,total)) :
    ∀ u, Nested.Part t u → ∀ leaf, u.text = some leaf → leaf.run.Few := by
  induction r using Nested.induct generalizing parent inherited level used total t with | step r ih =>
  rw [prepare] at h
  simp only [bind,Except.bind,pure,Except.pure] at h
  repeat' split at h
  all_goals first | contradiction | skip
  all_goals
    rename_i text shaped _ _ loop _ _ _
    cases h
    rw [← Array.forIn_toList] at loop
    have kids := Nested.loop_ok (fun _ (a : Nat × Array (MeasuredTree μ lim)) =>
        ∀ c ∈ a.2.toList, ∀ u, Nested.Part c u → ∀ leaf, u.text = some leaf → leaf.run.Few)
      (by simp) (by
        intro front c a s _ h step
        split at step <;> cases step
        rename_i one
        refine ⟨_,rfl,fun n mem => ?_⟩
        rw [Array.toList_push] at mem
        rcases List.mem_append.mp mem with mem | mem
        · exact h n mem
        · cases List.mem_singleton.mp mem
          exact ih c.val (Array.mem_toList_iff.mpr c.property) one) loop
    intro u part leaf has
    rcases part_cases part with rfl | ⟨c,mem,part⟩
    · cases has
      exact textFor_few shaped
    · exact kids c mem u part leaf has

private theorem attach_worded {t : MeasuredTree μ lim} {box : Box} {origin : Point} {ancestor : Option Rect}
    {out : LaidOut μ lim} (texts : ∀ u, Nested.Part t u → ∀ leaf, u.text = some leaf → leaf.run.Few)
    (h : t.attach box origin ancestor = .ok out) : out.Worded := by
  induction t using Nested.induct generalizing box origin ancestor out with | step t ih =>
  rw [attach] at h
  simp only [bind,Except.bind,pure,Except.pure] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i loop
  cases h
  rw [← Array.forIn_toList] at loop
  obtain ⟨_,_,_,kids⟩ := Nested.loop_front (fun _ (a : Array (LaidOut μ lim) × Subarray (Placed Box)) =>
      ∀ c ∈ a.1.toList, c.Worded) (by simp) (by
      intro front c a s _ h step
      split at step
      · cases step; exact .inl rfl
      split at step <;> cases step
      rename_i one
      have mem : c.val ∈ Nested.kids t := Array.mem_toList_iff.mpr c.property
      refine .inr ⟨_,rfl,fun n inside => ?_⟩
      rw [Array.toList_push] at inside
      rcases List.mem_append.mp inside with inside | inside
      · exact h n inside
      · cases List.mem_singleton.mp inside
        exact ih c.val mem (fun u part => texts u (part.up mem)) one) loop
  refine .node ?_ fun c mem => kids c (Array.mem_toList_iff.mpr mem)
  intro p eq
  dsimp only at eq
  obtain ⟨leaf,has,rfl⟩ := Option.map_eq_some_iff.mp eq
  have few := texts t .self leaf has
  split
  · exact TextLeaf.paragraph_few few ..
  · exact controlParagraph_few few ..

end MeasuredTree

/-- S-4. Layout refuses every text over the limit, so each paragraph of a placed tree is within it. -/
theorem Retained.toLayout_worded {r : Retained μ} {fonts : LayoutFonts lim} {env : Env}
    {m : MeasuredTree μ lim} {c : Constraints} {origin : Point} {clip : Option Rect} {out : LayoutResult μ lim}
    (measured : r.toLayout fonts env = .ok m) (placed : m.place c origin clip = .ok out) : out.root.Worded := by
  simp only [toLayout,bind,Except.bind,pure,Except.pure] at measured
  split at measured <;> try contradiction
  rename_i done
  cases measured
  simp only [MeasuredTree.place,bind,Except.bind,pure,Except.pure] at placed
  split at placed <;> try contradiction
  rename_i put
  split at placed <;> cases placed
  exact MeasuredTree.attach_worded (MeasuredTree.prepare_few done) put

end LeanGtk
