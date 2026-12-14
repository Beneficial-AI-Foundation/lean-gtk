import LeanGtk.Layout.Viewport
import LeanGtk.Tree.Field
import LeanGtk.Style.Typography
import LeanGtk.Tree.Env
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
  return ⟨t.source,t.env,t.style,box,origin,clip,paragraph,origin + offset,children⟩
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

/-- Convert a retained tree without rekeying it. Descendants see the nearest typed
environment and all inherited style overrides. The result can be resized repeatedly. -/
def Retained.toLayout (r : Retained μ) (fonts : LayoutFonts lim) (env : Env := {}) :
    Result (MeasuredTree μ lim) := do
  return (← MeasuredTree.prepare fonts r env {} 1 0).1

end LeanGtk
