import LeanGtk.Tree.Scroll
import LeanGtk.Tree.ControlMotion
import LeanGtk.Style.Theme
import LeanGtk.Tree.ToLayout
import LeanGtk.Layout.Snap
import LeanGtk.Text.Render

/-! # Retained paint and device-space containment (Plan.md §4.5 L-2, §4.3 R-1)

Snap absolute frame edges. Glyphs retain subpixel placement and can overhang a
layout box. The hull of the frame, ink and child extents is clipped by the
accumulated layout clip. Each emitted subtree has its own device clip, so the
same subtree can also be repainted in isolation.
-/

local notation "⟦" d "⟧" => LeanGtk.DisplayList.denote d

namespace LeanGtk

/-- Paint in document order with a cached device extent and group opacity. -/
structure PaintNode where
  id : NodeId
  frame : IRect
  clips : Bool
  extent : IRect
  own : List DisplayList
  opacity : UInt8
  children : Array PaintNode

/-- A subtree in its actual device-space context. -/
structure PaintedTree where
  root : PaintNode
  ancestor : Option IRect

namespace PaintedTree

/-- Restrict the extent by both clipping ancestors and the current clipping frame. -/
def visualBounds (t : PaintedTree) : IRect :=
  let r := if t.root.clips then t.root.extent ∩ t.root.frame else t.root.extent
  match t.ancestor with
  | none => r
  | some a => r ∩ a

/-- Inspect the paint of one subtree using the same path as layout. -/
def locate (t : PaintedTree) : List Nat → Option PaintedTree
  | [] => some t
  | i :: rest => t.root.children[i]?.bind fun c =>
      locate ⟨c, some t.visualBounds⟩ rest

/-- Apply partial opacity once, after drawing the node and its children. -/
def group (a : UInt8) (ds : List DisplayList) : DisplayList :=
  if a == 255 then .container ds else .opacityGroup a (.container ds)

private def compile (n : PaintNode) (ancestor : Option IRect) : DisplayList :=
  let bounds := visualBounds ⟨n,ancestor⟩
  let children := n.children.attach.map fun c => compile c.val (some bounds)
  .clip (.rect bounds) (group n.opacity (n.own ++ children.toList))
termination_by sizeOf n
decreasing_by
  have h := Array.sizeOf_lt_of_mem c.property
  cases n
  simp at h ⊢
  omega

/-- Actual drawing commands, including the root's device clip. -/
def displayList (t : PaintedTree) : DisplayList := compile t.root t.ancestor

/-- The children embedded in the list use the same context as subtree lookup. -/
theorem displayList_eq (t : PaintedTree) :
    t.displayList = .clip (.rect t.visualBounds) (group t.root.opacity (t.root.own ++
      t.root.children.toList.map fun c => displayList ⟨c, some t.visualBounds⟩)) := by
  rw [displayList, compile]
  simp [displayList]

/-- A clipping frame bounds its own paint and all of its descendants. -/
theorem inside_frame (t : PaintedTree) (h : t.root.clips) :
    t.visualBounds ⊆ t.root.frame := by
  intro p hp
  simp only [visualBounds, h, ↓reduceIte] at hp
  cases ha : t.ancestor <;> simp only [ha, GRect.contains_inter] at hp
  · exact hp.2
  · exact hp.1.2

/-- An inherited clip is never expanded. -/
theorem inside_ancestor (t : PaintedTree) (a : IRect) (h : t.ancestor = some a) :
    t.visualBounds ⊆ a := by
  intro p hp
  simp only [visualBounds, h, GRect.contains_inter] at hp
  exact hp.2

/-- Any path from a clipping ancestor remains confined to its visual extent. -/
theorem inside (t u : PaintedTree) (path : List Nat) (h : t.locate path = some u) :
    u.visualBounds ⊆ t.visualBounds := by
  induction path generalizing t with
  | nil =>
    simp [locate] at h
    subst u
    exact fun _ hp => hp
  | cons i path ih =>
    rw [locate, Option.bind_eq_some_iff] at h
    obtain ⟨c, _, hc⟩ := h
    exact fun p hp => inside_ancestor ⟨c, some t.visualBounds⟩ _ rfl p (ih _ hc p hp)

/-- A changed pixel in the emitted list must be in the computed visual bounds. -/
theorem contains_ink (t : PaintedTree) (p : Px) (dst : Rgba)
    (h : ⟦t.displayList⟧ p dst ≠ dst) : t.visualBounds.contains ⟨p.1,p.2⟩ := by
  rw [displayList, compile, DisplayList.denote_clip_rect] at h
  split at h
  · next hc => exact hc
  · contradiction

end PaintedTree

variable {μ : Type} {lim : Limits}

namespace LaidOut

private def snap (s : Scale) (r : Rect) := s.snapRectAt ⟨0,0⟩ r

private def logical (r : IRect) : Rect :=
  ⟨.ofPx r.x0, .ofPx r.y0, .ofPx r.x1, .ofPx r.y1⟩

private def scaled (s : Scale) (text : TextPaint) : TextPaint :=
  let m := Aff.scale s.factor s.factor
  { text with glyphs := text.glyphs.map fun g => { g with placement := g.placement * m } }

private def imageAt (frame : IRect) (img : Image) : DisplayList :=
  let sx := ((frame.x1 - frame.x0 : Int) : Rat) / img.w
  let sy := ((frame.y1 - frame.y0 : Int) : Rat) / img.h
  .transform ⟨sx,0,0,sy,frame.x0,frame.y0⟩ (.image img .bilinear)

-- Focus draws independently of the input owner. During a fade-out the
-- previous owner can still have a visible ring, but never a selection.
private def ringVisible (state : ControlState) (sample : Option ControlMotion.Values) : Bool :=
  match sample with
  | some v => v.focus != 0
  | none => state.focused

private def ringColor (sample : Option ControlMotion.Values) (color : Rgba)
    (base : Rgba := .transparent) : Rgba :=
  match sample with
  | some v => v.ring color base
  | none => color

private def decoration (t : LaidOut μ lim) (s : Scale) (frame : IRect)
    (input : ControlInput) (sample : Option ControlMotion.Values) : Result (List DisplayList × Rgba) := do
  let dark := (← t.env.read .colorScheme) == .dark
  let strong := (← t.env.read .contrast) == .increased
  let button := t.source.kind == .button
  let field := t.source.kind == .textField
  let control := button || field
  let theme := Theme.select dark strong
  let state := input.resolve t.id t.style.disabled
  -- The switch's On/Off word and accessible value always reflect the
  -- binding. Only its standard/prominent palette interpolates.
  let checked := if button && t.source.props.accessibilityRole == some .switch then
      t.source.props.checked else none
  let colors := match sample with
    | none => state.colors theme t.style.buttonStyle t.style.tint
    | some v => v.colors state theme t.style.buttonStyle t.style.tint checked
  let fill := t.source.props.background <|> t.source.props.backgroundToken.map theme.color <|>
    (if control then some (if button then colors.background else theme.color .field) else none)
  let radius := if control then Len.ofRat (5 * s.factor) else 0
  let width := max 1 (Len.ofRat (s.factor * (if strong then 2 else 1)))
  let mut ds := []
  if let some color := fill then
    ds := [DisplayList.roundedRect (logical frame) radius (.solid color)]
  if control then
    let stroke := if button then colors.border
      else if ringVisible state sample then
        ringColor sample (theme.color .focusRing) (theme.color .boundary)
      else theme.color .boundary
    ds := ds ++ [.border (logical frame) radius width (.solid stroke)]
  if button && ringVisible state sample then
    let inset := max 1 (Len.ofRat (2 * s.factor))
    let ring := (logical frame).inset (.uniform inset)
    let defaultRing := if colors.background == theme.color .control || colors.background == .transparent ||
        colors.background == theme.color .surface then theme.color .focusRing else colors.foreground
    let explicit := t.style.foreground <|> t.style.foregroundToken.map theme.color
    let color := if t.source.props.background.isSome || t.source.props.backgroundToken.isSome then
        explicit.getD defaultRing else defaultRing
    ds := ds ++ [.border ring (max 0 (radius - inset)) width (.solid (ringColor sample color))]
  let dim := t.style.disabled || (field && t.source.props.text.isEmpty)
  let ink := if button then colors.foreground else theme.color (if dim then .secondary else .primary)
  return (ds, (t.style.foreground <|> t.style.foregroundToken.map theme.color).getD ink)

/-- Compile visible presentation state with a certificate for identity, frame and clip. -/
def buildPaint (t : LaidOut μ lim) (s : Scale) (input : ControlInput)
    (samples : NodeId → Option ControlMotion.Values := fun _ => none) :
    Result { n : PaintNode // n.id = t.id ∧ n.frame = snap s t.frame ∧ n.clips = t.box.clip } := do
  let frame := snap s t.frame
  let sample := if t.style.disabled || t.style.hidden then none else samples t.id
  let (base, ink) ← decoration t s frame input sample
  let mut own := base
  let mut extent := if own.isEmpty then GRect.empty else frame
  let custom := match t.source.props.editor with
    | none => t.source.props.draw
    | some editor =>
      let active := (input.resolve t.id t.style.disabled).focused
      let visual := if t.style.disabled then none else input.editors.lookup t.id
      some (editor.paint visual active t.box.size)
  if let some draw := custom then
    own := own ++ [.clip (.rect frame) (draw frame s ink)]
    extent := extent ∪ frame
  if let some img := t.source.props.image then
    if t.source.kind == .image then
      own := own ++ [imageAt frame img]
      extent := extent ∪ frame
  if let some p := t.paragraph then
    if t.source.kind == .textField then
      let dark := (← t.env.read .colorScheme) == .dark
      let strong := (← t.env.read .contrast) == .increased
      let focused := (input.resolve t.id t.style.disabled).focused
      let selection := if focused then input.selection else none
      let ops ← Field.paint p t.frame t.textOrigin s (Theme.select dark strong) ink selection
      own := own ++ [ops]
      extent := extent ∪ frame
    else
      let text := scaled s (← p.paint (.solid ink) t.textOrigin)
      own := own ++ [text.displayList]
      extent := extent ∪ text.inkBounds
  if t.source.kind == .scrollView then
    let theme := Theme.select ((← t.env.read .colorScheme) == .dark)
      ((← t.env.read .contrast) == .increased)
    let rtl := (← t.env.read .layoutDirection) == .rtl
    own := own ++ [Scroll.barPaint t.box t.origin s theme rtl]
    extent := extent ∪ frame
  if (t.source.handlers.onAdjust.isSome || t.source.kind == .scrollView) &&
      ringVisible (input.resolve t.id t.style.disabled) sample then
    let dark := (← t.env.read .colorScheme) == .dark
    let strong := (← t.env.read .contrast) == .increased
    let width := max 1 (Len.ofRat (s.factor * (if strong then 2 else 1)))
    let ring := ringColor sample ((Theme.select dark strong).color .focusRing)
    own := own ++ [.border (logical frame) 0 width (.solid ring)]
    extent := extent ∪ frame
  let mut children := #[]
  for c in t.children.attach do
    let child ← buildPaint c.val s input samples
    extent := extent ∪ (PaintedTree.mk child.val none).visualBounds
    children := children.push child.val
  if t.style.hidden then extent := .empty
  return ⟨⟨t.id, frame, t.box.clip, extent, own, t.source.props.opacity, children⟩, rfl,rfl,rfl⟩
termination_by sizeOf t
decreasing_by
  have h := Array.sizeOf_lt_of_mem c.property
  cases t
  simp at h ⊢
  omega

/-- Prepare a validated display tree, preserving clips even when starting at
an interior layout node. Supply `ControlMotion.lookup live session now` for
sparse interaction samples. Unrelated controls use the static painter.
Samples affect only ink, never placement, selection or focus ownership. -/
def paint (t : LaidOut μ lim) (scale : Scale := .one)
    (input : ControlInput := {})
    (samples : NodeId → Option ControlMotion.Values := fun _ => none) : Result PaintedTree := do
  let root ← buildPaint t scale input samples
  let out := PaintedTree.mk root.val (t.clip.map (snap scale))
  out.displayList.validate lim
  return out

/-- Once all live interaction channels finish, the entire paint result,
including validation errors, is identical to the ordinary static frame.
Active records belonging to prior lifetimes cannot change it. -/
theorem paint_inactive (t : LaidOut μ lim) (scale : Scale) (input : ControlInput)
    (live : List ControlMotion.Motion) (session : Lifecycle.Session μ) (now : Nat)
    (done : ∀ m ∈ live, ∀ id, Lifecycle.owner? session id = some m.target.owner →
      m.active now = false) :
    t.paint scale input (ControlMotion.lookup live session now) = t.paint scale input := by
  have empty : ControlMotion.lookup live session now = fun _ => none := by
    funext id
    cases h : ControlMotion.lookup live session now id with
    | none => rfl
    | some v =>
      obtain ⟨m,mem,owner,active,_⟩ := ControlMotion.lookup_live live session now id v h
      rw [done m mem id owner] at active
      contradiction
  rw [empty]

/-- Successful paint returns a checked display list with the actual accumulated
layout clip, current node identity and clipping frame. -/
theorem paint_spec (t : LaidOut μ lim) (scale : Scale) (out : PaintedTree)
    {input : ControlInput} {samples : NodeId → Option ControlMotion.Values}
    (h : t.paint scale input samples = .ok out) :
    out.displayList.WellFormed lim ∧ out.ancestor = t.clip.map (scale.snapRectAt ⟨0,0⟩) ∧
    out.root.id = t.id ∧ out.root.frame = scale.snapRectAt ⟨0,0⟩ t.frame ∧
    out.root.clips = t.box.clip := by
  simp only [paint, bind, Except.bind] at h
  split at h
  · contradiction
  · next root hr =>
    split at h
    · contradiction
    · next u hv =>
      cases u
      cases h
      exact ⟨hv, rfl, root.property⟩

/-- A plain area can always be painted where the color scheme and the contrast can be read, as long as
no key focus is on it. Four levels and five nodes of a display list are enough. -/
theorem Area.painted {t : LaidOut μ lim} {r : Retained μ} {env : Env} (h : t.Area r env)
    (area : r.shape.Area) (depth : 4 ≤ lim.treeDepth) (nodes : 5 ≤ lim.nodes)
    (children : 1 ≤ lim.children) {scheme contrast} (h₁ : env.read .colorScheme = .ok scheme)
    (h₂ : env.read .contrast = .ok contrast) (s : Scale) (input : ControlInput)
    (calm : input.focused = none) : ∃ out, t.paint s input = .ok out := by
  obtain ⟨kind,_,_,_,image,draw,editor,_,_,_⟩ := area
  rw [Retained.shape] at kind image draw editor
  dsimp only at kind image draw editor
  obtain ⟨rfl,same,leaf,silent⟩ := h
  have k : t.source.kind = .spacer := kind
  have same : t.env = env := by cases h : t.env; cases env; simp_all
  subst same
  have dull : (input.resolve t.id t.style.disabled).focused = false := by
    unfold ControlInput.resolve
    split <;> simp [calm]
  have no₁ : (NodeKind.spacer == .button) = false := rfl
  have no₂ : (NodeKind.spacer == .textField) = false := rfl
  have no₃ : (NodeKind.spacer == .scrollView) = false := rfl
  have deco (frame : IRect) : ∃ ds ink, decoration t s frame input none = .ok (ds,ink) ∧
      (ds = [] ∨ ∃ r c, ds = [.roundedRect r 0 (.solid c)]) := by
    simp only [decoration,h₁,h₂,k,no₁,no₂,Bool.or_false,Bool.false_and,Bool.or_self,
      Bool.false_eq_true,ite_false,bind,Except.bind,pure,Except.pure]
    split
    · exact ⟨_,_,rfl,.inr ⟨_,_,rfl⟩⟩
    · exact ⟨_,_,rfl,.inl rfl⟩
  obtain ⟨ds,ink,deco,fill⟩ := deco (snap s t.frame)
  have built : ∃ n, buildPaint t s input = .ok n ∧ n.val.own = ds ∧ n.val.children = #[] := by
    obtain ⟨source,env,style,box,origin,clip,paragraph,text,children⟩ := t
    dsimp only at leaf k image draw editor silent dull
    subst leaf silent
    rw [buildPaint]
    simp only [ite_self,deco,k,image,draw,editor,no₃,dull,ringVisible,Bool.and_false,
      Bool.false_eq_true,ite_false,bind,Except.bind,pure,Except.pure]
    have over {β : Type} (b : β) (f) :
        forIn (m := Except Error) (#[] : Array (LaidOut μ lim)).attach b f = .ok b := by simp; rfl
    rw [over]
    by_cases hide : style.hidden = true <;> simp only [hide,ite_true,ite_false,Bool.false_eq_true] <;>
      exact ⟨_,rfl,rfl,rfl⟩
  obtain ⟨n,built,own,none⟩ := built
  have fits : (PaintedTree.mk n.val (t.clip.map (snap s))).displayList.validate lim = .ok () := by
    rw [PaintedTree.displayList_eq,PaintedTree.group,own,none]
    have valid := fun b => DisplayList.validate_fill depth nodes children b ds fill
    split
    · simpa using (valid _).1
    · simpa using (valid _).2 _
  simp only [paint,built,fits,bind,Except.bind]
  exact ⟨_,rfl⟩

private theorem decoration_cover (g : String → String) (t : LaidOut μ lim) (s : Scale) (frame : IRect)
    (input : ControlInput) (sample : Option ControlMotion.Values) :
    decoration (t.cover g) s frame input sample = decoration t s frame input sample := by
  simp only [decoration,cover_env,cover_source,Retained.cover_kind,Retained.cover_props,cover_id,cover_style]

private theorem buildPaint_cover (g : String → String) (t : LaidOut μ lim) (s : Scale) (input : ControlInput)
    (samples : NodeId → Option ControlMotion.Values) :
    (buildPaint (t.cover g) s input samples).map Subtype.val = (buildPaint t s input samples).map Subtype.val := by
  induction t using Nested.induct with | step t ih =>
  have adjust : (t.source.cover g).handlers.onAdjust = t.source.handlers.onAdjust := by
    rw [Retained.cover_handlers]; rfl
  rw [buildPaint,buildPaint]
  simp only [decoration_cover,cover_env,cover_source,Retained.cover_kind,Retained.cover_props,cover_id,
    cover_style,cover_frame,cover_box,cover_origin,cover_textOrigin,cover_paragraph,adjust]
  have after {α β γ : Type} {δ : Type} {x : Result α} {k : α → Result β} {k' : α → Result γ} {φ : β → δ}
      {ψ : γ → δ} (h : ∀ a, (k' a).map ψ = (k a).map φ) : (x >>= k').map ψ = (x >>= k).map φ := by
    cases x with
    | error => rfl
    | ok a => exact h a
  have loop (start : IRect × Array PaintNode) :
      forIn (t.cover g).children.attach start (fun c a => do
        let child ← buildPaint c.val s input samples
        pure (.yield (a.1 ∪ (PaintedTree.mk child.val none).visualBounds,a.2.push child.val)) :
          _ → _ → Result (ForInStep (IRect × Array PaintNode))) =
      forIn t.children.attach start (fun c a => do
        let child ← buildPaint c.val s input samples
        pure (.yield (a.1 ∪ (PaintedTree.mk child.val none).visualBounds,a.2.push child.val))) := by
    refine loop_same (c := cover g) (t.cover_children g) fun x m _ a => ?_
    have one := ih x (Array.mem_toList_iff.mpr m)
    revert one
    cases buildPaint (cover g x) s input samples <;> cases buildPaint x s input samples <;>
      simp only [Except.map,bind,Except.bind,pure,Except.pure] <;> intro one
    · cases one; rfl
    · cases one
    · cases one
    · rw [Except.ok.inj one]
  have branch {β γ δ : Type} {c : Prop} [Decidable c] {x y : Result β} {x' y' : Result γ} {φ : β → δ}
      {ψ : γ → δ} (h : x'.map ψ = x.map φ) (h' : y'.map ψ = y.map φ) :
      (if c then x' else y').map ψ = (if c then x else y).map φ := by split <;> assumption
  simp only [loop]
  repeat' first
    | refine after fun _ => ?_
    | refine branch ?_ ?_
    | split
    | rfl

/-- **The picture of a view does not depend on its private text.** Nor does an error. -/
theorem paint_cover (g : String → String) (t : LaidOut μ lim) (s : Scale) (input : ControlInput)
    (samples : NodeId → Option ControlMotion.Values) :
    (t.cover g).paint s input samples = t.paint s input samples := by
  have same := buildPaint_cover g t s input samples
  unfold paint
  rw [cover_clip]
  revert same
  cases buildPaint (t.cover g) s input samples <;> cases buildPaint t s input samples <;> intro same
  · cases same; rfl
  · cases same
  · cases same
  · simp only [bind,Except.bind,Except.ok.inj same]

end LaidOut
namespace PaintedTree

open DisplayList

-- Build one coverage mask per shape or outline within the requested window.
-- Keep the prepared closure behind a constructor. Returning a function directly
-- lets arity expansion move every mask allocation into the pixel loop.
private structure Program where
  run : Px → Rgba → Rgba

private def blend (paint : Paint) (m : Mask) (p : Px) (dst : Rgba) : Rgba :=
  over₈ ((samplePaint Aff.id p paint).modulate (m.get p.1 p.2)) dst

-- Preserve call-by-value for recursive inputs, even after compiler inlining.
@[noinline] private def clipped (r : IRect) (op : Program) : Program :=
  ⟨fun p dst => if r.contains ⟨p.1,p.2⟩ then op.run p dst else dst⟩

@[noinline] private def translucent (a : UInt8) (op : Program) : Program :=
  ⟨fun p dst => over₈ ((op.run p Rgba.transparent).modulate a) dst⟩

private def prepare (w : IRect) (d : DisplayList) : Program :=
  match d with
  | .clip (.rect r) child => clipped r (prepare (w ∩ r) child)
  | .opacityGroup a child => translucent a (prepare w child)
  | .container cs =>
    let ops := cs.attach.map fun c => prepare w c.val
    ⟨fun p dst => ops.foldl (fun bg op => op.run p bg) dst⟩
  | .image img .nearest => ⟨fun p dst => over₈ (img.get p.1 p.2) dst⟩
  | .fill path rule paint =>
    ⟨blend paint (Raster.fill (edges {} Aff.id path) rule w)⟩
  | .stroke path style paint =>
    ⟨blend paint (Raster.fill (Raster.Stroke.strokePath {} Aff.id style path) .nonzero w)⟩
  | .roundedRect r radius paint =>
    if r.IsEmpty then ⟨fun _ dst => dst⟩ else
      ⟨blend paint (Raster.fill (edges {} Aff.id (Path.ofRoundedRect r radius)) .nonzero w)⟩
  | .border r radius width paint =>
    if r.IsEmpty ∨ width ≤ 0 then ⟨fun _ dst => dst⟩ else
      ⟨blend paint (Raster.fill (edges {} Aff.id (borderPath r radius width)) .evenOdd w)⟩
  | .glyphRun gs paint =>
    let ms := gs.toList.map fun g => TextPaint.glyphMask g w
    ⟨fun p dst => ms.foldl (fun bg m => blend paint m p bg) dst⟩
  | other => ⟨⟦other⟧⟩
termination_by sizeOf d
decreasing_by
  all_goals simp <;> try omega
  have h := List.sizeOf_lt_of_mem c.property
  omega

private theorem blend_fill (paint : Paint) (w : IRect) (es : Array Raster.Edge)
    (rule : FillRule) (p : Px) (dst : Rgba) (hw : w.contains ⟨p.1,p.2⟩) :
    blend paint (Raster.fill es rule w) p dst =
      draw {} p 255 dst (samplePaint Aff.id p paint) es rule := by
  have hp : (pixelBox p).contains ⟨p.1,p.2⟩ := by
    simp [pixelBox, GRect.contains]; omega
  simp only [blend, draw, Raster.fill_eq_spec, coverage, Raster.Coverage.spec, hw, hp,
    ↓reduceIte, Rgba.premulChan_opaque]

private theorem fold_programs (ps : List Program) (p : Px) (dst : Rgba) :
    ps.foldl (fun bg op => op.run p bg) dst =
      (ps.map fun op => op.run p).foldl (fun bg f => f bg) dst := by
  rw [List.foldl_map]

private theorem fold_denote (ds : List DisplayList) (p : Px) (dst : Rgba) :
    (ds.map fun d => ⟦d⟧ p).foldl (fun bg f => f bg) dst = ⟦container ds⟧ p dst := by
  induction ds generalizing dst with
  | nil => simp
  | cons d ds ih => rw [List.map_cons, List.foldl_cons, ih, denote_cons]

/-- Native-size pixel buffers need no rational inverse transform per pixel. -/
theorem nearest_id (img : Image) (p : Px) :
    sampleImage Aff.id p img .nearest = img.get p.1 p.2 := by
  have hx : (Gradient.pixelCentre p.1 p.2).x.floor = p.1 := roundHalf_intCast _
  have hy : (Gradient.pixelCentre p.1 p.2).y.floor = p.2 := roundHalf_intCast _
  have hi : Aff.id.inv = Aff.id := by
    rw [← Aff.mul_id Aff.id.inv, Aff.inv_mul]
    change (Aff.translate 0 0).det ≠ 0
    rw [Aff.det_translate]
    decide
  simp only [sampleImage, localPoint, hi, Aff.apply_id, hx, hy]
  split
  · rfl
  · next h => exact (Surface.get_of_not_inB (by
      simp only [GRect.contains, Surface.bounds] at h
      exact h)).symm

private theorem prepare_eq (w : IRect) (d : DisplayList) (p : Px)
    (hw : w.contains ⟨p.1,p.2⟩) : (prepare w d).run p = ⟦d⟧ p := by
  funext dst
  rw [prepare.eq_def]
  split <;> try dsimp only [clipped, translucent]
  · next r child =>
    rw [denote_clip_rect]
    split
    · next h => rw [prepare_eq _ child p ((GRect.contains_inter _ _ _).mpr ⟨hw,h⟩)]
    · rfl
  · next a child => rw [denote_opacityGroup, prepare_eq w child p hw]
  · next cs =>
    rw [fold_programs, ← fold_denote, List.map_map]
    have he : (cs.attach.map fun c => (prepare w c.val).run p) = cs.map fun c => ⟦c⟧ p := by
      calc
        _ = cs.attach.map fun c => ⟦c.val⟧ p :=
          List.map_congr_left fun c _ => prepare_eq w c.val p hw
        _ = _ := by simp
    exact congrArg (fun fs => List.foldl (fun bg f => f bg) dst fs) he
  · simp only [denote, eval, nearest_id, Rgba.modulate_full]
  · simp only [denote, eval]
    exact blend_fill _ _ _ _ _ _ hw
  · simp only [denote, eval]
    exact blend_fill _ _ _ _ _ _ hw
  · simp only [denote, eval]
    split
    · rfl
    · exact blend_fill _ _ _ _ _ _ hw
  · simp only [denote, eval]
    split
    · rfl
    · exact blend_fill _ _ _ _ _ _ hw
  · next gs paint =>
    simp only [denote, eval, ← Array.foldl_toList, List.foldl_map]
    generalize gs.toList = xs
    induction xs generalizing dst with
    | nil => rfl
    | cons g gs ih =>
      rw [List.foldl_cons, List.foldl_cons, ih, TextPaint.glyphMask, blend_fill _ _ _ _ _ _ hw]
termination_by sizeOf d
decreasing_by
  all_goals subst d; simp <;> try omega
  have h := List.sizeOf_lt_of_mem c.property
  omega

/-- Rasterize the prepared tree. Shapes and glyphs are flattened once per draw
and their masks are clipped to the surface and the current damage hull. -/
def render (t : PaintedTree) (clip : IRegion) (s : Surface) : Surface :=
  s.mapRegion clip (prepare (clip.bounds ∩ s.bounds) t.displayList).run

/-- The prepared path agrees byte for byte with the reference display list. -/
theorem render_eq (t : PaintedTree) (clip : IRegion) (s : Surface) :
    t.render clip s = LeanGtk.render t.displayList clip s := by
  apply Surface.ext_chanAt (by simp [render]) (by simp [render])
  intro x y k hk
  unfold render LeanGtk.render
  rw [Surface.chanAt_mapRegion _ _ _ _ _ hk, Surface.chanAt_mapRegion _ _ _ _ _ hk]
  split
  · next h =>
    have hw : (clip.bounds ∩ s.bounds).contains ⟨x,y⟩ :=
      (GRect.contains_inter _ _ _).mpr ⟨GRegion.contains_bounds _ _ h.1, h.2⟩
    rw [prepare_eq _ _ (x,y) hw]
  · rfl

/-- Raster containment of the actual output, with arbitrary input and damage. -/
theorem contains_pixel (t : PaintedTree) (clip : IRegion) (s : Surface) (p : Px)
    (h : (t.render clip s).get p.1 p.2 ≠ s.get p.1 p.2) :
    t.visualBounds.contains ⟨p.1,p.2⟩ := by
  rw [render_eq, render_eq_denote] at h
  split at h
  · exact t.contains_ink p _ h
  · contradiction

/-! ### The levels of a drawing (Plan.md §4.1 S-4) -/

instance : Nested (PaintNode) where
  kids t := t.children.toList
  ends := ⟨sizeOf,fun t c mem => by
    have h := Array.sizeOf_lt_of_mem (Array.mem_toList_iff.mp mem)
    cases t
    simp at h ⊢
    omega⟩

-- A claim about every success of a stage. The join points of a long `do` block are proved once each.
private def Post {α : Type} (P : α → Prop) (r : Result α) : Prop := ∀ v, r = .ok v → P v

private theorem Post.bind {α β : Type} {P : β → Prop} {x : Result α} {f : α → Result β}
    (h : ∀ v, x = .ok v → Post P (f v)) : Post P (x >>= f) := by
  intro v ok
  cases x with
  | error => contradiction
  | ok a => exact h a rfl v ok

private theorem buildPaint_post {μ : Type} {lim : Limits} {P : Nat → Nat → Prop} (t : LaidOut μ lim)
    (s : Scale) (input : ControlInput) (samples : NodeId → Option ControlMotion.Values)
    (kids : ∀ extent out, forIn t.children.attach (extent,(#[] : Array PaintNode)) (fun c (a : IRect × Array PaintNode) => do
        let child ← c.val.buildPaint s input samples
        pure (.yield (a.1 ∪ (PaintedTree.mk child.val none).visualBounds,a.2.push child.val))) = Except.ok (ε := Error) out →
      ∀ n : PaintNode, n.children = out.2 → P (Nested.depth n) (Nested.nodes n)) :
    Post (fun n => P (Nested.depth n.val) (Nested.nodes n.val)) (t.buildPaint s input samples) := by
  rw [LaidOut.buildPaint]
  refine Post.bind fun pair _ => ?_
  obtain ⟨base,ink⟩ := pair
  simp (config := {zeta := false}) only []
  extract_lets own extent active visual custom children empty j₁ j₂ j₃ selection j₄ j₅
  clear_value own extent custom empty selection
  let Good (jp : Unit → List DisplayList → IRect → Result _) : Prop := ∀ u own extent,
    Post (fun n : {n : PaintNode // n.id = t.id ∧ n.frame = LaidOut.snap s t.frame ∧ n.clips = t.box.clip} =>
      P (Nested.depth n.val) (Nested.nodes n.val)) (jp u own extent)
  have h₁ : Good j₁ := by
    intro _ own extent
    refine Post.bind fun out loop => ?_
    have h := kids extent out loop
    dsimp only
    split <;>
    · intro n made
      cases made
      exact h _ rfl
  clear_value j₁
  have h₂ : Good j₂ := by
    intro _ own extent
    dsimp only [j₂]
    repeat' first | exact h₁ _ _ _ | (refine Post.bind fun _ _ => ?_) | split
  clear_value j₂
  have h₃ : Good j₃ := by
    intro _ own extent
    dsimp only [j₃]
    repeat' first | exact h₂ _ _ _ | (refine Post.bind fun _ _ => ?_) | split
  clear_value j₃
  have h₄ : Good j₄ := by
    intro _ own extent
    dsimp only [j₄]
    repeat' first | exact h₃ _ _ _ | (refine Post.bind fun _ _ => ?_) | split
  clear_value j₄
  have h₅ : Good j₅ := by
    intro _ own extent
    dsimp only [j₅]
    repeat' first | exact h₄ _ _ _ | (refine Post.bind fun _ _ => ?_) | split
  clear_value j₅
  repeat' first | exact h₅ _ _ _ | split

/-- Painting follows the layout. It adds neither a level nor a node. -/
theorem _root_.LeanGtk.LaidOut.buildPaint_depth {μ : Type} {lim : Limits} {t : LaidOut μ lim} {s : Scale}
    {input : ControlInput} {samples : NodeId → Option ControlMotion.Values}
    {n} (h : t.buildPaint s input samples = .ok n) :
    Nested.depth n.val = Nested.depth t ∧ Nested.nodes n.val = Nested.nodes t := by
  induction t using Nested.induct with | step t ih =>
  refine buildPaint_post (P := fun d k => d = Nested.depth t ∧ k = Nested.nodes t) t s input samples ?_ n h
  intro extent out loop m same
  rw [← Array.forIn_toList] at loop
  have h := Nested.loop_ok (fun (front : List {c // c ∈ t.children}) (a : IRect × Array PaintNode) =>
      a.2.toList.map Nested.depth = front.map (fun c => Nested.depth c.val) ∧
      a.2.toList.map Nested.nodes = front.map (fun c => Nested.nodes c.val))
    ⟨rfl,rfl⟩ (by
      intro front c a s _ h step
      simp only [bind,Except.bind,pure,Except.pure] at step
      split at step <;> cases step
      rename_i one
      have t := ih c.val (Array.mem_toList_iff.mpr c.property) one
      exact ⟨_,rfl,by simp [h.1,t.1],by simp [h.2,t.2]⟩) loop
  have plain (f : LaidOut μ lim → Nat) :
      (t.children.attach.toList.map fun c => f c.val) = (Nested.kids t).map f := by simp [Nested.kids]
  rw [plain,plain,← same] at h
  exact ⟨Nested.depth_congr h.1,Nested.nodes_congr h.2⟩

/-- Every painted view is two levels of the display list, its clip and its group. Partial opacity adds a
third one. If the drawings of the views themselves have at most `k` levels, nothing else adds any. -/
theorem displayList_depth (t : PaintedTree) :
    2 * Nested.depth t.root ≤ t.displayList.depth ∧
    ∀ k, (∀ n, Nested.Part t.root n → ∀ d ∈ n.own, d.depth ≤ k) →
      t.displayList.depth ≤ 3 * Nested.depth t.root + k := by
  obtain ⟨root,ancestor⟩ := t
  dsimp only
  constructor
  · have low (n : Nat) (h : (PaintedTree.mk root ancestor).displayList.depth ≤ 2*n+1) :
        Nested.depth root ≤ n := by
      induction root using Nested.induct generalizing ancestor n with | step root ih =>
      rw [displayList_eq] at h
      have inner := Nested.depth_le.mp h (.inl _) (.tail _ (.head _))
      have list : DisplayList.depth (.container (root.own ++ root.children.toList.map fun c =>
          displayList ⟨c,some (visualBounds ⟨root,ancestor⟩)⟩)) ≤ 2*n := by
        unfold group at inner
        split at inner
        · exact inner
        · exact Nat.le_trans (Nat.le_of_lt (Nested.depth_kid (.head _))) inner
      cases n with
      | zero => exact absurd (Nested.depth_pos _) (Nat.not_lt.mpr list)
      | succ n =>
        refine Nested.depth_le.mpr fun c mem => ih c mem (some (visualBounds ⟨root,ancestor⟩)) n ?_
        refine Nested.depth_le.mp list (.inl (displayList ⟨c,some (visualBounds ⟨root,ancestor⟩)⟩))
          (List.mem_map_of_mem (List.mem_append_right _ ?_))
        exact List.mem_map_of_mem (f := fun c => displayList ⟨c,some (visualBounds ⟨root,ancestor⟩)⟩) mem
    have pos := Nested.depth_pos root
    refine Nat.not_lt.mp fun over => ?_
    have := low (Nested.depth root - 1) (by omega)
    omega
  · intro k own
    induction root using Nested.induct generalizing ancestor with | step root ih =>
    rw [displayList_eq]
    obtain ⟨m,eq⟩ : ∃ m, Nested.depth root = m+1 :=
      ⟨Nested.depth root-1,by have := Nested.depth_pos root; omega⟩
    have list : DisplayList.depth (.container (root.own ++ root.children.toList.map fun c =>
        displayList ⟨c,some (visualBounds ⟨root,ancestor⟩)⟩)) ≤ 3*m+k+1 := by
      refine Nested.depth_le.mpr fun d mem => ?_
      obtain ⟨d,inside,rfl⟩ := List.mem_map.mp mem
      rcases List.mem_append.mp inside with mem | mem
      · exact Nat.le_trans (own root .self d mem) (Nat.le_add_left ..)
      · obtain ⟨c,kid,rfl⟩ := List.mem_map.mp mem
        have h := ih c kid (some (visualBounds ⟨root,ancestor⟩)) fun n part => own n (part.up kid)
        have : Nested.depth c < Nested.depth root := Nested.depth_kid kid
        change DisplayList.depth _ ≤ _
        omega
    rw [eq,show 3*(m+1)+k = (3*m+k+2)+1 by omega]
    refine Nested.depth_le.mpr fun d mem => ?_
    rcases List.mem_cons.mp mem with rfl | mem
    · exact Nested.depth_le.mpr fun _ mem => (nomatch mem)
    · cases List.mem_singleton.mp mem
      unfold group
      split
      · exact Nat.le_succ_of_le list
      · refine Nested.depth_le.mpr fun d mem => ?_
        cases List.mem_singleton.mp mem
        exact list

/-- Paint is accepted only if twice the levels of the layout are within `treeDepth`. -/
theorem _root_.LeanGtk.LaidOut.paint_depth {μ : Type} {lim : Limits} {t : LaidOut μ lim} {s : Scale}
    {input : ControlInput} {samples : NodeId → Option ControlMotion.Values} {out : PaintedTree}
    (h : t.paint s input samples = .ok out) :
    2 * Nested.depth t ≤ out.displayList.depth ∧ Nested.depth out.root = Nested.depth t ∧
      Nested.nodes out.root = Nested.nodes t ∧ out.displayList.depth ≤ lim.treeDepth ∧
      out.displayList.nodes ≤ lim.nodes := by
  have fits := (t.paint_spec s out h).1.depth_le
  simp only [LaidOut.paint,bind,Except.bind,pure,Except.pure] at h
  split at h <;> try contradiction
  rename_i root built
  split at h <;> cases h
  have same := LaidOut.buildPaint_depth built
  have two := (displayList_depth ⟨root.val,t.clip.map (LaidOut.snap s)⟩).1
  exact ⟨same.1 ▸ two,same.1,same.2,fits⟩

end PaintedTree
end LeanGtk
