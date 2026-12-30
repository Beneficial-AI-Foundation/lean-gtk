import LeanGtk.Core.Depth
import LeanGtk.Core.Walk
import LeanGtk.Text.Unicode.BidiExplicit
import LeanGtk.Text.Navigate
import LeanGtk.Core.FileDrop
import LeanGtk.Core.PointerShape
import LeanGtk.Core.Magnify
import LeanGtk.Anim.Transition
import LeanGtk.Anim.Timeline
import LeanGtk.Tree.Id
import LeanGtk.Layout.Frame
import LeanGtk.Layout.Grid
import LeanGtk.Graphics.DisplayList
import LeanGtk.Style.Tokens

/-!
# Declarative nodes (Plan.md §3.7, §4.7 V-1–V-3, V-8, §5.2–§5.4)

The description splits properties from typed message handlers. The address, node
kind and state tag determine continuity. A new label, handler or initial value
alone does not change identity. Children remain in declaration order.
-/

namespace LeanGtk

/-- Stable kinds for matching. Custom controls provide their own kind tag. -/
inductive NodeKind where
  | group
  | text
  | button
  | textField
  | image
  | spacer
  | vstack
  | hstack
  | zstack
  | grid
  | scrollView
  | padding
  | frame
  | background
  | overlay
  | stateful
  | forEach
  | environment
  | custom (tag : String)
  deriving DecidableEq, Repr, Inhabited

/-- The full identity used when looking up retained state within one window. -/
structure NodeId where
  path : IdPath
  kind : NodeKind
  stateTag : Option String := none
  deriving DecidableEq, Repr, Inhabited

/-- The default button of an alert always requires a secure press (H-8).
It has to be shown whole and fully opaque for the time of the rest: a button that is always translucent, or in a
translucent view, can never be pressed (`docs/publications.md` §8). Only a button can carry this reserved identity. Stateful containers may
independently use any tag without affecting their descendants. -/
def NodeId.secureDefault (id : NodeId) : Bool :=
  id.kind == .button && id.stateTag == some "LeanGtk.Alert.default"

/-- Semantic type styles for declarative labels (Plan.md §5.2 and §5.5). -/
inductive Font where
  /-- Normal text: 16 logical pixels, Inter Regular. The environment's text scale multiplies the
  size of every style. -/
  | body
  /-- 28 logical pixels, Inter SemiBold. -/
  | title
  /-- 20 logical pixels, Inter SemiBold. -/
  | headline
  /-- 13 logical pixels, Inter Regular. -/
  | caption
  /-- 16 logical pixels, JetBrains Mono, where all characters have one width. -/
  | monospaced
  deriving Inhabited, DecidableEq, Repr

/-- Semantic role of a node. A missing override uses the kind's default role. -/
inductive A11y.Role where
  | group | staticText | image | button | link | textField | secureField
  | checkBox | radioButton | switch | slider | progressBar | separator | scrollView
  | list | listItem | disclosure | tab | tabGroup | menu | menuItem | comboBox
  | spinButton | toolbar | heading | window
  deriving DecidableEq, Repr, Inhabited

/-- One implicit animation scope. Compare the stored key at the same
modifier position on the same retained identity across presentations. -/
structure AnimationTrigger where
  animation : Animation
  value : Value
  deriving DecidableEq, Repr

/-- Overlay and selection state for the matching committed document.
The renderer never needs access to the editing history. -/
structure EditorVisual where
  text : String
  anchor : Nat
  caret : Nat
  affinity : Affinity
  scroll : Point
  preedit : Option (String × Nat)
  deriving DecidableEq, Repr

/-- Shared geometry for routing and painting. Only reuse selection metadata
when the controlled document matches the snapshot that produced it. -/
def EditorVisual.reflow {lim : Limits} (visual : Option EditorVisual)
    (base : EditorLayout lim) (size : Size) : EditorLayout lim := Id.run do
  let e := base.resize size
  let some v := visual | return e
  if v.text != e.buffer.text then return e
  return Navigate.select {e with scroll := v.scroll} ⟨v.anchor,v.caret,v.affinity,none⟩

/-- Pair a committed editor layout with a selection operation certified for
that exact layout, including stale visuals and other viewport sizes. -/
structure EditorBinding (lim : Limits) where
  base : EditorLayout lim
  reflow : Option EditorVisual → Size → EditorLayout lim
  valid : ∀ v size, reflow v size = EditorVisual.reflow v base size

/-- Ordinary controls use the reference selection and resize operation. -/
def EditorBinding.ofLayout {lim : Limits} (e : EditorLayout lim) : EditorBinding lim :=
  ⟨e,fun v size => EditorVisual.reflow v e size,fun _ _ => rfl⟩

/-- The binding is observationally equal to its ordinary counterpart,
including the selection function. -/
theorem EditorBinding.eq_ofLayout {lim : Limits} (b : EditorBinding lim) :
    b = ofLayout b.base := by
  obtain ⟨e,f,h⟩ := b
  have hf : f = fun v size => EditorVisual.reflow v e size := funext fun v => funext (h v)
  cases hf
  rfl

private def ordinaryRoute (layout : (lim : Limits) → Option (EditorLayout lim)) :
    (lim : Limits) → {b : Option (EditorBinding lim) // b.map EditorBinding.base = layout lim} :=
  fun lim => ⟨(layout lim).map EditorBinding.ofLayout, by cases layout lim <;> rfl⟩

/-- A multiline leaf installs its geometry and renderer together. The
runtime asks for a layout indexed by its own limits before routing input. -/
structure EditorControl where
  /-- None retains the simple logical editor. A direction selects UAX #9. -/
  bidi : Option Bidi.Direction := none
  layout : (lim : Limits) → Option (EditorLayout lim)
  paint : Option EditorVisual → Bool → Size → IRect → Scale → Rgba → DisplayList
  /-- A runtime can obtain a specialized selector only for the exact same
  layout and limits accepted by this control. -/
  route : optParam
    ((lim : Limits) → {b : Option (EditorBinding lim) // b.map EditorBinding.base = layout lim})
    (ordinaryRoute layout) := ordinaryRoute layout

/-- Routing preserves the original layout lookup, including a limit mismatch,
and every successful lookup provides the reference selection behavior. -/
theorem EditorControl.route_eq (c : EditorControl) (lim : Limits) :
    (c.route lim).val = (c.layout lim).map EditorBinding.ofLayout := by
  refine Eq.trans ?_ (congrArg (Option.map EditorBinding.ofLayout) (c.route lim).property)
  cases (c.route lim).val with
  | none => rfl
  | some b => exact congrArg some b.eq_ofLayout

/-- The place of a command in its `MenuCommands.Table`: its index in declaration order, with its group
and key, so that a reference into another table finds nothing. It is data and grants nothing. -/
structure CommandRef where
  /-- Index of the command in the table. -/
  index : Nat
  /-- `Command.group`. -/
  group : String
  /-- `Command.key`. -/
  key : String
  deriving DecidableEq, Repr

/-- Properties common to the first primitive views, containers and layout modifiers.
The field label and current text are separate so edits preserve the accessible name. -/
structure NodeProps where
  text : String := ""
  label : String := ""
  image : Option Image := none
  /-- A custom leaf draws in snapped device coordinates within its assigned frame. -/
  draw : Option (IRect → Scale → Rgba → DisplayList) := none
  editor : Option EditorControl := none
  spacing : Len := 0
  alignment : Alignment := .center
  grid : Option Grid := none
  minimum : Size := ⟨0,0⟩
  flex : Nat := 0
  padding : EdgeInsets := {}
  /-- Window-axis displacement applied after layout to this entire subtree. -/
  offset : Option Point := none
  frame : Frame := {}
  foreground : Option Rgba := none
  background : Option Rgba := none
  foregroundToken : Option ColorToken := none
  backgroundToken : Option ColorToken := none
  tint : Option ColorToken := none
  buttonStyle : Option ButtonStyle := none
  font : Option Font := none
  monospacedDigits : Bool := false
  environment : Array (String × Value) := #[]
  opacity : UInt8 := 255
  hidden : Bool := false
  disabled : Bool := false
  clipped : Bool := false
  accessibilityLabel : Option String := none
  accessibilityRole : Option A11y.Role := none
  accessibilityValue : Option String := none
  checked : Option Bool := none
  expanded : Option Bool := none
  /-- Explicit request attached only to this node's current tap handler. -/
  tapAnimation : Option Animation := none
  /-- Implicit requests, innermost modifier first. -/
  animations : Array AnimationTrigger := #[]
  /-- Effect for insertion and removal of this whole subtree. -/
  transition : Option Transition := none
  /-- The shape of the mouse pointer over this view, asked with the place relative to its frame.
  Where the answer is `none`, the views around it decide. It is no input handler: a view does not get
  clicks or hover by it. -/
  pointer : Option (Point → Option PointerShape) := none
  /-- The command that a tap on this node chooses. Only a node with a tap handler chooses anything. The
  router uses it to find `MenuCommands.Command.activated`. -/
  command : Option CommandRef := none
  deriving Inhabited

/-- Value changes in control coordinates. A pointer sample is relative to
the assigned frame and can fall outside it while a drag is captured. -/
inductive Adjustment where
  | increment | decrement | minimum | maximum | pageUp | pageDown
  | point (localPosition : Point) (size : Size)
  | wheel (delta : Point)
  deriving DecidableEq, Repr

/-- A primary pointer drag. Both callbacks receive the cumulative displacement
from the press in window coordinates, including movement on the final release. -/
structure DragGesture (μ : Type) where
  changed : Point → μ
  ended : Option (Point → μ) := none
  minimumDistance : Len := 3

/-- A completed internal text drop. Position is in logical window coordinates.
Owner lifetimes and the text byte bound are checked before delivery. -/
structure TextDrop where
  source : NodeId
  target : NodeId
  position : Point
  text : String
  deriving DecidableEq, Repr

/-- A completed file drop. Paths have local URI provenance, with no
filesystem authority. Position is in logical window coordinates. -/
structure DroppedFiles where
  /-- The view under the pointer. It can be inside the view that has the handler. -/
  target : NodeId
  position : Point
  files : Array FileDrop.Grant
  deriving DecidableEq, Repr

/-- Messages and typed event-to-message functions. None of them can update the tree
during dispatch. Absence is distinct from a handler emitting a no-op message. -/
structure Handlers (μ : Type) where
  onTap : Option μ := none
  drag : Option (DragGesture μ) := none
  onDrop : Option (TextDrop → μ) := none
  onFileDrop : Option (DroppedFiles → μ) := none
  onHover : Option (Bool → μ) := none
  /-- Every event of a pinch that began over this view, with the place relative to its frame. It is no
  handler for clicks: a view does not get clicks, hover or scrolling by it. -/
  onMagnify : Option (MagnifyEvent → μ) := none
  /-- Editor-only source of the current secret. Paint and inspection see the masked text. -/
  secretInput : Option (Unit → String) := none
  onAdjust : Option (Adjustment → Option μ) := none
  onChange : Option (String → μ) := none
  onAppear : Option μ := none
  onDisappear : Option μ := none
  /-- Resolve a stateful block at its actual identity before reconciling its children. -/
  onResolve : Option (NodeId → Value → μ) := none
  deriving Inhabited

/-- One declarative node. A missing key uses its zero-based sibling position.
The optional tag identifies the state declaration, independently of initial data. -/
structure Node (μ : Type) where
  kind : NodeKind
  props : NodeProps := {}
  handlers : Handlers μ := {}
  key : Option Value := none
  stateTag : Option String := none
  initialState : Value := .unit
  children : Array (Node μ) := #[]

namespace Node

variable {μ : Type}

/-- A structural parent for a block that must be represented by one node. -/
def group (children : Array (Node μ)) : Node μ := { kind := .group, children }

instance : Inhabited (Node μ) := ⟨group #[]⟩

/-- Install an explicit, serializable sibling key. -/
def keyed {α : Type} [Storable α] (n : Node μ) (key : α) : Node μ :=
  { n with key := some (Storable.encode key) }

/-- Resolve an address relative to the parent, before any duplicate-key fallback. -/
def identity (n : Node μ) (parent : IdPath) (index : Nat) : NodeId :=
  ⟨parent.child index n.key, n.kind, n.stateTag⟩

/-- A keyed node keeps its identity across a change of sibling position. -/
theorem identity_keyed {α : Type} [Storable α] (n : Node μ) (key : α) (p : IdPath)
    (i j : Nat) : (n.keyed key).identity p i = (n.keyed key).identity p j := rfl

private def check (lim : Limits) (n : Node μ) (level used : Nat) : Result Nat := do
  lim.check .treeDepth level
  lim.check .nodes (used + 1)
  lim.check .children n.children.size
  lim.check .paragraphBytes n.props.text.utf8ByteSize
  lim.check .paragraphBytes n.props.label.utf8ByteSize
  if let some s := n.props.accessibilityLabel then lim.check .paragraphBytes s.utf8ByteSize
  if let some s := n.props.accessibilityValue then lim.check .paragraphBytes s.utf8ByteSize
  if let some image := n.props.image then lim.check .imageSide (max image.w image.h)
  let mut count := used + 1
  for child in n.children.attach do
    count ← check lim child.val (level + 1) count
  return count
termination_by sizeOf n
decreasing_by
  have h := Array.sizeOf_lt_of_mem child.property
  cases n
  simp at h ⊢
  omega

/-- Check a complete window description before reconciliation. Count the root as
depth one and share a node budget across siblings. Report the first limit exceeded. -/
def validate (lim : Limits) (n : Node μ) : Result Unit := do
  let _ ← check lim n 1 0
  return ()

/-- A plain area: a spacer without children, text, image or drawing of its own, and with no other
settings than those around it. Its size, colors, opacity, clip, offset, shape, animations, key, state
and handlers are free. -/
structure Area (n : Node μ) : Prop where
  kind : n.kind = .spacer
  children : n.children = #[]
  text : n.props.text = ""
  label : n.props.label = ""
  image : n.props.image = none
  draw : n.props.draw = none
  editor : n.props.editor = none
  environment : n.props.environment = #[]
  spokenLabel : n.props.accessibilityLabel = none
  spokenValue : n.props.accessibilityValue = none

/-- A plain area is within every positive limit. -/
theorem Area.validate {n : Node μ} (h : n.Area) {lim : Limits} (depth : 0 < lim.treeDepth)
    (nodes : 0 < lim.nodes) : n.validate lim = .ok () := by
  have depth : lim.check .treeDepth 1 = .ok () := (Limits.check_eq_ok_iff ..).mpr depth
  have nodes : lim.check .nodes (0+1) = .ok () := (Limits.check_eq_ok_iff ..).mpr nodes
  have zero (k : LimitKind) : lim.check k 0 = .ok () := (Limits.check_eq_ok_iff ..).mpr (Nat.zero_le _)
  have empty : "".utf8ByteSize = 0 := rfl
  obtain ⟨kind,props,handlers,key,tag,initial,children⟩ := n
  obtain ⟨_,rfl,text,label,image,_,_,_,spoken,value⟩ := h
  dsimp only at text label image spoken value
  rw [Node.validate,Node.check]
  simp only [text,label,image,spoken,value,empty,depth,nodes,zero,Array.size_empty,bind,Except.bind]
  rfl

/-! ### The levels of an accepted description (Plan.md §4.1 S-4) -/

instance : Nested (Node μ) where
  kids n := n.children.toList
  ends := ⟨sizeOf,fun n c mem => by
    have h := Array.sizeOf_lt_of_mem (Array.mem_toList_iff.mp mem)
    cases n
    simp at h ⊢
    omega⟩

/-- The children of a description are its declared children. -/
theorem mem_kids {n c : Node μ} : c ∈ Nested.kids n ↔ c ∈ n.children := Array.mem_toList_iff

/-- The upper `keep+1` levels. What is below them is cut off. -/
def cut : Nat → Node μ → Node μ
  | 0,n => {n with children := #[]}
  | keep+1,n => {n with children := n.children.map (cut keep)}

private theorem check_ok {lim : Limits} {n : Node μ} (level used total : Nat)
    (ok : check lim n level used = .ok total) :
    level + Nested.depth n ≤ lim.treeDepth + 1 ∧ used + Nested.nodes n = total ∧ total ≤ lim.nodes := by
  induction n using Nested.induct generalizing level used total with | step n ih =>
  rw [check] at ok
  simp only [bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i depth
  split at ok <;> try contradiction
  rename_i nodes
  have depth : level ≤ lim.treeDepth := (Limits.check_eq_ok_iff ..).mp depth
  have nodes : used + 1 ≤ lim.nodes := (Limits.check_eq_ok_iff ..).mp nodes
  repeat' split at ok
  all_goals first | contradiction | skip
  all_goals
    rename_i result
    cases ok
    rw [← Array.forIn_toList] at result
    have h := Nested.loop_ok (fun front a => (∀ c ∈ front, level + 1 + Nested.depth c.val ≤ lim.treeDepth + 1) ∧
        used + 1 + (front.map fun c => Nested.nodes c.val).sum = a ∧ a ≤ lim.nodes)
      ⟨fun _ mem => (nomatch mem),rfl,nodes⟩ (by
        intro front c a s _ h step
        split at step <;> cases step
        rename_i v one
        have t := ih c.val (mem_kids.mpr c.property) _ _ _ one
        refine ⟨_,rfl,?_,by simp only [List.map_append,List.map_cons,List.map_nil,List.sum_append,
          List.sum_cons,List.sum_nil]; omega,t.2.2⟩
        intro x mem
        rcases List.mem_append.mp mem with mem | mem
        · exact h.1 x mem
        · cases List.mem_singleton.mp mem
          exact t.1) result
    obtain ⟨room,room'⟩ : ∃ k, lim.treeDepth = level + k := ⟨lim.treeDepth - level,by omega⟩
    refine ⟨?_,?_,h.2.2⟩
    · have : Nested.depth n ≤ room + 1 := by
        refine Nested.depth_le.mpr fun c mem => ?_
        have : level + 1 + Nested.depth c ≤ lim.treeDepth + 1 := h.1 ⟨c,mem_kids.mp mem⟩ (Array.mem_toList_iff.mpr (Array.mem_attach ..))
        omega
      omega
    · rw [Nested.nodes_eq]
      have sum : (n.children.attach.toList.map fun c => Nested.nodes c.val) = (Nested.kids n).map Nested.nodes := by
        simp [Nested.kids]
      have := h.2.1
      rw [sum] at this
      omega

/-- An accepted description has at most `treeDepth` levels and `nodes` nodes. -/
theorem validate_depth {lim : Limits} {n : Node μ} (ok : n.validate lim = .ok ()) :
    Nested.Fits lim n := by
  simp only [validate,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · contradiction
  · rename_i total done
    have := check_ok _ _ _ done
    exact ⟨by omega,by omega⟩

private theorem check_error {lim : Limits} {n : Node μ} (level used : Nat) (e : Error)
    (h : check lim n level used = .error e) : ∃ k actual most, e = .limitExceeded k actual most := by
  induction n using Nested.induct generalizing level used e with | step n ih =>
  have small {k : LimitKind} {a : Nat} {e : Error} (h : lim.check k a = .error e) :
      ∃ k actual most, e = .limitExceeded k actual most := by
    unfold Limits.check at h
    split at h <;> cases h
    exact ⟨_,_,_,rfl⟩
  rw [check] at h
  simp only [bind,Except.bind,pure,Except.pure,← Array.forIn_toList] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h; exact small (by assumption))
    | skip
  all_goals
    rename_i bad
    cases h
    obtain ⟨c,a,bad⟩ := Nested.loop_error bad
    split at bad <;> cases bad
    exact ih c.val (mem_kids.mpr c.property) _ _ _ (by assumption)

/-- A refused description names the limit, the size found and the largest accepted one. -/
theorem validate_error {lim : Limits} {n : Node μ} {e : Error} (h : n.validate lim = .error e) :
    ∃ k actual most, e = .limitExceeded k actual most := by
  simp only [validate,bind,Except.bind,pure,Except.pure] at h
  split at h <;> cases h
  exact check_error _ _ _ (by assumption)

private theorem check_cut (lim : Limits) (n : Node μ) (level used keep : Nat)
    (enough : lim.treeDepth < level + keep) : check lim (cut keep n) level used = check lim n level used := by
  induction keep generalizing n level used with
  | zero =>
    have over : lim.check .treeDepth level = .error (.limitExceeded .treeDepth level lim.treeDepth) := by
      unfold Limits.check
      rw [ite_eq_right (by simp only [Limits.get]; omega)]
      rfl
    rw [check,check,over]
    rfl
  | succ keep ih =>
    rw [check,check]
    have loop (used : Nat) :
        forIn (m := Except Error) (cut (keep+1) n).children.attach used (fun c a => do
          let v ← check lim c.val (level+1) a
          pure (.yield v)) =
        forIn (m := Except Error) n.children.attach used (fun c a => do
          let v ← check lim c.val (level+1) a
          pure (.yield v)) := by
      let f : Node μ → Nat → Result (ForInStep Nat) := fun c a => do
        let v ← check lim c (level+1) a
        pure (.yield v)
      refine (Nested.loop_attach (cut (keep+1) n).children f used).trans
        (Eq.trans ?_ (Nested.loop_attach n.children f used).symm)
      change forIn (n.children.map (cut keep)) used f = _
      rw [Array.forIn_map]
      exact congrArg (forIn n.children used) (funext fun c => funext fun a => by
        simp only [f,ih c (level+1) a (by omega)])
    simp only [loop,show (cut (keep+1) n).children.size = n.children.size from Array.size_map ..]
    rfl

/-- The check never looks more than one level below the limit: what is there cannot change its answer,
so nothing descends into it. -/
theorem validate_cut (lim : Limits) (n : Node μ) :
    (n.cut lim.treeDepth).validate lim = n.validate lim := by
  unfold validate
  rw [check_cut lim n 1 0 _ (by omega)]

/-- What is left has at most `keep+1` levels. -/
theorem cut_depth (n : Node μ) (keep : Nat) : Nested.depth (n.cut keep) ≤ keep+1 := by
  induction keep generalizing n with
  | zero => exact Nested.depth_le.mpr fun _ mem => absurd (mem_kids.mp mem) (Array.not_mem_empty _)
  | succ keep ih =>
    refine Nested.depth_le.mpr fun c mem => ?_
    obtain ⟨d,_,rfl⟩ := Array.mem_map.mp (mem_kids.mp mem)
    exact ih d

private theorem check_map {ν : Type} (g : Node μ → Node ν)
    (same : ∀ n, (g n).props = n.props ∧ (g n).children = n.children.map g) (lim : Limits) (n : Node μ)
    (level used : Nat) : check lim (g n) level used = check lim n level used := by
  induction n using Nested.induct generalizing level used with | step n ih =>
  rw [check,check]
  have loop (used : Nat) :
      forIn (m := Except Error) (g n).children.attach used (fun c a => do
        let v ← check lim c.val (level+1) a
        pure (.yield v)) =
      forIn (m := Except Error) n.children.attach used (fun c a => do
        let v ← check lim c.val (level+1) a
        pure (.yield v)) := by
    let f : Node ν → Nat → Result (ForInStep Nat) := fun c a => do
      let v ← check lim c (level+1) a
      pure (.yield v)
    refine (Nested.loop_attach (g n).children f used).trans ?_
    rw [(same n).2,Array.forIn_map]
    refine (Nested.loop_attach n.children (fun c => f (g c)) used).symm.trans ?_
    exact congrArg (forIn n.children.attach used) (funext fun c => funext fun a => by
      simp only [f,ih c.val (mem_kids.mpr c.property) (level+1) a])
  simp only [loop,(same n).1,show (g n).children.size = n.children.size by rw [(same n).2,Array.size_map]]

/-- A change of a whole tree that keeps the properties and the shape does not change what the check says. -/
theorem validate_map {ν : Type} (g : Node μ → Node ν)
    (same : ∀ n, (g n).props = n.props ∧ (g n).children = n.children.map g) (lim : Limits) (n : Node μ) :
    (g n).validate lim = n.validate lim := by
  unfold validate
  rw [check_map g same]

/-- The children of a view, for a walk without recursion. -/
def walkShape : Walk.Shape (Node μ) where
  kids := Node.children
  ends := ⟨sizeOf,fun n c h => by
    have := Array.sizeOf_lt_of_mem h
    cases n
    simp at this ⊢
    omega⟩

end Node
end LeanGtk
