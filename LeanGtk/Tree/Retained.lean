import LeanGtk.Tree.Node

/-!
# Retained nodes (Plan.md §4.7 V-1, V-2 and §5.3)

A node holds the latest declarative fields and one live state value. The current
initializer stays with the declaration and can differ from the live state. A path
of child indices selects a position in the current presentation, while `NodeId`
identifies the state owner at that position.
-/

namespace LeanGtk

/-- The current node and its state. The identity contains the resolved path, kind
and state tag. The declared key is preserved even if a key policy uses a fallback. -/
structure Retained (μ : Type) where
  id : NodeId
  props : NodeProps
  handlers : Handlers μ
  key : Option Value
  initialState : Value
  state : Value
  children : Array (Retained μ)

variable {μ : Type}

/-- Describe a node at a resolved address, independent of prior state. -/
def Node.idAt (n : Node μ) (path : IdPath) : NodeId := ⟨path,n.kind,n.stateTag⟩

/-- Descend by current child indices, resolving positional or explicit key components. -/
def Node.locate (n : Node μ) (path : IdPath) : List Nat → Option (NodeId × Node μ)
  | [] => some (n.idAt path,n)
  | i :: rest =>
    match n.children[i]? with
    | none => none
    | some child => child.locate (path.child i child.key) rest

namespace Retained

/-- An empty window before the first view. -/
def empty : Option (Retained μ) := none

/-- Latest declared kind. -/
def kind (r : Retained μ) : NodeKind := r.id.kind

/-- Latest state declaration tag. -/
def stateTag (r : Retained μ) : Option String := r.id.stateTag

/-- Install fresh properties and handlers together with the selected live state. -/
def ofNode (n : Node μ) (path : IdPath) (state : Value) (children : Array (Retained μ)) :
    Retained μ :=
  ⟨n.idAt path,n.props,n.handlers,n.key,n.initialState,state,children⟩

/-- Erase runtime state, reconstructing the entire current declaration from its
retained fields, including handlers and initializers (V-1). It uses stack for each level, like the
construction of the tree. -/
def shape (r : Retained μ) : Node μ :=
  {kind := r.kind, props := r.props, handlers := r.handlers, key := r.key,
   stateTag := r.stateTag, initialState := r.initialState,
   children := r.children.attach.map (fun child => child.val.shape)}
termination_by sizeOf r
decreasing_by
  have h := Array.sizeOf_lt_of_mem child.property
  cases r
  simp at h ⊢
  omega

/-- Shape preserves all children in their current order. -/
theorem shape_children (r : Retained μ) :
    r.shape.children = r.children.map shape := by rw [shape]; simp

/-- Read a subtree by its current position, failing for a missing component. -/
def locate (r : Retained μ) : List Nat → Option (Retained μ)
  | [] => some r
  | i :: rest =>
    match r.children[i]? with
    | none => none
    | some child => child.locate rest

/-- Select the live state at a position together with its owner. -/
def stateAt (r : Retained μ) (indices : List Nat) : Option (NodeId × Value) :=
  (r.locate indices).map (fun t => (t.id,t.state))

/-- Read the old children, treating a missing node as an empty block. -/
def previous (old : Option (Retained μ)) : Array (Retained μ) :=
  match old with
  | none => #[]
  | some r => r.children

/-- Read an existing subtree from an optional previous root. -/
def prior (old : Option (Retained μ)) (indices : List Nat) : Option (Retained μ) :=
  old.bind fun r => r.locate indices

/-- Descending by one child is compatible with a missing parent. -/
theorem prior_cons (old : Option (Retained μ)) (i : Nat) (rest : List Nat) :
    prior old (i :: rest) = prior (previous old)[i]? rest := by
  cases old with
  | none => simp [prior,previous]
  | some r =>
    simp only [prior,previous,Option.bind_some,locate]
    cases r.children[i]? <;> rfl

/-- First construction without reading any previous nodes. It checks nothing and uses stack for each level, so it
is for a view that `Node.validate` has accepted. -/
def buildAt (n : Node μ) (path : IdPath) : Retained μ :=
  ofNode n path n.initialState (n.children.attach.mapIdx fun i child =>
    buildAt child.val (path.child i child.val.key))
termination_by sizeOf n
decreasing_by
  have h := Array.sizeOf_lt_of_mem child.property
  cases n
  simp at h ⊢
  omega

end Retained

/-- Build the first retained tree for a window. The view must have passed `Node.validate`: this checks no limit
and uses stack for each level. `reconcileChecked` with no previous tree checks first. -/
def build (v : Node μ) : Retained μ :=
  Retained.buildAt v (IdPath.root.child 0 v.key)

instance : Nested (Retained μ) where
  kids t := t.children.toList
  ends := ⟨sizeOf,fun t c mem => by
    have h := Array.sizeOf_lt_of_mem (Array.mem_toList_iff.mp mem)
    cases t
    simp at h ⊢
    omega⟩

/-- A retained tree has the levels and nodes of its declaration. -/
theorem Retained.shape_depth (r : Retained μ) :
    Nested.depth r.shape = Nested.depth r ∧ Nested.nodes r.shape = Nested.nodes r := by
  induction r using Nested.induct with | step r ih =>
  constructor
  · refine Nested.depth_congr ?_
    simp only [Nested.kids,Retained.shape_children,Array.toList_map,List.map_map]
    exact List.map_congr_left fun c mem => (ih c mem).1
  · refine Nested.nodes_congr ?_
    simp only [Nested.kids,Retained.shape_children,Array.toList_map,List.map_map]
    exact List.map_congr_left fun c mem => (ih c mem).2

end LeanGtk
