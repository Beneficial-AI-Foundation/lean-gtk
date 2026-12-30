import LeanGtk.Tree.Retained

/-!
# Reconciliation (Plan.md §4.7 V-1, V-2, §5.3)

Match siblings by position. Reuse live state only when the complete resolved
identity agrees. Ancestor kinds do not form part of the address. A resolver can
supply a different candidate and effective key per sibling without changing
the state test or shape proof. The checked entry point validates the new node
description before building the result.
-/

namespace LeanGtk

variable {μ : Type}

namespace Reconcile

/-- A sibling policy selects an old candidate and a component for the new path. -/
structure Slot (μ : Type) where
  old : Option (Retained μ)
  key : Option Value

/-- The choice for one prepared sibling block, by new index and declaration.

This is a structure and not a bare function type for the sake of cost: the compiler gives a
definition of function type all its arguments at once, so a table built before the inner function
would be built again for every sibling. A structure stops that expansion, but only with a second
field, because the compiler replaces a structure of one field by that field. -/
structure Selector (μ : Type) where
  select : Nat → Node μ → Slot μ
  /-- Whether the block matches children by their keys, and not only by position. -/
  byKey : Bool := false

instance : CoeFun (Selector μ) fun _ => Nat → Node μ → Slot μ := ⟨Selector.select⟩

/-- A resolver may prepare an index once per sibling block. -/
abbrev Resolver (μ : Type) := Array (Retained μ) → Array (Node μ) → Selector μ

/-- Baseline policy. Explicit keys affect identity but do not search other slots. -/
def positional : Resolver μ := fun old _ => {select := fun i n => ⟨old[i]?,n.key⟩}

/-- Retain only state owned by this exact identity. -/
def nextState (old : Option (Retained μ)) (id : NodeId) (initial : Value) : Value :=
  match old with
  | some r => if r.id = id then r.state else initial
  | none => initial

/-- Reconcile one subtree at its resolved identity path. -/
def atPath (resolve : Resolver μ) (old : Option (Retained μ)) (n : Node μ)
    (path : IdPath) : Retained μ :=
  let select := resolve (Retained.previous old) n.children
  let children := n.children.attach.mapIdx fun i child =>
    let slot := select i child.val
    atPath resolve slot.old child.val (path.child i slot.key)
  Retained.ofNode n path (nextState old (n.idAt path) n.initialState) children
termination_by sizeOf n
decreasing_by
  have h := Array.sizeOf_lt_of_mem child.property
  cases n
  simp at h ⊢
  omega

/-- Resolve a whole window, with the root at index zero. The tree must have passed `Node.validate`, as for
`reconcile`. -/
def withResolver (resolve : Resolver μ) (old : Option (Retained μ)) (v : Node μ) : Retained μ :=
  atPath resolve old v (IdPath.root.child 0 v.key)

/-- Each root takes its entire identity from the new declaration. -/
@[simp] theorem atPath_id (resolve : Resolver μ) (old : Option (Retained μ)) (n : Node μ)
    (p : IdPath) : (atPath resolve old n p).id = n.idAt p := by
  rw [atPath]; rfl

/-- The resolver never bypasses the identity check on live state. -/
theorem atPath_state (resolve : Resolver μ) (old : Option (Retained μ)) (n : Node μ)
    (p : IdPath) : (atPath resolve old n p).state = nextState old (n.idAt p) n.initialState := by
  rw [atPath]; rfl

/-- Child indexing exposes the exact candidate and resolved path selected by the
sibling policy. In particular a removed slot has no retained output. -/
theorem atPath_child (resolve : Resolver μ) (old : Option (Retained μ)) (n : Node μ)
    (p : IdPath) (i : Nat) :
    (atPath resolve old n p).children[i]? = n.children[i]?.map (fun v =>
      let slot := resolve (Retained.previous old) n.children i v
      atPath resolve slot.old v (p.child i slot.key)) := by
  rw [atPath]
  by_cases hi : i < n.children.size
  · simp [Retained.ofNode,hi]
  · simp [Retained.ofNode,Array.getElem?_eq_none (Nat.le_of_not_lt hi)]

/-- Reconciliation recovers every declared field, for every sibling resolution. -/
theorem atPath_shape (resolve : Resolver μ) (old : Option (Retained μ)) (n : Node μ)
    (p : IdPath) : (atPath resolve old n p).shape = n := by
  have hc : (atPath resolve old n p).shape.children = n.children := by
    rw [Retained.shape_children]
    apply Array.ext_getElem?
    intro i
    rw [Array.getElem?_map,atPath_child]
    cases hh : n.children[i]? with
    | none => rfl
    | some child =>
      let slot := resolve (Retained.previous old) n.children i child
      exact congrArg some (atPath_shape resolve slot.old child (p.child i slot.key))
  have he : ∀ (r : Retained μ), r.shape.children = n.children →
      r.id = n.idAt p → r.props = n.props → r.handlers = n.handlers → r.key = n.key →
      r.initialState = n.initialState → r.shape = n := by
    intro r hchild hid hp hh hk hi
    rw [Retained.shape] at hchild ⊢
    dsimp only at hchild
    simp only [Retained.kind, Retained.stateTag,hchild,hid,Node.idAt,hp,hh,hk,hi]
    cases n; rfl
  apply he _ hc
  all_goals rw [atPath]; rfl
termination_by sizeOf n
decreasing_by
  have h := Array.sizeOf_lt_of_mem (Array.mem_of_getElem? hh)
  cases n
  simp at h ⊢
  omega

/-- Empty positional reconciliation is the independent first-construction traversal. -/
theorem atPath_empty (n : Node μ) (p : IdPath) :
    atPath positional none n p = Retained.buildAt n p := by
  rw [atPath, Retained.buildAt]
  simp only [nextState,Retained.previous,positional]
  congr 1
  apply Array.ext
  · simp
  intro i hi hj
  simp only [Array.getElem_mapIdx]
  simp only [Array.size_mapIdx,Array.size_attach] at hi
  simp only [Array.getElem_attach]
  simpa using atPath_empty n.children[i] (p.child i n.children[i].key)
termination_by sizeOf n
decreasing_by
  have ht : i < n.children.size := by simpa using hi
  have h := Array.sizeOf_lt_of_mem (Array.getElem_mem ht)
  cases n
  simp only [Node.mk.sizeOf_spec] at h ⊢
  omega

end Reconcile

/-- Reconcile a node tree with the current window. The tree must have passed `Node.validate`: this checks no limit
and uses stack for each level. `reconcileChecked` checks first. -/
def reconcile (old : Option (Retained μ)) (v : Node μ) : Retained μ :=
  Reconcile.withResolver Reconcile.positional old v

/-- Validate size, depth and payload budgets before accepting a new view. -/
def reconcileChecked (lim : Limits) (old : Option (Retained μ)) (v : Node μ) :
    Result (Retained μ) := do
  v.validate lim
  return reconcile old v

/-- Reconciliation does not retain stale properties, handlers or children (V-1). -/
@[simp] theorem reconcile_shape (old : Option (Retained μ)) (v : Node μ) :
    (reconcile old v).shape = v := Reconcile.atPath_shape ..

/-- Empty reconciliation equals first construction (V-1). -/
@[simp] theorem reconcile_empty (v : Node μ) :
    reconcile Retained.empty v = build v := Reconcile.atPath_empty ..

/-- Pointwise correspondence at arbitrary depth, for the positional policy.
This exposes the live state of the selected old subtree and no other subtree. -/
theorem Reconcile.atPath_locate (old : Option (Retained μ)) (n : Node μ) (path : IdPath)
    (indices : List Nat) :
    (atPath positional old n path).locate indices =
      (n.locate path indices).map (fun entry =>
        atPath positional (Retained.prior old indices) entry.2 entry.1.path) := by
  induction indices generalizing n old path with
  | nil => cases old <;> rfl
  | cons i rest ih =>
    rw [Retained.locate,Node.locate,atPath_child,Retained.prior_cons]
    cases n.children[i]? with
    | none => rfl
    | some child => exact ih _ _ _

/-- Pointwise state selection, including missing positions. -/
theorem Reconcile.atPath_stateAt (old : Option (Retained μ)) (n : Node μ) (path : IdPath)
    (indices : List Nat) :
    (atPath positional old n path).stateAt indices =
      (n.locate path indices).map (fun entry => (entry.1,
        nextState (Retained.prior old indices) entry.1 entry.2.initialState)) := by
  induction indices generalizing n old path with
  | nil =>
    simp only [Retained.stateAt,Retained.locate,Node.locate,Option.map_some,atPath_id,atPath_state]
    cases old <;> rfl
  | cons i rest ih =>
    rw [Retained.stateAt,Retained.locate,Node.locate,atPath_child,Retained.prior_cons]
    cases n.children[i]? with
    | none => rfl
    | some child => exact ih _ _ _

/-- Select a state owner in a declaration, including the top-level component. -/
def Node.ownerAt (v : Node μ) (indices : List Nat) : Option (NodeId × Node μ) :=
  v.locate (IdPath.root.child 0 v.key) indices

/-- The retained state map follows the exact current declaration addresses (V-2). -/
theorem reconcile_stateAt (old : Option (Retained μ)) (v : Node μ) (indices : List Nat) :
    (reconcile old v).stateAt indices =
      (v.ownerAt indices).map (fun entry => (entry.1,
        Reconcile.nextState (Retained.prior old indices) entry.1 entry.2.initialState)) :=
  Reconcile.atPath_stateAt ..

/-- Reconciliation neither adds a level nor a node, for every old tree and sibling policy
(Plan.md §4.1 S-4). -/
theorem Reconcile.atPath_depth (resolve : Reconcile.Resolver μ) (old : Option (Retained μ)) (n : Node μ)
    (path : IdPath) : Nested.depth (Reconcile.atPath resolve old n path) = Nested.depth n ∧
      Nested.nodes (Reconcile.atPath resolve old n path) = Nested.nodes n := by
  have h := (Reconcile.atPath resolve old n path).shape_depth
  rw [Reconcile.atPath_shape] at h
  exact ⟨h.1.symm,h.2.symm⟩

end LeanGtk
