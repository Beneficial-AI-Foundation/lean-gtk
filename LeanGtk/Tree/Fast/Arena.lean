import LeanGtk.Tree.Keyed

/-!
# Dense retained tree arena (Plan.md §4.7 V-1, V-2, §4.12 P-2, P-5, §8.4)

Append each parent after its children. The table holds raw payloads and
integer edges, with no pointer to the source tree. Positional traversal
and handle resolution operate directly on the table. Expand only at an
interface that requires the recursive tree.

Handles belong to one window history. Replace or clear the table as a
unit and increment its unbounded generation, even for a repeated NodeId.
Use the returned arena for the next publication, including after clear.
-/

namespace LeanGtk.TreeArena

variable {μ : Type}

/-- One nonrecursive retained payload and its child slots in sibling order. -/
structure Row (μ : Type) where
  id : NodeId
  props : NodeProps
  handlers : Handlers μ
  key : Option Value
  initialState : Value
  state : Value
  children : Array Nat

/-- Copy the fields of a retained node, substituting the flat edges. -/
def row (r : Retained μ) (children : Array Nat) : Row μ :=
  ⟨r.id,r.props,r.handlers,r.key,r.initialState,r.state,children⟩

private def expand (a : Array (Row μ)) : Array (Retained μ) :=
  a.foldl (fun acc r => acc.push ⟨r.id,r.props,r.handlers,r.key,r.initialState,r.state,
    r.children.filterMap fun i => acc[i]?⟩) #[]

private theorem size_expand (a : Array (Row μ)) : (expand a).size = a.size := by
  exact Array.foldl_induction (as := a) (fun i (b : Array (Retained μ)) => b.size = i)
    (init := #[]) (f := fun acc r => acc.push ⟨r.id,r.props,r.handlers,r.key,r.initialState,r.state,
      r.children.filterMap fun i => acc[i]?⟩) rfl (by intros; simp_all)

private def Extends (a b : Array (Row μ)) : Prop :=
  ∀ (i : Nat) t, (expand a)[i]? = some t → (expand b)[i]? = some t

private def Links (a : Array (Row μ)) (ids : Array Nat) (ts : Array (Retained μ)) : Prop :=
  (ids.map fun i => (expand a)[i]?) = ts.map some

private theorem Links.extend {a b : Array (Row μ)} {ids : Array Nat}
    {ts : Array (Retained μ)} (h : Links a ids ts) (ext : Extends a b) : Links b ids ts := by
  unfold Links at *
  apply Array.ext_getElem?
  intro i
  have eq := congrArg (fun xs => xs[i]?) h
  simp only [Array.getElem?_map] at eq ⊢
  cases hi : ids[i]? <;> cases ht : ts[i]? <;> simp [hi,ht] at eq ⊢
  exact ext _ _ eq

/-- Each slot reconstructs its own payload and all its edges resolve to
exactly the children in the expanded tree. -/
def WellFormed (a : Array (Row μ)) : Prop :=
  ∀ (i : Nat) r, a[i]? = some r → ∃ t, (expand a)[i]? = some t ∧
    r = row t r.children ∧ Links a r.children t.children

private def Built (a b : Array (Row μ)) (r : Retained μ) : Prop :=
  WellFormed b ∧ Extends a b ∧ (expand b)[b.size-1]? = some r

private theorem push (a : Array (Row μ)) (wf : WellFormed a) (r : Retained μ)
    (ids : Array Nat) (h : Links a ids r.children) :
    Built a (a.push (row r ids)) r := by
  have children : (ids.filterMap fun i => (expand a)[i]?) = r.children := by
    have k := congrArg (fun xs => xs.filterMap id) h
    rw [Array.filterMap_map, Array.filterMap_map] at k
    simpa [Function.comp_def] using k
  have eq : expand (a.push (row r ids)) = (expand a).push r := by
    unfold expand at *
    rw [Array.foldl_push]
    simp only [row,children]
    cases r; rfl
  have ext : Extends a (a.push (row r ids)) := by
    intro i t ht
    have lt := (Array.getElem?_eq_some_iff.mp ht).choose
    rw [eq, Array.getElem?_push, ite_eq_right (Nat.ne_of_lt lt),ht]
  refine ⟨?_,ext,by simp only [eq,Array.size_push,Nat.add_sub_cancel, Array.getElem?_push,size_expand,ite_true]⟩
  intro i v hv
  rw [Array.getElem?_push] at hv
  split at hv
  · rename_i hi
    cases hv
    exact ⟨r,by simp only [eq,Array.getElem?_push,size_expand,ite_true,hi],rfl,h.extend ext⟩
  · obtain ⟨t,atSlot,payload,links⟩ := wf i v hv
    exact ⟨t,ext i t atSlot,payload,links.extend ext⟩

private abbrev Forest (μ : Type) := Array (Row μ) × Array Nat

private def forest {α : Type} (xs : Array α) (visit : α → Array (Row μ) → Array (Row μ))
    (a : Array (Row μ)) : Forest μ :=
  xs.foldl (fun acc child =>
    let next := visit child acc.1
    (next,acc.2.push (next.size-1))) (a,Array.emptyWithCapacity xs.size)

private theorem forest_ok {α : Type} (xs : Array α) (tree : α → Retained μ)
    (visit : α → Array (Row μ) → Array (Row μ))
    (ok : ∀ x a, WellFormed a → Built a (visit x a) (tree x))
    (a : Array (Row μ)) (wf : WellFormed a) :
    let out := forest xs visit a
    WellFormed out.1 ∧ Extends a out.1 ∧ Links out.1 out.2 (xs.map tree) := by
  let inv := fun (i : Nat) (acc : Forest μ) =>
    WellFormed acc.1 ∧ Extends a acc.1 ∧ Links acc.1 acc.2 ((xs.extract 0 i).map tree)
  have aux : inv xs.size (forest xs visit a) := by
    unfold forest
    apply Array.foldl_induction inv
    · exact ⟨wf,fun _ _ h => h,by simp [Links]⟩
    intro i acc prev
    obtain ⟨valid,ext,last⟩ := ok xs[i] acc.1 prev.1
    refine ⟨valid,fun j t h => ext j t (prev.2.1 j t h),?_⟩
    have links := prev.2.2.extend ext
    unfold Links at *
    simp only [Array.extract_succ_right (Nat.zero_lt_succ _) i.isLt,
      Array.map_push,links,last]
    rfl
  simpa only [inv,Array.extract_size] using aux

private def pack (r : Retained μ) (a : Array (Row μ)) : Array (Row μ) :=
  let children := forest r.children.attach (fun child => pack child.val) a
  children.1.push (row r children.2)
termination_by sizeOf r
decreasing_by
  have h := Array.sizeOf_lt_of_mem child.property
  cases r
  simp at h ⊢
  omega

private theorem pack_ok (r : Retained μ) (a : Array (Row μ)) (wf : WellFormed a) :
    Built a (pack r a) r := by
  obtain ⟨valid,ext,links⟩ := forest_ok r.children.attach Subtype.val
    (fun child => pack child.val) (fun child => pack_ok child.val) a wf
  simp at links
  obtain ⟨final,more,last⟩ := push _ valid r _ links
  rw [pack]
  exact ⟨final,fun i t h => more i t (ext i t h),last⟩
termination_by sizeOf r
decreasing_by
  have h := Array.sizeOf_lt_of_mem child.property
  cases r
  simp at h ⊢
  omega

/-- Flat table for one window. The final slot, when present, is the root. -/
structure Arena (μ : Type) where
  generation : Nat
  rows : Array (Row μ)
  valid : WellFormed rows

/-- Slot addresses are scoped to a single arena lineage. -/
structure Handle where
  generation : Nat
  slot : Nat
  deriving DecidableEq, Repr

private theorem empty_ok : WellFormed (#[] : Array (Row μ)) := by
  intro i r h
  simp at h

/-- Start a new history with no root. -/
def empty : Arena μ := ⟨0,#[],empty_ok⟩

/-- Replace the entire table, releasing all retired payloads. -/
def replace (a : Arena μ) (next : Option (Retained μ)) : Arena μ :=
  match next with
  | none => ⟨a.generation+1,#[],empty_ok⟩
  | some t => ⟨a.generation+1,pack t #[],(pack_ok t #[] empty_ok).1⟩

/-- Reconstruct a retained tree in a single bottom-up pass. -/
def abs (a : Arena μ) : Option (Retained μ) :=
  (expand a.rows)[a.rows.size-1]?

/-- Packing into reused slots preserves every retained field. -/
theorem abs_replace (a : Arena μ) (next : Option (Retained μ)) :
    abs (replace a next) = next := by
  cases next with
  | none => rfl
  | some t => exact (pack_ok t #[] empty_ok).2.2

/-- A generation check and a single checked array read. -/
def resolve (a : Arena μ) (h : Handle) : Option (Row μ) :=
  if h.generation = a.generation then a.rows[h.slot]? else none

/-- Follow sibling indices from any slot, rejecting missing edges and invalid endpoints. -/
def walk (rows : Array (Row μ)) (slot : Nat) : List Nat → Option Nat
  | [] => if slot < rows.size then some slot else none
  | i :: path =>
    match rows[slot]?.bind (fun r => r.children[i]?) with
    | none => none
    | some child => walk rows child path

/-- Follow child positions from the installed root without expanding the table. -/
def handleAt (a : Arena μ) (path : List Nat) : Option Handle :=
  (walk a.rows (a.rows.size-1) path).map (Handle.mk a.generation)

/-- Read an owner's live state directly by path. -/
def stateAt (a : Arena μ) (path : List Nat) : Option (NodeId × Value) :=
  ((handleAt a path).bind (resolve a)).map (fun r => (r.id,r.state))

private theorem walk_eq (a : Arena μ) (slot : Nat) (path : List Nat) :
    (walk a.rows slot path).bind (fun i => (expand a.rows)[i]?) =
      Retained.prior (expand a.rows)[slot]? path := by
  induction path generalizing slot with
  | nil =>
    rw [walk]
    split
    · unfold Retained.prior
      rw [Option.bind_some]
      cases (expand a.rows)[slot]? <;> rfl
    · rename_i h
      rw [Array.getElem?_eq_none (by rw [size_expand]; omega)]
      rfl
  | cons i path ih =>
    rw [walk,Retained.prior_cons]
    cases hr : a.rows[slot]? with
    | none =>
      have hn := Array.getElem?_eq_none_iff.mp hr
      rw [Array.getElem?_eq_none (show (expand a.rows).size ≤ slot by rw [size_expand]; omega)]
      simp [Retained.previous,Retained.prior]
    | some r =>
      obtain ⟨t,ht,_,links⟩ := a.valid _ _ hr
      have eq := congrArg (fun xs => xs[i]?) links
      simp only [Array.getElem?_map] at eq
      rw [ht]
      simp only [Option.bind_some,Retained.previous]
      cases hi : r.children[i]? <;> cases hj : t.children[i]? <;> simp [hi,hj] at eq ⊢
      · rfl
      rw [ih,eq]

private theorem walk_live (rows : Array (Row μ)) (slot i : Nat) (path : List Nat)
    (h : walk rows slot path = some i) : i < rows.size := by
  induction path generalizing slot with
  | nil => simp [walk] at h; exact h.2 ▸ h.1
  | cons _ _ ih =>
    rw [walk] at h
    split at h
    · contradiction
    · exact ih _ h

/-- Every issued address resolves to the actual retained subtree payload. -/
theorem handle_live (a : Arena μ) (path : List Nat) (h : Handle)
    (issued : handleAt a path = some h) :
    ∃ t r, Retained.prior (abs a) path = some t ∧ resolve a h = some r ∧
      r = row t r.children := by
  obtain ⟨i,hi,rfl⟩ := Option.map_eq_some_iff.mp issued
  have lt := walk_live _ _ _ _ hi
  have hr := Array.getElem?_eq_getElem lt
  obtain ⟨t,ht,payload,_⟩ := a.valid _ _ hr
  exact ⟨t,_,by rw [abs,← walk_eq,hi,Option.bind_some,ht],by simp [resolve],payload⟩

/-- Every live handle uses the current generation, including the root. -/
theorem issued_generation (a : Arena μ) (path : List Nat) (h : Handle)
    (issued : handleAt a path = some h) : h.generation = a.generation := by
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp issued
  rfl

/-- Constant-time state access per path component simulates recursive lookup. -/
theorem stateAt_eq (a : Arena μ) (path : List Nat) :
    stateAt a path = (abs a).bind (fun t => t.stateAt path) := by
  have eq : (abs a).bind (fun t => t.stateAt path) =
      (Retained.prior (abs a) path).map (fun t => (t.id,t.state)) := by
    cases abs a <;> rfl
  rw [eq,stateAt]
  cases h : handleAt a path with
  | none =>
    simp only [handleAt, Option.map_eq_none_iff] at h
    rw [abs,← walk_eq,h]
    rfl
  | some addr =>
    obtain ⟨t,r,ht,hr,hp⟩ := handle_live a path addr h
    rw [ht,Option.bind_some,hr,hp]
    rfl

/-- A different generation never resolves, even at an occupied index. -/
theorem stale (a : Arena μ) (h : Handle) (old : h.generation ≠ a.generation) :
    resolve a h = none := by rw [resolve,ite_eq_right old]

/-- No failed lookup can yield an address. Conversely every current
retained position is reachable via a handle. -/
theorem missing (a : Arena μ) (path : List Nat) :
    handleAt a path = none ↔ Retained.prior (abs a) path = none := by
  cases h : handleAt a path with
  | none =>
    simp only [handleAt,Option.map_eq_none_iff] at h
    rw [abs,← walk_eq,h]
    simp
  | some addr =>
    obtain ⟨t,_,ht,_⟩ := handle_live a path addr h
    simp [ht]

/-- Retire all handles once per replacement, including clear and reinstall. -/
theorem generation_replace (a : Arena μ) (next : Option (Retained μ)) :
    (replace a next).generation = a.generation + 1 := by cases next <;> rfl

/-- A stale handle stays stale through any sequence of slot reuses. -/
theorem retired (a : Arena μ) (path : List Nat) (h : Handle)
    (issued : handleAt a path = some h)
    (next : Option (Retained μ)) (later : List (Option (Retained μ))) :
    resolve (later.foldl replace (replace a next)) h = none := by
  have gen : ∀ b : Arena μ, (later.foldl replace b).generation = b.generation + later.length := by
    induction later with
    | nil => intro; rfl
    | cons _ _ ih =>
      intro b
      rw [List.foldl_cons,ih,generation_replace,List.length_cons]
      omega
  apply stale
  rw [issued_generation a path h issued,gen,generation_replace]
  omega

/-- Reconciled arena and all duplicate-key diagnostics in their original order. -/
structure Update (μ : Type) where
  arena : Arena μ
  warnings : Array Keyed.Duplicate

/-- Check the declaration before expanding the previous tree. Delegate sibling
matching to the keyed policy, then install the result in a fresh generation.
On error keep the original arena, including its live handles. -/
def checked (lim : Limits) (a : Arena μ) (v : Node μ) : Result (Update μ) := do
  v.validate lim
  let result := Keyed.run (abs a) v
  return ⟨replace a (some result.tree),result.warnings⟩

/-- Checked replacement simulates keyed reconciliation with identical errors,
retained payloads and duplicate diagnostics. -/
theorem checked_eq (lim : Limits) (a : Arena μ) (v : Node μ) :
    (checked lim a v).map (fun u => (abs u.arena,u.warnings)) =
      (Keyed.checked lim (abs a) v).map (fun u => (some u.tree,u.warnings)) := by
  unfold checked Keyed.checked
  cases v.validate lim <;> simp [bind,Except.bind,pure,Except.pure,Except.map,abs_replace]

/-- Every successful checked publication preserves the flat invariant and
invalidates previous handles without generation wraparound. -/
theorem checked_ok (lim : Limits) (a : Arena μ) (v : Node μ) (u : Update μ)
    (ok : checked lim a v = .ok u) :
    WellFormed u.arena.rows ∧ u.arena.generation = a.generation+1 := by
  unfold checked at ok
  cases hv : v.validate lim <;> simp [hv,bind,Except.bind,pure,Except.pure] at ok
  subst u
  exact ⟨Arena.valid _,generation_replace ..⟩

end LeanGtk.TreeArena
