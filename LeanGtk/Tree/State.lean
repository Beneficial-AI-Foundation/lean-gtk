import LeanGtk.Tree.Reconcile

/-!
# Typed local state (Plan.md §4.7 V-2, §5.3)

The retained tree is the store. A setter captures the resolved identity, never a
position in an old array. Resolve that path against the current tree, then check
the kind, declaration tag and live decoder before committing. Child construction
is suspended so validating a write does not re-run a view.
-/

namespace LeanGtk

-- No structural recursion or size lemma is needed for suspended view bodies.
set_option genSizeOfSpec false in
/-- Application messages and toolkit-local edits share the ordinary handler slots.
Only a state declaration's resolution handler should return a body or a type error. -/
inductive LocalMsg (μ : Type) where
  | app (message : μ)
  | set (owner : NodeId) (value : Value)
  | body (build : Unit → Array (Node (LocalMsg μ)))
  | invalid

namespace LocalState

variable {μ α : Type}

/-- Read the node's live value using a checked decoder. -/
def read (α : Type) [Storable α] (r : Retained μ) : Option α :=
  Storable.decode r.state

/-- Supply a typed edit to the event dispatcher. -/
def setter [Storable α] (owner : NodeId) (value : α) : LocalMsg μ :=
  .set owner (Storable.encode value)

/-- A declaration body can run only at a value accepted by its live decoder. -/
def body (h : Handlers (LocalMsg μ)) (owner : NodeId) (value : Value) :
    Result (Unit → Array (Node (LocalMsg μ))) :=
  match h.onResolve with
  | some resolve =>
    match resolve owner value with
    | .body build => .ok build
    | _ => .error (.invalidArgument "state value does not match the declaration")
  | none => .error (.invalidArgument "missing state declaration")

private def replace (r : Retained (LocalMsg μ)) (owner : NodeId) (v : Value) :
    Result (Retained (LocalMsg μ)) := do
  if r.id != owner || owner.kind != .stateful then throw (.notFound "local state owner")
  let _ ← body r.handlers owner v
  return { r with state := v }

-- The path loses one component at each descent in the live tree.
private def descend (owner : NodeId) (v : Value) (r : Retained (LocalMsg μ)) :
    List IdPart → Result (Retained (LocalMsg μ))
  | [] => replace r owner v
  | part :: rest => do
    let wanted : IdPath := ⟨part :: r.id.path.reversed⟩
    let some i := r.children.findIdx? (fun child => child.id.path == wanted)
      | throw (.notFound "local state path")
    if h : i < r.children.size then
      let next ← descend owner v r.children[i] rest
      return { r with children := r.children.set i next }
    else throw (.notFound "local state child")

/-- Update one live owner. A stale path, changed declaration or invalid payload
fails without committing any part of the edit. Re-render after processing the event. -/
def write (r : Retained (LocalMsg μ)) (owner : NodeId) (v : Value) :
    Result (Retained (LocalMsg μ)) :=
  descend owner v r owner.path.parts.tail

/-- Either forward an application message, or update the retained local store.
Reject internal resolution results if they reach ordinary event dispatch. -/
def dispatch (r : Retained (LocalMsg μ)) (msg : LocalMsg μ) :
    Result (Retained (LocalMsg μ) × Option μ) :=
  match msg with
  | .app value => .ok (r, some value)
  | .set owner value => do return (← write r owner value, none)
  | _ => .error (.invalidArgument "state resolution is not an event")

private theorem descend_live (owner : NodeId) (v : Value) (r next : Retained (LocalMsg μ))
    (parts : List IdPart) (h : descend owner v r parts = .ok next) :
    ∃ indices, next.stateAt indices = some (owner, v) := by
  induction parts generalizing r next with
  | nil =>
    rw [descend] at h
    unfold replace at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    split at h
    · contradiction
    rename_i hcheck
    simp at hcheck
    split at h
    · contradiction
    cases h
    exact ⟨[], by simp [Retained.stateAt, Retained.locate, hcheck.1]⟩
  | cons part rest ih =>
    rw [descend] at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    split at h
    · rename_i i hi
      split at h
      · rename_i lt
        split at h
        · contradiction
        rename_i changed selected
        cases h
        obtain ⟨path, hp⟩ := ih _ changed selected
        refine ⟨i :: path, ?_⟩
        simpa [Retained.stateAt, Retained.locate, lt] using hp
      · contradiction
    · contradiction

/-- A successful typed edit has the expected owner and value at a current slot. -/
theorem write_read [Storable α] (r next : Retained (LocalMsg μ)) (owner : NodeId) (a : α)
    (h : write r owner (Storable.encode a) = .ok next) :
    ∃ path target, next.locate path = some target ∧ target.id = owner ∧ read α target = some a := by
  obtain ⟨path, hp⟩ := descend_live _ _ _ _ _ h
  unfold Retained.stateAt at hp
  obtain ⟨target, ht, hid⟩ := Option.map_eq_some_iff.mp hp
  obtain ⟨hi, hv⟩ := Prod.mk.inj hid
  exact ⟨path, target, ht, hi, by simp [read, hv]⟩

/-- At a matching identity, the typed state read is independent of the new
initializer, for every sibling resolver. -/
theorem preserved [Storable α] (resolve : Reconcile.Resolver μ) (old : Retained μ)
    (n : Node μ) (path : IdPath) (value : α)
    (hid : old.id = n.idAt path) (hv : read α old = some value) :
    read α (Reconcile.atPath resolve (some old) n path) = some value := by
  unfold read at *
  rw [Reconcile.atPath_state]
  simpa [Reconcile.nextState, hid] using hv

/-- A different identity reads the encoded initial value. -/
theorem reset [Storable α] (resolve : Reconcile.Resolver μ) (old : Retained μ)
    (n : Node μ) (path : IdPath) (value : α)
    (hid : old.id ≠ n.idAt path) (hi : n.initialState = Storable.encode value) :
    read α (Reconcile.atPath resolve (some old) n path) = some value := by
  rw [read, Reconcile.atPath_state]
  simp [Reconcile.nextState, hid, hi]

private theorem descend_depth {owner : NodeId} {v : Value} {parts : List IdPart}
    {r next : Retained (LocalMsg μ)} (h : descend owner v r parts = .ok next) :
    Nested.depth next = Nested.depth r ∧ Nested.nodes next = Nested.nodes r := by
  induction parts generalizing r next with
  | nil =>
    rw [descend] at h
    unfold replace at h
    simp only [bind,Except.bind,pure,Except.pure] at h
    repeat' split at h
    all_goals first | contradiction | skip
    all_goals
      cases h
      exact ⟨Nested.depth_congr rfl,Nested.nodes_congr rfl⟩
  | cons part rest ih =>
    rw [descend] at h
    simp only [bind,Except.bind,pure,Except.pure] at h
    split at h <;> try contradiction
    rename_i i _
    split at h <;> try contradiction
    rename_i lt
    split at h <;> try contradiction
    rename_i changed selected
    cases h
    have same := ih selected
    have back (f : Retained (LocalMsg μ) → Nat) (eq : f changed = f r.children[i]) :
        (r.children.set i changed).toList.map f = r.children.toList.map f := by
      rw [Array.toList_set,List.map_set,eq]
      exact List.ext_getElem (by simp) fun j h₁ h₂ => by
        rw [List.getElem_set]
        split
        · subst_vars; simp
        · rfl
    exact ⟨Nested.depth_congr (back _ same.1),Nested.nodes_congr (back _ same.2)⟩

/-- A local edit neither adds a level nor a node (Plan.md §4.1 S-4). -/
theorem write_depth {r next : Retained (LocalMsg μ)} {owner : NodeId} {v : Value}
    (h : write r owner v = .ok next) :
    Nested.depth next = Nested.depth r ∧ Nested.nodes next = Nested.nodes r := descend_depth h

end LocalState
end LeanGtk
