import LeanGtk.Tree.State
import LeanGtk.View.Map

/-!
# Deferred stateful views (Plan.md §4.7 V-2, §5.3)

`stateful% (initial) fun state setState => …` emits one state declaration.
`LocalState.render` matches that declaration against the last retained tree, then
builds its children from the live value. Nested blocks receive their own actual
paths, even after keyed reordering. Dispatch edits with `LocalState.dispatch`
before rendering the next frame.
-/

namespace LeanGtk

variable {μ α : Type}

/-- Lift ordinary handlers into a view that also sends local edits. -/
def View.withLocalState (v : View μ) : View (LocalMsg μ) := View.map LocalMsg.app v

/-- Explicitly tagged counterpart of `stateful%`. The body is deferred until the
parent has resolved this node's position or key. -/
def stateful [Storable α] (tag : String) (initial : α)
    (content : α → (α → LocalMsg μ) → View (LocalMsg μ)) : View (LocalMsg μ) :=
  let resolve := fun owner value =>
    match Storable.decode (α := α) value with
    | none => LocalMsg.invalid
    | some a => .body (fun _ => (content a (LocalState.setter owner)).nodes)
  .emit { kind := .stateful, stateTag := some tag, initialState := Storable.encode initial,
          handlers := { onResolve := some resolve } }

/-- An encoded value resolves to exactly the declared body with a typed setter
that targets the current identity. -/
theorem stateful_body [Storable α] (tag : String) (initial a : α) (owner : NodeId)
    (content : α → (α → LocalMsg μ) → View (LocalMsg μ)) :
    LocalState.body (stateful tag initial content).one.handlers owner (Storable.encode a) =
      .ok (fun _ => (content a (LocalState.setter owner)).nodes) := by
  simp [stateful, LocalState.body]

namespace LocalState

private abbrev Policy (μ : Type) := Reconcile.Resolver (LocalMsg μ)
private abbrev Live (μ : Type) := Retained (LocalMsg μ)

private def children (n : Node (LocalMsg μ)) (path : IdPath) (value : Value) :
    Result (Array (Node (LocalMsg μ))) := do
  if n.kind = .stateful then
    let build ← body n.handlers (n.idAt path) value
    return build ()
  return n.children

-- Count the root as depth one. The strict depth check precedes evaluating a
-- suspended body. Recursive calls consume a level in the configured window tree.
private def visit (lim : Limits) (resolve : Policy μ) (old : Option (Live μ))
    (n : Node (LocalMsg μ)) (path : IdPath) (depth used : Nat) :
    Result (Live μ × Nat) := do
  if _h : depth < lim.treeDepth then
    lim.check .nodes (used + 1)
    Node.validate lim { n with children := #[] }
    let value := Reconcile.nextState old (n.idAt path) n.initialState
    let cs ← children n path value
    lim.check .children cs.size
    let select := resolve (Retained.previous old) cs
    let mut out := #[]
    let mut count := used + 1
    for child in cs do
      let slot := select out.size child
      let (next, total) ← visit lim resolve slot.old child (path.child out.size slot.key)
        (depth + 1) count
      out := out.push next
      count := total
    return (Retained.ofNode n path value out, count)
  else
    throw (.limitExceeded .treeDepth (depth + 1) lim.treeDepth)
termination_by lim.treeDepth - depth
decreasing_by omega

/-- Resolve a view against previous state and enforce tree and payload budgets
on the actual expanded nodes. Pass the same sibling policy on successive frames. -/
def render (lim : Limits) (old : Option (Retained (LocalMsg μ))) (v : View (LocalMsg μ))
    (resolve : Reconcile.Resolver (LocalMsg μ) := Reconcile.positional) :
    Result (Retained (LocalMsg μ)) := do
  let n := v.one
  let (tree, _) ← visit lim resolve old n (IdPath.root.child 0 n.key) 0 0
  return tree

/-- A plain area (`Node.Area`) needs no state and is taken as it is. -/
theorem render_area {lim : Limits} (v : View (LocalMsg μ)) (area : v.one.Area)
    (depth : 0 < lim.treeDepth) (nodes : 0 < lim.nodes) (resolve : Reconcile.Resolver (LocalMsg μ)) :
    ∃ r, render lim none v resolve = .ok r ∧ r.shape = v.one := by
  have count : lim.check .nodes (0+1) = .ok () := (Limits.check_eq_ok_iff ..).mpr nodes
  have zero : lim.check .children 0 = .ok () := (Limits.check_eq_ok_iff ..).mpr (Nat.zero_le _)
  have valid := area.validate depth nodes
  have made (path : IdPath) : ∃ r, visit lim resolve none v.one path 0 0 = .ok (r,0+1) ∧
      r.shape = v.one := by
    generalize v.one = n at *
    have kind := area.kind
    have leaf := area.children
    obtain ⟨sort,props,handlers,key,tag,initial,children'⟩ := n
    dsimp only at kind leaf
    subst kind leaf
    have same (path value) : children (⟨.spacer,props,handlers,key,tag,initial,#[]⟩ : Node (LocalMsg μ))
        path value = .ok #[] := rfl
    rw [visit]
    simp only [depth,dite_true,count,zero,valid,same,Array.size_empty,bind,Except.bind]
    refine ⟨_,rfl,?_⟩
    rw [Retained.shape]
    simp [Retained.ofNode,Node.idAt,Retained.kind,Retained.stateTag]
  obtain ⟨r,made,shape⟩ := made (IdPath.root.child 0 v.one.key)
  refine ⟨r,?_,shape⟩
  simp only [render,made,bind,Except.bind,pure,Except.pure]

private theorem visit_state (lim : Limits) (resolve : Policy μ) (old : Option (Live μ))
    (n : Node (LocalMsg μ)) (path : IdPath) (depth used total : Nat) (tree : Live μ)
    (h : visit lim resolve old n path depth used = .ok (tree, total)) :
    tree.id = n.idAt path ∧
    tree.state = Reconcile.nextState old (n.idAt path) n.initialState := by
  rw [visit] at h
  split at h
  · simp only [bind, Except.bind, pure, Except.pure] at h
    repeat first | contradiction | split at h
    cases h
    exact ⟨rfl, rfl⟩
  · contradiction

/-- Every successful render uses the identity and live state chosen by reconciliation. -/
theorem render_state (lim : Limits) (old : Option (Retained (LocalMsg μ)))
    (v : View (LocalMsg μ)) (resolve : Reconcile.Resolver (LocalMsg μ))
    (tree : Retained (LocalMsg μ)) (h : render lim old v resolve = .ok tree) :
    tree.id = v.one.identity IdPath.root 0 ∧
    tree.state = Reconcile.nextState old (v.one.identity IdPath.root 0) v.one.initialState := by
  unfold render at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · contradiction
  rename_i pair hp
  obtain ⟨result, total⟩ := pair
  cases h
  exact visit_state _ _ _ _ _ _ _ total result hp

private theorem visit_depth {lim : Limits} {resolve : Policy μ} {old : Option (Live μ)}
    {n : Node (LocalMsg μ)} {path : IdPath} {depth used total : Nat} {tree : Live μ}
    (h : visit lim resolve old n path depth used = .ok (tree,total)) :
    depth + Nested.depth tree ≤ lim.treeDepth ∧ used + Nested.nodes tree = total ∧ total ≤ lim.nodes := by
  induction fuel : lim.treeDepth - depth generalizing old n path depth used total tree with
  | zero =>
    rw [visit,dite_eq_right (by omega)] at h
    contradiction
  | succ fuel ih =>
    rw [visit] at h
    split at h <;> try contradiction
    rename_i deep
    simp only [bind,Except.bind,pure,Except.pure] at h
    split at h <;> try contradiction
    rename_i room
    have room : used + 1 ≤ lim.nodes := (Limits.check_eq_ok_iff ..).mp room
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i out loop
    cases h
    rw [← Array.forIn_toList] at loop
    have h := Nested.loop_ok (fun _ (a : Array (Live μ) × Nat) =>
        (∀ c ∈ a.1.toList, depth + 1 + Nested.depth c ≤ lim.treeDepth) ∧
        used + 1 + (a.1.toList.map Nested.nodes).sum = a.2 ∧ a.2 ≤ lim.nodes)
      ⟨by simp,by simp,room⟩ (by
        intro front c a s _ h step
        split at step <;> cases step
        rename_i one
        have t := ih one (by omega)
        refine ⟨_,rfl,?_,?_,t.2.2⟩
        · intro x mem
          rw [Array.toList_push] at mem
          rcases List.mem_append.mp mem with mem | mem
          · exact h.1 x mem
          · cases List.mem_singleton.mp mem
            exact t.1
        · rw [Array.toList_push,List.map_append,List.sum_append]
          simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
          omega) loop
    obtain ⟨room,eq⟩ : ∃ k, lim.treeDepth = depth + 1 + k := ⟨lim.treeDepth - (depth+1),by omega⟩
    refine ⟨?_,?_,h.2.2⟩
    · have : Nested.depth (Retained.ofNode n path (Reconcile.nextState old (n.idAt path) n.initialState)
          out.1) ≤ room + 1 :=
        Nested.depth_le.mpr fun c mem => by have := h.1 c mem; omega
      omega
    · rw [Nested.nodes_eq]
      have := h.2.1
      simp only [Nested.kids,Retained.ofNode]
      omega

/-- An expanded tree has at most `treeDepth` levels and `nodes` nodes. The body of a state declaration
below the limit is never evaluated, because the recursion itself ends there. -/
theorem render_depth {lim : Limits} {old : Option (Retained (LocalMsg μ))} {v : View (LocalMsg μ)}
    {resolve : Reconcile.Resolver (LocalMsg μ)} {tree : Retained (LocalMsg μ)}
    (h : render lim old v resolve = .ok tree) :
    Nested.Fits lim tree := by
  simp only [render,bind,Except.bind,pure,Except.pure] at h
  split at h <;> try contradiction
  rename_i done
  cases h
  have := visit_depth done
  exact ⟨by omega,by omega⟩

end LocalState
end LeanGtk
