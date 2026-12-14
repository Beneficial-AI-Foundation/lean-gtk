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

end LocalState
end LeanGtk
