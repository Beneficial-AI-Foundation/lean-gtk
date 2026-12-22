import LeanGtk.View.Stateful

/-! # Local state preservation and typed dispatch (Plan.md §4.7 V-2, §5.3) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
V-2. A previous live value survives reconciliation at the same path, kind and
state tag, independently of the new initializer. A changed identity reads its
own encoded initializer. These laws apply at any subtree selected by the resolver. -/
def local_state_preserved : Prop :=
  ∀ (μ α : Type) [Storable α] (resolve : Reconcile.Resolver μ) (old : Retained μ)
    (n : Node μ) (path : IdPath) (value : α),
    let next := Reconcile.atPath resolve (some old) n path
    (old.id = n.idAt path → LocalState.read α old = some value →
      LocalState.read α next = some value) ∧
    (old.id ≠ n.idAt path → n.initialState = Storable.encode value →
      LocalState.read α next = some value)

/-- PRIMARY SPEC
V-2. A successful typed edit is readable at its live owner. The deferred renderer
uses the same state selection rule as ordinary reconciliation, and resolving a
declared block at an encoded value gives the exact typed body and setter. -/
def local_state_render : Prop :=
  ∀ (μ α : Type) [Storable α],
    (∀ (r next : Retained (LocalMsg μ)) owner (a : α),
      LocalState.write r owner (Storable.encode a) = .ok next →
        ∃ path target, next.locate path = some target ∧ target.id = owner ∧
          LocalState.read α target = some a) ∧
    (∀ lim old (v : View (LocalMsg μ)) resolve tree,
      LocalState.render lim old v resolve = .ok tree →
      tree.id = v.one.identity IdPath.root 0 ∧
      tree.state = Reconcile.nextState old (v.one.identity IdPath.root 0) v.one.initialState) ∧
    (∀ tag (initial a : α) owner (content : α → (α → LocalMsg μ) → View (LocalMsg μ)),
      LocalState.body (stateful tag initial content).one.handlers owner (Storable.encode a) =
        .ok (fun _ => (content a (LocalState.setter owner)).nodes))

end LeanGtk.Spec
