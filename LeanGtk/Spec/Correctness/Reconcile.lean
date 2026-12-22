import LeanGtk.Tree.Reconcile

/-! # Declarative shape and positional state ownership (Plan.md §4.7 V-1, V-2) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
Erasing live state recovers the complete new declaration, including handlers and
initializers. Empty reconciliation equals the independent constructor (V-1). -/
def reconcile_view : Prop :=
  ∀ (μ : Type) (old : Option (Retained μ)) (v : Node μ),
    (reconcile old v).shape = v ∧ reconcile Retained.empty v = build v

/-- PRIMARY SPEC
A surviving identity at any depth keeps the previous live value, regardless of
changes to the declarative initializer, properties or handlers (V-2). -/
def reconcile_keep : Prop :=
  ∀ (μ : Type) (old : Option (Retained μ)) (v : Node μ) (is : List Nat)
    (before : Retained μ) (now : Node μ),
    Retained.prior old is = some before → v.ownerAt is = some (before.id,now) →
      (reconcile old v).stateAt is = some (before.id,before.state)

/-- PRIMARY SPEC
If the old candidate is missing or differs in path, kind or state tag, the live
value is the new initializer. A removed position retains no subtree (V-2). -/
def reconcile_replace : Prop :=
  ∀ (μ : Type) (old : Option (Retained μ)) (v : Node μ) (is : List Nat),
    (∀ (id : NodeId) (now : Node μ), v.ownerAt is = some (id,now) →
      (∀ before, Retained.prior old is = some before → before.id ≠ id) →
      (reconcile old v).stateAt is = some (id,now.initialState)) ∧
    (v.ownerAt is = none → (reconcile old v).locate is = none)

/-- SECONDARY SPEC
For any sibling resolution, reconstruction still gives the new declaration, and
the selected candidate must pass the same identity check before reuse (V-1, V-2). -/
def reconcile_resolver : Prop :=
  ∀ (μ : Type) (f : Reconcile.Resolver μ) (old : Option (Retained μ)) (v : Node μ)
    (p : IdPath),
    let r := Reconcile.atPath f old v p
    r.shape = v ∧ r.id = v.idAt p ∧ r.state = Reconcile.nextState old (v.idAt p) v.initialState

end LeanGtk.Spec
