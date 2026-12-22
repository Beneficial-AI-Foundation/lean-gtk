import LeanGtk.A11y.Fast.Diff

/-! # Incremental accessibility guarantees (Plan.md §4.9 X-1, §8.4 P-1, P-3) -/

namespace LeanGtk.Spec
open A11y A11y.Diff

/-- PRIMARY SPEC
Changing focus on a cached presentation produces the full current accessible
tree, including all occurrences of duplicate identities (X-1, P-3). -/
def incrementalA11y_focus : Prop :=
  ∀ {μ : Type} {lim} {root : LaidOut μ lim} {policy} (s : Snapshot root policy) focus,
    (refocus s focus).tree = derive root focus policy

/-- PRIMARY SPEC
Rebuilding a parent from current child snapshots and applying the resulting
splice to any prior bridge table gives the exact new accessibility tree,
including order, geometry, state and advertised actions (X-1, P-1, P-3). -/
def incrementalA11y_update : Prop :=
  ∀ {μ : Type} {lim} (root : LaidOut μ lim) focus policy children current old,
    let next := assemble root focus policy children current
    next.tree = derive root focus policy ∧
      (between old next.tree).apply old = derive root focus policy

end LeanGtk.Spec
