import LeanGtk.Tree.Fast.Reconcile
import LeanGtk.View.Memo

/-! # Incremental reconciliation guarantees (Plan.md §4.7 V-6, §8.4 P-1, P-3) -/

namespace LeanGtk.Spec
open IncrementalReconcile

/-- PRIMARY SPEC
P-1, P-3. Every cold start, clean frame or dirty live tree yields exactly
the result of rebuilding and reconciling, including all handlers and errors. -/
def incremental_reconcile : Prop :=
  ∀ {κ μ : Type} [BEq κ] [LawfulBEq κ] (p : Policy μ) (make : κ → Result (Node μ))
    (key : κ) (prior : Prior p make),
    (step p make key prior).map Entry.tree =
      (make key).map (Reconcile.withResolver p.resolve prior.current)

/-- PRIMARY SPEC
V-6, P-3. With the window's keyed policy and budget checks, the incremental
path agrees with full reconciliation of a memoised view for any memo history.
A clean repeat returns the entire existing entry unchanged. -/
def incremental_reconcile_memo : Prop :=
  ∀ {κ μ : Type} [BEq κ] [LawfulBEq κ] (buildView : κ → View μ) (lim : Limits)
    (key : κ) (cache : Option (Memo buildView)),
    let make := fun k => (buildView k).checked lim
    (∀ prior : Prior keyed make,
      (step keyed make key prior).map Entry.tree =
        ((memo buildView key cache).view.checked lim).map
          (Reconcile.withResolver Keyed.resolve prior.current)) ∧
    (∀ e : Entry keyed make, step keyed make e.key (.clean e) = .ok e)

end LeanGtk.Spec
