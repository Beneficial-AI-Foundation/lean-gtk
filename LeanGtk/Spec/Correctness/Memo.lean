import LeanGtk.View.Memo

/-! # Cache soundness (Plan.md §4.7 V-6) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
V-6. For every builder and lawful input equality, a warm or cold cache emits
the exact freshly built roots. Every sibling resolution policy then produces
the same retained tree with the current live state. Checked reconciliation
also returns the same result under the current limits. -/
def memo_sound : Prop :=
  ∀ (κ μ : Type) [BEq κ] [LawfulBEq κ] (buildView : κ → View μ) (key : κ)
    (cache : Option (Memo buildView)),
    let v := (memo buildView key cache).view
    v.nodes = (buildView key).nodes ∧
    (∀ resolve old, Reconcile.withResolver resolve old v.one =
      Reconcile.withResolver resolve old (buildView key).one) ∧
    (∀ lim old, reconcileChecked lim old v.one = reconcileChecked lim old (buildView key).one)

end LeanGtk.Spec
