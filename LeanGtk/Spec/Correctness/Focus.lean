import LeanGtk.Event.Focus

/-! # Window focus and nonmodal keyboard traversal (Plan.md §4.6 H-5) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
Only one owner can be focused. For every presented subtree the available owners
are exactly its visible, enabled nodes accepted by the focus policy (H-5). -/
def focus_ownership : Prop :=
  ∀ (μ : Type) (lim : Limits) (root : LaidOut μ lim) (accept : Retained μ → Bool),
    let s := Focus.Scope.ofTree root accept
    (∀ id, id ∈ s.order ↔ ∃ t ∈ Focus.nodes root,
      t.id = id ∧ t.style.hidden = false ∧ ¬t.visibleFrame.IsEmpty ∧
      t.style.disabled = false ∧ accept t.source) ∧
    ∀ x : Focus.State, s.Valid x → ∀ a b, x = some a → x = some b → a = b ∧ a ∈ s.order

/-- PRIMARY SPEC
Reconciliation against any replacement scope clears stale owners and keeps
eligible ones. Direct requests and both tab directions always leave valid focus (H-5). -/
def focus_repair : Prop :=
  ∀ (s : Focus.Scope) (x : Focus.State),
    (∀ id, s.repair x = some id ↔ x = some id ∧ id ∈ s.order) ∧
    s.Valid (s.repair x) ∧ (∀ id, s.Valid (s.request id)) ∧
    s.Valid (s.tabNext x) ∧ s.Valid (s.tabPrev x)

/-- PRIMARY SPEC
Forward traversal is a cyclic permutation with Shift+Tab as inverse. Every
eligible identity is reachable within one cycle, including from no focus (H-5). -/
def focus_cycle : Prop :=
  ∀ s : Focus.Scope,
    s.order.Nodup ∧
    (∀ n i (hi : i < s.order.length),
      s.tabSteps n (some s.order[i]) = s.order[(i + n) % s.order.length]?) ∧
    ∀ a ∈ s.order,
      s.tabPrev (s.tabNext (some a)) = some a ∧
      s.tabNext (s.tabPrev (some a)) = some a ∧
      (∃ n ≤ s.order.length, s.tabSteps n none = some a) ∧
      ∀ b ∈ s.order, ∃ n < s.order.length, s.tabSteps n (some a) = some b

end LeanGtk.Spec
