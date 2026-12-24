import LeanGtk.Tree.Fast.LayoutSession

/-! # Retained placement across resize sequences (Plan.md §4.5 L-5, §8.4 P-3, S7) -/

namespace LeanGtk.Spec
open LayoutSession

/-- PRIMARY SPEC
Cold placement starts from the measured policy and produces the exact
reference result, including attachment and identity errors (L-5, P-3). -/
def layoutSession_start : Prop :=
  ∀ {μ : Type} {lim} (t : MeasuredTree μ lim) capacity q,
    let s := start t capacity q
    s.Valid ∧ s.current.request = q ∧ s.current.result = reference t q

/-- PRIMARY SPEC
Each resize preserves both placement entries and the child identities.
The returned result agrees with full placement for the requested proposal,
origin and clip, including the complete attached tree and diagnostics (L-5, P-3). -/
def layoutSession_resize : Prop :=
  ∀ {μ : Type} {lim} {t : MeasuredTree μ lim} {capacity} (s : Session t capacity) q,
    s.Valid → (s.resize q).Valid ∧ (s.resize q).current.request = q ∧
      (s.resize q).current.result = reference t q

/-- PRIMARY SPEC
Returning to the current size after any one intervening request reuses
the complete original placement and performs no child work. The child
proposal histories remain as they were after the intervening request (L-5, P-3). -/
def layoutSession_repeat : Prop :=
  ∀ {μ : Type} {lim} {t : MeasuredTree μ lim} {capacity} (s : Session t capacity) q,
    let next := s.resize q
    let back := next.resize s.current.request
    back.childHits = none ∧ back.current = s.current ∧ back.core = next.core

/-- PRIMARY SPEC
On a complete placement miss, each child reports a hit exactly for a
retained proposal at its current position. The new child histories are
the ones produced by the certified boundary traversal (L-5, P-3). -/
def layoutSession_children : Prop :=
  ∀ {μ : Type} {lim} {t : MeasuredTree μ lim} {capacity} (s : Session t capacity) q,
    s.current.request ≠ q → (∀ e, s.previous = some e → e.request ≠ q) →
    let plan := s.core.rule.plan t.layoutEnv (s.core.children.map Relayout.Child.summary).toArray
      q.constraints
    let flags := s.core.children.zipIdx.map fun (child,i) =>
      (child.cache.lookup (plan.proposals[i]?.getD .unbounded)).isSome
    (s.resize q).childHits = some flags.toArray ∧
      (s.resize q).core.children =
        (Relayout.run s.core.rule s.core.children q.constraints).children

end LeanGtk.Spec
