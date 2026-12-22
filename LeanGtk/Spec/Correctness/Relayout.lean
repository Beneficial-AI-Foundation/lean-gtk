import LeanGtk.Layout.Fast.Boundaries

/-! # Relayout boundary guarantees (Plan.md §4.5 L-5, §8.4 P-3) -/

namespace LeanGtk.Spec
open Relayout

/-- PRIMARY SPEC
Even after replacing or reordering children, relayout gives the complete fresh
pass, including all diagnostics and counters, and preserves child identity (L-5). -/
def relayout_full : Prop :=
  ∀ {env capacity} rule (children : List (Child env capacity)) c,
    let out := run rule children c
    out.pass = layoutPass (.mk rule (children.map Child.node)) env c ∧
      out.children.map Child.node = children.map Child.node

/-- PRIMARY SPEC
Each child step reuses a pass exactly when the current proposal is retained
for that child. The updated boundary stores the corresponding cache (L-5, P-3). -/
def relayout_invalidation : Prop :=
  ∀ {env capacity} cs (acc : Batch env capacity) (child : Child env capacity),
    let c := (cs : Array Constraints)[acc.batch.boxes.size]?.getD .unbounded
    let next := step cs acc child
    (next.hits = acc.hits.push true ↔ ∃ e ∈ child.cache.entries, e.constraints = c) ∧
      next.children = acc.children.push { child with cache := (child.cache.access c).cache }

end LeanGtk.Spec
