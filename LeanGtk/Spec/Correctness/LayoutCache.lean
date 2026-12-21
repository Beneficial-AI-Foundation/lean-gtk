import LeanGtk.Layout.Fast.Cache

/-! # Bounded layout cache coherence (Plan.md §4.5 L-5, §8.4 P-3) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
For any subtree, environment and capacity, a successful lookup returns exactly
the fresh pass for the requested proposal, including diagnostics and counters.
Access on a hit returns that entry and leaves storage unchanged (P-3, L-5). -/
def layoutCache_hit : Prop :=
  ∀ {node env capacity} (cache : LayoutCache.Bounded node env capacity) c entry,
    cache.lookup c = some entry →
      entry.constraints = c ∧ entry.pass = layoutPass node env c ∧
      cache.access c = ⟨entry, true, cache⟩

/-- PRIMARY SPEC
An access always returns the full fresh layout and respects the capacity.
With positive capacity, repeating the proposal immediately hits and preserves
the entire resulting cache (P-3, L-5). -/
def layoutCache_access : Prop :=
  ∀ {node env capacity} (cache : LayoutCache.Bounded node env capacity) c,
    let out := cache.access c
    out.entry.constraints = c ∧ out.entry.pass = layoutPass node env c ∧
      out.cache.entries.length ≤ capacity ∧
      (0 < capacity → out.cache.access c = ⟨out.entry, true, out.cache⟩)

end LeanGtk.Spec
