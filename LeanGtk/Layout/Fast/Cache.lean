import LeanGtk.Layout.Protocol

/-! # Bounded layout reuse (Plan.md §4.5 L-5, §8.4 P-3)

A cache belongs to one subtree and environment. These indices include the
policy closures, so no function comparison, user key or hash is trusted.
Start empty when either changes. Keep the last distinct proposals inserted,
newest first. Hits leave the queue untouched. A capacity of zero disables
retention. The bound counts complete passes, including their diagnostics.
-/

namespace LeanGtk.LayoutCache

/-- A FIFO of complete certified layout passes for at most `capacity` proposals. -/
structure Bounded (node : LayoutNode) (env : LayoutEnv) (capacity : Nat) where
  entries : List (LayoutCache node env)
  bound : entries.length ≤ capacity

/-- One access, distinguishing actual reuse from a fresh measurement.
The counters in the stored pass describe the original measurement. -/
structure Access (node : LayoutNode) (env : LayoutEnv) (capacity : Nat) where
  entry : LayoutCache node env
  hit : Bool
  cache : Bounded node env capacity

namespace Bounded

/-- Begin with no proposals retained. -/
def empty (node : LayoutNode) (env : LayoutEnv) (capacity : Nat) : Bounded node env capacity :=
  ⟨[], Nat.zero_le capacity⟩

variable {node : LayoutNode} {env : LayoutEnv} {capacity : Nat}

/-- Match both axes of the proposal exactly, including unbounded maxima. -/
def lookup (cache : Bounded node env capacity) (c : Constraints) : Option (LayoutCache node env) :=
  cache.entries.find? fun entry => decide (entry.constraints = c)

/-- Reuse a complete pass, or run full layout once and drop the oldest
proposal if necessary. The hit branch never prepares or visits the tree. -/
def access (cache : Bounded node env capacity) (c : Constraints) : Access node env capacity :=
  match cache.lookup c with
  | some entry => ⟨entry, true, cache⟩
  | none =>
    let entry : LayoutCache node env := ⟨c, layoutPass node env c, rfl⟩
    ⟨entry, false, ⟨(entry :: cache.entries).take capacity, by
      rw [List.length_take]
      exact Nat.min_le_left ..⟩⟩

end Bounded
end LeanGtk.LayoutCache
