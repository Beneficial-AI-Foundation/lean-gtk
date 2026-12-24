import LeanGtk.Spec.Correctness.KeyedMoves

/-! # Sibling edits and their lower bound (Plan.md §4.7 V-3, §8.4) -/

namespace LeanGtk.Proofs
open KeyedMoves

/-- Both ordered filters of stationary keys agree, so the merge consumes each once. -/
theorem keyed_moves_replay : Spec.keyed_moves_replay := by
  intro old new ho hn
  exact ⟨replay_eq ho hn,(changes_eq old new).1,(changes_eq old new).2,moves_eq old new⟩

/-- The unmoved survivors of any valid sequence form a common subsequence. -/
theorem keyed_moves_minimal : Spec.keyed_moves_minimal := by
  intro old new _ hn
  exact ⟨cost_eq old new hn,(stationary_spec old new).2.2,fun _ t => minimal hn t⟩

/-- The adapter verifies complete keys and uniqueness on both sides. -/
theorem keyed_moves_eligible : Spec.keyed_moves_eligible := by
  intro μ old new
  exact forChildren_eq old new

end LeanGtk.Proofs
