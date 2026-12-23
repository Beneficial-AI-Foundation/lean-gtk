import LeanGtk.Spec.Correctness.Arena

/-! # Dense retained tree refinement (Plan.md §4.7 V-1, V-2, §4.12 P-2, P-5, §8.4) -/

namespace LeanGtk.Proofs
open TreeArena

/-- Bottom-up reconstruction inverts packing and preserves positional reads. -/
theorem arena_tree : Spec.arena_tree :=
  fun a next path => ⟨Arena.valid _,abs_replace a next,stateAt_eq a path⟩

/-- Reconciliation checks budgets and advances the generation on success. -/
theorem arena_checked : Spec.arena_checked := by
  intro μ lim a v
  refine ⟨checked_eq lim a v,?_⟩
  intro u ok
  obtain ⟨wf,gen⟩ := checked_ok lim a v u ok
  refine ⟨wf,?_⟩
  intro path h issued
  apply stale
  rw [issued_generation a path h issued,gen]
  omega

/-- Handle issuance matches tree membership and later generations cannot alias. -/
theorem arena_handles : Spec.arena_handles :=
  fun a path => ⟨missing a path,fun h issued =>
    ⟨handle_live a path h issued,retired a path h issued⟩⟩

end LeanGtk.Proofs
