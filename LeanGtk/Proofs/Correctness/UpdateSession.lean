import LeanGtk.Spec.Correctness.UpdateSession

/-! # Snapshot and sibling update correctness (Plan.md §4.7 V-3/V-6, §8.4 P-1/P-3) -/

namespace LeanGtk.Proofs
open UpdateSession KeyedMoves

/-- A fixed-point reconciliation and a certified paint snapshot justify full reuse. -/
theorem update_session : Spec.update_session := by
  intro κ μ α _ _ make draw
  exact ⟨step_eq_reference, fun c => by simp [step]⟩

/-- The adapter sees exactly the live keys after removing declaration metadata. -/
theorem update_session_moves : Spec.update_session_moves := by
  intro μ old tree change
  have hk : Keyed.keys tree.shape.children = tree.children.toList.filterMap Retained.key := by
    have key (r : Retained μ) : r.shape.key = r.key := by rw [Retained.shape]
    simp [Keyed.keys,Retained.shape_children,List.filterMap_map,Function.comp_def,key]
  cases change with
  | unchanged h => exact h
  | planned batch eq =>
    rw [forChildren_eq] at eq
    rw [hk,Retained.shape_children,Array.size_map] at eq
    split at eq
    · rename_i h
      cases batch <;> simp only [Option.some.injEq,reduceCtorEq] at eq
      subst_vars
      exact ⟨h,replay_eq h.2.2.1 h.2.2.2,fun _ t => minimal h.2.2.2 t⟩
    · cases batch <;> first | assumption | contradiction

/-- A fresh batch wraps the retained presentation without replaying previous effects. -/
theorem update_session_snapshot : Spec.update_session_snapshot := by
  intro σ μ ε ρ lim _ _ cfg p prior b
  exact Snapshot.Incremental.step_eq cfg p prior b

end LeanGtk.Proofs
