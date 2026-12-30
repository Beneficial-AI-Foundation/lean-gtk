import LeanGtk.Proofs.Stability.TreeDepth
import LeanGtk.Spec.Stability.HitWork

/-! # The work of pointer targets (Plan.md §4.1 S-4, S-6, review/PLAN.md §7c) -/

namespace LeanGtk.Proofs

/-- By `HitTarget.counted_eq` and `HitTarget.counted_bound`. -/
theorem hit_work_bound : Spec.hit_work_bound := by
  intro μ lim t p accept counted
  obtain ⟨visited,tried,asked,miss⟩ := HitTarget.counted_bound t p accept
  refine ⟨HitTarget.counted_eq t p accept,visited,tried,asked,miss,?_⟩
  have := Nat.le_trans asked (Nat.mul_le_mul_right (Nested.depth t) tried)
  rw [Nat.add_mul,Nat.mul_comm (Nested.depth t)]
  simp only [HitWork.total,counted]
  omega

/-- By `hit_work_bound`. An installed tree has at most half of `treeDepth` levels. -/
theorem tree_hit_work : Spec.tree_hit_work := by
  intro μ lim s h root same at' accept
  obtain ⟨two,nodes,_⟩ := h root same
  refine ⟨nodes,Nat.le_trans (hit_work_bound root at' accept).2.2.2.2.2 (Nat.mul_le_mul_right _ ?_)⟩
  omega

/-- By `accepted_tree_depth`. -/
theorem hit_work_reachable : Spec.hit_work_reachable := by
  intro σ μ ε ρ lim p cfg mode
  exact ⟨fun _ _ _ _ _ run => tree_hit_work _ ((accepted_tree_depth p cfg mode).1 _ _ _ _ _ run).1,
    fun _ _ _ _ run _ _ stored => tree_hit_work _ ((accepted_tree_depth p cfg mode).2 _ _ _ _ run _ _ stored)⟩

/-- By `kept_tree_depth`. -/
theorem kept_hit_work : Spec.kept_hit_work :=
  ⟨fun _ _ _ _ _ m h o w stored => tree_hit_work _ (kept_tree_depth.1 _ _ _ _ _ m h o w stored).1,
    fun _ _ _ _ _ _ _ _ _ _ h => tree_hit_work _ (kept_tree_depth.2 _ _ _ _ _ _ _ _ _ _ h).1⟩

end LeanGtk.Proofs
