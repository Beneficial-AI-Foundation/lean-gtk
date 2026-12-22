import LeanGtk.Spec.Correctness.Distribution

/-! # Proof of stack allocation laws (Plan.md §4.5 L-4) -/

namespace LeanGtk.Proofs

open Distribute

/-- The sum formula yields the bound and its flexible equality case. -/
theorem distribution_fit : Spec.distribution_fit := by
  intro xs a g h
  rw [occupied_eq]
  split <;> omega

/-- Grants include a nonnegative base. Rigid grants exclude all flex bonus. -/
theorem distribution_children : Spec.distribution_children := by
  intro xs a g
  refine ⟨allocate_items .., ?_⟩
  intro r hr
  obtain ⟨h,hrigid⟩ := allocate_limits xs a g r hr
  unfold Grant.units
  constructor
  · omega
  · intro hz
    rw [hrigid hz]
    omega

/-- The cumulative quotient is stable under appending more demands. Euclidean
division identifies the unassigned fraction exactly. -/
theorem distribution_remainder : Spec.distribution_remainder := by
  intro b s w is rest hw
  dsimp only
  rw [issue_prefix, issue_bonus, share, Nat.mul_comm (_ / w), Nat.add_comm, Nat.mod_add_div]
  exact ⟨rfl, Nat.mod_lt _ hw⟩

/-- No bonus is issued for an overflowing stack or a rigid stack. -/
theorem distribution_extremes : Spec.distribution_extremes := by
  intro xs a g
  rw [occupied_eq]
  unfold natural
  split <;> omega

end LeanGtk.Proofs
