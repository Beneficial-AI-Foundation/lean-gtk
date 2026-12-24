import LeanGtk.Spec.Correctness.LinearSiblings

/-! # Steps of keyed reconciliation (Plan.md §4.1 S-6, §4.7 V-3) -/

namespace LeanGtk.Proofs

/-- Without mixed blocks each old child is the candidate of at most one new child. -/
theorem reconcile_linear : Spec.reconcile_linear := by
  intro μ old v
  refine ⟨Keyed.counted_eq old v,fun plain => ?_⟩
  have h := Keyed.counted_le old v
  rw [plain] at h
  omega

/-- The general bound, by induction on the new view. -/
theorem reconcile_steps : Spec.reconcile_steps := fun _ => Keyed.counted_le

end LeanGtk.Proofs
