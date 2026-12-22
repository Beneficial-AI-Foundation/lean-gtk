import LeanGtk.Spec.Correctness.Coalescing

/-! # Pointer motion coalescing (Plan.md §4.6 H-3, H-8, H-9, §8.4) -/

namespace LeanGtk.Proofs

/-- Each contraction deletes one earlier move and preserves all barriers. -/
theorem coalescing_order : Spec.coalescing_order := by
  intro mode s xs
  have h := Coalesce.trace mode s xs
  exact ⟨h,h.sublist,h.sublist.length_le,h.order⟩

/-- A retained move overwrites the earlier position before any barrier. -/
theorem coalescing_position : Spec.coalescing_position := by
  intro mode s xs p
  have h := Coalesce.trace mode s xs
  exact ⟨h.position p,h.checkpoints_eq p,h.state⟩

/-- Coalescing preserves validated input and its exact exit state. -/
theorem coalescing_valid : Spec.coalescing_valid :=
  fun mode lim s raw => ⟨Coalesce.batch_valid mode lim s raw,rfl⟩

/-- Secure observation retains every delivered sample. -/
theorem coalescing_exact : Spec.coalescing_exact := fun _ _ _ => rfl

end LeanGtk.Proofs
