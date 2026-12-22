import LeanGtk.Spec.Correctness.Reconcile

/-! # Shape and state after reconciliation (Plan.md §4.7 V-1, V-2) -/

namespace LeanGtk.Proofs

/-- Independent reconstruction and first construction agree at every child. -/
theorem reconcile_view : Spec.reconcile_view := fun _ old v =>
  ⟨reconcile_shape old v,reconcile_empty v⟩

/-- Apply the pointwise theorem to an unchanged identity. -/
theorem reconcile_keep : Spec.reconcile_keep := by
  intro μ old v is before now ho hv
  simp [reconcile_stateAt,hv,ho,Reconcile.nextState]

/-- A new owner uses its initializer. A missing owner has no retained position. -/
theorem reconcile_replace : Spec.reconcile_replace := by
  intro μ old v is
  constructor
  · intro id now hv fresh
    rw [reconcile_stateAt,hv]
    cases h : Retained.prior old is with
    | none => rfl
    | some before => simp [Reconcile.nextState,fresh before h]
  · intro hv
    unfold reconcile Reconcile.withResolver
    rw [Reconcile.atPath_locate]
    unfold Node.ownerAt at hv
    rw [hv]; rfl

/-- The shape and identity tests are independent of the sibling lookup strategy. -/
theorem reconcile_resolver : Spec.reconcile_resolver := fun _ f old v p =>
  ⟨Reconcile.atPath_shape f old v p, Reconcile.atPath_id f old v p, Reconcile.atPath_state f old v p⟩

end LeanGtk.Proofs
