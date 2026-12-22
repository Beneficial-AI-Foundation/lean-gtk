import LeanGtk.Spec.Correctness.IncrementalPaint

/-! # Retained node paint (Plan.md §4.12 P-3, §8.4) -/

namespace LeanGtk.Proofs

open IncrementalPaint

/-- Exact comparison transfers the entry invariant to the requested inputs. -/
theorem incremental_paint_lookup : Spec.incremental_paint_lookup := by
  intro old k children e
  refine ⟨lookup_iff old k children e, fun hit => ?_⟩
  obtain ⟨_, rfl, rfl⟩ := (lookup_iff _ _ _ _).mp hit
  exact e.coherent

/-- Both hit and rebuild paths retain the new key and reference output. -/
theorem incremental_paint_update : Spec.incremental_paint_update := by
  intro old t children correct
  refine ⟨update_displayList old t children correct, ?_⟩
  apply (lookup_iff _ _ _ _).mpr
  rw [update_eq]
  exact ⟨rfl, rfl, rfl⟩

/-- Elide child comparison under equality of child outputs. -/
theorem incremental_paint_local : Spec.incremental_paint_local :=
  Entry.updateLocal_eq

end LeanGtk.Proofs
