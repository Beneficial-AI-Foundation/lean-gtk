import LeanGtk.Spec.Correctness.IncrementalInput

/-! # Live motion and accessible publication (Plan.md §4.6 H-3, H-8, H-9, §4.9 X-1, §8.4) -/

namespace LeanGtk.Proofs
open LeanGtk.Runtime

/-- The validated trace reaches the actual host transcript. -/
theorem incremental_input : Spec.incremental_input := by
  intro σ μ ε ρ lim delivery mode p s raw cs
  have h := Input.dispatch_ok delivery s raw
  dsimp only
  rw [Input.step_events]
  exact ⟨h.1.valid (Validator.run_valid ..),h.2.1,h.1.order,
    fun point => ⟨h.1.checkpoints_eq point,h.1.position point⟩,h.2.2⟩

/-- A single sensitive target vetoes coalescing for the whole batch. -/
theorem incremental_guard : Spec.incremental_guard := by
  intro σ μ lim s raw
  exact ⟨Input.everySample s raw,fun mode => Input.protectedTarget mode s raw⟩

/-- The published state indexes both the retained table and its emitted patch. -/
theorem incremental_accessibility : Spec.incremental_accessibility := by
  intro σ μ ε ρ lim delivery mode p s cache raw cs result
  exact ⟨rfl,result.2.cache.correct,result.2.correct⟩

end LeanGtk.Proofs
