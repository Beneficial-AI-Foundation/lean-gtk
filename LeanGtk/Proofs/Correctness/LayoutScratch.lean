import LeanGtk.Spec.Correctness.LayoutScratch

/-! # Reused layout storage refines fresh storage (Plan.md §4.12 P-1, §8.4 "memory") -/

namespace LeanGtk.Proofs
open LayoutScratch

/-- Lent arrays are always cleared first, so the old contents cannot matter. -/
theorem layoutScratch_pass : Spec.layoutScratch_pass :=
  fun pool node env c => layoutPass_eq pool node env c

/-- Each pass is independent of the pool left by the previous one. -/
theorem layoutScratch_sequence : Spec.layoutScratch_sequence :=
  fun pool jobs => (layoutAll_eq pool jobs).1

/-- The two folds agree on every field except the pool. -/
theorem layoutScratch_boundary : Spec.layoutScratch_boundary :=
  fun s rule children c => (run_eq s rule children c).1

/-- Outputs and child histories agree after each step. -/
theorem layoutScratch_resizes : Spec.layoutScratch_resizes :=
  fun s core cs => (resizeAll_eq s core [] cs).1

/-- The budget is an invariant of the pool type, checked on every return. -/
theorem layoutScratch_retained : Spec.layoutScratch_retained := by
  intro α lim p
  refine ⟨p.retained,fun xs n over => ?_⟩
  simp only [Pool.give]
  exact dite_eq_right (by omega)

/-- Returned arrays are emptied before they are stored. -/
theorem layoutScratch_clean : Spec.layoutScratch_clean :=
  ⟨⟨by intro b hb; simp at hb,by intro b hb; simp at hb⟩,
    fun pool jobs => (layoutAll_eq pool jobs).2,
    fun s rule children c => (run_eq s rule children c).2,
    fun s core cs => (resizeAll_eq s core [] cs).2⟩

end LeanGtk.Proofs
