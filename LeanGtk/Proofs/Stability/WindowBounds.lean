import LeanGtk.Spec.Stability.WindowBounds

/-! # X11 input initialization, admission and runs (Plan.md §4.1 S-7, review/PLAN.md §7a) -/

namespace LeanGtk.Proofs
open X11.Multi

/-- The three configuration switches leave the initially empty queue alone. -/
theorem multi_input_initial : Spec.multi_input_initial := by
  intro σ μ ε ρ lim p cfg name data mode now s out ok
  have empty : s.waiting = [] := by
    rcases ok with h | ⟨address, uid, timeout, h⟩
    · exact start_empty h
    · exact start_ime_empty h
  refine ⟨empty, ?_⟩
  intro shared paced latched
  change s.waiting = [] ∧ s.waiting.length ≤ lim.eventQueue
  rw [empty]
  exact ⟨rfl, Nat.zero_le _⟩

/-- Use the cost equality at the production check, before appending. -/
theorem multi_input_admission : Spec.multi_input_admission := by
  intro σ μ ε ρ lim s xs
  exact ⟨admission_exact s xs, fun _ bound ok => enqueue_bounded bound ok⟩

/-- Initialize from the connection actually selected by the host. Every step
preserves the bound regardless of the reports it emits. -/
theorem multi_pending_input_bounded : Spec.multi_pending_input_bounded := by
  intro σ μ ε ρ lim p cfg name data mode now s out started initial reports final setup turns
  induction turns with
  | refl =>
    have init := multi_input_initial σ μ ε ρ lim p cfg name data mode now s out started
    rcases setup with rfl | ⟨shared, paced, latched, rfl⟩
    · rw [init.1]
      exact Nat.zero_le _
    · exact (init.2 shared paced latched).2
  | step _ ok ih => exact step_input_bounded ok ih

end LeanGtk.Proofs
