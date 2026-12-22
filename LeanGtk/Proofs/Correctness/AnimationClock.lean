import LeanGtk.Spec.Correctness.AnimationClock

/-! # Capped advancement and scheduling proofs (Plan.md §4.8 A-4, A-5) -/

namespace LeanGtk.Proofs

open Scheduler

/-- Check both the due test and the actual published animation sample. -/
theorem animation_advance : Spec.animation_advance := by
  intro c sample interval cap
  cases h : c.lastFrame with
  | none => simp [Clock.advance,h,Clock.tick]
  | some t =>
    by_cases due : max c.now sample < t + max 1 interval
    · simp [Clock.advance,h,Clock.tick,due]
    · simp [Clock.advance,h,Clock.tick,due,Clock.frame]
      exact ⟨Nat.min_le_left .., Nat.le_of_not_gt due⟩

/-- Changing demand cannot reset elapsed animation time or charge idle time. -/
theorem animation_trace : Spec.animation_trace := by
  intro c interval cap xs
  induction xs generalizing c with
  | nil => simp [Clock.replay]
  | cons x xs ih =>
    let next := (c.advance x.1 interval cap).1.arm x.2
    have step := animation_advance c x.1 interval cap
    have ht : next.now = max c.now x.1 := step.1
    have ha : c.animation ≤ next.animation := step.2.1
    have hb : next.animation ≤ c.animation + cap := step.2.2.1
    obtain ⟨lo,hi,wall,all⟩ := ih next
    change c.animation ≤ (next.replay interval cap xs).animation ∧ _
    simp only [List.length_cons, Nat.succ_mul, List.mem_cons]
    have middle := Nat.le_trans hi (Nat.add_le_add_right hb _)
    rw [Nat.add_assoc, Nat.add_comm cap] at middle
    rw [ht] at wall
    exact ⟨Nat.le_trans ha lo, middle, Nat.le_trans (Nat.le_max_left ..) wall, by
        intro y hy
        rcases hy with rfl | hy
        · exact Nat.le_trans (Nat.le_max_right ..) wall
        · exact all y hy⟩

/-- Heterogeneous deadline lists encode the actual active predicate. -/
theorem animation_track : Spec.animation_track := by
  intro α s c
  by_cases h : s.duration = 0 <;> simp [running,track,h,Anim.Timeline.active]

/-- Membership in the active set is the only additional reason for a frame. -/
theorem animation_demand : Spec.animation_demand := by
  intro c interval tracks host
  have active : running c tracks = true ↔ ∃ t, some t ∈ tracks ∧ c.animation < t := by
    simp only [running, List.any_eq_true]
    constructor
    · rintro ⟨(_|t),mem,h⟩
      · contradiction
      · exact ⟨t,mem,of_decide_eq_true h⟩
    · rintro ⟨t,mem,h⟩
      exact ⟨some t,mem,decide_eq_true h⟩
  cases h : running c tracks <;> simp [planTracks,h,← active]

end LeanGtk.Proofs
