import LeanGtk.Spec.Correctness.Scheduler

/-! # Scheduling proofs (Plan.md §4.7 V-9, §4.8 A-4, A-5) -/

namespace LeanGtk.Proofs

open Scheduler

/-- Clamping and capping use independent extrema on the two timelines. -/
theorem scheduler_clock : Spec.scheduler_clock := by
  intro c sample cap
  simp [Clock.tick, Clock.frame]
  exact ⟨Nat.le_max_left _ _, Nat.le_max_right _ _, Nat.min_le_left _ _⟩

/-- Timers are independent of frame demand. -/
theorem scheduler_frame : Spec.scheduler_frame := by
  intro lim μ q clock interval d
  simp only [plan]
  constructor
  · simp only [Bool.or_eq_true]
    grind
  · intro h
    simp [show (d.dirty || d.pending) = true from Bool.or_eq_true _ _ |>.mpr h]

/-- No time source remains active on an idle app. -/
theorem scheduler_idle : Spec.scheduler_idle := by
  intro lim μ q clock interval d
  have empty : q.deadline = none ↔ q.entries = [] := by simp [Timers.deadline]
  constructor
  · cases hd : q.deadline with
    | none =>
      have := empty.mp hd
      simp [plan, hd, this]
      grind
    | some t =>
      have ne : q.entries ≠ [] := fun h => by rw [empty.mpr h] at hd; contradiction
      simp [plan, hd, ne]
      grind
  · intro h e
    subst d
    simp [plan, empty.mpr e]

/-- Membership and minimality of the optional minimum give the clock deadline. -/
theorem scheduler_wake : Spec.scheduler_wake := by
  intro lim μ q clock interval
  simp [plan]
  cases hd : q.deadline with
  | none => simpa [Timers.deadline] using hd
  | some t =>
    obtain ⟨mem, lower⟩ := List.min?_eq_some_iff.mp hd
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
    refine ⟨Nat.le_max_left _ _, ⟨x,hx,rfl⟩, ?_⟩
    intro y hy
    have := lower _ (List.mem_map_of_mem hy)
    exact Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans this (Nat.le_max_right _ _)⟩

/-- An earliest timer is findable and eligibility agrees with its deadline. -/
theorem scheduler_due : Spec.scheduler_due := by
  intro lim μ q now
  unfold Timers.fire
  cases hd : q.deadline with
  | none =>
    have h : q.entries = [] := by simpa [Timers.deadline] using hd
    simp [h]
  | some t =>
    obtain ⟨mem, lower⟩ := List.min?_eq_some_iff.mp hd
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
    by_cases due : x.due > now
    · simp [due]
      intro y hy
      exact Nat.lt_of_lt_of_le due (lower _ (List.mem_map_of_mem hy))
    · have ok : ∃ y ∈ q.entries, y.due ≤ now := ⟨x,hx,Nat.le_of_not_gt due⟩
      simp [due, ok]
      split
      next h =>
        have := List.find?_eq_none.mp h x hx
        simp at this
      next y _ => split <;> rfl

/-- Frame pacing remains anchored to the previous frame. -/
theorem scheduler_pacing : Spec.scheduler_pacing := by
  intro lim μ q c interval
  simp [plan]
  cases q.deadline <;> simp [← Nat.max_assoc c.now c.now]

end LeanGtk.Proofs
