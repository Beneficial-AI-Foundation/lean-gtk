import LeanGtk.Spec.Correctness.WinLate

/-! # Proofs about the Win32 loop and late answers (Plan.md §3.4, §4.8 A-5, §4.11 C-2)

What concerns the private state of the scheduler is proved next to it, in `Backend/Win/Loop.lean`.
-/

namespace LeanGtk.Proofs
open Backend Win.Loop Spec.WinLate

/-- Proof of `Spec.win_late_plan_unchanged`. -/
theorem win_late_plan_unchanged : Spec.win_late_plan_unchanged :=
  fun _ _ _ _ _ _ s t => ⟨fun h => by simp only [State.plan, h], fun _ h => s.plan_from t h⟩

/-- Proof of `Spec.win_late_only_asked`. -/
theorem win_late_only_asked : Spec.win_late_only_asked :=
  fun _ _ _ _ _ _ _ => ⟨fun p cfg mode s h => start_ear p cfg mode s h,
    fun ops s n w v none e h => perform_ear ops s n w v none e h⟩

/-- Proof of `Spec.win_late_waiting`. -/
theorem win_late_waiting : Spec.win_late_waiting := by
  intro σ μ ε ρ τ lim s t ids ns
  induction ids generalizing s with
  | nil => intro resume h; exact ⟨resume, h⟩
  | cons id rest ih =>
    intro resume h
    obtain ⟨again, h⟩ := s.planned_owing id t ns resume h
    exact ih _ again h

private theorem taken_all {ρ : Type} {lim : Limits} (q : LateQueue ρ lim) (h : q.take.1.isSome = false) :
    q.take.2.contents = [] := by
  unfold LateQueue.take at h ⊢
  split at h
  · contradiction
  · rename_i f
    split at h
    · rename_i b; simp [LateQueue.contents, f, b]
    · contradiction

/-- Proof of `Spec.win_late_kept`. -/
theorem win_late_kept : Spec.win_late_kept := by
  intro ρ lim acts
  suffices ∀ (acts : List (Act ρ)) (w : World ρ lim),
      (w.queue.contents ≠ [] → 0 < w.owed ∨ w.rung = true ∨ w.ear ≠ .asleep) →
      ((acts.foldl World.step w).queue.contents ≠ [] →
        0 < (acts.foldl World.step w).owed ∨ (acts.foldl World.step w).rung = true ∨
          (acts.foldl World.step w).ear ≠ .asleep) from
    this acts {} (fun h => absurd rfl h)
  intro acts
  induction acts with
  | nil => intro w h; exact h
  | cons a rest ih =>
    intro w h
    refine ih _ ?_
    cases a with
    | answer id reply =>
      simp only [World.step]
      split
      · exact h
      · intro _; exact .inl (Nat.succ_pos _)
    | wake =>
      simp only [World.step]
      split
      · exact h
      · intro _; exact .inr (.inl rfl)
    | wait record => intro _; exact .inr (.inr (by simp [World.step, LateEar.heard]))
    | ask =>
      simp only [World.step]
      split
      · cases k : w.queue.take.1.isSome with
        | true => intro _; exact .inr (.inr (by simp [LateEar.asked]))
        | false => intro q; exact absurd (taken_all _ k) q
      · exact h

end LeanGtk.Proofs
