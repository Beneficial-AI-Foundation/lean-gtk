import LeanGtk.Spec.Correctness.WinCursor

/-! # Proofs about the mouse pointer on Windows (Plan.md §4.6 H-1, §4.10 B-9)

What concerns the private state of the scheduler is proved next to it, in `Backend/Win/Loop.lean`, and
what one turn reports in `Backend/Win/Pointer.lean` and `Backend/Win/Backend.lean`.
-/

namespace LeanGtk.Proofs
open Win.Loop Spec.WinCursor

variable {σ μ ε ρ τ : Type} {lim : Limits} {p : Program σ μ ε ρ} {cfg : Config μ lim}
  {mode : Runtime.Mode μ}

private theorem run_tracks {s : State σ μ ε ρ τ lim} {asked : List PointerShape}
    (h : Run p cfg mode s asked) : asked.headD .arrow = s.pointer.told ∧ s.Tracks := by
  induction h with
  | start h => obtain ⟨e, t⟩ := start_tracks p cfg mode _ h; exact ⟨by rw [e]; rfl, t⟩
  | @turn _ _ _ act _ t ih =>
    obtain ⟨told, tracks⟩ := t.tracks
    refine ⟨?_, tracks ih.2⟩
    rw [told]
    cases act.shape? with
    | none => exact ih.1
    | some => rfl

/-- Proof of `Spec.win_cursor_followed`. -/
theorem win_cursor_followed : Spec.win_cursor_followed := by
  intro σ μ ε ρ τ lim p cfg mode s asked h
  obtain ⟨told, tracks⟩ := run_tracks h
  refine ⟨told, fun b k => ⟨tracks.shape b k, fun t rest => ?_⟩⟩
  rw [told, s.plan_asked t b k rest]
  exact tracks.shape b k

/-- Proof of `Spec.win_cursor_once`. -/
theorem win_cursor_once : Spec.win_cursor_once := by
  intro σ μ ε ρ τ lim p cfg mode s asked h
  induction h with
  | start =>
    intro before a b after e
    have := congrArg List.length e
    simp at this
    omega
  | @turn s n asked act run t ih =>
    cases e : act.shape? with
    | none => exact ih
    | some shape =>
      cases act <;> cases e
      obtain ⟨at', _, plan, _, _⟩ := t
      have new := (s.plan_shape at' _ _ plan).2.1
      rw [← (run_tracks run).1] at new
      intro before a b after split
      cases before with
      | cons x before => exact ih before a b after (List.cons.inj split).2
      | nil =>
        obtain ⟨rfl, rest⟩ := List.cons.inj split
        cases asked with
        | nil => rw [← (List.cons.inj rest).1]; exact new
        | cons x _ => rw [← (List.cons.inj rest).1]; exact new

/-- Proof of `Spec.win_cursor_driven`. -/
theorem win_cursor_driven : Spec.win_cursor_driven := by
  intro σ μ ε ρ τ ω lim ops s w
  refine ⟨fun n v h => ?_, fun t u shape resume now plan => ⟨fun ask call => ?_, fun call => ?_⟩⟩
  · obtain ⟨t, act, next, plan, leads, same⟩ := perform_turn ops s n w v h
    exact ⟨act, t, next, plan, leads, same.imp id fun e => ⟨_, e⟩⟩
  all_goals
    simp only [EStateM.run] at now
    simp only [perform, bind, EStateM.bind, EStateM.run, pure, now, plan, call]
  · cases ask shape u <;> rfl
  · rfl

/-- Proof of `Spec.win_cursor_harmless`. -/
theorem win_cursor_harmless : Spec.win_cursor_harmless :=
  ⟨fun _ _ _ _ _ _ s t shape resume h =>
    let ⟨n, yes, stats, _, no⟩ := (s.plan_shape t shape resume h).2.2.2
    ⟨n, yes, stats, no⟩,
  fun _ _ _ _ _ _ _ _ ops call s h => perform_unpointed ops call s h⟩

/-- Proof of `Spec.win_cursor_numbers`. -/
theorem win_cursor_numbers : Spec.win_cursor_numbers := by
  constructor
  · intro s; cases s <;> decide
  · intro a b; cases a <;> cases b <;> decide

end LeanGtk.Proofs
