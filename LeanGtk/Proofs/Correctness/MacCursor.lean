import LeanGtk.Spec.Correctness.MacCursor

/-! # Proofs about the mouse pointer on macOS (Plan.md §4.6 H-1, §4.10 B-9)

What concerns the private state of the scheduler is proved next to it, in `Backend/Mac/Loop.lean`, and
what one turn reports in `Backend/Mac/Pointer.lean` and `Backend/Mac/Backend.lean`.
-/

namespace LeanGtk.Proofs
open Mac Mac.Loop Spec.MacCursor

variable {σ μ ε ρ τ : Type} {lim : Limits} {p : Program σ μ ε ρ} {cfg : Config μ lim}
  {mode : Runtime.Mode μ} {services : Service.Config σ μ} {ok : State σ μ ε ρ τ lim → Prop}

private theorem run_tracks {s : State σ μ ε ρ τ lim} {asked : List PointerShape}
    (h : Run p cfg mode services ok s asked) : asked.headD .arrow = s.pointer.told ∧ s.Tracks := by
  induction h with
  | start h => obtain ⟨e,t⟩ := start_tracks p cfg mode services _ h; exact ⟨by rw [e]; rfl,t⟩
  | @turn _ _ _ act _ t _ ih =>
    obtain ⟨told,tracks⟩ := t.pointed
    refine ⟨?_,(tracks ih.2).1⟩
    rw [told]
    cases act.shape? with
    | none => exact ih.1
    | some => rfl

/-- Proof of `Spec.mac_cursor_followed`. -/
theorem mac_cursor_followed : Spec.mac_cursor_followed := by
  intro σ μ ε ρ τ lim p cfg mode services s asked h
  obtain ⟨told,tracks⟩ := run_tracks h
  refine ⟨told,fun b k => ⟨tracks.shape b k,fun t ms resume wait => ?_⟩⟩
  rcases (s.plan_asked t ms resume wait (by rw [k]; rfl)).1 with away | ends | same
  · exact .inl away
  · exact .inr (.inl ends)
  · rw [told,same]
    exact .inr (.inr (tracks.shape b k))

/-- Proof of `Spec.mac_cursor_once`. -/
theorem mac_cursor_once : Spec.mac_cursor_once := by
  intro σ μ ε ρ τ lim p cfg mode services s asked h
  induction h with
  | start =>
    intro before a b after e
    have := congrArg List.length e
    simp at this
    omega
  | @turn s n asked act run t _ ih =>
    cases e : act.shape? with
    | none => exact ih
    | some shape =>
      cases act <;> cases e
      obtain ⟨at',_,plan,_,_⟩ := t
      have new := (s.plan_shape at' _ _ plan).2.1
      rw [← (run_tracks run).1] at new
      intro before a b after split
      cases before with
      | cons x before => exact ih before a b after (List.cons.inj split).2
      | nil =>
        obtain ⟨rfl,rest⟩ := List.cons.inj split
        cases asked with
        | nil => rw [← (List.cons.inj rest).1]; exact new
        | cons x _ => rw [← (List.cons.inj rest).1]; exact new

/-- Proof of `Spec.mac_cursor_unnamed`. -/
theorem mac_cursor_unnamed : Spec.mac_cursor_unnamed := by
  intro σ μ ε ρ τ lim p cfg mode services s asked h
  suffices asked = [] ∧ s.pointer.wish = .arrow from this.1
  induction h with
  | start h => exact ⟨rfl,by rw [(start_tracks p cfg mode services _ h).1]⟩
  | @turn s n asked act run t good ih =>
    obtain ⟨rfl,wish⟩ := ih
    obtain ⟨told,tracks⟩ := run_tracks run
    refine ⟨?_,(t.pointed.2 tracks).2 good wish⟩
    cases e : act.shape? with
    | none => rfl
    | some shape =>
      cases act <;> cases e
      obtain ⟨at',_,plan,_,_⟩ := t
      have k := s.plan_shape at' _ _ plan
      exact absurd (k.1.trans (wish.trans told)) k.2.1

/-- Proof of `Spec.mac_cursor_shown`. -/
theorem mac_cursor_shown : Spec.mac_cursor_shown := by
  intro σ μ ε ρ τ lim s t
  refine ⟨fun shape resume h => ?_,fun ms resume h opened => (s.plan_asked t ms resume h opened).2⟩
  obtain ⟨_,_,away,ends,opened,owed,unset,_⟩ := s.plan_shape t shape resume h
  exact ⟨opened,away,ends,owed,unset⟩

/-- Proof of `Spec.mac_cursor_driven`. -/
theorem mac_cursor_driven : Spec.mac_cursor_driven := by
  intro σ μ ε ρ τ ω lim ops service transfer accessibility surfaces s w
  refine ⟨fun n v h => perform_turn ops service transfer accessibility surfaces s n w v h,
    fun t u shape resume now plan => ⟨fun ask call => ?_,fun call => ?_⟩⟩
  all_goals
    simp only [EStateM.run] at now
    simp only [perform,performWith,bind,EStateM.bind,EStateM.run,pure,now,plan,call]
  · cases ask shape u <;> rfl
  · rfl

/-- Proof of `Spec.mac_cursor_harmless`. -/
theorem mac_cursor_harmless : Spec.mac_cursor_harmless :=
  ⟨fun _ _ _ _ _ _ s t shape resume h =>
    let ⟨n,_,stats,yes,no⟩ := (s.plan_shape t shape resume h).2.2.2.2.2.2.2
    ⟨n,yes,stats,no⟩,
  fun _ _ _ _ _ _ _ _ ops call service transfer accessibility surfaces s h =>
    perform_unpointed ops call s service transfer accessibility surfaces h⟩

/-- Proof of `Spec.mac_cursor_numbers`. -/
theorem mac_cursor_numbers : Spec.mac_cursor_numbers := by
  constructor
  · intro s; cases s <;> decide
  · intro a b; cases a <;> cases b <;> decide

end LeanGtk.Proofs
