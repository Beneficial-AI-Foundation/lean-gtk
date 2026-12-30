import LeanGtk.Spec.Security.FieldPaste

/-! # Proofs of `LeanGtk.Spec.Security.FieldPaste` (Plan.md §4.6 H-10, §4.4 T-3, §4.11 C-1)

The work about the router is done beside its code. -/

namespace LeanGtk.Proofs

open LeanGtk.Route

/-- One request is added to an output that is otherwise that of an unheard key. -/
theorem field_paste_asks : Spec.field_paste_asks := by
  intro μ α lim cfg s now f k live chord settled ready
  exact ⟨native_field_paste cfg s now k f chord live settled ready,fun _ => rfl⟩

/-- A repeat is no user action, so copy and cut have none, and an open paste is left alone. -/
theorem field_paste_held : Spec.field_paste_held :=
  ⟨fun _ _ chord held => fieldChord_held chord held,
    fun _ _ _ cfg s now f k action live chord settled held waits =>
      native_field_held cfg s now k action f chord live settled held waits⟩

/-- Requests of the router come from one branch, and `Commands.issue` has none for a ticket. -/
theorem field_paste_private : Spec.field_paste_private := by
  refine ⟨fun μ α lim cfg s now raw ticket h => native_reads cfg s now raw ticket h,?_,?_⟩
  · intro σ μ ε ρ lim p s e some
    obtain ⟨ticket,mem⟩ := List.exists_mem_of_ne_nil _ some
    obtain ⟨c,mem,eq⟩ := List.mem_filterMap.mp mem
    cases c with
    | write => cases eq
    | read t =>
    cases e with
    | native raw =>
      obtain ⟨_,k,f,rfl,chord,live,_⟩ := native_reads _ (s.host.route.arm s.stagedDrag) _ raw t mem
      rw [State.arm_liveField] at live
      exact ⟨k,f,rfl,chord,live⟩
    | clock now => exact (List.not_mem_nil (Host.clock_clips .. ▸ mem)).elim
    | pasted ticket text =>
      have none : (Runtime.receiveInput p s (.pasted ticket text)).clips = [] :=
        (pasted_activation _ _ ticket text).2
      exact (List.not_mem_nil (none ▸ mem)).elim
    | scale value =>
      have none : (Runtime.receiveInput p s (.scale value)).clips = [] := by
        unfold Runtime.receiveInput Runtime.State.heed
        dsimp only
        repeat' split
        all_goals rfl
      exact (List.not_mem_nil (none ▸ mem)).elim
    | _ => exact (List.not_mem_nil mem).elim
  · intro μ ε lim
    refine ⟨fun a session owner s cs r mem ticket eq => ?_,fun _ => ⟨rfl,rfl⟩⟩
    have := Commands.run_ticket a session owner s cs r mem
    rw [eq] at this
    cases this

private theorem fits {lim : Limits} {n : Nat} (h : n ≤ lim.clipboard) : lim.check .clipboard n = .ok () := by
  simp [Limits.check,Limits.get,h]

/-- The edit is that of the buffer, wrapped by the history of the control. -/
theorem field_paste_once : Spec.field_paste_once := by
  intro μ α lim cfg s ticket text f b open' live settled small done fits'
  have all := pasted_live cfg s ticket text f open' live settled
  simp only [fits small,bind,Except.bind,done] at all
  obtain ⟨next,eq,there,rfl,quiet,undo⟩ := all.2 fits'
  refine ⟨by cases f.text <;> rfl,TextBuffer.insert_text done,next,eq,there,?_,rfl,quiet,undo⟩
  rw [eq]
  cases next <;> rfl

/-- The checks come before the edit, and a failed edit has no result to install. -/
theorem field_paste_refused : Spec.field_paste_refused := by
  constructor
  · intro μ α lim cfg s ticket text f open' live settled bad
    refine ⟨live,?_⟩
    have all := pasted_live cfg s ticket text f open' live settled
    split at all
    · exact ⟨_,all,fun hidden => by simp [hidden]⟩
    · rename_i b ok
      cases size : lim.check .clipboard text.utf8ByteSize with
      | error e => simp [size,bind,Except.bind] at ok
      | ok _ =>
        simp only [size,bind,Except.bind] at ok
        rcases bad with big | ⟨e,no⟩ | ⟨c,fine,no⟩
        · simp [Limits.check,Limits.get,Nat.not_le.mpr big] at size
        · rw [no] at ok; cases ok
        · rw [fine] at ok
          cases ok
          exact ⟨_,all.1 no,fun _ => rfl⟩
  · intro σ μ ε ρ lim p s ticket text
    rfl

/-- Both cases are the first branches of `Route.pasted`. -/
theorem field_paste_stale : Spec.field_paste_stale := by
  intro μ α lim cfg s ticket text
  exact ⟨pasted_other cfg s ticket text,pasted_stale cfg s ticket text⟩

/-- Read it off the function. -/
theorem field_paste_answer : Spec.field_paste_answer := by
  intro σ μ ε ρ lim m next o text ok
  exact (Windows.completePaste_ok ok).2

end LeanGtk.Proofs
