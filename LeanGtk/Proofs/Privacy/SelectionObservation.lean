import LeanGtk.Spec.Privacy.SelectionObservation

/-! # X11 submission observation (Plan.md §4.11 C-0 and C-5, review/PLAN.md §1b) -/

namespace LeanGtk.Proofs
open X11 X11.Multi WindowRoster

variable {σ μ ε ρ : Type} {lim : Limits} {wire w : MultiSession.State lim}
  {rt : Windows.Machine σ μ ε ρ lim} {o : Owner} {r : Commands.Receipt μ ε} {tag now : Nat}

private theorem accepted (ok : beginSelection wire rt o r tag now = .ok w) :
    Spec.SelectionAccepted wire rt o r tag now w := by
  simp only [beginSelection,bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at ok
  split at ok <;> try contradiction
  rename_i win found
  refine ⟨win,found,?_⟩
  split at ok <;> try contradiction
  rename_i reply checked
  cases reply with
  | none => contradiction
  | some cmd =>
    cases cmd with
    | copy p => exact .inl ⟨p,checked,ok⟩
    | paste k => exact .inr ⟨.inl ⟨k,checked⟩,ok⟩
    | fieldPaste t => exact .inr ⟨.inr ⟨t,checked⟩,ok⟩

private theorem changed {cmd : SelectionWire.Command lim}
    (ok : wire.submitSelection o tag .clipboard cmd = .ok w) :
    wire.selections.available = true ∧ w.selections.available = false := by
  simp only [MultiSession.State.submitSelection,bind,Except.bind,pure,Except.pure] at ok
  repeat' first
    | contradiction
    | (rename_i h; cases ok; exact SelectionWire.State.submit_busy h)
    | split at ok

/-- The observer is both sound and complete for successful application
submissions and identifies the actual new wire state. -/
theorem selection_observation : Spec.selection_observation := by
  intro σ μ ε ρ lim e call s t
  constructor
  · constructor
    · intro sent
      obtain ⟨_,ok⟩ := iteration_slot sent.1 call
      obtain ⟨wire,rt,o,r,w,h,g,k,idle,sub,_⟩ := clipboard_submitted ok sent.2
      exact ⟨wire,rt,o,r,w,sent.1,h,g,k,idle,sub⟩
    · rintro ⟨wire,rt,o,r,w,kind,h,g,k,idle,sub⟩
      obtain ⟨_,ok⟩ := iteration_slot kind call
      exact ⟨kind,(clipboard_of_submit ok h g k idle sub).1⟩
  · rintro wire rt o r w ⟨kind,h,g,k,idle,sub⟩
    obtain ⟨_,ok⟩ := iteration_slot kind call
    obtain ⟨_,session,runtime,_⟩ := clipboard_of_submit ok h g k idle sub
    have start := submit_begin sub
    have result := accepted start
    have busy : wire.selections.available = true ∧ w.selections.available = false := by
      obtain ⟨_,_,cmd⟩ := result
      rcases cmd with ⟨_,_,claim⟩ | ⟨_,read⟩
      · exact changed claim
      · exact changed read
    refine ⟨session,runtime,?_,busy.1,busy.2,start,result⟩
    intro same
    subst w
    exact Bool.noConfusion (busy.1.symm.trans busy.2)

end LeanGtk.Proofs
