import LeanGtk.Spec.Correctness.EditorInput

/-! # Multiline input correctness (Plan.md §4.4 T-3, §4.6 H-10) -/

namespace LeanGtk.Proofs
open EditorInput

/-- Edits and coalescing run through the full snapshot zipper. The bounded
buffer and both stacks retain their dependent invariants for all events. -/
theorem editor_input_history : Spec.editor_input_history := by
  intro lim s t
  refine ⟨fun _ _ _ _ _ _ _ _ =>
    ⟨t.buffer.valid,t.edits.history.bounded,fun b _ => b.buffer.valid⟩,
    fun op h => s.edits.edit_ok _ op (State.command_ok h).1,
    fun now op h => s.edits.coalesce_ok _ now op (State.command_ok h).1,?_⟩
  intro ok available
  simp only [State.command,EditCommands.State.apply,Except.map,Except.ok.injEq] at ok
  subst t
  simp [State.command,State.reset,EditCommands.State.apply,Except.map,
    s.edits.history.redo_undo available]

/-- The exact selected range is spliced in both independent and grouped
insertion paths. A reserved key consumes its commit in this same dispatch. -/
theorem editor_input_commit : Spec.editor_input_commit := by
  intro lim s t now
  refine ⟨fun _ plain h => State.run_buffer plain h,?_,?_⟩
  · intro layout origin size bidi value h
    cases he : s.text now (.commit value) with
    | error err => simp [State.handle,RawEvent.resets,he,bind,Except.bind] at h
    | ok next =>
      simp [State.handle,RawEvent.resets,he,bind,Except.bind,pure,Except.pure] at h
      subst t
      obtain ⟨insert,overlay,compose⟩ := State.commit_ok he
      exact ⟨overlay,compose,TextBuffer.insert_text insert⟩
  · intro layout origin size bidi k value down live tag done
    simp only [State.handle,RawEvent.resets,State.key,down,tag,
      s.composed k value live tag done]
    cases s.command (.edit (.insert value)) <;> rfl

/-- The preedit layer is transient, including on resets and repeated cancel. -/
theorem editor_input_cancel : Spec.editor_input_cancel := by
  intro lim s t now
  refine ⟨?_,fun _ empty plain h => State.cancel_run empty plain h,?_⟩
  · intro value cursor h
    obtain ⟨same,overlay⟩ := State.preedit_ok h
    have eq := congrArg (fun (x : State lim) => x.edits.history) same
    exact ⟨eq,overlay⟩
  · intro layout origin size bidi e h
    simp [State.handle,h,pure,Except.pure]

end LeanGtk.Proofs
