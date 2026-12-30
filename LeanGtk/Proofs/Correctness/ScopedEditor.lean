import LeanGtk.Spec.Correctness.ScopedEditor
import LeanGtk.Text.Unicode.TableFacts

/-! # Proofs of `Spec/Correctness/ScopedEditor.lean` (review/PLAN.md §4b.stale, §4b.line, §4b.stale.focus) -/

namespace LeanGtk.Proofs
open Windows.Restricted.Scoped

/-- By `Flow.editor_kept`: a scoped history is a history of budgets like the others (`Trail.flow`). -/
theorem scoped_editor_kept : Spec.scoped_editor_kept := by
  intro _ _ _ _ _ profile p _ _ mode _ _ _ _ _ _ _ _ did run drawn between again silent
  exact run.flow.editor_kept (stageMachine_intake profile p mode) drawn between silent again

/-- By `Flow.known` and `Flow.editor_renewed`, in the same way. -/
theorem scoped_editor_renewed : Spec.scoped_editor_renewed := by
  intro _ _ _ _ lim profile p _ _ mode _ _ _ o did run
  have input := stageMachine_intake (lim := lim) profile p mode
  exact ⟨fun rest w stored => run.flow.known input rest o w stored,fun s source => run.flow.editor_renewed input source o⟩

private theorem steps {lim : Limits} {h : EditHistory lim} (own : h.Lined) :
    ∀ b ∈ h.current :: h.past ++ h.future, Lined b.text := by
  intro b mem
  rcases List.mem_append.mp mem with mem | mem
  · rcases List.mem_cons.mp mem with rfl | mem
    · exact own.current
    · exact own.past b mem
  · exact own.future b mem

/-- By `Trail.lined`, an induction over the entries of the history. -/
theorem scoped_line_editor : Spec.scoped_line_editor := fun _ _ _ _ _ _ run _ _ _ here editor b mem =>
  have := Unicode.lineEndsAlone
  have own := steps (run.lined here editor) b mem
  ⟨own,own.singleLine⟩

/-- By `Trail.seated`. -/
theorem scoped_line_seated : Spec.scoped_line_seated := fun _ _ _ _ _ _ run _ _ here there =>
  have := Unicode.lineEndsAlone
  (run.seated here).1 there

/-- By `Trail.lined` for the sign-in program. -/
theorem scoped_line_password : Spec.scoped_line_password := fun _ _ _ _ _ _ _ run _ _ _ here editor b mem => by
  have := Unicode.lineEndsAlone
  have own := steps (run.lined here editor) b mem
  simp [Login.Secret.holds,Login.Secret.release,Login.Secret.typed,own.singleLine]

end LeanGtk.Proofs
