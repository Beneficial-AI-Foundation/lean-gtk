import LeanGtk.Spec.Correctness.SingleLine
import LeanGtk.Text.Unicode.TableFacts

/-! # A field of one line holds one line (Plan.md §4.6 H-10, §4.3 T-3, §4.9 X-6, review/PLAN.md §4b.line) -/

namespace LeanGtk.Proofs

private theorem steps {lim : Limits} {h : EditHistory lim} (own : h.Lined) :
    ∀ b ∈ h.current :: h.past ++ h.future, Lined b.text := by
  intro b mem
  rcases List.mem_append.mp mem with mem | mem
  · rcases List.mem_cons.mp mem with rfl | mem
    · exact own.current
    · exact own.past b mem
  · exact own.future b mem

theorem single_line_text : Spec.single_line_text := fun text =>
  have := Unicode.lineEndsAlone
  ⟨Lined.of_singleLine text,Lined.singleLine,(Lined.of_singleLine text).singleLine⟩

theorem single_line_editor : Spec.single_line_editor := fun _ _ _ _ _ _ run _ _ _ here editor b mem =>
  have := Unicode.lineEndsAlone
  have own := steps (run.lined here editor) b mem
  ⟨own,own.singleLine⟩

theorem single_line_seated : Spec.single_line_seated := fun _ _ _ _ _ _ run _ _ here there => by
  have := Unicode.lineEndsAlone
  have ⟨o,owner⟩ := Option.isSome_iff_exists.mp (run.seated here there)
  have ⟨view,found,alive⟩ := Option.bind_eq_some_iff.mp owner
  exact ⟨view,found,by rw [alive]; rfl⟩

theorem single_line_password : Spec.single_line_password := fun _ _ _ _ _ _ _ run _ _ _ here editor b mem => by
  have := Unicode.lineEndsAlone
  have own := steps (run.lined here editor) b mem
  simp [Login.Secret.holds,Login.Secret.release,Login.Secret.typed,own.singleLine]

end LeanGtk.Proofs
