import LeanGtk.Spec.Correctness.AppendEdit

/-! # Direct append and final selection (Plan.md §4.4 T-3, §8.4 P-1) -/

namespace LeanGtk.Proofs

/-- The selector specializes exactly one case of the reference command interpreter. -/
theorem appendEdit_apply : Spec.appendEdit_apply :=
  TextBuffer.apply_eq_applyFast

/-- The whole-text constructor places the selection at the final boundary. -/
theorem appendEdit_selection : Spec.appendEdit_selection := by
  intro lim b s atEnd
  refine ⟨(TextBuffer.insert_end b s atEnd).symm, ?_⟩
  intro next ok
  simp only [TextBuffer.appendText, bind, Except.bind, TextBuffer.ofString] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  cases ok
  exact ⟨rfl,rfl,rfl⟩

end LeanGtk.Proofs
