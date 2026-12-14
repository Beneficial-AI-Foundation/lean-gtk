import LeanGtk.Spec.Correctness.TextInput

/-! # Commit projection and composition isolation (Plan.md §4.6 H-10) -/

namespace LeanGtk.Proofs

/-- The commit projection preserves the complete edit zipper and exact splice text. -/
theorem text_input_commit : Spec.text_input_commit :=
  fun _ s next => ⟨TextInput.run_history s next,
    fun _ h => ⟨(TextInput.commit_ok h).1, TextInput.commit_text h⟩⟩

/-- Transient composition never enters history, including on focus loss. -/
theorem text_input_cancel : Spec.text_input_cancel :=
  fun _ s next => ⟨fun _ _ h => TextInput.preedit h, TextInput.cancel_sequence s next,
    TextInput.handle_reset s⟩

end LeanGtk.Proofs
