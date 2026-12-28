import LeanGtk.Spec.Privacy.Hello
import LeanGtk.Proofs.Security.Activation

/-! # Commands of the greeting program (Plan.md §4.11 C-2, review/PLAN.md §1c) -/

namespace LeanGtk.Proofs

/-- Specialize the simple program law to the view used by demo-hello. -/
theorem hello_no_commands : Spec.hello_no_commands := by
  have h := commands_closed.2 Bool false Hello.view "Hello"
  exact ⟨h.1, h.2, fun _ => rfl, fun _ _ => rfl⟩

end LeanGtk.Proofs
