import LeanGtk.Spec.Correctness.PreparedControl

/-! # Exact prepared routing and painting (Plan.md §4.12 P-3, §8.3 S5) -/

namespace LeanGtk.Proofs

/-- Routing checks the same control, limits and handler. -/
theorem prepared_control_route : Spec.prepared_control_route := by
  intro μ lim t
  exact Route.editorBinding_eq t

/-- Replace only the certified geometry provider before drawing. -/
theorem prepared_control_paint : Spec.prepared_control_paint := by
  intro lim e style visual focused size frame s ink bidi
  unfold TextEditor.retainedPrepared
  rw [(TextEditor.preparedBinding e).eq_ofLayout]
  rfl

/-- Both installed callbacks share the binding, so replacing it proves
equality of the complete view. -/
theorem prepared_control_view : Spec.prepared_control_view := by
  intro μ lim label e onChange style bidi
  unfold TextEditor.editablePrepared
  rw [(TextEditor.preparedBinding e).eq_ofLayout]
  rfl

end LeanGtk.Proofs
