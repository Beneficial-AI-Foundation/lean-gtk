import LeanGtk.Spec.Correctness.Drag

/-! # Drag vector accounting and terminal outcomes (Plan.md §4.6 H-6) -/

namespace LeanGtk.Proofs

open Gesture

/-- The incremental vectors telescope at each input prefix. -/
theorem drag_displacement : Spec.drag_displacement := Drag.displacement

/-- Both recognizers make completion and cancellation final. -/
theorem drag_hover_finish : Spec.drag_hover_finish :=
  ⟨fun s => ⟨Drag.finish s, Drag.cancel s, Drag.terminal s⟩,
   fun s => ⟨Hover.finish s, Hover.cancel s, Hover.terminal s⟩⟩

end LeanGtk.Proofs
