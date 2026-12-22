import LeanGtk.Event.Gesture.Drag

/-! # Drag and hover guarantees (Plan.md §4.6 H-6) -/

namespace LeanGtk.Spec

open Gesture

/-- PRIMARY SPEC
H-6. At every prefix, the sum of delivered drag deltas, including a final
release delta, equals the current position minus the press position. -/
def drag_displacement : Prop :=
  ∀ inputs, let t := Drag.run inputs
    t.total = t.state.current - t.state.start

/-- PRIMARY SPEC
H-6. From any state of either recognizer the end marker yields a terminal
outcome. Cancelling a live sequence sends cancellation. A terminal machine
remains quiet and unchanged on every further input. -/
def drag_hover_finish : Prop :=
  (∀ s : Drag.State,
    (Drag.step s .finish).1.phase.Terminal ∧
    (s.phase = .tracking → Drag.step s .cancel = ({s with phase := .cancelled}, .cancelled)) ∧
    (s.phase.Terminal → ∀ i, Drag.step s i = (s, .quiet))) ∧
  (∀ s : Hover.State,
    (Hover.step s .finish).1.phase.Terminal ∧
    (s.phase = .tracking → Hover.step s .cancel = ({s with phase := .cancelled}, .cancelled)) ∧
    (s.phase.Terminal → ∀ i, Hover.step s i = (s, .quiet)))

end LeanGtk.Spec
