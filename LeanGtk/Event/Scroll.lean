import LeanGtk.Event.Input
import LeanGtk.Layout.Scroll

/-! # Vertical scrolling input (Plan.md §4.5 L-10, §5.5)

Wheel deltas arrive in logical units, including subpixel precise scrolling.
Keyboard navigation uses the measured viewport for page distances.
-/

namespace LeanGtk.Scroll

/-- Apply a wheel or trackpad sample. The horizontal component is independent. -/
def wheel (state : State) (e : ScrollEvent) : State :=
  state.move e.delta.y

/-- One line of keyboard travel, capped by the visible extent. -/
def line (state : State) : Len := min 24 (max 0 state.axis.viewport)

/-- Ordinary navigation keys, including space and shift-space. Repeated
presses scroll. Key releases and modified application shortcuts fall through. -/
def key (state : State) (k : KeyEvent) : Option State := do
  let m := k.modifiers
  guard (k.down && !m.control && !m.meta && !m.alt)
  if k.logical == .space then
    return state.move (if m.shift then 0 - state.axis.viewport else state.axis.viewport)
  guard (!m.shift)
  match k.logical with
  | .up => some (state.move (0 - line state))
  | .down => some (state.move (line state))
  | .home => some (state.axis.atOffset 0)
  | .end => some (state.axis.atOffset state.axis.maxOffset)
  | .pageUp => some (state.move (0 - state.axis.viewport))
  | .pageDown => some (state.move state.axis.viewport)
  | _ => none

/-- Wheel scrolling and the matching downward key use the same clamping. -/
theorem down_eq_wheel (s : State) (code : UInt32) (p : Point) :
    key s {physical := code, logical := .down, down := true} =
      some (wheel s {position := p, delta := ⟨0,line s⟩}) := rfl

end LeanGtk.Scroll
