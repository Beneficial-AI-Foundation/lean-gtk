import LeanGtk.Tree.Node
import LeanGtk.Style.Theme

/-! # Control state for painting (Plan.md §4.9, §5.5)

Pointer and keyboard presses have independent lifetimes. Focus is a separate
visual layer so the ring can remain visible through either kind of press.
-/

namespace LeanGtk

/-- Interaction flags for one control after applying inherited disabled state. -/
structure ControlState where
  hovered : Bool := false
  pressed : Bool := false
  focused : Bool := false
  disabled : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- Routing snapshot for the current frame. IDs are compared against the
retained tree, never against labels or sibling positions. -/
structure ControlInput where
  hovered : Option NodeId := none
  pressed : Option NodeId := none
  focused : Option NodeId := none
  keyboard : Option NodeId := none
  selection : Option (Nat × Nat) := none
  editors : List (NodeId × EditorVisual) := []
  deriving DecidableEq, Repr, Inhabited

/-- A disabled control has no interactive visuals. Keyboard depression is
visible only while the original target retains focus. -/
def ControlInput.resolve (input : ControlInput) (id : NodeId) (disabled : Bool) : ControlState :=
  if disabled then {disabled := true} else
    let focused := input.focused == some id
    { hovered := input.hovered == some id, focused
      pressed := input.pressed == some id || (focused && input.keyboard == some id) }

/-- Use the theme's audited foreground/background pairs at every step.
Depression exchanges neutral and prominent fills. Hover changes the outline
even in high-contrast themes whose neutral backgrounds coincide. -/
def ControlState.colors (st : ControlState) (theme : Theme) (style : ButtonStyle)
    (tint : ColorToken := .accent) : ButtonColors :=
  let base := theme.button style st.disabled tint
  let accent := theme.color (if style == .destructive then .destructive else Theme.tintSlot tint)
  if st.disabled then base
  else if st.pressed then
    if style == .prominent then ⟨accent,theme.color .surface,accent⟩
    else ⟨theme.color .onAccent,accent,accent⟩
  else if st.hovered then
    if style == .prominent then {base with border := theme.color .primary}
    else {base with background := theme.color .surface, border := accent}
  else base

end LeanGtk
