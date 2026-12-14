import LeanGtk.Widgets.ControlState
import LeanGtk.Widgets.Icon
import LeanGtk.View.Primitives

/-! # Button family (Plan.md §4.9 X-4, §5.2, §5.5)

All variants emit one primitive button. The same focus, keyboard shortcut
arbitration, pointer cancellation and accessibility action therefore apply
regardless of presentation. A bare Button inherits its subtree's style.
-/

namespace LeanGtk
variable {μ : Type}

/-- Shared fallback for missing names before any caller override. -/
def Button.title (label : String) : String :=
  if label.isEmpty || label.trimAscii.isEmpty then "Button" else label

/-- Blank strings cannot produce an unnamed styled or icon button. -/
theorem Button.title_named (label : String) : (title label).isEmpty = false := by
  unfold title
  split
  · decide
  · simp_all

/-- Choose a local button appearance without introducing a wrapper node. -/
def Button.styled (label : String) (action : μ) (style : ButtonStyle) : View μ :=
  (Button (title label) action).buttonStyle style

/-- Reset an inherited appearance to the neutral control fill. -/
def Button.standard (label : String) (action : μ) : View μ := styled label action .standard

/-- A high-emphasis action with the inherited tint as its resting fill. -/
def Button.prominent (label : String) (action : μ) : View μ := styled label action .prominent

/-- An unobtrusive action with a transparent resting background. -/
def Button.plain (label : String) (action : μ) : View μ := styled label action .plain

/-- A destructive appearance. The application remains responsible for confirmation. -/
def Button.destructive (label : String) (action : μ) : View μ := styled label action .destructive

private def iconInk (symbol : Symbol) (frame : IRect) (scale : Scale) (ink : Rgba) : DisplayList :=
  let inset := max 1 (scale.edge 4)
  let side := min (scale.edge 18) (min frame.width frame.height - 2 * inset)
  let x := frame.x0 + (frame.width - side) / 2
  let y := frame.y0 + (frame.height - side) / 2
  if side ≤ 0 then .container [] else symbol.draw ⟨x,y,x+side,y+side⟩ ink

/-- An icon-only button with a required spoken label. A centred vector symbol
uses the resolved button foreground and leaves room for the focus ring. -/
def IconButton (symbol : Symbol) (label : String) (action : μ) : View μ :=
  .emit { kind := .button
          props := {accessibilityLabel := some (Button.title label), draw := some (iconInk symbol)}
          handlers := {onTap := some action} }

/-- Styling preserves a single focusable button and its exact action. -/
theorem Button.styled_node (label : String) (action : μ) (style : ButtonStyle) :
    (styled label action style).one =
      {kind := .button, props := {label := title label,buttonStyle := some style},
       handlers := {onTap := some action}} := by
  simp [styled,Button,ViewM.one,ViewM.buttonStyle,ViewM.nodes,ViewM.emit,ViewM.mapNodes]

/-- The accessible name does not become a second, visible text label. -/
theorem IconButton.semantics (symbol : Symbol) (label : String) (action : μ) :
    let n := (IconButton symbol label action).one
    n.kind = .button ∧ n.props.label = "" ∧ n.props.accessibilityLabel = some (Button.title label) ∧
    n.handlers.onTap = some action ∧ n.children = #[] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end LeanGtk
