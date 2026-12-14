import LeanGtk.Widgets.Picker
import LeanGtk.View.Builder
import LeanGtk.View.Environment

/-! # Keyed tabs (Plan.md §4.7 V-3, §4.9 X-2, §7 phase 10) -/

namespace LeanGtk
variable {α μ : Type} [Storable α] [DecidableEq α]

private def TabView.tab (direction : LayoutDirection) (n : Node μ) : Node μ :=
  let adjust := n.handlers.onAdjust.map fun f a =>
    match direction,a with
    | .rtl,.increment => f .decrement
    | .rtl,.decrement => f .increment
    | _,_ => f a
  {n with props := {n.props with accessibilityRole := some .tab}
          handlers := {n.handlers with onAdjust := adjust}}

/-- A typed selection and one mounted page. Supply distinct values for the
tabs. A stale selection leaves all tabs available and mounts no stale page.
Home and End follow declaration order. Horizontal arrows follow visual order. -/
def TabView (selection : Binding α μ) (tabs : Array (α × String)) (page : α → ViewM μ PUnit)
    (label : String := "Tabs") (direction : LayoutDirection := .ltr) : View μ :=
  let choices := Picker.choices selection tabs .segmented (some Storable.encode)
  let strip : Node μ := {
    kind := .hstack
    props := {accessibilityRole := some .tabGroup,accessibilityLabel := some (Button.title label)}
    children := choices.map (TabView.tab direction)}
  let children := if (Picker.selected tabs selection.get).isSome then
      #[strip,(Node.group (page selection.get).nodes).keyed selection.get]
    else #[strip]
  .emit (({kind := .vstack,props := {spacing := 8,alignment := {horizontal := .leading}},children}
    : Node μ).environment .layoutDirection direction)

end LeanGtk
