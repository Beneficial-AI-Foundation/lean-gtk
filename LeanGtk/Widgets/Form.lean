import LeanGtk.Widgets.ScrollView
import LeanGtk.View.Primitives
import LeanGtk.View.Modifiers

/-! # Eager forms and labelled sections (Plan.md §4.7 V-3, §4.9 X-1, §5.5)

The heading is a separate semantic text node. A form places each top-level
entry in a directional inset and scrolls those entries using the same
measured viewport as ScrollView.
-/

namespace LeanGtk

variable {μ : Type}

/-- A named heading followed by sibling controls in their declaration order.
The optional footer is supporting text after the controls. -/
def Section (title : String) (content : ViewM μ PUnit) (footer : String := "") : View μ :=
  let name := if title.trimAscii.isEmpty then "Section" else title
  let heading : Node μ := {
    kind := .text
    props := {text := name,font := some .headline,accessibilityRole := some .heading}}
  let tail := if footer.isEmpty then #[] else #[((Text footer).font .caption |>.foreground .secondary).one]
  .emit {kind := .vstack
         props := {spacing := 8,alignment := {horizontal := .leading}
                   accessibilityLabel := some name}
         children := #[heading] ++ content.nodes ++ tail}

/-- Keep an explicit identity at the sibling level even after adding the
form's standard padding. -/
def Form.entry (item : Node μ) : Node μ :=
  {kind := .padding, key := item.key, props := {padding := ⟨6,12,6,12⟩}
   children := #[item]}

/-- A scrollable sequence of controls and sections. Entries are eager,
with one stable slot per top-level child. -/
def Form (content : ViewM μ PUnit) (label : String := "Form") : View μ :=
  .emit {kind := .scrollView
         props := {clipped := true, backgroundToken := some .canvas
                   accessibilityLabel := some (if label.trimAscii.isEmpty then "Form" else label)}
         children := content.nodes.map Form.entry}

/-- All declared sibling keys survive the form's spacing wrappers. -/
theorem Form.keys (content : ViewM μ PUnit) (label : String) :
    (Form content label).one.children.map Node.key = content.nodes.map Node.key := by
  change (content.nodes.map entry).map Node.key = _
  rw [Array.map_map]
  rfl

end LeanGtk
