import LeanGtk.View.Primitives
import LeanGtk.View.Builder
import LeanGtk.View.Theme
import LeanGtk.Widgets.Icon

/-! # Text-based widgets (Plan.md §4.9, §5.2, §5.5)

The primitive `Text` already resolves inherited typography and semantic
foregrounds. Use the same shaping and layout pipeline for decorated labels.
-/

namespace LeanGtk

variable {μ : Type}

/-- Pair a title with a leading symbol. The stack follows layout direction
and both parts inherit the surrounding foreground. -/
def Label (title : String) (symbol : Symbol) (iconSize : Len := 18) : View μ :=
  (HStack (spacing := 6) do
    Icon symbol (size := max 0 iconSize)
    Text title).accessibilityLabel title

private def underline (frame : IRect) (scale : Scale) (ink : Rgba) : DisplayList :=
  let inset := roundHalf (8 * scale.factor)
  let y := frame.y1 - roundHalf (2 * scale.factor)
  let thickness := max 1 (roundHalf scale.factor)
  let r : Rect := ⟨.ofPx (frame.x0 + inset), .ofPx (y - thickness),
    .ofPx (frame.x1 - inset), .ofPx y⟩
  .roundedRect r 0 (.solid ink)

/-- A named, underlined link. Pointer, Enter, Space and accessibility activation
send the same application message. Opening a destination is an application effect.
Blank titles use a visible fallback so the link always has a name. -/
def Link (title : String) (action : μ) : View μ :=
  let label := if title.isEmpty || title.trimAscii.isEmpty then "Link" else title
  .emit { kind := .button
          props := { label, buttonStyle := some .plain, accessibilityRole := some .link
                     draw := some underline }
          handlers := { onTap := some action } }

/-- Before any caller overrides, every link is named and has a single shared action. -/
theorem Link.named (title : String) (action : μ) :
    let node := (Link title action).one
    node.props.label.isEmpty = false ∧ node.handlers.onTap = some action ∧
      node.kind = .button ∧ node.props.accessibilityRole = some .link := by
  simp only [Link, ViewM.one_emit]
  split
  · decide
  · simp_all

private def capsule (frame : IRect) (scale : Scale) (ink : Rgba) : DisplayList :=
  let r : Rect := ⟨.ofPx frame.x0,.ofPx frame.y0,.ofPx frame.x1,.ofPx frame.y1⟩
  .border r (Len.ofRat (r.height.toRat / 2)) (Len.ofPx (max 1 (roundHalf scale.factor)))
    (.solid ink)

/-- A noninteractive caption with a pill outline. Contrast and type size follow
the current palette and text-scale environment. -/
def Chip (tag : String) : View μ :=
  .emit { kind := .padding
          props := { padding := {top := 4,bottom := 4,leading := 9,trailing := 9}
                     foregroundToken := some .boundary, draw := some capsule
                     accessibilityLabel := some tag }
          children := #[((Text tag).font .caption |>.foreground .primary).one] }

end LeanGtk
