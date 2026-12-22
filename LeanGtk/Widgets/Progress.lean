import LeanGtk.View.Primitives
import LeanGtk.View.Builder
import LeanGtk.View.Theme

/-! # Determinate progress and gauge indicators (Plan.md §4.9 X-4, §5.5)

Indication and accessible value come from one normalized rational. The bar
is continuous. The gauge has twenty intervals and a numeric readout.
-/

namespace LeanGtk

namespace ProgressView

/-- Normalize the completed amount. A nonpositive total is an empty scale. -/
def fraction (value total : Rat) : Rat :=
  if total ≤ 0 then 0 else max 0 (min 1 (value / total))

/-- The active mark stays inside the indicator. -/
theorem fraction_bounds (value total : Rat) : 0 ≤ fraction value total ∧ fraction value total ≤ 1 := by
  unfold fraction
  split <;> grind

private def linear (ratio : Rat) (frame : IRect) (s : Scale) (ink : Rgba) : DisplayList :=
  let h := min frame.height (max 1 (s.edge 8))
  let y := frame.y0 + (frame.height - h) / 2
  let rect := fun x => (⟨.ofPx frame.x0,.ofPx y,.ofPx x,.ofPx (y+h)⟩ : Rect)
  let radius := Len.ofRat ((h : Rat) / 2)
  let width := Len.ofPx (max 1 (s.edge 1))
  let stop := frame.x0 + roundHalf (ratio * frame.width)
  .container [.border (rect frame.x1) radius width (.solid ink),
    .roundedRect (rect stop) radius (.solid ink)]

-- Rational parametrization of the upper semicircle. Filled dots denote
-- completed intervals. Empty dots keep the whole scale visible in every theme.
private def dial (ratio : Rat) (frame : IRect) (_ : Scale) (ink : Rgba) : DisplayList :=
  let radius : Rat := min ((frame.width : Rat) / 2) (frame.height : Rat) * 9 / 10
  let cx := (frame.x0 : Rat) + (frame.width : Rat) / 2
  let cy := (frame.y0 : Rat) + ((frame.height : Rat) + radius) / 2
  let dot := max 1 (radius / 20)
  let count := roundHalf (ratio * 20)
  .container ((List.range 21).map fun (i : Nat) =>
    let u := (i : Rat) / 10 - 1
    let x := cx + radius * (2 * u) / (1 + u*u)
    let y := cy - radius * (1 - u*u) / (1 + u*u)
    let r : Rect := ⟨.ofRat (x-dot),.ofRat (y-dot),.ofRat (x+dot),.ofRat (y+dot)⟩
    if count > 0 && (i : Int) ≤ count then
      .roundedRect r (.ofRat dot) (.solid ink)
    else .border r (.ofRat dot) (.ofRat (max 1 (dot / 3))) (.solid ink))

private def indicator {μ : Type} (label : String) (value total : Rat) (width : Len)
    (radial : Bool) : View μ :=
  let ratio := fraction value total
  let percent := toString (roundHalf (ratio * 100)) ++ "%"
  let name := if label.trimAscii.isEmpty then (if radial then "Gauge" else "Progress") else label
  let w := max 24 width
  let h := if radial then Len.ofRat (w.toRat / 2) else 8
  let graphic : Node μ := {
    kind := .custom (if radial then "Gauge" else "ProgressView")
    props := {minimum := ⟨w,h⟩, foregroundToken := some .accent
              draw := some (if radial then dial ratio else linear ratio)} }
  let caption : View μ := HStack (spacing := 6) do
    Text name
    Text percent |>.monospacedDigits
  .emit { kind := .vstack
          props := {spacing := 4, accessibilityLabel := some name, accessibilityValue := some percent
                    accessibilityRole := some .progressBar}
          children := if radial then #[graphic,caption.one] else #[caption.one,graphic] }

end ProgressView

/-- A horizontal progress bar with a visible label and rounded percentage. -/
def ProgressView {μ : Type} (title : String) (value : Rat) (total : Rat := 1)
    (width : Len := 160) : View μ :=
  ProgressView.indicator title value total width false

/-- A segmented semicircular gauge with a percentage readout. -/
def Gauge {μ : Type} (title : String) (value : Rat) (total : Rat := 1)
    (width : Len := 112) : View μ :=
  ProgressView.indicator title value total width true

end LeanGtk
