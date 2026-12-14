import LeanGtk.Style.Symbols
import LeanGtk.View.Basic

/-! # Vector symbols (Plan.md §5.5)

For example, `Icon .exclamationmarkTriangle (size := 18) (label := "Warning")`.
The path is centred in its frame at the largest undistorted size and stroked
in device space using the inherited foreground.
-/

namespace LeanGtk

/-- Render a Lucide symbol in a snapped device frame with round caps and joins. -/
def Symbol.draw (symbol : Symbol) (frame : IRect) (ink : Rgba) : DisplayList :=
  let side := min (frame.x1 - frame.x0) (frame.y1 - frame.y0)
  if side ≤ 0 then .container [] else
    let k := (side : Rat) / 24
    let dx := ((frame.x0 + frame.x1 - side : Int) : Rat) / 2
    let dy := ((frame.y0 + frame.y1 - side : Int) : Rat) / 2
    let path := symbol.path.transform ⟨k,0,0,k,dx,dy⟩
    .stroke path { width := 2 * k, cap := .round, join := .round } (.solid ink)

/-- A scalable icon in logical pixels. Give standalone icons an accessible label. -/
def Icon {μ : Type} (symbol : Symbol) (size : Len := 24)
    (label : Option String := none) : View μ :=
  .emit { kind := .custom "Icon", props := {
    minimum := ⟨size,size⟩, accessibilityLabel := label, accessibilityRole := some .image
    draw := some fun frame _ ink => symbol.draw frame ink } }

end LeanGtk
