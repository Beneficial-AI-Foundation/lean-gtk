import LeanGtk.View.Primitives
import LeanGtk.View.Theme

/-! # Adaptive separators (Plan.md §4.9, §5.4–§5.5) -/

namespace LeanGtk

/-- Orientation of the dividing rule itself. -/
inductive DividerAxis where
  /-- A line from side to side, between rows. -/
  | horizontal
  /-- A line from top to bottom, between columns. -/
  | vertical
  deriving DecidableEq, Repr, Inhabited

private def rule (axis : DividerAxis) (length : Option Len) (d : Len)
    (r : IRect) (s : Scale) (ink : Rgba) : DisplayList :=
  let px := fun (n : Len) => max 1 (roundHalf (s.factor * n.toRat))
  let requested := length.map fun n => if n == 0 then 0 else px n
  let span := fun (n : Int) => min n (requested.getD n)
  let (w,h) := match axis with
    | .horizontal => (span r.width, min r.height (px d))
    | .vertical => (min r.width (px d), span r.height)
  let x := r.x0 + (r.width - w) / 2
  let y := r.y0 + (r.height - h) / 2
  .roundedRect ⟨.ofPx x,.ofPx y,.ofPx (x+w),.ofPx (y+h)⟩ 0 (.solid ink)

/-- A separator in the theme boundary colour. Fill the available length
under finite proposals, using the preferred length under unbounded layout.
An explicit length requests a fixed span. -/
def Divider {μ : Type} (axis : DividerAxis := .horizontal) (length : Option Len := none)
    (thickness : Len := 1) : View μ :=
  let d := max 1 thickness
  let length := length.map (max 0)
  let n := length.getD 24
  let (size,frame) : Size × Frame := match axis with
    | .horizontal => (⟨n,d⟩,{width := length, height := some d, maxWidth := .infinity})
    | .vertical => (⟨d,n⟩,{height := length, width := some d, maxHeight := .infinity})
  .emit { kind := .frame
          props := { frame, foregroundToken := some .boundary, draw := some (rule axis length d)
                     accessibilityRole := some .separator }
          children := #[(View.Spacer size 0).one] }

end LeanGtk
