import LeanGtk.View.Primitives
import LeanGtk.View.Theme

/-! # Image layout and sampling (Plan.md §4.3 R-8, §4.9, §5.5)

`View.Image` uses natural size. `Image.fitted` requests a target size and
resolves the transform only after placement and device snapping. Both keep
the source pixels unchanged. Theme backgrounds show through alpha and margins.
-/

namespace LeanGtk

/-- Policy for the relation between a decoded image and its allocated frame. -/
inductive ImageSizing where
  /-- Keep the proportions and show the whole image. Margins may remain. -/
  | fit
  /-- Keep the proportions and cover the frame. The image may be cut at two sides. -/
  | fill
  /-- Fill the frame exactly. The proportions may change. -/
  | stretch
  deriving DecidableEq, Repr, Inhabited

/-- Centre an image using exact device scale factors. Tree paint clips fill
mode to the given frame, so the cropped image cannot cover neighbouring views. -/
def Image.placement (image : Image) (sizing : ImageSizing) (frame : IRect) : Option Aff := do
  guard (!decide frame.IsEmpty && image.w > 0 && image.h > 0)
  let w := ((frame.x1 - frame.x0 : Int) : Rat)
  let h := ((frame.y1 - frame.y0 : Int) : Rat)
  let sx := w / image.w
  let sy := h / image.h
  let (x,y) := match sizing with
    | .fit => (min sx sy,min sx sy)
    | .fill => (max sx sy,max sx sy)
    | .stretch => (sx,sy)
  return ⟨x,0,0,y,frame.x0 + (w - x * image.w) / 2,frame.y0 + (h - y * image.h) / 2⟩

/-- Place a decoded image in a preferred logical size. Select a background
with `.background .surface` or another theme token on the result. -/
def Image.fitted {μ : Type} (image : Image) (size : Size) (sizing : ImageSizing := .fit)
    (label : Option String := none) (filter : ImageFilter := .bilinear) : View μ :=
  .emit { kind := .custom "Image.fitted", props := {
    image := some image, minimum := size, clipped := true
    accessibilityLabel := label, accessibilityRole := some .image
    draw := some fun frame _ _ =>
      match image.placement sizing frame with
      | none => .container []
      | some t => .transform t (.image image filter) } }

end LeanGtk
