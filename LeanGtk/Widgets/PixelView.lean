import LeanGtk.View.Primitives
import LeanGtk.Tree.PixelStore

/-! # Indexed, RGB24 and RGBA frame views (Plan.md §5.5, §4.3 R-8, R-NES-1)

Frames are packed row-major, starting at the top left. Convert once per
submitted source and retain only the owned premultiplied image. Scaling
uses the display list, without allocating a second image at the target size.
-/

namespace LeanGtk

/-- Stretch to the assigned frame or preserve aspect ratio with centred bars. -/
inductive PixelScaling where
  /-- Stretch to the frame. The proportions may change. -/
  | nearest
  /-- Largest size that fits with the proportions kept. Bars in the border color fill the rest. -/
  | letterboxNearest
  /-- Largest centred whole-number zoom that fits. If even 1× cannot
  fit, fall back to letterbox nearest to preserve the entire frame. -/
  | integerNearest
  deriving DecidableEq, Repr, Inhabited

namespace PixelView

private def bars (frame box : IRect) (color : Rgba) : List DisplayList :=
  let pieces : List IRect :=
    [⟨frame.x0,frame.y0,frame.x1,box.y0⟩,⟨frame.x0,box.y1,frame.x1,frame.y1⟩,
     ⟨frame.x0,box.y0,box.x0,box.y1⟩,⟨box.x1,box.y0,frame.x1,box.y1⟩]
  pieces.filterMap fun r =>
    if r.IsEmpty then none else
      some (.roundedRect ⟨.ofPx r.x0,.ofPx r.y0,.ofPx r.x1,.ofPx r.y1⟩ 0 (.solid color))

/-- Device placement using the same integer box and source indices as
`Image.letterboxMap`. The half-pixel offset moves the sampling origin to
the first pixel centre, so output column i reads floor(i * w / dw).
The bars exclude the image, preserving transparency in RGBA frames. -/
def draw (img : Image) (scaling : PixelScaling) (border : Rgba) (frame : IRect) : DisplayList :=
  let w := (frame.x1 - frame.x0).toNat
  let h := (frame.y1 - frame.y0).toNat
  let (ox,oy,dw,dh) := match scaling with
    | .nearest => (0,0,w,h)
    | .letterboxNearest => Image.fitBox img.w img.h w h
    | .integerNearest =>
      let k := min (w / img.w) (h / img.h)
      if k == 0 then Image.fitBox img.w img.h w h
      else ((w-k*img.w)/2,(h-k*img.h)/2,k*img.w,k*img.h)
  let x := frame.x0 + ox
  let y := frame.y0 + oy
  let box : IRect := ⟨x,y,x + dw,y + dh⟩
  let margin := bars frame box border
  if dw == 0 || dh == 0 || img.w == 0 || img.h == 0 then .container margin
  else if x == 0 && y == 0 && dw == img.w && dh == img.h && margin.isEmpty then
    .image img .nearest
  else
    let t : Aff := ⟨(dw : Rat)/img.w,0,0,(dh : Rat)/img.h,(x : Rat)+1/2,(y : Rat)+1/2⟩
    .container (margin ++ [.transform t (.image img .nearest)])

/-- Reuse a stored frame without copying its already detached pixels. -/
def ofStore {μ : Type} (store : PixelStore) (scaling : PixelScaling := .letterboxNearest)
    (size : Option Size := none) (border : Rgba := .ofRgb 0 0 0)
    (label : Option String := none) : View μ :=
  let img := store.image
  let natural := size.getD ⟨.ofPx img.w,.ofPx img.h⟩
  .emit { kind := .custom "PixelView", props := {
    minimum := natural, image := some img, clipped := true, accessibilityLabel := label
    accessibilityRole := some .image, draw := some fun frame _ _ => draw img scaling border frame } }

/-- Snapshot a decoded frame, with source dimensions as the natural size by default. -/
def ofImage {μ : Type} (img : Image) (scaling : PixelScaling := .letterboxNearest)
    (size : Option Size := none) (border : Rgba := .ofRgb 0 0 0)
    (label : Option String := none) : View μ :=
  ofStore (.copy img) scaling size border label

/-- Validate the frame before constructing a view, reporting any source error. -/
def checked {μ : Type} (lim : Limits) (buffer : PixelBuffer)
    (scaling : PixelScaling := .letterboxNearest) (size : Option Size := none)
    (border : Rgba := .ofRgb 0 0 0) (label : Option String := none) : Result (View μ) := do
  return ofStore (← PixelStore.decode buffer lim) scaling size border label

end PixelView

/-- Display a packed frame. An invalid frame becomes an explicit text placeholder.
Use `PixelView.checked` to handle errors or enforce application-specific limits. -/
def PixelView {μ : Type} (buffer : PixelBuffer) (scaling : PixelScaling := .letterboxNearest)
    (size : Option Size := none) (border : Rgba := .ofRgb 0 0 0)
    (label : Option String := none) : View μ :=
  match PixelView.checked .default buffer scaling size border label with
  | .ok view => view
  | .error _ => Text "Invalid pixel buffer"

end LeanGtk
