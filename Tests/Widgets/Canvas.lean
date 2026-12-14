import LeanGtk.Widgets.Canvas
import LeanGtk.Widgets.PixelView
import LeanGtk.Tree.Paint
import Tests.Kit.Suite

/-! # Canvas and packed pixel frame tests (Plan.md §4.3 R-1, R-8, §5.5) -/

namespace Tests.Widgets.Canvas

open LeanGtk

private abbrev Fonts := LayoutFonts Limits.default

private def red := Rgba.ofRgb 255 0 0
private def blue := Rgba.ofRgb 0 0 255
private def black := Rgba.ofRgb 0 0 0
private def frame := PixelBuffer.rgb24 ⟨#[255,0,0,0,0,255]⟩ 2 1

private def layout (fonts : Fonts) (v : View Nat) (scale : Scale := .one) :
    Result PaintedTree := do
  let t ← (build v.one).toLayout fonts
  let out ← t.place .unbounded ⟨1,1⟩
  out.root.paint scale

private def containment (fonts : Fonts) : Bool := Id.run do
  let huge : DisplayList := .opacityGroup 255 (.transform (.scale 10 10)
    (.fill (.rect (-1) (-1) 2 2) .nonzero (.solid red)))
  let v : View Nat := LeanGtk.Canvas huge ⟨3,2⟩ (label := "Chart")
  let .ok p := layout fonts v ⟨2,by decide⟩ | return false
  let .ok dst := Surface.new .default 10 8 | return false
  let out := p.render (.ofRect dst.bounds) dst
  if p.visualBounds != ⟨2,2,8,6⟩ || v.one.props.accessibilityLabel != some "Chart" then return false
  for y in [0:8] do
    for x in [0:10] do
      let expected := if 2 ≤ x ∧ x < 8 ∧ 2 ≤ y ∧ y < 6 then red else Rgba.transparent
      if out.get x y != expected then return false
  return true

private def localDrawing (fonts : Fonts) : Bool := Id.run do
  let mark : DisplayList := .fill (.rect 1 0 1 1) .nonzero (.solid blue)
  let .ok p := layout fonts (LeanGtk.Canvas mark ⟨3,2⟩) ⟨2,by decide⟩ | return false
  let .ok dst := Surface.new .default 9 7 | return false
  let out := p.render (.ofRect dst.bounds) dst
  return out.get 3 2 == .transparent && out.get 4 2 == blue && out.get 5 3 == blue &&
    out.get 6 2 == .transparent && out.get 4 4 == .transparent

private def conversion : Bool := Id.run do
  let .ok rgb := frame.decode | return false
  let .ok rgba := (PixelBuffer.rgba ⟨#[255,127,5,128,4,5,6,0]⟩ 1 2).decode | return false
  let .image copy .nearest := PixelView.draw rgb .letterboxNearest black ⟨0,0,2,1⟩
    | return false
  return copy.bytes == ⟨#[255,0,0,255,0,0,255,255]⟩ &&
    rgba.bytes == ⟨#[128,64,3,128,0,0,0,0]⟩ && rgba.w == 1 && rgba.h == 2

private def invalid : Bool := Id.run do
  let tiny := { Limits.default with imageSide := 1 }
  let .error (.limitExceeded .imageSide 2 1) := frame.decode tiny | return false
  let .error (.limitExceeded .side 2 1) := frame.decode { Limits.default with side := 1 }
    | return false
  for bad in [PixelBuffer.rgb24 ⟨#[0,1]⟩ 1 1, .rgba ⟨#[0,1,2,3,4]⟩ 1 1, .rgba .empty 0 1] do
    if (PixelView.checked .default bad : Result (View Nat)).isOk then return false
    if (PixelView bad : View Nat).one.kind != .text then return false
  return true

private def placement (fonts : Fonts) : Bool := Id.run do
  let v : View Nat := PixelView frame (size := some ⟨5,5⟩) (label := "Frame")
  if v.one.props.accessibilityLabel != some "Frame" then return false
  let .ok p := layout fonts v | return false
  let .ok dst := Surface.new .default 7 7 | return false
  let out := p.render (.ofRect dst.bounds) dst
  let .ok img := frame.decode | return false
  let .ok expected := Image.letterbox .default img 5 5 black | return false
  for y in [0:5] do
    for x in [0:5] do
      if out.get (x+1) (y+1) != expected.get x y then return false
  let .ok q := layout fonts (PixelView frame .nearest (some ⟨5,5⟩)) | return false
  let stretched := q.render (.ofRect dst.bounds) dst
  return out.get 0 1 == .transparent && stretched.get 3 1 == red &&
    stretched.get 4 5 == blue && stretched.get 6 5 == .transparent

private def nativeFrame (fonts : Fonts) : Bool := Id.run do
  let bytes := Buf.build (256 * 240 * 3) fun i => (i / 3).toUInt8
  let v : View Nat := PixelView (.rgb24 bytes 256 240)
  let .ok t := (build v.one).toLayout fonts | return false
  let .ok out := t.place .unbounded ⟨0,0⟩ | return false
  let .ok p := out.root.paint | return false
  let [.clip (.rect bounds) (.image img .nearest)] := p.root.own | return false
  return bounds == ⟨0,0,256,240⟩ && img.get 0 0 == black &&
    img.get 255 239 == Rgba.ofRgb 255 255 255

private def transparentContent : Bool := Id.run do
  let img := Image.ofFn 1 1 (fun _ _ => .transparent)
  let draw := PixelView.draw img .letterboxNearest black ⟨1,0,4,1⟩
  return ⟦draw⟧ (1,0) red == black && ⟦draw⟧ (2,0) red == red &&
    ⟦draw⟧ (3,0) red == black && ⟦draw⟧ (4,0) red == red

/-- Check both display-list composition and the full retained layout/paint path. -/
def suite : Suite where
  name := "widgets.canvas"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse .default bytes | return ← expect "canvas layout font" false
    let fonts := LayoutFonts.single face
    let a ← expect "clipping against oversized transformed ink" (containment fonts)
    let b ← expect "local coordinates at scale two" (localDrawing fonts)
    let c ← expect "RGB24, straight alpha and identity placement" conversion
    let d ← expect "invalid packed buffers and limits" invalid
    let e ← expect "letterbox parity and nearest stretching" (placement fonts)
    let f ← expect "bars preserve alpha in the image area" transparentContent
    let g ← expect "native 256 × 240 image command" (nativeFrame fonts)
    return a + b + c + d + e + f + g

end Tests.Widgets.Canvas
