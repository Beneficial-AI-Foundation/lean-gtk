import LeanGtk.Tree.Paint
import LeanGtk.View.Builder
import LeanGtk.View.Modifiers
import LeanGtk.View.Primitives
import LeanGtk.View.Environment
import Tests.Kit.Suite

/-! # Retained paint through the output surface (Plan.md §4.5 L-2) -/

namespace Tests.Tree.Paint

open LeanGtk

private abbrev Fonts := LayoutFonts Limits.default
private def red := Rgba.ofRgb 220 0 0
private def blue := Rgba.ofRgb 0 0 200

private def imageClip (fonts : Fonts) : Bool := Id.run do
  let img := Image.ofFn 4 3 fun _ _ => red
  let v : View Nat := (ZStack do
    View.Image img
    View.Image (Image.ofFn 4 3 fun _ _ => blue) |>.hidden)
    |>.background blue |>.opacity (1/2) |>.clipped
  let .ok t := (build v.one).toLayout fonts | return false
  let .ok out := t.place .unbounded ⟨1,1⟩ (some ⟨2,1,4,4⟩) | return false
  let .ok paint := out.root.paint ⟨2, by decide⟩ | return false
  let some first := paint.locate [0] | return false
  let some hidden := paint.locate [1] | return false
  let .ok dst := Surface.new .default 12 10 | return false
  let clip := GRegion.ofRect dst.bounds
  let rendered := paint.render clip dst
  return paint.root.clips && paint.visualBounds == ⟨4,2,8,8⟩ &&
    first.visualBounds == paint.visualBounds && decide hidden.visualBounds.IsEmpty &&
    rendered.bytes == (render paint.displayList clip dst).bytes &&
    rendered.get 4 2 == red.modulate 128 && rendered.get 7 7 == red.modulate 128 &&
    rendered.get 3 3 == .transparent && rendered.get 8 3 == .transparent

private def text (fonts : Fonts) : Bool := Id.run do
  let v : View Nat := Text "Ag" |>.foreground red
  let .ok t := (build v.one).toLayout fonts | return false
  let .ok out := t.place .unbounded ⟨2,2⟩ | return false
  let .ok paint := out.root.paint | return false
  let .ok dst := Surface.new .default 32 32 | return false
  let rendered := paint.render (.ofRect dst.bounds) dst
  return (List.range 32).any fun y => (List.range 32).any fun x =>
    let c := rendered.get x y
    c.r > 0 && c.g == 0 && c.b == 0

private def controls (fonts : Fonts) (strong : Bool) : Bool := Id.run do
  let v : View Nat := (VStack do
    Button "OK" 1 |>.background blue
    TextField "Name" ⟨"",String.length⟩)
    |>.environment .colorScheme .dark |>.environment .contrast (if strong then .increased else .standard)
  let .ok t := (build v.one).toLayout fonts | return false
  let .ok out := t.place .unbounded | return false
  let .ok paint := out.root.paint | return false
  let some a := paint.locate [0] | return false
  let some b := paint.locate [1] | return false
  let [.roundedRect _ _ (.solid bg), .border _ _ width _, .glyphRun gs _] :=
    a.root.own | return false
  let [.roundedRect _ _ (.solid field), .border .., .clip (.rect viewport) (.glyphRun label _)] :=
    b.root.own | return false
  -- Increased contrast uses the black field of the high-contrast dark palette.
  let expected := if strong then Rgba.ofRgb 0 0 0 else Rgba.ofRgb 30 36 48
  return bg == blue && width == (if strong then 2 else 1) && field == expected &&
    !decide viewport.IsEmpty && !gs.isEmpty && !label.isEmpty && a.root.id != b.root.id

/-- Exercise raster containment, group opacity, ink, images and control layers. -/
def suite : Suite where
  name := "tree.paint"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse .default bytes | return ← expect "paint font" false
    let fonts := LayoutFonts.single face
    let a ← expect "image, opacity group and scaled clipping" (imageClip fonts)
    let b ← expect "text ink and foreground" (text fonts)
    let c ← expect "control backgrounds, borders and labels" (controls fonts true && controls fonts false)
    return a + b + c

end Tests.Tree.Paint
