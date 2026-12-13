import Tests.Scenes.Scene
import LeanGtk.Graphics.Render

/-!
# Raster gallery (Plan.md §4.3 R-0, R-1, R-6, R-7, R-8, R-11 and §9)

Small icon-sized canvases keep the pixel-by-pixel reference renderer practical in CI.
Each scene exercises a distinct rendering rule. The paired scenes isolate one change,
such as the fill rule, grouping order, or reconstruction filter.
-/

namespace Tests.Scenes.Gallery

open LeanGtk

private def ink := Rgba.ofRgb 29 27 62
private def milk := Rgba.ofRgb 255 244 218
private def rose := Rgba.ofRgb 250 78 98
private def sun := Rgba.ofRgb 255 187 49
private def aqua := Rgba.ofRgb 38 214 189
private def iris := Rgba.ofRgb 123 95 238
private def clear := Rgba.transparent

private def icon (name summary : String) (bg : Rgba) (d : DisplayList)
    (clip : IRegion := .ofRect ⟨0,0,24,24⟩) : Scene where
  name := name
  summary := summary
  render := fun _ => do
    d.validate .default
    let s ← Image.generate .default 24 24 (fun _ _ => bg)
    return LeanGtk.render d clip s

private def shape (p : Path) (c : Rgba) : DisplayList := .fill p .nonzero (.solid c)
private def tile (x y w h : Rat) (c : Rgba) := shape (.rect x y w h) c
private def disc (x y r : Rat) (c : Rgba) := shape (.circle x y r) c
private def dome := Path.circle 12 12 10
private def plate := Path.rect 2 2 20 20
private def double := plate.append (.rect 7 7 10 10)
private def steps := ((Path.line ⟨2,16⟩ ⟨8,7⟩).lineTo ⟨16,17⟩).lineTo ⟨22,8⟩
private def wave := (Path.empty.moveTo ⟨0,13⟩).cubicTo ⟨7,-6⟩ ⟨17,32⟩ ⟨24,11⟩
private def sunset := Paint.linear ⟨0,2⟩ ⟨0,22⟩ [(0,iris),(1/2,rose),(1,sun)]
private def stripe := Paint.linear ⟨0,0⟩ ⟨24,24⟩ [(0,aqua),(1/2,aqua),(1/2,iris),(1,iris)]
private def overlap : DisplayList :=
  .container [tile 3 3 13 13 rose, tile 8 8 13 13 aqua]
private def fade := Mask.ofFn 0 0 24 24 fun x _ => (x.toNat * 255 / 23).toUInt8
private def bars := Mask.ofFn 0 0 24 24 fun _ y => if y % 4 < 2 then 255 else 64
private def patch := Image.ofFn 4 4 fun x y =>
  if x == y then rose else if x+y == 3 then sun else if x < y then aqua else iris
private def scaled (filter : ImageFilter) : DisplayList :=
  .transform (.translate 2 2) (.transform (.scale 5 5) (.image patch filter))

private def geometry : List Scene := [
  icon "rect-tiles" "Half-open edges on adjacent rectangles" ink <| .container [
    tile 2 2 8 20 rose, tile 10 2 12 8 sun, tile 10 10 12 12 aqua],
  icon "rect-quarter" "Quarter-pixel offsets and fractional dimensions" clear <| .container [
    tile (9/4) (9/4) (77/4) (9/2) iris, tile (9/4) (37/4) (49/4) (9/2) rose,
    tile (9/4) (65/4) (25/4) (9/2) aqua],
  icon "rect-cutout" "Two same-direction contours under even-odd fill" milk <|
    .fill double .evenOdd stripe,
  icon "rect-winding" "Two same-direction contours under nonzero fill" milk <|
    .fill double .nonzero stripe,
  icon "round-toggle" "Capsule with a clamped corner radius and a sliding thumb" ink <|
    .container [.roundedRect ⟨1,6,23,18⟩ 14 (.solid aqua), disc 17 12 4 ink],
  icon "round-key" "Rounded square and two overlaid strokes of solid colour" clear <|
    .container [.roundedRect ⟨2,2,22,22⟩ 5 (.solid iris), tile 6 11 12 2 milk, tile 11 6 2 12 milk],
  icon "border-inset" "Nested rounded borders with disjoint interiors" ink <|
    .container [.border ⟨2,2,22,22⟩ 6 2 (.solid aqua), .border ⟨6,6,18,18⟩ 3 2 (.solid sun)],
  icon "border-full" "An inward border wider than half the shape" clear <|
    .border ⟨3,4,21,20⟩ 4 9 sunset]

private def paths : List Scene := [
  icon "stroke-miter" "Miter joins and square caps" ink <|
    .stroke steps {width := 3, cap := .square} (.solid sun),
  icon "stroke-bevel" "Bevel joins and butt caps" ink <|
    .stroke steps {width := 3, join := .bevel} (.solid rose),
  icon "stroke-round" "Round joins and caps" ink <|
    .stroke steps {width := 3, cap := .round, join := .round} (.solid aqua),
  icon "stroke-hairline" "Cubic hairline clipped at the canvas edges" milk <|
    .stroke wave {width := 0} (.solid iris),
  icon "dash-offset" "Alternating dashes with a nonzero phase" ink <|
    .stroke steps {width := 2, dash := #[4,2], dashOffset := 1} (.solid milk),
  icon "dash-odd" "Odd dash array on a closed contour" milk <|
    .stroke (.rect 4 4 16 16) {width := 2, dash := #[6,2,3]} (.solid iris),
  icon "curve-leaf" "Closed quadratic lens" ink <|
    shape (((Path.empty.moveTo ⟨3,21⟩).quadTo ⟨0,0⟩ ⟨21,3⟩).quadTo ⟨24,24⟩ ⟨3,21⟩).close aqua,
  icon "curve-wave" "Cubic contour with implicit closure" clear <|
    .fill ((wave.lineTo ⟨24,22⟩).lineTo ⟨0,22⟩) .nonzero sunset]

private def layers : List Scene := [
  icon "gradient-dusk" "Three-stop linear gradient with a horizon" ink <|
    .container [.fill dome .nonzero sunset, tile 0 16 24 1 ink, tile 0 19 24 1 ink],
  icon "gradient-orb" "Offset radial gradient with saturated edges" clear <|
    .fill dome .nonzero (.radial ⟨8,7⟩ 15 [(0,milk),(1/3,aqua),(1,iris)]),
  icon "gradient-alpha" "Interpolating from a solid to clear" clear <|
    .fill plate .nonzero (.linear ⟨2,0⟩ ⟨22,0⟩ [(0,rose),(1,clear)]),
  icon "clip-rect" "A translated disc cropped to a vertical strip" milk <|
    .clip (.rect ⟨8,1,18,23⟩) (.transform (.translate 2 0) (.fill dome .nonzero sunset)),
  icon "clip-mask" "Horizontal coverage ramp on a solid disc" ink <|
    .clip (.mask fade) (shape dome aqua),
  icon "clip-product" "Intersection of a ramp and a two-level stripe mask" clear <|
    .clip (.both (.mask fade) (.mask bars)) (.fill plate .nonzero sunset),
  icon "clip-region" "Overlapping repaint rectangles with a central hole" ink
    (.opacityGroup 180 (tile 0 0 24 24 sun))
    ⟨[⟨2,2,22,7⟩,⟨2,2,7,22⟩,⟨17,2,22,22⟩,⟨2,17,22,22⟩]⟩,
  icon "opacity-group" "Overlap first, composite once" milk <| .opacityGroup 144 overlap,
  icon "opacity-leaves" "Composite two overlapping translucent leaves separately" milk <|
    .container [.opacityGroup 144 (tile 3 3 13 13 rose), .opacityGroup 144 (tile 8 8 13 13 aqua)],
  icon "opacity-nested" "Masked group within a translucent parent on clear" clear <|
    .opacityGroup 200 (.container [shape dome iris, .clip (.mask bars) (.opacityGroup 190 overlap)])]

private def effects : List Scene := [
  icon "shadow-offset" "Hard shadow translated left and down" milk <|
    .container [.shadow (Mask.ofRect ⟨7,4,21,18⟩) ⟨-3,3,0,ink⟩, tile 7 4 14 14 rose],
  icon "shadow-soft" "Three-pass blurred shadow on transparent pixels" clear <|
    .container [.shadow (Mask.ofRect ⟨6,5,17,16⟩) ⟨2,3,3,ink⟩, tile 6 5 11 11 sun],
  icon "image-nearest" "Fivefold nearest sampling" ink (scaled .nearest),
  icon "image-bilinear" "Fivefold bilinear sampling" ink (scaled .bilinear),
  icon "transform-tilt" "Rational rotation about the centre" milk <|
    .transform (.translate 12 12) (.transform (.rotate (4/5) (3/5))
      (.container [tile (-8) (-6) 16 12 iris, tile (-8) (-3) 16 2 aqua])),
  icon "glyph-outlines" "Local placements of two glyphs in a transformed run" ink <|
    .transform (.translate 3 5) (.glyphRun #[
      ⟨(Path.rect 0 0 3 14).append (.rect 0 11 8 3), .id⟩,
      ⟨(Path.rect 0 0 8 3).append (.rect 0 0 3 14), .translate 10 0⟩] (.solid milk)),
  icon "mountain-lake" "Clipped skyline, setting sun and translucent water" ink <|
    .clip (.rect ⟨2,2,22,22⟩) (.container [
      .fill plate .nonzero sunset, disc 16 9 4 milk,
      shape (((Path.line ⟨0,17⟩ ⟨8,7⟩).lineTo ⟨15,15⟩).lineTo ⟨24,11⟩).close ink,
      .opacityGroup 205 (tile 0 16 24 8 aqua), tile 14 18 5 1 milk, tile 15 20 3 1 milk])]

/-- The complete raster gallery, in feature order. -/
def scenes : List Scene := geometry ++ paths ++ layers ++ effects

end Tests.Scenes.Gallery
