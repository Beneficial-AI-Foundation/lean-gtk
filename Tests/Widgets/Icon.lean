import LeanGtk.Widgets.Icon
import LeanGtk.Tree.Paint
import LeanGtk.View.Modifiers
import Tests.Kit.Suite

/-! # Lucide geometry and retained painting (Plan.md §5.5) -/

namespace Tests.Widgets.Icon

open LeanGtk

private def ink := Rgba.ofRgb 235 68 30

private def coverage : Bool := Id.run do
  if Symbol.all.size != 75 || Symbol.all.toList.eraseDups.length != 75 then return false
  for symbol in Symbol.all do
    let .stroke path style (.solid c) := symbol.draw ⟨0,0,24,24⟩ ink | return false
    if path != symbol.path || c != ink || style.width != 2 ||
        style.cap != .round || style.join != .round then return false
    let edges := Raster.Stroke.strokePath {} .id style path
    let mask := Raster.fill edges .nonzero ⟨0,0,24,24⟩
    if mask.total < 255 * 8 || mask.total > 255 * 400 then return false
  return true

private def geometry : Bool := Id.run do
  let .stroke check style _ := Symbol.check.draw ⟨5,3,21,15⟩ ink | return false
  let .container [] := Symbol.plus.draw ⟨1,1,1,1⟩ ink | return false
  let some (PathCmd.moveTo p) := Symbol.exclamationmarkTriangle.path.cmds[0]? | return false
  return style.width == 1 && p == ⟨2173/100,18⟩ &&
    check.cmds == #[.moveTo ⟨17,6⟩,.lineTo ⟨23/2,23/2⟩,.lineTo ⟨9,9⟩]

private def demo (fonts : LayoutFonts Limits.default) : Bool := Id.run do
  let v : View Nat := (LeanGtk.Icon .plus (size := 12) (label := "Add")).foreground ink
  if v.one.props.accessibilityLabel != some "Add" ||
      v.one.props.accessibilityRole != some .image then return false
  let .ok t := (build v.one).toLayout fonts | return false
  let .ok out := t.place .unbounded ⟨1,1⟩ | return false
  let .ok paint := out.root.paint | return false
  let .ok dst := Surface.new .default 14 14 | return false
  let rendered := paint.render (.ofRect dst.bounds) dst
  let mid := rendered.get 7 7
  return paint.root.frame == ⟨1,1,13,13⟩ && mid.r > 120 && mid.g < 80 &&
    rendered.get 1 1 == .transparent && rendered.get 7 0 == .transparent

/-- Rasterize the complete set, inspect exact points, and render a real icon view. -/
def suite : Suite where
  name := "widgets.icon"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse .default bytes | return ← expect "icon layout font" false
    let a ← expect "all symbols produce nonempty strokes" coverage
    let b ← expect "centred scaling and exact source coordinates" geometry
    let c ← expect "label, placement and inherited foreground" (demo (.single face))
    return a + b + c

end Tests.Widgets.Icon
