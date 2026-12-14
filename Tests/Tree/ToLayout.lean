import LeanGtk.Tree.ToLayout
import LeanGtk.View.Builder
import LeanGtk.View.Modifiers
import LeanGtk.View.Primitives
import LeanGtk.View.Environment
import Tests.Kit.Suite

/-! # Retained identity through measurement and placement (Plan.md §4.5, §4.7) -/

namespace Tests.Tree.ToLayout

open LeanGtk

private abbrev Fonts := LayoutFonts Limits.default

private def sample : View Nat :=
  (HStack (spacing := 6) do
    Text "AA" |>.environment .textScale 2 |>.id "larger"
    Text "AA" |>.id "normal")
    |>.environment .layoutDirection .rtl |>.font .headline |>.disabled
    |>.foreground (.ofRgb 1 2 3) |>.clipped |>.id "row"

private def placed (fonts : Fonts) : Bool := Id.run do
  let tree := build sample.one
  let .ok t := tree.toLayout fonts | return false
  let .ok out := t.place .unbounded ⟨10,12⟩ (some ⟨0,0,100,110⟩) | return false
  let some a := out.root.locate [0] | return false
  let some b := out.root.locate [1] | return false
  let some p := a.paragraph | return false
  let some q := b.paragraph | return false
  let .ok scale := a.env.read .textScale | return false
  return out.root.matchesTree tree && out.pass.calls == 3 && a.id != b.id &&
    a.id.path == tree.id.path.child 0 (some (Storable.encode "larger")) &&
    a.origin.x > b.origin.x && b.origin.x == 10 && p.run.fontSize == 40 &&
    q.run.fontSize == 20 && scale == 2 && a.style.disabled && b.style.disabled &&
    a.style.foreground == some (.ofRgb 1 2 3) && out.root.box.clip &&
    a.clip == some (out.root.frame ∩ ⟨0,0,100,110⟩) && q.style.alignment == .trailing

private def controls (fonts : Fonts) : Bool := Id.run do
  let view : View Nat := (VStack (spacing := 4) do
    Button "OK" 3 |>.background (.ofRgb 0 0 0)
    TextField "Name" ⟨"Ada",String.length⟩
    View.Spacer ⟨1,3⟩)
    |>.padding 8 |>.frame (width := some 180) |>.id "outer"
  let tree := build view.one
  let .ok t := tree.toLayout fonts | return false
  let .ok out := t.place .unbounded | return false
  let some button := out.root.locate [0,0,0] | return false
  let some field := out.root.locate [0,0,1] | return false
  let some p := field.paragraph | return false
  return out.pass.calls == 6 && out.root.box.w == 180 && out.root.matchesTree tree &&
    button.source.handlers.onTap == some 3 && decide (Target.Meets button.box.size) &&
    button.textOrigin.x == button.origin.x + 8 && button.frame.y1 < field.origin.y &&
    String.join (p.run.clusters.map ShapedCluster.text) == "Ada" &&
    field.source.handlers.onChange.map (· "four") == some 4

private def layers (fonts : Fonts) : Bool := Id.run do
  let img := Image.ofFn 16 12 (fun _ _ => .ofRgb 1 2 3)
  let view : View Nat := ScrollView do
    View.Grid do
      ZStack do
        View.Image img
        View.Spacer
      (Text "123" |>.monospacedDigits)
        |>.backgroundView (View.Image img) |>.overlay (Text "x" |>.hidden)
  let tree := build view.one
  let .ok t := tree.toLayout fonts | return false
  let .ok out := t.place .unbounded | return false
  let some image := out.root.locate [0,0,0] | return false
  let some hidden := out.root.locate [0,1,1] | return false
  let some label := out.root.locate [0,1,0,1] | return false
  return image.box.size == ⟨16,12⟩ && out.root.box.clip && out.root.matchesTree tree &&
    hidden.style.hidden && hidden.clip.isSome && label.style.monospacedDigits &&
    label.paragraph.isSome

private def invalid (fonts : Fonts) : Bool := Id.run do
  let .ok grid := Grid.checked #[.auto] #[.auto] #[] | return false
  let view : View Nat := View.Grid (grid := some grid) do Text "bad cell"
  let malformed : Node Nat := { kind := .overlay }
  return !((build view.one).toLayout fonts).isOk &&
    !((build malformed).toLayout fonts).isOk

/-- Exercise all current view primitives and the ordered layout handoff. -/
def suite : Suite where
  name := "tree.toLayout"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse .default bytes | return ← expect "layout font" false
    let fonts := LayoutFonts.single face
    let mut fails := 0
    fails := fails + (← expect "typed environment, RTL, clip and outer identities" (placed fonts))
    fails := fails + (← expect "control text, handlers and target geometry" (controls fonts))
    fails := fails + (← expect "image, spacer, grid, layers and scroll clip" (layers fonts))
    fails := fails + (← expect "malformed child counts" (invalid fonts))
    return fails

end Tests.Tree.ToLayout
