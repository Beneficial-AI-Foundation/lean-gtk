import LeanGtk.Tree.Fast.Paint
import Tests.Kit.Suite

/-! # Retained paint slot invalidation (Plan.md §4.12 P-3, §8.4) -/

namespace Tests.Tree.IncrementalPaint
open LeanGtk LeanGtk.IncrementalPaint

private def red := Rgba.ofRgb 255 0 0
private def blue := Rgba.ofRgb 0 0 255
private def box : IRect := ⟨0,0,4,4⟩

private def leaf (i : Nat) (color : Rgba) : PaintNode :=
  ⟨⟨IdPath.root.child i, .image, none⟩, box, false, box,
    [.clip (.rect box) (.container [.image (Image.ofFn 4 4 fun _ _ => color) .nearest])],
    255, #[]⟩

private def root : PaintedTree :=
  ⟨⟨⟨.root, .group, none⟩, box, true, box, [], 255, #[leaf 0 red, leaf 1 blue]⟩, none⟩

private def hits (e : Entry) (t : PaintedTree) : Bool :=
  (lookup (some e) (localOf t) (childLists t)).isSome

private def invalidation : Bool := Id.run do
  let e := update none (localOf root) (childLists root)
  let n := root.root
  let small : IRect := ⟨1,1,3,3⟩
  if !hits e root || !hits e { root with ancestor := some box } then return false
  if hits e { root with ancestor := some small } then return false
  for changed in [{n with id := {n.id with stateTag := some "new"}},
      {n with frame := small}, {n with opacity := 130}, {n with own := [.container []]},
      {n with children := #[leaf 0 blue, leaf 1 blue]},
      {n with children := n.children.reverse}, {n with children := #[]}] do
    if hits e ⟨changed, none⟩ then return false
  let a := leaf 0 red
  let old := update none (localOf ⟨a, none⟩) []
  return hits old ⟨a, none⟩ && !hits old ⟨leaf 0 blue, none⟩

private def outputs : Bool := Id.run do
  let .ok s := Surface.new .default 4 4 | return false
  let clip := GRegion.ofRect box
  let e := update none (localOf root) (childLists root)
  let rev : PaintedTree := ⟨{root.root with children := root.root.children.reverse}, none⟩
  let changed := update (some e) (localOf rev) (childLists rev)
  let faded : PaintedTree := ⟨{rev.root with opacity := 128}, none⟩
  let next := changed.updateLocal (localOf faded)
  let out := render next.commands clip s
  return hits next faded && out.bytes == (render faded.displayList clip s).bytes &&
    out.get 2 2 == red.modulate 128 && (render e.commands clip s).get 2 2 == blue

/-- Test cache reuse and invalidation through the reference renderer. -/
def suite : Suite where
  name := "tree.incrementalPaint"
  run := do
    let n ← expect "identity, effective clips, opacity, image bytes and child order" invalidation
    return n + (← expect "ordered child replacement and local opacity refresh" outputs)

end Tests.Tree.IncrementalPaint
