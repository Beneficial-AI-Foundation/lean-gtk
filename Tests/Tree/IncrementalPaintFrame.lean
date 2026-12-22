import LeanGtk.Tree.Fast.PaintFrame
import Tests.Kit.Suite

/-! # Branch reuse and full frame comparisons (Plan.md §4.12 P-1/P-3, §8.4) -/

namespace Tests.Tree.IncrementalPaintFrame
open LeanGtk LeanGtk.IncrementalPaint

private def box : IRect := ⟨0,0,4,4⟩
private def leaf (i : Nat) (c : Rgba) : PaintNode :=
  ⟨⟨IdPath.root.child i, .image, none⟩, box, false, box,
    [.image (Image.ofFn 4 4 fun _ _ => c) .nearest], 255, #[]⟩

private def a := leaf 0 (.ofRgb 220 0 0)
private def b := leaf 1 (.ofRgb 0 220 0)
private def c := leaf 1 (.ofRgb 0 0 220)

private def group (cs : Array PaintNode) (alpha : UInt8 := 255) : PaintNode :=
  ⟨⟨.root, .group, none⟩, box, true, box, [], alpha, cs⟩

private def scene (cs : Array PaintNode) (alpha : UInt8 := 255) : PaintedTree :=
  ⟨group #[group cs alpha, { a with opacity := 64 }], none⟩

private def reuse : Bool := Id.run do
  let cold := refresh none (scene #[a,b])
  let warm := refresh (some cold) (scene #[a,b])
  if cold.val.hit || !warm.val.hit then return false
  let edited := refresh (some warm) (scene #[a,c])
  let some parent := edited.val.children[0]? | return false
  let some sibling := edited.val.children[1]? | return false
  if edited.val.hit || parent.hit || !sibling.hit ||
      parent.children.map Branch.hit != #[true,false] then return false
  let faded := refresh (some edited) (scene #[a,c] 100)
  let some fadedParent := faded.val.children[0]? | return false
  return !faded.val.hit && !fadedParent.hit && fadedParent.children.all Branch.hit

private def edits : Bool := Id.run do
  let .ok s := Surface.new .default 4 4 | return false
  let clip : IRegion := ⟨[⟨0,0,3,2⟩, ⟨1,2,4,4⟩]⟩
  let mut old : Option Snapshot := none
  let mut dst := s
  for t in [scene #[a,b] 100, scene #[b,a] 100, scene #[b] 100,
      scene #[c,a,b] 120, {scene #[c,a,b] 120 with ancestor := some ⟨1,1,3,3⟩},
      ⟨group #[], none⟩, ⟨b, none⟩] do
    let (out, next) := IncrementalPaint.render old t clip dst
    if out.bytes != (t.render clip dst).bytes || next.val.hit ||
        next.val.children.size != t.root.children.size then return false
    if !(refresh (some next) t).val.hit then return false
    old := some next
    dst := out
  return true

/-- Compare reference bytes across edits and inspect which groups were rebuilt. -/
def suite : Suite where
  name := "tree.incrementalPaintFrame"
  run := do
    let n ← expect "unchanged branches hit across leaf and group edits" reuse
    return n + (← expect "order, removal, insertion, inherited clip and root replacement" edits)

end Tests.Tree.IncrementalPaintFrame
