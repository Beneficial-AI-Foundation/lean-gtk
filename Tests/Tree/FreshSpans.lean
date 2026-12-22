import LeanGtk.Tree.Fast.Spans
import Tests.Kit.Suite

/-! # Certified and raw span inputs (Plan.md §4.3 R-1, R-6, §8.4 P-1) -/

namespace Tests.Tree.FreshSpans
open LeanGtk

private def backdrop := Rgba.ofStraight ⟨198,89,211,91⟩
private def ink := Rgba.ofStraight ⟨12,14,150,127⟩

private def patterned (x y : Nat) : Rgba :=
  if (x+2*y)%3 == 0 then .transparent else if x < y then ink else .ofRgb 23 44 65

private def tree (ds : List DisplayList) : PaintedTree :=
  let frame : IRect := ⟨-1,-2,20,15⟩
  ⟨{id := default,frame,extent := frame,clips := true,own := ds,
    opacity := 255,children := #[]},none⟩

private def commands : List DisplayList :=
  [.roundedRect ⟨1,1,14,9⟩ 2 (.solid ink),
   .clip (.rect ⟨2,2,10,12⟩)
     (.transform ⟨3/2,0,0,3/2,1,2⟩ (.image (Image.ofFn 6 5 patterned) .nearest)),
   .border ⟨0,0,16,12⟩ 1 1 (.solid (.ofRgb 9 25 234))]

private def damage : IRegion := ⟨[⟨-1,2,13,15⟩,⟨4,-2,16,6⟩,⟨20,1,33,22⟩]⟩

private def agrees (t : PaintedTree) (clip : IRegion) (w h : Nat) (bg : Rgba) : Bool :=
  let a := Spans.renderFresh t clip w h bg
  let b := t.render clip (FastSolid.image w h bg)
  a.w == b.w && a.h == b.h && a.bytes == b.bytes

private def fresh : Bool :=
  let scene := tree commands
  let layered := tree [.opacityGroup 107 (.container commands)]
  let full := GRegion.ofRect scene.visualBounds
  let out := Spans.renderFresh scene full 24 20 backdrop
  out.get 23 19 == backdrop && out.get 0 4 != backdrop &&
    agrees scene full 24 20 backdrop && agrees scene damage 24 20 .transparent &&
    agrees layered damage 24 20 backdrop && agrees (tree []) full 24 20 ink &&
    agrees scene .empty 24 20 backdrop && agrees scene full 0 20 ink && agrees scene full 24 0 ink

private def certified : Bool :=
  let input := Image.ofFn 24 20 patterned
  let t := tree commands
  let result := Spans.renderPremul t damage input (Image.ofFn_premul _ _ _)
  result.bytes == (t.render damage input).bytes && result.bytes != input.bytes

-- An empty scene still clamps raw bytes inside the damaged region.
private def raw : Bool := Id.run do
  let some s := Surface.ofBytes? 2 1 ⟨#[99,8,40,9,255,177,23,0]⟩ | return false
  let clip := GRegion.ofRect (⟨0,0,1,1⟩ : IRect)
  let out := Spans.renderGrid (tree []) clip s
  return out.bytes == (⟨#[9,8,9,9,255,177,23,0]⟩ : ByteArray)

/-- Cover fresh, certified nonuniform and untrusted raw input separately. -/
def suite : Suite where
  name := "tree.freshSpans"
  run := do
    let a ← expect "fresh clips, transparent clears, transforms, opacity and empty dimensions" fresh
    let b ← expect "nonuniform premultiplied source under overlapping damage" certified
    let c ← expect "raw input retains normalization within damage only" raw
    return a+b+c

end Tests.Tree.FreshSpans
