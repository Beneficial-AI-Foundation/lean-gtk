import LeanGtk.Tree.Fast.Cull
import Tests.Kit.Suite

/-! # Occlusion hits and conservative fallback (Plan.md §4.3 R-5, §8.4 P-1) -/

namespace Tests.Graphics.Occlusion
open LeanGtk

private def view : IRect := ⟨0,0,8,6⟩
private def red := Rgba.ofRgb 255 0 0
private def blue := Rgba.ofRgb 0 0 255
private def glass := Rgba.ofStraight ⟨20,210,50,130⟩
private def block (c : Rgba) : DisplayList :=
  .roundedRect ⟨0,0,8,6⟩ 0 (.solid c)

private def node (own : List DisplayList) (children : Array PaintNode := #[]) : PaintNode :=
  ⟨default,view,true,view,own,255,children⟩

private def siblings : Bool := Id.run do
  let t : PaintedTree :=
    ⟨node [] #[node [block red],node [block blue],node [block glass]],none⟩
  let clip := GRegion.ofRect view
  let cut := LeanGtk.Occlusion.choose t clip
  let [.clip _ (.container [_,_])] := cut.root.own | return false
  let fresh := LeanGtk.Occlusion.renderFresh t clip 8 6 glass
  return cut.root.children.isEmpty && fresh.bytes == (Spans.renderFresh t clip 8 6 glass).bytes &&
    fresh.get 2 3 == over₈ glass blue

private def cropped : Bool := Id.run do
  let cover : DisplayList := .roundedRect ⟨1,1,5,4⟩ 0 (.solid blue)
  let t : PaintedTree := ⟨node [block red,cover],none⟩
  let rect : IRect := ⟨1,1,5,4⟩
  let clip := GRegion.ofRect rect
  let canvas := Image.ofFn 8 6 (fun _ _ => glass)
  let out := LeanGtk.Occlusion.renderPremul t clip canvas (Image.ofFn_premul _ _ _)
  let some (.clip _ (.container [_])) := LeanGtk.Occlusion.select? t.displayList rect |
    return false
  return (LeanGtk.Occlusion.select? t.displayList view).isNone &&
    out.bytes == (Spans.renderPremul t clip canvas (Image.ofFn_premul _ _ _)).bytes &&
    out.get 1 1 == blue && out.get 5 1 == glass

private def fallback : Bool :=
  let cases : List DisplayList := [block glass,
    .clip (.rect ⟨0,0,7,6⟩) (block blue),
    .roundedRect ⟨0,0,8,6⟩ 1 (.solid red),
    .roundedRect ⟨0.5,0,8,6⟩ 0 (.solid red),
    .opacityGroup 200 (block blue), .transform Aff.id (block red)]
  cases.all fun d =>
    (LeanGtk.Occlusion.select? (.container [block red,d]) view).isNone

/-- Verify actual prefix removal, suffix preservation, clipped hits and misses. -/
def suite : Suite where
  name := "graphics.occlusion"
  run := do
    let a ← expect "covered sibling discarded before translucent foreground" siblings
    let b ← expect "full coverage of damage alone permits culling" cropped
    let c ← expect "partial, transformed and antialiased covers retain earlier paint" fallback
    return a+b+c

end Tests.Graphics.Occlusion
