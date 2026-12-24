import LeanGtk.Tree.Fast.Spans
import LeanGtk.View.Builder
import LeanGtk.View.Modifiers
import LeanGtk.View.Primitives
import Tests.Kit.Suite

/-! # Compiled span passes (Plan.md §4.3 R-1, R-6, R-7, R-9, §8.4 P-1) -/

namespace Tests.Tree.SpanRender
open LeanGtk

private def tree (commands : List DisplayList) : PaintedTree :=
  let frame : IRect := ⟨-2,-2,22,18⟩
  ⟨{id := default,frame,extent := frame,clips := true,own := commands,
    opacity := 255,children := #[]},none⟩

-- Source channels intentionally exceed alpha so a missed normalization
-- pass or a write outside the clip is observable in the raw result.
private def raw (seed : Nat) : Surface :=
  ⟨24,20,Buf.build (4*24*20) (fun i => (i*39 + seed).toUInt8),(Buf.build_spec ..).1⟩

private def blue := Rgba.ofRgb 6 52 177
private def red := Rgba.ofStraight ⟨219,33,17,117⟩
private def damage : IRegion := ⟨[⟨-1,2,13,15⟩,⟨4,-2,16,6⟩,⟨20,1,33,22⟩]⟩

private def agrees (t : PaintedTree) (s : Surface) (clip : IRegion) : Bool :=
  let a := Spans.render t clip s
  let b := t.render clip s
  a.w == b.w && a.h == b.h && a.bytes == b.bytes && (Spans.renderGrid t clip s).bytes == b.bytes

private def shapes (seed : Nat) : Bool := Id.run do
  let s := raw seed
  let full := GRegion.ofRect s.bounds
  let box : Rect := ⟨0,1,18,14⟩
  let solid := DisplayList.roundedRect box 0 (.solid blue)
  let t := tree [solid]
  if !agrees t s full || (Spans.render t full s).get 12 3 != blue then return false
  let g : Gradient := {shape := .linear ⟨0,2⟩ ⟨14,8⟩,stops := [(0,blue),(1,red)]}
  let mixed := tree [solid,
    .clip (.rect ⟨2,2,17,16⟩) (.fill (.ofRoundedRect box 4) .evenOdd (.gradient g)),
    .stroke (.ofRect box) {width := 1/2} (.solid red),
    .border box 3 2 (.solid red),.border box 4 0 (.solid blue),
    .roundedRect ⟨2,3,2,7⟩ 0 (.solid blue),
    .shadow (Mask.ofRect ⟨5,4,14,11⟩) ⟨2,-1,3,red⟩,.shadow (Mask.ofRect ⟨-4,9,3,30⟩) ⟨0,0,0,blue⟩,
    .transform (.translate 3 1) (.shadow (Mask.ofRect ⟨1,1,6,5⟩) ⟨1,1,2,red⟩),
    .glyphRun #[⟨.ofRect box,.id⟩,⟨.ofRoundedRect box 3,.translate 3 2⟩] (.solid red)]
  return agrees mixed s damage && agrees mixed s full && agrees mixed s .empty &&
    agrees (tree []) s damage && agrees (tree [.opacityGroup 127 mixed.displayList]) s damage

private def images (seed : Nat) : Bool :=
  let src := Image.ofFn 7 4 (fun x y => if x + y < 4 then red else blue)
  let d := DisplayList.image src .nearest
  let t := tree [d,.transform (.translate 4 2) d]
  agrees t (raw seed) damage

private def controls (fonts : LayoutFonts .default) : Bool := Id.run do
  let v : View Nat := VStack do
    Button "Settings" 1 |>.background blue
    Text "Spacing and glyphs" |>.foreground red
  let .ok t := (build v.one).toLayout fonts | return false
  let .ok layout := t.place .unbounded ⟨4,2⟩ | return false
  let .ok painted := layout.root.paint | return false
  let dst := Image.ofFn 200 100 fun _ _ => .transparent
  let rect := GRegion.ofRect dst.bounds
  let result := Spans.render painted rect dst
  return result.bytes != dst.bytes && result.bytes == (painted.render rect dst).bytes

/-- Exercise raw destinations, overlapping clips, shape and glyph passes,
transforms, bulk fills, opacity groups and an actual retained control. -/
def suite : Suite where
  name := "tree.spanRender"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/Inter-Regular.ttf"
    let .ok face := Face.parse .default bytes | return ← expect "span font" false
    let a ← expect "solid, translucent, glyph and gradient spans over raw bytes" (shapes bytes.size)
    let b ← expect "nearest and transformed images under partial damage" (images bytes.size)
    let c ← expect "retained controls and positioned Inter glyph masks" (controls (.single face))
    return a+b+c

end Tests.Tree.SpanRender
