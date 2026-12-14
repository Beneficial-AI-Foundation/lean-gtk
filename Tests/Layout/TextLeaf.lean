import LeanGtk.Layout.TextLeaf
import Tests.Kit.Suite

/-! # Text scale and height-for-width probes (Plan.md §4.5 L-8) -/

namespace Tests.Layout.TextLeaf

open LeanGtk

private abbrev Label := LeanGtk.TextLeaf Limits.default

private def sizes (t : Label) : Bool := Id.run do
  for (scale, w, h) in ([(1,60,40), (3/2,90,60), (2,120,80), (0,60,40), (-1,60,40)] :
      List (Rat × Len × Len)) do
    let e : LayoutEnv := { textScale := scale }
    let size := (t.node.intrinsic e).natural
    let b := layout t.node e (.tight size)
    if size != ⟨w,h⟩ || b.size != size || b.clip || b.overflow then return false
  return true

private def wrap (t : Label) : Bool := Id.run do
  let e : LayoutEnv := {}
  let b := layout t.node e (.loose ⟨36,100⟩)
  let p := t.paragraph e b.w
  let narrow := layout t.node e (.loose ⟨18,100⟩)
  let shortBox := layout t.node e (.tight ⟨36,1⟩)
  return (t.node.intrinsic e).minimum.w == 36 && b.size == ⟨36,80⟩ &&
    b.baseline == some p.metrics.baseline && p.lines.length == 2 &&
    !b.clip && !b.overflow && narrow.clip && narrow.overflow &&
    shortBox.clip && shortBox.overflow && shortBox.baseline == some 1

private def scaleAndMirror (t : Label) : Bool := Id.run do
  let e : LayoutEnv := { textScale := 2, rtl := true }
  let b := layout t.node e (.loose ⟨80,200⟩)
  let p := t.paragraph e b.w
  return b.size == ⟨80,160⟩ && p.lines.map TextLine.x == [8,32] &&
    p.run.fontSize == 40 && p.lines.map TextLine.start == [0,3]

private def run : IO Nat := do
  let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
  let .ok mono := Face.parse .default bytes | return ← expect "parse monospace" false
  let .ok label := LeanGtk.TextLeaf.ofString { primary := mono } 20 "aa bb"
    | return ← expect "shape label" false
  let t := { label with lineHeight := 40 }
  let mut n := 0
  n := n + (← expect "natural size at all scales" (sizes t))
  n := n + (← expect "height for width, baseline and overflow" (wrap t))
  n := n + (← expect "scale, wrap and mirror leading alignment" (scaleAndMirror t))
  return n

/-- Natural and constrained text measurements using the retained shaped run. -/
def suite : Suite := ⟨"layout.textLeaf", run⟩

end Tests.Layout.TextLeaf
