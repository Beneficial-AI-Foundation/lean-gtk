import LeanGtk.Layout.Frame
import Tests.Kit.Suite

/-! # Frame and inset regressions (Plan.md §4.5 L-1, L-2, L-7, L-11) -/

namespace Tests.Layout.Frame

open LeanGtk

private def label : LayoutNode := .leaf { minimum := ⟨2,1⟩, natural := ⟨8,4⟩ } (some 3)

private def padding : Bool := Id.run do
  let padded := label.insets { top := 1, leading := 3, trailing := -2 }
    { trailing := 1, bottom := 2 } { trailing := 1 }
  let b := layout padded {} .unbounded
  let rtl := layout padded { rtl := true } .unbounded
  let tiny := layout (label.padding 5) {} (.tight ⟨3,4⟩)
  let some p := b.children[0]? | return false
  let some q := rtl.children[0]? | return false
  let some r := tiny.children[0]? | return false
  return (padded.intrinsic {}).minimum == ⟨7,4⟩ &&
    b.size == ⟨13,7⟩ && b.baseline == some 4 && p.origin == ⟨3,1⟩ &&
    rtl.size == b.size && q.origin == ⟨2,1⟩ && !tiny.overflow && r.box.size == ⟨0,0⟩

private def bounds : Bool := Id.run do
  let node := label.frame (width := some 16) (minHeight := 7)
    (alignment := ⟨.trailing,.bottom⟩)
  let b := layout node {} .unbounded
  let small := layout node {} (.loose ⟨5,3⟩)
  let fill := label.frame (maxWidth := .infinity) (maxHeight := .finite 2)
  let some p := b.children[0]? | return false
  return b.size == ⟨16,7⟩ && p.origin == ⟨8,3⟩ && b.baseline == some 6 &&
    small.size == ⟨5,3⟩ && !small.overflow &&
    (layout fill {} .unbounded).size == ⟨8,2⟩ &&
    (layout fill {} (.loose ⟨30,30⟩)).size == ⟨30,2⟩

private def ratio : Bool := Id.run do
  let node := label.aspectRatio (3/2)
  let b := layout node {} (.tight ⟨12,12⟩)
  let some p := b.children[0]? | return false
  let shifted := layoutPass (label.offset ⟨1,2⟩) { rtl := true } .unbounded
  let some q := shifted.box.children[0]? | return false
  return p.frame == ⟨0,2,12,10⟩ && b.baseline == some 5 &&
    (layout node {} (.loose ⟨30,10⟩)).size == ⟨15,10⟩ &&
    (layout (label.aspectRatio 0) {} .unbounded).size == ⟨8,8⟩ &&
    q.origin == ⟨-1,2⟩ && shifted.box.overflow && shifted.diagnostics.length == 1

/-- Check normalized insets, conflicting frame limits, fit and logical offset. -/
def suite : Suite where
  name := "layout.frame"
  run := do
    let mut fails := 0
    fails := fails + (← expect "padding, borders, safe areas, RTL and tiny bounds" padding)
    fails := fails + (← expect "frame fixed, min, max and fill" bounds)
    fails := fails + (← expect "aspect ratio, letterboxing and offset" ratio)
    return fails

end Tests.Layout.Frame
