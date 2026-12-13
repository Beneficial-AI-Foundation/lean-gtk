import LeanGtk.Layout.Overlay
import Tests.Kit.Suite

/-! # Alignment and paint order (Plan.md §4.5 L-2, L-6, L-7, §5.4) -/

namespace Tests.Layout.Overlay

open LeanGtk

private def primary : LayoutNode := .leaf { natural := ⟨10,8⟩ } (some 6)
private def badge : LayoutNode := .leaf { natural := ⟨3,4⟩ } (some 2)

private def layered : Bool := Id.run do
  let align : Alignment := ⟨.trailing,.baseline⟩
  let front := primary.overlay badge align
  let back := primary.background badge align
  let f := layoutPass front {} .unbounded
  let b := layout back { rtl := true } .unbounded
  let some p := f.box.children[1]? | return false
  let some q := b.children[0]? | return false
  let some r := b.children[1]? | return false
  return (back.intrinsic {}).natural == ⟨10,8⟩ &&
    b.baseline == some 6 && f.box.baseline == some 6 && f.calls == 3 &&
    p.frame == ⟨7,4,10,8⟩ && q.frame == ⟨0,4,3,8⟩ && r.frame == b.bounds &&
    !b.overflow && !f.box.overflow

private def guides : Bool := Id.run do
  let child := badge.alignmentGuide (fun b => b.h - 1)
  let align : Alignment := ⟨.guide (fun b => b.w - 1), .baseline⟩
  let b := layout (primary.overlay child align) {} .unbounded
  let some p := b.children[1]? | return false
  let s := BaselineSpan.ofBoxes #[p.box, .leaf .unbounded ⟨4,7⟩ (some 2)]
  return p.origin == ⟨7,3⟩ && s.above == 3 && s.below == 5 && s.height == 8

private def fit : Bool := Id.run do
  let b := layout (primary.background badge (fill := true)) {} (.loose ⟨7,6⟩)
  let oversize := layoutPass (badge.overlay primary) {} .unbounded
  let small := Box.leaf .unbounded ⟨1,1⟩
  let big := Box.leaf .unbounded ⟨⟨67⟩,1⟩
  return b.size == ⟨7,6⟩ && b.children.all (fun p => p.frame == b.bounds) &&
    oversize.box.size == ⟨3,4⟩ && oversize.box.overflow && oversize.diagnostics.length == 1 &&
    (Alignment.center.origin false big small).x.units == 1 &&
    (Alignment.center.origin true big small).x.units == 2

/-- Overlay, background, guide and mirroring checks. -/
def suite : Suite where
  name := "layout.overlay"
  run := do
    let mut fails := 0
    fails := fails + (← expect "decoration order and mirrored baseline alignment" layered)
    fails := fails + (← expect "guide override and row ascent/descent" guides)
    fails := fails + (← expect "tight fill, oversized decoration and subpixel centering" fit)
    return fails

end Tests.Layout.Overlay
