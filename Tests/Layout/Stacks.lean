import LeanGtk.Layout.Stack
import Tests.Kit.Prop
import Tests.Kit.Suite

/-! # Measured stack placements (Plan.md §4.5 L-3, L-4) -/

namespace Tests.Layout.Stacks

open LeanGtk Tests.Kit

private def fixed (w h : Len) (baseline : Option Len := none) : LayoutNode :=
  .leaf {minimum := ⟨w,h⟩,natural := ⟨w,h⟩} baseline

private def frames (node : LayoutNode) (c : Constraints) (rtl : Bool := false) : Array Rect :=
  (layout node {rtl} c).children.map Placed.frame

private def baseline : Bool :=
  let row := LayoutNode.hstack [fixed 2 5 (some 4),fixed 3 6 (some 1)] 1 .baseline
  let b := layout row {} .unbounded
  b.baseline == some 4 && b.size == ⟨6,9⟩ && !b.overflow &&
    b.children.map Placed.frame == #[⟨0,0,2,5⟩,⟨3,3,6,9⟩] &&
    frames row .unbounded true == #[⟨4,0,6,5⟩,⟨0,3,3,9⟩]

private def pressure : Bool :=
  let n := LayoutNode.leaf {minimum := ⟨1,2⟩,natural := ⟨5,2⟩}
  let row := LayoutNode.hstack [n,n.layoutPriority 7] 1
  let pass := layoutPass row {} (.loose ⟨2,4⟩)
  frames row (.loose ⟨6,4⟩) == #[⟨0,0,1,2⟩,⟨2,0,6,2⟩] &&
    pass.box.overflow && pass.diagnostics.length == 1 && pass.calls == 3 &&
    pass.box.children.map Placed.frame == #[⟨0,0,1,2⟩,⟨2,0,3,2⟩]

private def column : Bool :=
  let col := LayoutNode.vstack [fixed 2 3, LayoutNode.spacer ⟨0,0⟩, (fixed 1 2).flex 2] 1 .leading
  let c := Constraints.tight ⟨5,13⟩
  frames col c == #[⟨0,0,2,3⟩,⟨0,4,0,6⟩,⟨0,7,1,13⟩] &&
    frames col c true == #[⟨3,0,5,3⟩,⟨5,4,5,6⟩,⟨4,7,5,13⟩]

private def fills (v : Nat × Nat × Nat) : Bool := Id.run do
  let (a,b,free) := v
  let w : Len := ⟨a+b+free+2⟩
  let row := LayoutNode.hstack [(fixed ⟨a⟩ 1).flex 2, (fixed ⟨b⟩ 1).flex 3] ⟨2⟩
  let c := Constraints.loose ⟨w,10⟩
  let ltr := layout row {} c
  let rtl := layout row {rtl := true} c
  let some x := ltr.children[0]? | return false
  let some y := ltr.children[1]? | return false
  let some u := rtl.children[0]? | return false
  let some v := rtl.children[1]? | return false
  return ltr.w == w && rtl.w == w && x.box.w.units.toNat == a + free*2/5 &&
    x.frame.x1 + ⟨2⟩ == y.frame.x0 && y.frame.x1 == w &&
    u.frame.x1 == w && v.frame.x1 + ⟨2⟩ == u.frame.x0 && v.frame.x0 == 0 &&
    !ltr.overflow && !rtl.overflow

/-- Source order, baseline, pressure, overflow, intentional depth overlap and RTL. -/
def suite : Suite where
  name := "layout.stacks"
  run := do
    let mut fails := 0
    fails := fails + (← expect "common baseline with separate ascent and descent maxima" baseline)
    fails := fails + (← expect "higher priority, minima and one diagnostic" pressure)
    fails := fails + (← expect "column with spacer and leading alignment" column)
    let depth := LayoutNode.zstack [fixed 6 4,fixed 2 2]
    fails := fails + (← expect "depth children intentionally overlap in paint order"
      (frames depth .unbounded == #[⟨0,0,6,4⟩,⟨2,1,4,3⟩]))
    let empty := layout (.hstack [] 7) {} .unbounded
    fails := fails + (← expect "empty row has no trailing gap"
      (empty.size == ⟨0,0⟩ && empty.children.isEmpty))
    fails := fails + (← checkWith "actual weighted subpixel allocation reaches both edges"
      (do return (← Gen.natRange 0 128, ← Gen.natRange 0 128, ← Gen.natRange 0 1024))
      (fun _ => []) fills 1024)
    return fails

end Tests.Layout.Stacks
