import LeanGtk.Layout.Grid
import Tests.Kit.Prop
import Tests.Kit.Suite

/-! # Grids through the measured layout driver (Plan.md §4.5 L-3, L-12) -/

namespace Tests.Layout.Grid

open LeanGtk Tests.Kit

private def child (w h : Len) : LayoutNode := .leaf {natural := ⟨w,h⟩}

private def checkSpans : Bool := Id.run do
  let .ok g := LeanGtk.Grid.checked #[.fixed 2,.auto,.fraction 1,.fraction 2]
    #[.fixed 2,.fraction 1] #[⟨0,0,1,2⟩,⟨1,0,1,1⟩,⟨2,0,2,1⟩,⟨1,1,3,1⟩] 1 1 | return false
  let .ok n := g.node [child 1 1,child 3 1,child 4 1,child 1 1] | return false
  let c := Constraints.tight ⟨17,8⟩
  let pass := layoutPass n {} c
  let rtl := layout n {rtl := true} c
  let r := g.resolved [child 1 1,child 3 1,child 4 1,child 1 1] {} c
  return pass.calls == 5 && pass.diagnostics.isEmpty && !pass.box.overflow &&
    r.x.lengths == [128,192,192,384] && r.y.lengths == [128,320] &&
    pass.box.children.map Placed.frame ==
      #[⟨0,0,2,8⟩,⟨3,0,6,2⟩,⟨7,0,17,2⟩,⟨3,3,17,8⟩] &&
    rtl.children.map Placed.frame ==
      #[⟨15,0,17,8⟩,⟨11,0,14,2⟩,⟨0,0,10,2⟩,⟨0,3,14,8⟩]

private def invalid : Bool := Id.run do
  let mk := LeanGtk.Grid.checked #[.auto,.auto] #[.auto,.auto]
  let .ok g := mk #[⟨0,0,2,2⟩] | return false
  return !(mk #[⟨0,0,2,1⟩,⟨1,0,1,2⟩]).isOk &&
    !(mk #[⟨0,0,1,0⟩]).isOk && !(mk #[⟨1,1,2,1⟩]).isOk && !(g.node []).isOk

private def intrinsic : Bool := Id.run do
  let .ok g := LeanGtk.Grid.checked #[.auto,.fraction 2] #[.auto] #[⟨0,0,2,1⟩] 1 0 | return false
  let .ok n := g.node [child 7 2] | return false
  let b := layout n {} .unbounded
  return b.size == ⟨7,2⟩ && b.children.map Placed.frame == #[⟨0,0,7,2⟩]

private def pressure (input : Nat × Nat) : Bool := Id.run do
  let (w,gap) := input
  let .ok g := LeanGtk.Grid.checked #[.fixed 3,.auto,.fraction 1] #[.fixed 1]
    #[⟨0,0,1,1⟩,⟨1,0,1,1⟩,⟨2,0,1,1⟩] ⟨gap⟩ 0 | return false
  let .ok n := g.node [child 2 1,child 1 1,child 2 1] | return false
  let b := layout n {} (.loose ⟨⟨w⟩,1⟩)
  let some a := b.children[0]? | return false
  let some m := b.children[1]? | return false
  let some z := b.children[2]? | return false
  let d : Len := ⟨min gap (w/2)⟩
  return !b.overflow && b.w.units.toNat == w && a.frame.x0 == 0 &&
    a.frame.x1 + d == m.frame.x0 && m.frame.x1 + d == z.frame.x0 && z.frame.x1 == b.w

/-- Real row and column spans, exact track fill, input validation and pressure. -/
def suite : Suite where
  name := "layout.grid"
  run := do
    let mut fails := 0
    fails := fails + (← expect "two-axis spans, fixed/auto/fraction, RTL and child visits" checkSpans)
    fails := fails + (← expect "reject overlap, empty or invalid span and wrong arity" invalid)
    fails := fails + (← expect "unbounded spanning intrinsic size" intrinsic)
    fails := fails + (← checkWith "gaps shrink and tracks fit down to zero available units"
      (do return (← Gen.natRange 0 1024, ← Gen.natRange 0 512)) (fun _ => []) pressure 1024)
    return fails

end Tests.Layout.Grid
