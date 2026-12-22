import LeanGtk.Layout.Mirror
import Tests.Kit.Suite

/-! # Native and structural RTL placement (Plan.md §4.5 L-7) -/

namespace Tests.Layout.Mirror

open LeanGtk

private def same (a b : Box) : Bool :=
  a.size == b.size && a.baseline == b.baseline && a.clip == b.clip &&
  a.overflow == b.overflow && a.children.size == b.children.size &&
  a.children.attach.zipIdx.all fun (p,i) =>
    match b.children[i]? with
    | none => false
    | some q => p.val.origin == q.origin && same p.val.box q.box
termination_by sizeOf a
decreasing_by
  have h := Array.sizeOf_lt_of_mem p.property
  cases a
  rcases p with ⟨⟨origin,child⟩,hc⟩
  simp at *
  omega

private def leaf (w h : Len) : LayoutNode := .leaf {natural := ⟨w,h⟩} (some h)

private def agrees (n : LayoutNode) (c : Constraints) : Bool :=
  let a := layoutPass n {} c
  let b := layoutPass (mirror n) {} c
  let d := layout n {rtl := true} c
  same b.box (mirrorFrames a.box) && same b.box d &&
    same a.box (mirrorFrames b.box) && a.calls == b.calls &&
    a.intrinsicQueries == b.intrinsicQueries

private def nested : Bool := Id.run do
  let .ok g := Grid.checked #[.auto,.fraction 1] #[.fixed 5] #[⟨0,0,1,1⟩,⟨1,0,1,1⟩] 1 0
    | return false
  let .ok grid := g.node [leaf 2 2,leaf 3 2] | return false
  let row := LayoutNode.hstack [leaf 3 2, LayoutNode.spacer ⟨0,0⟩,leaf 2 3] 1 .baseline
  let art := ((leaf 3 1).frame (some 7) (some 4)).insets {leading := 1,trailing := 2}
  let layers := (LayoutNode.zstack [art,leaf 2 2]).overlay (leaf 3 3)
  let top := layers.background ((leaf 4 3).offset ⟨2,1⟩)
  let col := LayoutNode.vstack [row,grid,top,(leaf 4 2).aspectRatio 2] 1 .leading
  return agrees col (.tight ⟨⟨1025⟩,40⟩)

private def ties : Bool := Id.run do
  let n := LayoutNode.vstack [leaf 1 1] 0 .center
  let c := Constraints.tight ⟨⟨67⟩,1⟩
  let some a := (layout n {} c).children[0]? | return false
  let some b := (layout n {rtl := true} c).children[0]? | return false
  let custom := LayoutNode.vstack [leaf 1 1] 0 (.guide fun box => box.w)
  return a.origin.x == ⟨1⟩ && b.origin.x == ⟨2⟩ && agrees n c && agrees custom c

private def physicalGuide : Bool :=
  let sub := LayoutNode.vstack [leaf 1 1,leaf 5 1] 0 .leading
  let n := LayoutNode.vstack [sub] 0 (.guide fun b =>
    (b.children[0]?.map (fun p => p.origin.x)).getD 0)
  let c := Constraints.tight ⟨8,2⟩
  let result := layout (mirror n) {} c
  same result (mirrorFrames (layout n {} c)) && !same result (layout n {rtl := true} c)

/-- Check child geometry, flags, costs and the scope of custom guide invariance. -/
def suite : Suite where
  name := "layout.mirror"
  run := do
    let mut fails := 0
    fails := fails + (← expect "native and structural reflection of nested containers" nested)
    fails := fails + (← expect "odd remainder and invariant custom guide" ties)
    fails := fails + (← expect "physical-coordinate guide distinguishes native RTL" physicalGuide)
    return fails

end Tests.Layout.Mirror
