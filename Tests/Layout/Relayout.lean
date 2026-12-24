import LeanGtk.Layout.Fast.Boundaries
import LeanGtk.Layout.Frame
import Tests.Kit.Suite

/-! # Independent child invalidation under resize and replacement (Plan.md §4.5 L-5) -/

namespace Tests.Layout.Relayout
open LeanGtk LeanGtk.Relayout

private def fixed := Constraints.tight ⟨16,6⟩

private def raw (c : Constraints) : LayoutPlan :=
  ⟨#[fixed, c], fun _ => { size := ⟨16,6⟩ }⟩

private def rule : LayoutRule :=
  ⟨fun _ _ => {}, fun _ xs c => LayoutPlan.checked xs c (raw c),
    fun _ xs c => LayoutPlan.checked_sound xs c (raw c)⟩

private def child (dx : Len) : Child {} 2 :=
  .cold ((LayoutNode.leaf { natural := ⟨10,4⟩ }).offset ⟨dx,0⟩) {} 2

private def resize : Bool := Id.run do
  let first := run rule [child 2, child 3] fixed
  let narrow := Constraints.tight ⟨8,6⟩
  let second := run rule first.children narrow
  let again := run rule second.children fixed
  let fresh := layoutPass (.mk rule (first.children.map Child.node)) {} fixed
  let [_, right] := again.children | return false
  let changed := run rule [child 4, right] fixed
  return first.hits == #[false,false] && second.hits == #[true,false] &&
    again.hits == #[true,true] && changed.hits == #[false,true] &&
    fresh.diagnostics.length ≥ 2 && again.pass.diagnostics == fresh.diagnostics &&
    again.pass.calls == fresh.calls && again.pass.intrinsicQueries == fresh.intrinsicQueries &&
    changed.pass.diagnostics != fresh.diagnostics

/-- Mixed hits and misses with two different overflowing subtrees. -/
def suite : Suite where
  name := "layout.relayout"
  run := expect "resize, restore, then replace one child and replay sibling diagnostics" resize

end Tests.Layout.Relayout
