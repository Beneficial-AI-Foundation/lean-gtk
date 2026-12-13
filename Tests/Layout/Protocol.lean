import LeanGtk.Layout.Lawful
import Tests.Kit.Suite

/-! # Single-pass and user layout regressions (Plan.md §4.5 L-1, L-2, L-5, L-6, L-14) -/

namespace Tests.Layout.Protocol

open LeanGtk

private structure Broken where

private instance : LeanGtk.Layout Broken where
  layout _ _ _ :=
    { proposals := #[.tight ⟨6,2⟩]
      finish := fun _ =>
        { size := ⟨-1,0⟩, baseline := some 20, clip := true
          children := #[⟨⟨-1,0⟩, .leaf .unbounded ⟨99,99⟩⟩] } }

private structure Overlay where

private instance : LeanGtk.Layout Overlay where
  intrinsic _ xs := xs[0]?.getD {}
  layout _ xs c :=
    LayoutPlan.checked xs c
      { proposals := xs.map fun _ => c.loosen
        finish := fun bs =>
          { size := ⟨8,4⟩, children := bs.map fun b => ⟨⟨0,0⟩, b⟩ } }

private instance : LawfulLayout Overlay :=
  .ofSound fun _ _ _ => LayoutPlan.checked_sound _ _ _

private def a : LayoutNode :=
  .measured (fun e => { natural := if e.rtl then ⟨1,2⟩ else ⟨4,2⟩ })
    fun _ c => { size := ⟨c.minW,2⟩, baseline := some 1 }

private def broken : LayoutNode :=
  .ofLayout (Layout.clamped.mk Broken.mk) [a, .leaf { natural := ⟨3,2⟩ }]

private def checked : Bool := Id.run do
  let pass := layoutPass broken {} (.tight ⟨4,2⟩)
  let b := pass.box
  let some p := b.children[0]? | return false
  let some q := b.children[1]? | return false
  return pass.calls == 3 && pass.intrinsicQueries == 6 &&
    b.size == ⟨4,2⟩ && b.baseline == some 2 && b.clip && b.overflow &&
    b.children.size == 2 && p.frame == ⟨-1,0,5,2⟩ && p.box.baseline == some 1 &&
    q.frame == ⟨0,0,3,2⟩ && pass.diagnostics == [⟨b.bounds,p.frame⟩]

private def nested : Bool := Id.run do
  let t := LayoutNode.ofLayout Overlay.mk [a, broken, broken]
  let ds := layoutPass t { rtl := true } .unbounded
  return (t.intrinsic {}).natural == ⟨4,2⟩ &&
    (t.intrinsic { rtl := true }).natural == ⟨1,2⟩ &&
    t.count == 8 && ds.calls == 8 && ds.intrinsicQueries == 16 &&
    ds.diagnostics.length == 4 && !ds.box.overflow

private def cached : Bool := Id.run do
  let first := layoutCached broken {} (.tight ⟨7,3⟩) none
  let hit := layoutCached broken {} first.constraints (some first)
  let miss := layoutCached broken {} (.tight ⟨4,2⟩) (some hit)
  return hit.pass.box.size == ⟨7,3⟩ && miss.pass.box.size == ⟨4,2⟩ &&
    hit.pass.diagnostics != miss.pass.diagnostics && miss.pass.calls == 3

/-- User policies with and without proof instances, including nested failures. -/
def suite : Suite where
  name := "layout.protocol"
  run := do
    let mut fails := 0
    fails := fails + (← expect "repair invented and missing children, clip and flag" checked)
    fails := fails + (← expect "retain descendant overflows and count every input node" nested)
    fails := fails + (← expect "cache hit and resize" cached)
    return fails

end Tests.Layout.Protocol
