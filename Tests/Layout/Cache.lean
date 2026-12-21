import LeanGtk.Layout.Fast.Cache
import LeanGtk.Layout.Frame
import Tests.Kit.Suite

/-! # Bounded proposal reuse (Plan.md §4.5 L-5, §8.4 P-3) -/

namespace Tests.Layout.Cache
open LeanGtk

private def tree : LayoutNode :=
  (LayoutNode.leaf { natural := ⟨10,4⟩ } (some 2)).offset ⟨2,0⟩

private def wide := Constraints.tight ⟨16,6⟩
private def narrow := Constraints.tight ⟨8,6⟩

private def resize : Bool := Id.run do
  let env : LayoutEnv := { rtl := true }
  let first := (LayoutCache.Bounded.empty tree env 2).access wide
  let second := first.cache.access narrow
  let again := second.cache.access wide
  let pass := again.entry.pass
  let fresh := layoutPass tree env wide
  let some child := pass.box.children[0]? | return false
  return !first.hit && !second.hit && again.hit &&
    again.cache.entries.length == 2 && second.entry.pass.box.size == ⟨8,6⟩ &&
    pass.box.size == fresh.box.size && pass.calls == 2 && pass.intrinsicQueries == 4 &&
    child.origin == ⟨-2,0⟩ && child.box.baseline == some 2 &&
    pass.box.overflow && pass.diagnostics == [⟨pass.box.bounds, child.frame⟩] &&
    pass.diagnostics == fresh.diagnostics

private def evict : Bool := Id.run do
  let first := (LayoutCache.Bounded.empty tree {} 2).access wide
  let second := first.cache.access wide.loosen
  let hit := second.cache.access wide
  let third := hit.cache.access .unbounded
  let retained := third.cache.access wide.loosen
  let dropped := retained.cache.access wide
  return !second.hit && hit.hit && !third.hit && retained.hit && !dropped.hit &&
    dropped.cache.entries.length == 2 && (dropped.cache.lookup .unbounded).isSome &&
    (dropped.cache.lookup wide.loosen).isNone

private def disabled : Bool := Id.run do
  let first := (LayoutCache.Bounded.empty tree {} 0).access narrow
  let second := first.cache.access narrow
  return !first.hit && !second.hit && second.cache.entries.isEmpty &&
    second.entry.pass.box.size == ⟨8,6⟩ && second.entry.pass.calls == 2

/-- Real layout, exact proposals, FIFO eviction and zero capacity. -/
def suite : Suite where
  name := "layout.cache"
  run := do
    let a ← expect "alternating widths preserve RTL overflow, baseline and counters" resize
    let b ← expect "hits leave FIFO order, loose and unbounded proposals distinct" evict
    let c ← expect "zero capacity runs layout without retaining passes" disabled
    return a + b + c

end Tests.Layout.Cache
