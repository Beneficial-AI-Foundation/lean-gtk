import LeanGtk.A11y.Fast.Diff
import Tests.Kit.Suite

/-! # Reusing current accessible descriptions (Plan.md §4.9 X-1, §8.4 P-3) -/

namespace Tests.A11y.IncrementalA11y
open LeanGtk LeanGtk.A11y LeanGtk.A11y.Diff

private abbrev Layout := LaidOut Nat .default

private def placed (node : Node Nat) (children : Array Layout := #[]) : Layout where
  source := build node
  env := {}
  style := {}
  box := {size := ⟨16,8⟩}
  origin := ⟨0,0⟩
  clip := none
  paragraph := none
  textOrigin := ⟨0,0⟩
  children := children

private def button (name : String) : Layout :=
  placed {
    kind := .button, key := some (.string name), props.label := name,
    handlers.onTap := some 1}

private def group (children : Array Layout) : Layout := placed (.group #[]) children

private def focusChange : Bool := Id.run do
  let a := button "a"
  let b := button "b"
  let root := group #[a,b,a]
  let old := snapshot root (some b.id) {}
  let next := refocus old (some a.id)
  let idle := between next.tree (refocus next (some a.id)).tree
  return next.tree.entries.map Entry.focused == [false,true,false,true] &&
    next.tree == derive root (some a.id) && (refocus next none).tree == derive root &&
    idle.erase == 0 && idle.insert.isEmpty

private def invalidate : Bool := Id.run do
  let a := button "a"
  let b := button "b"
  let changed := {a with origin := ⟨4,8⟩, style.disabled := true}
  let old := derive (group #[a,b])
  let cached := snapshot b none {}
  let live := group #[changed,b]
  let next := assemble live none {} [⟨changed,snapshot changed none {}⟩, ⟨b,cached⟩] (by rfl)
  let patch := between old next.tree
  let [row] := patch.insert | return false
  let protectedTree := derive live none {secure := fun _ => true}
  let policyPatch := between next.tree protectedTree
  return patch.keep == 1 && patch.erase == 1 && row.disabled && row.actions.isEmpty &&
    row.bounds == changed.frame && patch.apply old == derive live &&
    policyPatch.keep == 2 && policyPatch.erase == 1 && policyPatch.apply next.tree == protectedTree

private def topology : Bool := Id.run do
  let a := button "a"
  let b := button "b"
  let old := derive (group #[a,b])
  let moved := derive (group #[b,a])
  let removed := derive (group #[b])
  let edit := between old moved
  return edit.keep == 0 && edit.apply old == moved &&
    (between moved removed).apply moved == removed &&
    (between removed old).apply removed == old

/-- Focus, policy revocation, inherited state, geometry and structural changes. -/
def suite : Suite where
  name := "a11y.incremental"
  run := do
    let a ← expect "duplicate IDs, focus clearing and repeated focus" focusChange
    let b ← expect "replace changed geometry and revoke actions under a new policy" invalidate
    let c ← expect "sibling reorder, removal and insertion" topology
    return a+b+c

end Tests.A11y.IncrementalA11y
