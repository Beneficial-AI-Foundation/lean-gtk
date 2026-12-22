import LeanGtk.View.Memo
import LeanGtk.View.Primitives
import LeanGtk.View.Stateful
import Tests.Kit.Suite

/-! # Cold and warm views (Plan.md §4.7 V-6) -/

namespace Tests.View.Memo

open LeanGtk

private def buttons (input : Nat × String) : View Nat := Group do
  Text input.2
  Button "choose" input.1

private def updates : Bool := Id.run do
  let first := memo buttons (1,"A")
  let hit := memo buttons (1,"A") (some first)
  let changed := memo buttons (2,"A") (some hit)
  let fresh := memo buttons (2,"B") (some changed)
  let mixed : View Nat := Group do
    Text "before"
    fresh.view
    Text "after"
  let some old := hit.nodes[1]? | return false
  let some new := changed.nodes[1]? | return false
  let .error (.limitExceeded .children 2 1) :=
    reconcileChecked { Limits.default with children := 1 } none hit.view.one | return false
  return old.handlers.onTap == some 1 && new.handlers.onTap == some 2 &&
    mixed.nodes.map (·.props.text) == #["before","B","","after"]

private def count (key : Nat) : View (LocalMsg String) :=
  stateful "memo-count" key fun n set => Button (toString n) (set (n + 1))

private def live : Bool := Id.run do
  let entry := memo count 4
  let .ok tree := LocalState.render .default none entry.view | return false
  let some child := tree.locate [0] | return false
  let some tap := child.handlers.onTap | return false
  let .ok (edited, none) := LocalState.dispatch tree tap | return false
  let hit := memo count 4 (some entry)
  let .ok next := LocalState.render .default (some edited) hit.view | return false
  let some shown := next.locate [0] | return false
  return shown.props.label == "5" && LocalState.read Nat next == some 5

/-- A cache stores declarative nodes, never a stale retained snapshot. -/
def suite : Suite where
  name := "view.memo"
  run := do
    let a ← expect "complete key, handlers, siblings and changed limits" updates
    let b ← expect "cache hit reuses new local state" live
    return a + b

end Tests.View.Memo
