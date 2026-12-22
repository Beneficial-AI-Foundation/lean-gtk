import LeanGtk.Dev.Stateful
import LeanGtk.Tree.Keyed
import LeanGtk.View.Builder
import LeanGtk.View.Modifiers
import LeanGtk.View.Primitives
import Tests.Kit.Suite

/-! # Live local edits across rendering and keyed moves (Plan.md §4.7 V-2, §5.3) -/

namespace Tests.View.Stateful

open LeanGtk

private abbrev Msg := LocalMsg String

private def counter (initial : Nat) : View Msg :=
  stateful% (initial) fun n setCount =>
    Button (toString n) (setCount (n + 1))

private def replacement : View Msg :=
  stateful% (99 : Nat) fun n setCount => Button (toString n) (setCount 0)

private def rows (keys : List String) : View Msg :=
  VStack do
    for key in keys do (counter 3).id key
    (Button "save" "submit").withLocalState

private def rerender : Bool := Id.run do
  let .ok tree := LocalState.render .default none (counter 10) | return false
  let some button := tree.locate [0] | return false
  let some tap := button.handlers.onTap | return false
  let .ok (changed, none) := LocalState.dispatch tree tap | return false
  let .ok next := LocalState.render .default (some changed) (counter 50) | return false
  let some fresh := next.locate [0] | return false
  let .ok other := LocalState.render .default (some next) replacement | return false
  return tree.id.stateTag.isSome && tree.id == next.id && other.id != tree.id &&
    button.props.label == "10" && fresh.props.label == "11" &&
    LocalState.read Nat next == some 11 && LocalState.read Nat other == some 99 &&
    !(LocalState.dispatch other tap).isOk &&
    !(LocalState.dispatch tree (.set tree.id (.string "wrong type"))).isOk

private def reorder : Bool := Id.run do
  let .ok tree := LocalState.render .default none (rows ["a","b"]) Keyed.resolve | return false
  let some button := tree.locate [0,0] | return false
  let some tap := button.handlers.onTap | return false
  let .ok moved := LocalState.render .default (some tree) (rows ["b","a"]) Keyed.resolve
    | return false
  let .ok (updated, none) := LocalState.dispatch moved tap | return false
  let .ok fresh := LocalState.render .default (some updated) (rows ["b","a"]) Keyed.resolve
    | return false
  let some a := fresh.locate [1,0] | return false
  let some b := fresh.locate [0,0] | return false
  let some app := fresh.locate [2] | return false
  let some submit := app.handlers.onTap | return false
  let .ok (_, some "submit") := LocalState.dispatch fresh submit | return false
  let .ok removed := LocalState.render .default (some fresh) (rows ["b"]) Keyed.resolve
    | return false
  return a.props.label == "4" && b.props.label == "3" &&
    !(LocalState.dispatch removed tap).isOk

private def limits : Bool := Id.run do
  let v : View Msg := stateful% (true) fun flag _ => Group do
    if flag then counter 1
    counter 2
  let .error (.limitExceeded .treeDepth 3 2) :=
    LocalState.render { Limits.default with treeDepth := 2 } none v | return false
  let .error (.limitExceeded .nodes 5 4) :=
    LocalState.render { Limits.default with nodes := 4 } none v | return false
  let .error (.limitExceeded .children 2 1) :=
    LocalState.render { Limits.default with children := 1 } none v | return false
  return true

/-- Verify stable tags, nested expansion budgets and actions captured before keyed reorders. -/
def suite : Suite where
  name := "view.stateful"
  run := do
    let a ← expect "typed write, stale handler rejection and re-render" rerender
    let b ← expect "setter follows the moved owner and rejects a removed owner" reorder
    let c ← expect "nested dynamic views respect depth, count and fan-out" limits
    return a + b + c

end Tests.View.Stateful
