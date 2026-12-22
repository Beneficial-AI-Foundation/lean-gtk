import LeanGtk.View.Basic
import Tests.Kit.Suite

/-! # Builder and identity probes (Plan.md §5.2–§5.3, §4.7 V-2 and V-3) -/

namespace Tests.View.Basic

open LeanGtk

variable {μ : Type}

private def line (s : String) : ViewM μ PUnit :=
  .emit { kind := .text, props := { text := s } }

private def action (label : String) (msg : μ) : ViewM μ PUnit :=
  .emit { kind := .button, props := { label }, handlers := { onTap := some msg } }

private def stack (content : ViewM μ PUnit) (spacing : Len := 8) : View μ :=
  .emit { kind := .vstack, props := { spacing }, children := content.nodes }

private structure Counter where
  count : Nat := 0

private def counter (s : Counter) : View (Counter → Counter) :=
  stack (spacing := 12) do
    let count := s.count
    line (toString count)
    if count > 0 then line "positive"
    match count with
    | 0 => line "zero"
    | _ => line "nonzero"
    Group do
      for item in ["a", "b"] do line item
      action "+" (fun model => { model with count := model.count + 1 })

private def order : Bool := Id.run do
  let .ok root := (counter {}).checked | return false
  let some last := root.children[4]? | return false
  let some inc := last.handlers.onTap | return false
  return root.kind == .vstack && root.props.spacing == 12 &&
    root.children.map (·.props.text) == #["0","zero","a","b",""] &&
    last.props.label == "+" && (inc { count := 40 }).count == 41 &&
    (counter {count := 1}).one.children.size == 6

private def grouping : Bool := Id.run do
  let empty : View Nat := Group do pure ()
  let block : View Nat := Group do
    line "earlier"
    (Group do line "inside"; line "inside too") |>.mapNodes (fun n =>
      { n with props := { n.props with disabled := true } })
    line "later"
  return empty.one.kind == .group && empty.one.children.isEmpty &&
    block.one.kind == .group &&
    block.one.children.map (·.props.disabled) == #[false,true,true,false] &&
    (line (μ := Nat) "solo").one.kind == .text

private def identity : Bool := Id.run do
  let parent := IdPath.root.child 3
  let n : Node Nat := { kind := .textField, stateTag := some "field" }
  let k := n.keyed (0 : Nat)
  let changed := { k with props := { text := "edited" }, initialState := .int 5 }
  let id := k.identity parent 2
  return id.path.parts == [.position 3,.key (.int 0)] &&
    id == changed.identity parent 7 && id != n.identity parent 0 &&
    id != k.identity .root 2 && id != ({ k with kind := .button }).identity parent 2 &&
    id != ({ k with stateTag := none }).identity parent 2

private def limits : Bool := Id.run do
  let b := counter {}
  let .error (.limitExceeded .treeDepth 2 1) := b.checked { Limits.default with treeDepth := 1 }
    | return false
  let .error (.limitExceeded .nodes 6 5) := b.checked { Limits.default with nodes := 5 }
    | return false
  let .error (.limitExceeded .children 5 4) := b.checked { Limits.default with children := 4 }
    | return false
  let .error (.limitExceeded .paragraphBytes 2 1) :=
    (line (μ := Nat) "é").checked { Limits.default with paragraphBytes := 1 } | return false
  return true

/-- Check native Lean block syntax, handler typing, local transformation and validation. -/
def suite : Suite where
  name := "view.basic"
  run := do
    let mut n := 0
    n := n + (← expect "do statement order and expected message type" order)
    n := n + (← expect "transparent blocks and local modifiers" grouping)
    n := n + (← expect "position, key, parent, kind and state tag" identity)
    n := n + (← expect "tree, sibling, depth and paragraph limits" limits)
    return n

end Tests.View.Basic
