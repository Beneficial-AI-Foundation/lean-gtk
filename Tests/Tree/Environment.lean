import LeanGtk.View.Environment
import LeanGtk.Tree.Reconcile
import Tests.Kit.Suite

/-! # Environment shadowing after reconciliation (Plan.md §4.7 V-7) -/

namespace Tests.Tree.Environment

open LeanGtk

private def accent : EnvKey Nat := ⟨"Tests.accent",17⟩

private def label : Node Unit := {kind := .text}

private def nesting : Bool := Id.run do
  let inner := (Node.group #[label,label.environment accent 9]).environment accent 5
  let v := Node.group #[inner,label]
  let inherited := ({} : Env).set accent 1
  let old := build (v.environment accent 2)
  let r := reconcile (some old) (v.environment accent 3)
  let t := r.propagate inherited
  let some left := t.locate [0,0] | return false
  let some right := t.locate [0,1] | return false
  let some sibling := t.locate [1] | return false
  let .ok a := left.read accent | return false
  let .ok b := right.read accent | return false
  let .ok c := sibling.read accent | return false
  let .ok d := (label.propagate).here.read accent | return false
  let .ok e := (label.propagate inherited).here.read accent | return false
  return a == 5 && b == 9 && c == 3 && d == 17 && e == 1 && (t.locate [0,8]).isNone

private def multi : Bool := Id.run do
  let block : ViewM Unit PUnit := do
    ViewM.emit (label.keyed (1 : Nat))
    ViewM.emit label
  let v := ((block.environment accent 7).environment accent 11).environment .reduceMotion true
  let allNodes : ViewM Unit PUnit := do
    ViewM.emit label
    v
  let nodes := allNodes.nodes
  let some first := nodes[0]? | return false
  let some second := nodes[1]? | return false
  let .ok a := (first.propagate).here.read accent | return false
  return a == 17 && nodes.size == 3 && second.key == some (.int 1) &&
    (nodes.extract 1 3).all fun n =>
      let e := (n.propagate).here
      match e.read accent, e.read .reduceMotion with
      | .ok 11, .ok true => true
      | _, _ => false

private def standard : Bool := Id.run do
  let v := ((ViewM.emit label).environment .layoutDirection .rtl).environment .textScale (5/4)
  let e := (v.one.propagate).here
  let .ok a := e.toLayout | return false
  let .ok s := e.read .colorScheme | return false
  let .ok c := e.read .contrast | return false
  let .ok l := e.read .locale | return false
  return a.rtl && a.textScale == 5/4 && s == .light && c == .standard && l == "und"

private def malformed : Bool :=
  let e : Env := ⟨[(accent.name,.string "bad"),(accent.name,.int 4)]⟩
  let badScale : Env := ⟨[(EnvKey.textScale.name,.list [.int 1,.int 0])]⟩
  !(e.read accent).isOk && !badScale.toLayout.isOk

/-- Exercise defaults, inheritance, nearest overrides, typed storage and the layout bridge. -/
def suite : Suite where
  name := "tree.environment"
  run := do
    let mut n := 0
    n := n + (← expect "nearest override and sibling isolation after reconciliation" nesting)
    n := n + (← expect "multi-root view, last override and previous sibling" multi)
    n := n + (← expect "RTL, exact text scale and defaults" standard)
    n := n + (← expect "malformed nearest binding and invalid denominator" malformed)
    return n

end Tests.Tree.Environment
