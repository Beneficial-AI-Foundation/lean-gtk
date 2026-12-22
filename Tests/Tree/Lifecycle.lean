import LeanGtk.Tree.Lifecycle
import LeanGtk.Tree.Keyed
import Tests.Kit.Prop
import Tests.Kit.Suite

/-! # Committed lifecycle transitions and queued results (Plan.md §4.7 V-2) -/

namespace Tests.Tree.Lifecycle

open LeanGtk LeanGtk.Lifecycle Tests.Kit

private def row (i msg : Nat) : Node Nat :=
  ({kind := .button, handlers := {onAppear := some msg, onDisappear := some (msg+100)}} :
    Node Nat).keyed i

private def window (old : Option (Retained Nat)) (rows : Array (Node Nat)) :=
  (LeanGtk.Keyed.run old (.group rows)).tree

private def messages (es : List (LeanGtk.Lifecycle.Event Nat)) : List Nat :=
  es.filterMap (·.message)

private def batches : Bool := Id.run do
  let a := window none #[row 1 1,row 2 2,row 3 3]
  let (s,incoming) := step empty (some a)
  let b := window (some a) #[row 3 30,row 1 10,row 4 40]
  let (t,changed) := step s (some b)
  let (u,same) := step t (some b)
  let (closed,leaving) := step u none
  let (_,again) := step closed none
  return incoming.map (·.change) == [.appear,.appear,.appear,.appear] &&
    messages incoming == [1,2,3] && messages changed == [102,40] &&
    changed.map (·.change) == [.disappear,.appear] && same.isEmpty &&
    messages leaving == [130,110,140] && leaving.length == 4 && again.isEmpty

private def stale : Bool := Id.run do
  let a := window none #[row 1 1,row 2 2]
  let (s,_) := step empty (some a)
  let some first := a.children[0]? | return false
  let some o := owner? s first.id | return false
  let ticket : Ticket := ⟨99,o⟩
  let moved := window (some a) #[row 2 20,row 1 10]
  let (t,_) := step s (some moved)
  let removed := window (some moved) #[row 2 20]
  let (u,_) := step t (some removed)
  let (v,_) := step u (some a)
  let some fresh := owner? v first.id | return false
  return deliver t ticket 42 == some 42 && deliver u ticket 42 == none &&
    deliver v ticket 42 == none && deliver v ⟨99,fresh⟩ 42 == some 42 && fresh.birth > o.birth

private def duplicate : Bool := Id.run do
  let node := row 1 1
  let raw := build (Node.group #[node,node])
  let (_,es) := step empty (some raw)
  let resolved := window none #[node,node]
  let (_,es') := step empty (some resolved)
  return es.length == 2 && es'.length == 3 && messages es' == [1,1]

/-- Exercise callback ordering, movement, revocation, re-entry and closing twice. -/
def suite : Suite where
  name := "tree.lifecycle"
  run := do
    let mut failures := 0
    failures := failures + (← expect "departures precede arrivals, latest handlers on exit" batches)
    failures := failures + (← expect "stale task after removing and reviving a key" stale)
    failures := failures + (← expect "one lifetime per resolved identity" duplicate)
    return failures

end Tests.Tree.Lifecycle
