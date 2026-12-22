import LeanGtk.Tree.Fast.Reconcile
import LeanGtk.View.Basic
import Tests.Kit.Suite

/-! # Clean and dirty keyed memo hits (Plan.md §4.7 V-6, §8.4 P-3) -/

namespace Tests.Tree.IncrementalReconcile
open LeanGtk LeanGtk.IncrementalReconcile

private def field (n : Nat) (key : String) : Node Nat :=
  Node.keyed {
    kind := .textField
    initialState := .int n
    handlers := {onChange := some (fun s => s.length + n)}} key

private def make (n : Nat) : Result (Node Nat) :=
  let roots := match n with
    | 0 => #[field 0 "a",field 1 "b"]
    | 1 => #[field 1 "b",field 2 "a"]
    | _ => #[field n "a",field n "a"]
  (ViewM.emit (Node.group roots)).checked {Limits.default with nodes := if n == 3 then 1 else 3}

private def updates : Bool := Id.run do
  let .ok start := step keyed make 0 (.cold none) | return false
  let edited := {start.tree with
    children := start.tree.children.modify 0 fun t => {t with state := .string "live"}}
  let .ok dirty := step keyed make 0 (.dirty start (some edited)) | return false
  let .ok hit := step keyed make 0 (.clean dirty) | return false
  let some a := hit.tree.locate [0] | return false
  unless a.state == .string "live" do return false
  let .ok moved := step keyed make 1 (.clean hit) | return false
  let some b := moved.tree.locate [1] | return false
  let some change := b.handlers.onChange | return false
  unless b.state == .string "live" && change "abc" == 5 do return false
  let .ok dropped := step keyed make 1 (.dirty moved none) | return false
  return dropped.tree.children.map Retained.state == #[.int 1,.int 2]

private def duplicate : Bool := Id.run do
  let .ok first := step keyed make 2 (.cold none) | return false
  let .ok hit := step keyed make 2 (.clean first) | return false
  let .error (.limitExceeded .nodes _ _) := step keyed make 3 (.clean hit) | return false
  return (Keyed.collect hit.tree #[]).size == 1

/-- Live edits, resets, handler changes, key reordering, duplicate keys and budgets. -/
def suite : Suite where
  name := "tree.incrementalReconcile"
  run := do
    let n ← expect "dirty edits and clean memo hits" updates
    return n + (← expect "duplicate fallback and changed-key rejection" duplicate)

end Tests.Tree.IncrementalReconcile
