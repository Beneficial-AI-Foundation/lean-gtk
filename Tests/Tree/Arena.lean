import LeanGtk.Tree.Fast.Arena
import Tests.Kit.Suite

/-! # Compiled retained arena checks (Plan.md §4.7 V-1, V-2, §4.12 P-2, P-5, §8.4) -/

namespace Tests.Tree.Arena
open LeanGtk LeanGtk.TreeArena

private def field (key : String) (n : Nat) : Node Nat :=
  Node.keyed {
    kind := .textField, initialState := .int n,
    handlers := { onChange := some (fun text => n+text.length) }} key

private def nested : Bool := Id.run do
  let tree := build (Node.group #[field "a" 2,Node.group #[field "b" 3,field "c" 4]])
  let a := replace empty (some tree)
  let some root := handleAt a [] | return false
  let some r := resolve a root | return false
  let some child := handleAt a [1,0] | return false
  let some c := resolve a child | return false
  let some change := c.handlers.onChange | return false
  let some back := TreeArena.abs a | return false
  let paths := [[],[0],[1],[1,0],[1,1],[0,0],[2],[1,2]]
  return a.rows.size == 5 && root.slot == 4 && r.children == #[0,3] &&
    change "abc" == 6 && (resolve a ⟨a.generation,5⟩).isNone &&
    paths.all fun path => stateAt a path == tree.stateAt path &&
      back.stateAt path == tree.stateAt path &&
      (handleAt a path).isSome == (tree.locate path).isSome

private def reuse : Bool := Id.run do
  let first := replace empty (some (build (field "a" 1)))
  let some old := handleAt first [] | return false
  let cleared := replace first none
  let second := replace cleared (some (build (field "b" 2)))
  let some fresh := handleAt second [] | return false
  let third := replace second (some (build (field "a" 3)))
  let some again := handleAt third [] | return false
  return old.slot == fresh.slot && fresh.slot == again.slot &&
    (handleAt cleared []).isNone && (resolve cleared old).isNone &&
    (resolve second old).isNone && (resolve third old).isNone && (resolve third fresh).isNone &&
    ((resolve third again).map Row.state == some (.int 3))

private def moved : Bool := Id.run do
  let tree := build (Node.group #[field "a" 1,field "b" 2])
  let a := replace empty (some {tree with
    children := tree.children.modify 0 fun t => {t with state := .string "live"}})
  let some before := handleAt a [0] | return false
  let .ok u := checked .default a (Node.group #[field "b" 3,field "a" 4]) | return false
  let some h := handleAt u.arena [1] | return false
  let some current := resolve u.arena h | return false
  let some change := current.handlers.onChange | return false
  let dup := Node.group #[field "b" 5,field "b" 6]
  let .ok d := checked .default u.arena dup | return false
  let .error (.limitExceeded .nodes _ _) :=
    checked {Limits.default with nodes := 1} u.arena dup | return false
  return current.state == .string "live" && change "abc" == 7 &&
    (resolve u.arena before).isNone && (resolve d.arena h).isNone &&
    u.warnings.isEmpty && d.warnings.size == 1

private def wide (n : Nat) : Bool :=
  let tree := build (Node.group (Array.ofFn fun i : Fin n =>
    ({kind := .textField, initialState := .int i.val} : Node Nat)))
  let a := replace empty (some tree)
  a.rows.size == n+1 && Fold.range 0 (n+1) true fun ok i =>
    ok && stateAt a [i] == tree.stateAt [i]

/-- Compare direct reads and reconstruction with live declarations and local edits. -/
def suite : Suite where
  name := "tree.arena"
  run := do
    let a ← expect "nested rows, callbacks, and missing paths" nested
    let b ← expect "reuse across clear and repeated identity" reuse
    let c ← expect "checked moves, edits, duplicate keys, and limits" moved
    let d ← expect "empty and wide sibling blocks" (wide 0 && wide 4096)
    return a+b+c+d

end Tests.Tree.Arena
