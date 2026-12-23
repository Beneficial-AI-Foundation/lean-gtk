import LeanGtk.Tree.Fast.Columns
import Tests.Kit.Suite

/-! # Retained tree columns on compiled paths (Plan.md §4.12 P-2, P-5, §8.4) -/

namespace Tests.Tree.Columns
open LeanGtk LeanGtk.TreeArena

private def field (name : String) (n : Nat) : Node Nat :=
  Node.keyed {
    kind := .textField, props := {text := name}, initialState := .int n,
    handlers := {onChange := some (fun text => n + text.length)}} name

private def absent (c : Columns Nat) (h : Handle) : Bool :=
  (c.owner h).isNone && (c.callbacks h).isNone && (c.resolve h).isNone

private def nested : Bool := Id.run do
  let t := build (Node.group #[Node.group #[field "left" 1,field "right" 2],field "last" 3])
  let a := replace empty (some t)
  let c := Columns.ofArena a
  let some h := handleAt a [0,1] | return false
  let some r := c.resolve h | return false
  let some change := (c.callbacks h).bind Handlers.onChange | return false
  let some back := c.abs | return false
  let paths := [[],[0],[0,0],[0,1],[0,2],[1],[1,0],[2]]
  return c.data.size == 5 && c.data.edges.toArray == #[#[],#[],#[0,1],#[],#[2,3]] &&
    r.props.text == "right" && r.key == (field "right" 2).key &&
    r.initialState == .int 2 && change "text" == 6 && c.owner h == t.stateAt [0,1] &&
    absent c ⟨c.generation,5⟩ && absent c ⟨c.generation+1,h.slot⟩ &&
    paths.all fun path => c.handleAt path == handleAt a path &&
      c.stateAt path == t.stateAt path && back.stateAt path == t.stateAt path

private def reuse : Bool := Id.run do
  let t := build (field "repeat" 42)
  let c := Columns.replace Columns.empty (some t)
  let some h := c.handleAt [] | return false
  let same := c.replace (some t)
  let clear := same.replace none
  let last := clear.replace (some t)
  let some now := last.handleAt [] | return false
  return absent same h && absent clear h && absent last h && clear.data.size == 0 &&
    (clear.handleAt []).isNone && h.slot == now.slot && now.generation == h.generation+3 &&
    last.owner now == c.owner h && last.toArena.rows.size == 1

private def reconcile : Bool := Id.run do
  let t := build (Node.group #[field "x" 2,field "y" 3])
  let changed := {t with children := t.children.modify 1 fun y => {y with state := .string "edited"}}
  let c := Columns.replace Columns.empty (some changed)
  let some h := c.handleAt [1] | return false
  let v := Node.group #[field "y" 9,field "x" 8]
  let .ok u := c.checked .default v | return false
  let some moved := u.columns.handleAt [0] | return false
  let some change := (u.columns.callbacks moved).bind Handlers.onChange | return false
  let some r := u.columns.resolve moved | return false
  let dup := Node.group #[field "x" 1,field "x" 2]
  let .ok d := u.columns.checked .default dup | return false
  let .error (.limitExceeded .nodes _ _) :=
    u.columns.checked {Limits.default with nodes := 1} dup | return false
  return absent u.columns h && r.state == .string "edited" && r.initialState == .int 9 &&
    change "abc" == 12 && u.warnings.isEmpty && d.warnings.size == 1 &&
    absent d.columns moved && (u.columns.owner moved).isSome

private def wide (n : Nat) : Bool :=
  let t := build (Node.group (Array.ofFn fun i : Fin n =>
    ({kind := .textField, initialState := .int i.val} : Node Nat)))
  let c := Columns.replace Columns.empty (some t)
  c.data.size == n+1 && Fold.range 0 (n+1) true fun ok i =>
    ok && c.stateAt [i] == t.stateAt [i]

/-- Compare field reads and traversal across keyed publications and slot reuse. -/
def suite : Suite where
  name := "tree.columns"
  run := do
    let a ← expect "transpose, callback, path and invalid handles" nested
    let b ← expect "same identity across replacement, clear and reinstall" reuse
    let c ← expect "edited state, new handlers, duplicate keys and validation" reconcile
    let d ← expect "zero and 4096 siblings" (wide 0 && wide 4096)
    return a+b+c+d

end Tests.Tree.Columns
