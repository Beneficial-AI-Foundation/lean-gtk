import LeanGtk.Tree.Keyed
import LeanGtk.View.ForEach
import Tests.Kit.Prop
import Tests.Kit.Suite

/-! # Keyed edits, nested state and ambiguous blocks (Plan.md §4.7 V-3) -/

namespace Tests.Tree.Keyed

open LeanGtk Tests.Kit

private def item (n : Nat) : View Nat :=
  .emit (.group #[{kind := .textField, initialState := .int n}])

private def rows (xs : Array Nat) : Node Nat :=
  (ForEach xs (key := id) item).one

private def edit (input : Nat × Nat) : Bool :=
  let (size,shift) := input
  let orig := (LeanGtk.Keyed.run none (rows (Array.range size))).tree
  let changed := orig.children.mapIdx fun i r =>
    {r with state := .int (100+i), children := r.children.modify 0 fun c =>
      {c with state := .int (200+i)}}
  let old := {orig with children := changed}
  let moved := ((Array.range (size+3)).reverse.map (fun n => (n+shift) % (size+3))).filter
    (fun i => i % 3 != 0)
  let out := LeanGtk.Keyed.run (some old) (rows moved)
  out.warnings.isEmpty && out.tree.children.size == moved.size &&
    moved.zipIdx.all fun (k,j) => Id.run do
      let some r := out.tree.children[j]? | return false
      let some c := r.children[0]? | return false
      return r.key == some (.int k) &&
        r.state == (if k < size then .int (100+k) else .unit) &&
        c.state == (if k < size then .int (200+k) else .int k)

private def conflict : Bool := Id.run do
  let root := Node.group #[rows #[3,8,3,8],rows #[4,4]]
  let out := LeanGtk.Keyed.run none root
  let p := IdPath.root.child 0
  let some a := out.tree.children[0]? | return false
  let some first := a.children[0]? | return false
  let some second := a.children[1]? | return false
  let some third := a.children[2]? | return false
  return out.warnings == #[⟨p.child 0,.int 3⟩,⟨p.child 1,.int 4⟩] &&
    first.id.path == (p.child 0).child 0 && second.id.path == (p.child 0).child 1 &&
    third.id.path == (p.child 0).child 2 && first.key == third.key

private def mixed : Bool := Id.run do
  let plain : Node Nat := {kind := .button}
  let keyed := plain.keyed (0 : Nat)
  let src := Node.group #[plain,keyed]
  let orig := (LeanGtk.Keyed.run none src).tree
  let old := {orig with children := orig.children.mapIdx fun i r => {r with state := .int i}}
  let reset := {keyed with stateTag := some "changed"}
  let out := LeanGtk.Keyed.run (some old) (Node.group #[reset,plain])
  let list := (ForEach [(1 : Nat),2] (key := id) item).one
  return out.warnings.isEmpty && out.tree.children.map Retained.state == #[.unit,.unit] &&
    list.kind == .forEach && list.children.map Node.key == #[some (.int 1),some (.int 2)]

/-- Compare nested live state to an independent key oracle over arbitrary rotations. -/
def suite : Suite where
  name := "tree.keyed"
  run := do
    let mut failures := 0
    failures := failures + (← expect "all slots fall back and each parent warns" conflict)
    failures := failures + (← expect "key zero, positions, state tags and lists" mixed)
    failures := failures + (← checkWith "nested moves, insertions and deletions"
      (do return (← Gen.nat 45, ← Gen.nat 100)) (fun _ => []) edit 512)
    return failures

end Tests.Tree.Keyed
