import LeanGtk.Tree.Reconcile
import Tests.Kit.Prop
import Tests.Kit.Suite

/-! # Reconciliation of real nested declarations (Plan.md §4.7 V-1, V-2) -/

namespace Tests.Tree.Reconcile

open LeanGtk Tests.Kit

private def field (n : Nat) (tag : String := "entry") : Node Nat :=
  { kind := .textField
    props := {text := toString n}
    handlers := {onTap := some n, onChange := some (fun s => s.length + n)}
    stateTag := some tag
    initialState := .int n }

private def nested : Bool := Id.run do
  let first := build (Node.group #[.group #[field 1,field 2]])
  let changed := first.children.modify 0 fun group =>
    {group with children := group.children.modify 0 (fun t => {t with state := .string "live"})}
  let old := {first with children := changed}
  let new := Node.group #[.group #[field 6]]
  let r := reconcile (some old) new
  let some t := r.locate [0,0] | return false
  let some h := t.handlers.onChange | return false
  let some d := r.shape.children[0]? | return false
  let some f := d.children[0]? | return false
  return t.state == .string "live" && t.initialState == .int 6 &&
    t.id.path.parts == [.position 0,.position 0,.position 0] &&
    f.props.text == "6" && f.handlers.onTap == some 6 && h "abc" == 9 &&
    (r.locate [0,1]).isNone && d.children.size == 1

private def replacements : Bool := Id.run do
  let a := field 1
  let old := build (Node.group #[a,a,a.keyed "before"])
  let n := field 9
  let now := Node.group #[{n with kind := .button},field 8 "different",n.keyed "after",n]
  let r := reconcile (some old) now
  let gone := reconcile (some r) (Node.group #[])
  let reinserted := reconcile (some gone) (Node.group #[field 42])
  return r.children.map Retained.state == #[.int 9,.int 8,.int 9,.int 9] &&
    gone.children.isEmpty && reinserted.children.map Retained.state == #[.int 42]

private def indexed (input : Nat × Nat × Nat) : Bool :=
  let (start,stop,cut) := input
  let xs := (List.range start).map (fun i => field i)
  let ys := (List.range stop).map (fun i => field (100+i) (if i < cut then "entry" else "reset"))
  let out := reconcile (some (build (Node.group xs.toArray))) (Node.group ys.toArray)
  out.children.size == stop && out.children.zipIdx.all fun (t,i) =>
    t.state == .int (if i < start && i < cut then (i : Int) else (100+i : Nat))

private def budget : Bool :=
  let n := Node.group #[field 1,field 2]
  match reconcileChecked {Limits.default with nodes := 2} none n with
  | .error (.limitExceeded .nodes 3 2) => true
  | _ => false

/-- Check live state, fresh handlers, removals, child order and the checked entry point. -/
def suite : Suite where
  name := "tree.reconcile"
  run := do
    let mut failures := 0
    failures := failures + (← expect "nested state survives an initializer and handler update" nested)
    failures := failures + (← expect "identity changes, removal and reinsertion" replacements)
    failures := failures + (← expect "validate before building" budget)
    failures := failures + (← checkWith "positional retention against an index oracle"
      (do return (← Gen.nat 24, ← Gen.nat 24, ← Gen.nat 24))
      (fun _ => []) indexed 512)
    return failures

end Tests.Tree.Reconcile
