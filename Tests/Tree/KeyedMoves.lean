import LeanGtk.Tree.Fast.Moves
import Tests.Kit.Suite

/-! # Keyed batch replay and move counts (Plan.md §4.7 V-3, §8.4) -/

namespace Tests.Tree.KeyedMoves
open LeanGtk LeanGtk.KeyedMoves

-- All 65 ordered subsets of four keys, including the empty list.
private def orders : List (List Value) :=
  (List.range 4).foldl (fun acc (k : Nat) =>
    acc ++ acc.flatMap fun xs =>
      (List.range (xs.length+1)).map fun i => xs.take i ++ .int k :: xs.drop i) [[]]

-- Enumerate every subset independently of the rolling dynamic program.
private def oracle (old new : List Value) : Nat :=
  let survivors := old.filter new.contains
  let choices := survivors.foldr (fun k acc => acc ++ acc.map (k :: ·)) [[]]
  let best := choices.foldl (fun n xs => if xs.isSublist new then max n xs.length else n) 0
  survivors.length - best

private def exhaustive : Bool :=
  orders.length == 65 && orders.all fun old => orders.all fun new =>
    let p := plan old new
    p.replay old == some new && p.moves.length == oracle old new &&
      p.remove == old.filter (fun k => !new.contains k) &&
      p.insertions == new.filter (fun k => !old.contains k)

private def siblings : Bool := Id.run do
  let plain : Node Nat := {kind := .textField}
  let a := plain.keyed "a"
  let b := plain.keyed "b"
  let c := plain.keyed "c"
  let d := plain.keyed "d"
  let old := (build (Node.group #[a,b,c])).children
  let some p := forChildren? old #[c,d,a] | return false
  return p.moves.length == 1 && p.remove == [.string "b"] && p.insertions == [.string "d"] &&
    p.replay [.string "a",.string "b",.string "c"] == some [.string "c",.string "d",.string "a"] &&
    (forChildren? old #[a,a]).isNone && (forChildren? old #[a,plain]).isNone &&
    (forChildren? (old ++ old) #[a]).isNone && (forChildren? #[build plain] #[a]).isNone

private def ordered : Bool :=
  let old := (List.range 10000).map fun (i : Nat) => Value.int i
  let new := .int 10001 :: old.drop 1
  let p := plan old new
  p.moves.isEmpty && p.replay old == some new

/-- Compare against brute force on all small orders and check the array adapter. -/
def suite : Suite where
  name := "tree.keyedMoves"
  run := do
    let mut n ← expect "4225 ordered pairs against subset enumeration" exhaustive
    n := n + (← expect "mixed edits and fallback eligibility" siblings)
    n := n + (← expect "10000 keys with insert and delete but no relocation" ordered)
    return n

end Tests.Tree.KeyedMoves
