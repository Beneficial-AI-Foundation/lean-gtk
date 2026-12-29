import LeanGtk.Event.HitWork
import LeanGtk.Tree.KeyedCounted
import Tests.Kit.Suite

/-! # Counted hit tests (Plan.md §4.1 S-4, S-6, review/PLAN.md §7c)

The counts on real trees, deep and wide, for hits and misses. A closed root makes the hit test ask the whole
chain for every node. That is why the bound has the levels as a factor, and it finds a count that forgets the
ancestors. The last check is the exception of reconciliation from linear work. -/

namespace Tests.Event.HitWork
open LeanGtk

/-- `d` views inside each other. The innermost one takes input. -/
private def tower (kind : NodeKind) (d : Nat) (props : NodeProps := {}) : Node Nat :=
  let leaf : Node Nat := {kind := .spacer, props := {minimum := ⟨20,20⟩}, handlers := {onTap := some 1}}
  (List.range (d-1)).foldl (fun n _ =>
    let children := match kind with
      | .overlay | .background => #[n,{kind := .spacer}]
      | _ => #[n]
    {kind, props, children}) leaf

/-- A root with `n-1` leaves. -/
private def row (n : Nat) : Node Nat :=
  {kind := .zstack, children := Array.ofFn (n := n-1) fun _ => {kind := .spacer, props := {minimum := ⟨20,20⟩}}}

private def place (n : Node Nat) : IO (Result (LaidOut Nat .default)) := do
  let .ok face := Face.parse .default (← IO.FS.readBinFile "assets/fonts/Inter-Regular.ttf")
    | throw (.userError "font")
  return do return (← (← (build n).toLayout (.single face)).place (.tight ⟨300,300⟩)).root

private def sameHit {lim : Limits} (a b : Option (HitTarget Nat lim)) : Bool :=
  a.map (fun n => (n.id,n.ancestors.map LaidOut.id)) == b.map (fun n => (n.id,n.ancestors.map LaidOut.id))

/-- The counts of real trees. A closed root behind `d` levels is asked again for every node, so the product in
the bound is needed. -/
private def hits : IO Nat := do
  let mut bad := 0
  for (name,n) in [("deep",tower .zstack 60),("wide",row 400),("one",tower .zstack 1)] do
    let .ok t ← place n | return ← expect "placed" false
    for p in ([⟨150,150⟩,⟨0,0⟩,⟨-9,5⟩,⟨299,299⟩] : List Point) do
      for accept in [HitTarget.defaultAccept,fun _ => true,fun _ => false] do
        let (found,w) := HitTarget.counted t p accept
        let real := hitTest t p accept
        bad := bad + (← expect s!"counted hit, {name}" (sameHit found real &&
          w.visited == Nested.nodes t && w.tried ≤ w.visited && w.asked ≤ w.tried * Nested.depth t &&
          (real.isSome || w.tried == w.visited) &&
          real.all fun n => n.ancestors.length + Nested.depth n.node ≤ Nested.depth t))
  for d in [1,2,30,60] do
    let .ok t ← place (tower .group d) | return ← expect "placed" false
    let closed := {t with style := {t.style with disabled := true}}
    let (found,w) := HitTarget.counted closed ⟨5,5⟩ fun _ => true
    -- The root is asked alone, the next node with it, and so on.
    bad := bad + (← expect s!"closed root over {d} levels, {w.asked}"
      (found.isNone && w.tried == d && w.asked == d * (d+1) / 2))
    let (found,w) := HitTarget.counted t ⟨5,5⟩ fun _ => true
    bad := bad + (← expect "open root" (found.isSome && w.tried == 1 && w.asked == d))
  return bad

/-- The exception from linear work. In a block with a keyed child beside one without a key both can take the
same old child, one by its key and one by its position. Eight such blocks inside each other compare a wide old
block 256 times, so no linear bound holds. The general bound does. -/
private def mixed : IO Nat := do
  let rec next : Nat → Node Nat
    | 0 => row 2
    | d+1 => {kind := .vstack, children := #[{next d with key := some (.int 1)},{next d with key := none}]}
  let rec prior : Nat → Node Nat
    | 0 => row 400
    | d+1 => {kind := .vstack, children := #[{kind := .spacer},{prior d with key := some (.int 1)}]}
  let steps (old new : Node Nat) := (Keyed.counted (some (build old)) new).2
  let linear (old new : Node Nat) : Bool := steps old new ≤ 5 * new.count + 4 * old.count
  return (← expect "linear without mixed blocks"
      (linear (row 400) (row 2) && linear (tower .vstack 200) (tower .vstack 200) && (next 0).mixed == 0)) +
    (← expect "not linear with eight mixed blocks" ((next 8).mixed == 8 && !linear (prior 8) (next 8))) +
    (← expect "the general bound" ((List.range 9).all fun d =>
      steps (prior d) (next d) ≤ 5 * (next d).count + 2 ^ (next d).mixed * (4 * (prior d).count)))

/-- Counts of hit tests, and the exception of reconciliation. -/
def suite : Suite where
  name := "event.hitwork"
  run := do return (← hits) + (← mixed)

end Tests.Event.HitWork
