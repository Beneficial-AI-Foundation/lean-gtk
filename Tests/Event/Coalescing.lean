import LeanGtk.Event.Fast.Coalesce
import Tests.Kit.Suite

/-! # Coalescing real validated input (Plan.md §4.6 H-3, H-8, H-9) -/

namespace Tests.Event.Coalescing
open LeanGtk

private def ptr (action : PointerAction) (x : Len) : RawEvent :=
  .pointer {action,position := ⟨x,0⟩}

private def transitions : Bool :=
  let down := ptr (.down 1) 3
  let up := ptr (.up 1) 7
  let key : RawEvent := .key {physical := 38,logical := .character 'a',down := true}
  let release : RawEvent := .key {physical := 38,logical := .character 'a',down := false}
  let scroll : RawEvent := .scroll {position := ⟨14,1⟩,delta := ⟨0,-1⟩}
  let input := [ptr .enter 0,ptr .move 1,ptr .move 2,down,ptr .move 4,ptr .move 5,
    ptr .move 6,up,ptr .move 8,ptr .move 9,key,ptr .move 10,ptr .move 11,
    .text (.commit "a"),ptr .move 12,release,ptr .move 13,scroll]
  let b := Coalesce.batch .hover .default {} input
  let all := Validator.run .default {} input
  b.events.map (·.raw) == [ptr .enter 0,ptr .move 2,down,ptr .move 4,ptr .move 5,ptr .move 6,
    up,ptr .move 9,key,ptr .move 11,.text (.commit "a"),ptr .move 12,release,ptr .move 13,scroll] &&
    b.events.foldl Coalesce.track none == some ⟨14,1⟩ && b.state.last == ⟨13,0⟩ &&
    Coalesce.checkpoints none b.events == Coalesce.checkpoints none all.events &&
    Coalesce.batch .everySample .default {} input == all

private def boundaries : Bool :=
  let m := fun x => Coalesce.move ⟨x,1⟩ {} none
  let modified := Coalesce.move ⟨2,0⟩ {control := true} none
  let synthetic := { m 3 with synthetic := true }
  let timed := fun t => Coalesce.move ⟨4,0⟩ {} (some t)
  let xs := [m 0,m 1,modified,m 2,synthetic,m 3,timed 4,timed 5,m 6]
  Coalesce.run .hover {inside := true} xs ==
    [m 1,modified,m 2,synthetic,m 3,timed 5,m 6] &&
    Coalesce.run .hover {inside := true,held := [2]} xs == xs &&
    Coalesce.run .hover {} xs == xs &&
    Coalesce.run .everySample {inside := true} xs == xs

private def loss : Bool :=
  let lim := {Limits.default with side := 10}
  let input := [ptr .enter 0,ptr .move 4,ptr .move 90,ptr (.down 3) 12,ptr .move 7,
    ptr .move (-20),.window (.focus false),ptr .move 8]
  let b := Coalesce.batch .hover lim {} input
  b.events.map (·.raw) == [ptr .enter 0,ptr .move 10,ptr (.down 3) 10,ptr .move 7,
    ptr .move (-10),ptr (.up 3) (-10),ptr .leave (-10),.window (.focus false)] &&
    b.events.map (·.synthetic) == [false,false,false,false,false,true,true,false] &&
    b.events.foldl Coalesce.track (some ⟨3,2⟩) == none && b.state.last == ⟨-10,0⟩

private def burst (n : Nat) : Bool :=
  let moves := (List.range n).map fun (i : Nat) => Coalesce.move ⟨.ofPx i,3⟩ {} none
  let result := Coalesce.run .hover {inside := true} moves
  result == moves.getLast?.toList

/-- Cover motion on both sides of input barriers, held-button paths,
secure delivery, synthetic repairs, clamping and sustained hover bursts. -/
def suite : Suite where
  name := "event.coalescing"
  run := do
    let a ← expect "press, drag, release, key, text and scroll order" transitions
    let b ← expect "modifier, timed, synthetic and exact-mode boundaries" boundaries
    let c ← expect "focus loss preserves repairs, clamping and final position" loss
    let d ← expect "empty, singleton and long motion runs" ([0,1,4096].all burst)
    return a+b+c+d

end Tests.Event.Coalescing
