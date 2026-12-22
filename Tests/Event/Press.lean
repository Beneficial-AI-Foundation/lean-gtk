import LeanGtk.Event.Gesture.Press
import Tests.Kit.Prop
import Tests.Kit.Suite

/-! # Press boundaries and cancellations (Plan.md §4.6 H-6) -/

namespace Tests.Event.Press

open LeanGtk Gesture.Press Tests.Kit

private def config (k : Kind) : Config :=
  {kind := k, slop := 5*64, tapLimit := 10, threshold := 30, doubleInterval := 12}

private def down (t : Nat) (x : Len := 0) := pointer ⟨t,⟨x,0⟩⟩ (.down 1)
private def up (t : Nat) (x : Len := 0) := pointer ⟨t,⟨x,0⟩⟩ (.up 1)

private def hits (k : Kind) (xs : List Input) : Array Recognition :=
  let c := config k
  (xs.foldl (fun (p : State × Array Recognition) i =>
    let (s,out) := step c p.1 i
    (s,match out with | none => p.2 | some r => p.2.push r)) (.waiting,#[])).2

private def taps : Bool :=
  let inside := pointer ⟨5,⟨3,4⟩⟩ .move
  let outside := pointer ⟨5,⟨4,4⟩⟩ .move
  (hits .tap [down 0,inside,up 10,up 10,down 11,up 12]).size == 1 &&
  (hits .tap [down 0,outside,up 10]).isEmpty &&
  (hits .tap [down 0,up 11]).isEmpty && (hits .tap [down 5,up 4]).isEmpty &&
  (hits .tap [down 0,up 10 6]).isEmpty

private def doubles : Bool :=
  (hits .doubleTap [down 0,up 10,down 22 5,up 32 5]).size == 1 &&
  (hits .doubleTap [down 0,up 10,down 23,up 25]).isEmpty &&
  (hits .doubleTap [down 0,up 10,down 22 6,up 23 6]).isEmpty &&
  (hits .doubleTap [down 0,up 10,down 22,up 33]).isEmpty

private def holds : Bool :=
  (hits .longPress [down 5,.tick 34,up 34]).isEmpty &&
  (hits .longPress [down 5,.tick 35,.tick 40,up 42]).size == 1 &&
  (hits .longPress [down 5,up 35]).size == 1 &&
  (hits .longPress [down 5,up 35 6]).isEmpty

private def cancellation : Bool :=
  let repaired := Input.event 10 {raw := .pointer ⟨.up 1,⟨0,0⟩,{},none⟩,synthetic := true}
  let lost := Input.event 10 {raw := .window (.focus false)}
  [repaired,lost,.cancel].all (fun i =>
    feed (config .tap) .waiting [down 0,i,up 10] == .done .cancelled) &&
  feed (config .doubleTap) .waiting [down 0,up 1,.finish] == .done .failed &&
  feed (config .longPress) .waiting [down 0,.finish,.tick 50] == .done .failed

/-- Threshold equality, excursions, rollback, cancellation and terminal absorption. -/
def suite : Suite where
  name := "event.press"
  run := do
    let mut failures := 0
    failures := failures + (← expect "tap timing and Euclidean slop" taps)
    failures := failures + (← expect "both strokes and separation" doubles)
    failures := failures + (← expect "long press tick or release" holds)
    failures := failures + (← expect "synthetic up, focus loss and finish" cancellation)
    return failures

end Tests.Event.Press
