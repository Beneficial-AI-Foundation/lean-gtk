import LeanGtk.Event.Gesture.Arena
import Tests.Kit.Prop
import Tests.Kit.Suite

/-! # Exclusive races over actual gesture machines (Plan.md §4.6 H-6) -/

namespace Tests.Event.Gestures

open LeanGtk LeanGtk.Gesture LeanGtk.Gesture.Arena Tests.Kit

private def pointer (t : Nat) (x : Len) (a : PointerAction) : Arena.Input :=
  Press.pointer ⟨t,⟨x,0⟩⟩ a

private def down := pointer 0 0 (.down 1)
private def tap := Recognizer.press {kind := .tap,slop := 5*64,tapLimit := 10}
private def long := Recognizer.press {kind := .longPress,threshold := 15}
private def drag := Recognizer.drag (5*64)

private def tie : Bool := Id.run do
  let stream := [down,pointer 10 5 (.up 1),.finish,.cancel,down]
  let a := Arena.run [tap,drag] stream
  let b := Arena.run [drag,tap] stream
  let #[⟨0,.press (.tap _)⟩] := a.outputs | return false
  let #[⟨0,.drag (some p) (.ended d)⟩] := b.outputs | return false
  return p == ⟨0,0⟩ && d == ⟨5,0⟩ && a.state == .done (some 0) .ended &&
    b.state == .done (some 0) .ended

private def deferred : Bool := Id.run do
  let xs := [down,pointer 2 2 .move,pointer 4 6 .move,pointer 5 3 .move,pointer 6 4 (.up 1)]
  let t := Arena.run [tap,drag,long] xs
  let #[⟨1,.drag (some p) (.changed a)⟩,⟨1,.drag none (.changed b)⟩,
        ⟨1,.drag none (.ended c)⟩] := t.outputs | return false
  return p == ⟨0,0⟩ && a == ⟨6,0⟩ && a+b+c == ⟨4,0⟩ &&
    t.state == .done (some 1) .ended

private def holds : Bool := Id.run do
  let t := Arena.run [tap,long,drag] [down,.tick 15,pointer 18 12 .move,pointer 20 12 (.up 1)]
  let #[⟨1,.press (.longPress _)⟩] := t.outputs | return false
  let ds := [down,pointer 2 0 (.up 1),pointer 4 1 (.down 1),pointer 5 1 (.up 1)]
  let d := Arena.run [drag,.press {kind := .doubleTap}] ds
  let #[⟨1,.press (.doubleTap ..)⟩] := d.outputs | return false
  return t.state == .done (some 1) .ended && d.state == .done (some 1) .ended

private def cancelled : Bool := Id.run do
  let t := Arena.run [tap,.hover,drag] [pointer 0 0 .enter,down,pointer 5 7 .move,
    .cancel,pointer 6 8 (.up 1),.finish]
  let #[⟨1,.hover (.entered _)⟩,⟨1,.hover (.moved _)⟩,⟨1,.hover .cancelled⟩] :=
    t.outputs | return false
  let u := Arena.run [tap,drag] [down,.finish]
  let v := Arena.run [tap,.drag 0] [down,.finish,.cancel]
  return t.state == .done (some 1) .cancelled && u.state == .done none .failed &&
    u.outputs.isEmpty && v.state == .done (some 1) .cancelled && v.outputs.size == 2

/-- Resolve simultaneous claims, delayed thresholds, timers, hover and cancellation. -/
def suite : Suite where
  name := "event.gestures"
  run := do
    let mut failures := 0
    failures := failures + (← expect "simultaneous tap and drag at threshold" tie)
    failures := failures + (← expect "deferred drag preserves total displacement" deferred)
    failures := failures + (← expect "clock wakeup and double tap" holds)
    failures := failures + (← expect "cancel and finish preserve slot" cancelled)
    return failures

end Tests.Event.Gestures
