import LeanGtk.Event.Gesture.Drag
import LeanGtk.Event.Validate
import Tests.Kit.Suite

/-! # Routed pointer streams and repairs (Plan.md §4.6 H-3, H-6) -/

namespace Tests.Event.Gesture.Drag

open LeanGtk LeanGtk.Gesture LeanGtk.Gesture.Drag

private def raw (action : PointerAction) (x y : Len) : RawEvent :=
  .pointer { action, position := ⟨x,y⟩ }

private def inputs (events : List RawEvent) : Array Input :=
  (Validator.run .default {} events).events.toArray.map Input.event

private def motion : Bool := Id.run do
  let stream := inputs [raw .enter 1 2, raw (.down 1) 1 2, raw (.down 2) 1 2,
    raw .move 4.5 8, raw (.up 2) 4.5 8, raw .leave 4.5 8,
    raw .move (-1) 5, raw (.up 1) 2 (-2)]
  let t := run (stream.push .finish)
  return t.state.phase == .ended && t.total == ⟨1,-4⟩ &&
    t.outputs == #[.quiet, .began ⟨1,2⟩, .quiet, .changed ⟨3.5,6⟩, .quiet, .quiet,
      .changed ⟨-5.5,-3⟩, .ended ⟨3,-7⟩, .quiet]

private def hover (xs : Array Input) : Hover.State × Array Hover.Output :=
  xs.foldl (fun (s, out) i =>
    let (next, o) := Hover.step s i
    (next, out.push o)) ({}, #[])

private def repairs : Bool := Id.run do
  let xs := inputs [raw .enter 1 2, raw (.down 1) 1 2, raw .move 3 4, .window (.focus false)]
  let t := run xs
  let (s, out) := hover xs
  return t.state.phase == .cancelled && t.total == ⟨2,2⟩ &&
    t.outputs == #[.quiet, .began ⟨1,2⟩, .changed ⟨2,2⟩, .cancelled, .quiet, .quiet] &&
    s.phase == .cancelled &&
    out == #[.entered ⟨1,2⟩, .quiet, .moved ⟨3,4⟩, .quiet, .cancelled, .quiet]

private def endings : Bool := Id.run do
  let live := inputs [raw .enter 3 4, raw (.down 1) 3 4]
  let (_, out) := hover (inputs [raw .enter 3 4, raw .leave 5 6, raw .enter 3 4])
  return out == #[.entered ⟨3,4⟩, .ended ⟨5,6⟩, .quiet] &&
    (run #[.finish]).state.phase == .failed &&
    (run (live.push .finish)).state.phase == .cancelled &&
    (hover (live.push .cancel)).1.phase == .cancelled

/-- Validate multiple buttons, off-window motion, final deltas and synthetic resets. -/
def suite : Suite where
  name := "event.gesture.drag"
  run := do
    let a ← expect "drag delta sum across button and crossing events" motion
    let b ← expect "focus loss repairs cancel both machines" repairs
    let c ← expect "physical leave, incomplete input and absorptive terminals" endings
    return a + b + c

end Tests.Event.Gesture.Drag
