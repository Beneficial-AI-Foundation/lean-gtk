import LeanGtk.Event.Validate
import Tests.Kit.Suite

/-! # Raw input and lifecycle repair examples (Plan.md §4.6 H-3) -/

namespace Tests.Event.Input

open LeanGtk LeanGtk.Validator

private def ptr (a : PointerAction) (pos : Point := ⟨3,4⟩) : RawEvent :=
  .pointer { action := a, position := pos }

private def broken : Bool :=
  let raw := [ptr .move,ptr .leave,ptr (.up 2),ptr .enter,ptr .enter,ptr (.down 1),
    ptr (.down 1),ptr .leave,ptr .move,ptr (.up 1),ptr (.up 1),ptr .move]
  let b := run .default {} raw
  b.events.map (·.raw) == [ptr .enter,ptr (.down 1),ptr .leave,ptr .move,ptr (.up 1)] &&
    !b.state.inside && b.state.held.isEmpty

private def barrier (w : WindowEvent) : Bool :=
  let b := run .default {} [ptr .enter,ptr (.down 1),ptr (.down 3)]
  let c := run .default b.state [.window w,ptr (.up 1),ptr .leave]
  c.events.map (·.raw) == [ptr (.up 3),ptr (.up 1),ptr .leave,.window w] &&
    c.events.map (·.synthetic) == [true,true,true,false] &&
    !c.state.inside && c.state.held.isEmpty

private def clamp : Bool :=
  let lim := { Limits.default with side := 7 }
  let huge := Len.mk (2^100)
  let raw := [ptr .enter, ptr .move ⟨huge,-huge⟩, .scroll ⟨⟨0,1⟩,⟨-huge,huge⟩,{},true⟩,
    .window (.resized ⟨huge,-huge⟩)]
  (run lim {} raw).events.map (·.raw) == [ptr .enter,ptr .move ⟨7,-7⟩,
    .scroll ⟨⟨0,1⟩,⟨-7,7⟩,{},true⟩, .window (.resized ⟨7,0⟩)]

private def keys : Bool :=
  let raw : List RawEvent := [.key ⟨38,.character 'a',true,{ control := true },true,.plain⟩,
    .text (.preedit "é" 1),.text .cancel,.text (.commit "é"),.window .closeRequested]
  (run .default {} raw).events.map (·.raw) == raw

/-- Validate duplicate suppression, implicit grabs, loss recovery and clamping. -/
def suite : Suite where
  name := "event.input"
  run := do
    let mut fails := 0
    fails := fails + (← expect "duplicates, orphan release, grab and outside motion" broken)
    fails := fails + (← expect "ordered synthetic releases and leave"
      ([.focus false,.unmapped,.disconnected,.closed].all barrier))
    fails := fails + (← expect "signed positions, deltas and nonnegative size" clamp)
    fails := fails + (← expect "key repeat, composition and close request survive" keys)
    return fails

end Tests.Event.Input
