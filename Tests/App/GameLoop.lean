import LeanGtk.App.GameLoop
import LeanGtk.Event.KeyState
import LeanGtk.App.Route
import LeanGtk.App.Scheduler
import Tests.Kit.Suite


/-! # Consumer frame clock and physical input (Plan.md §5.8, R-NES-2/3) -/

namespace Tests.App.GameLoop
open LeanGtk

private inductive Msg where
  | frame (info : FrameInfo)
  | key (event : KeyEvent)
  | window (event : WindowEvent)
  deriving DecidableEq

private def subs := LeanGtk.GameLoop.subscriptions Msg.frame Msg.key Msg.window

private def timing : Bool := Id.run do
  let mut clock : Scheduler.Clock := {}
  let mut seen := []
  for sample in [100,130,120,130,200] do
    let (next,info) := (clock.tick sample).frame 50
    clock := next
    seen := seen ++ Route.frames subs info
  return seen == [.frame ⟨0,0⟩,.frame ⟨30,30⟩,.frame ⟨30,0⟩,.frame ⟨30,0⟩,.frame ⟨80,50⟩]

private def rate : LeanGtk.GameLoop.Rate := {hz := 60, cap := 4}

private def fixed : Bool := Id.run do
  let start : LeanGtk.GameLoop.Clock := {}
  let a := start.advance rate ⟨100,0⟩
  let b := a.clock.advance rate ⟨25000100,25000000⟩
  let c := b.clock.advance rate ⟨50000100,25000000⟩
  let d := c.clock.advance rate ⟨1050000100,1⟩
  let e := d.clock.advance rate ⟨900,1⟩
  let f := e.clock.advance rate ⟨1050000100,1⟩
  return a.steps == 0 && b.steps == 1 && b.clock.fraction == 500000000 &&
    c.steps == 2 && c.clock.fraction == 0 && d.steps == 4 && d.dropped == 56 &&
    d.run (· + 1) 8 == 12 && e.clock == d.clock && e.steps == 0 && f.steps == 0

private def keyboard : Bool := Id.run do
  let k : KeyEvent := {physical := 38,logical := .character 'a',down := true}
  let other := {k with physical := 39}
  let up := {k with logical := .character 'A', down := false}
  let s := KeyState.empty {Limits.default with eventQueue := 2}
  let [.key down] := Route.subscribed subs ⟨.key k,false⟩ none | return false
  let .ok (a,first) := s.update down | return false
  let .ok (b,again) := a.update k | return false
  let .ok (c,explicit) := b.update {other with «repeat» := true} | return false
  let .error (.limitExceeded .eventQueue 3 2) := c.update {k with physical := 40} | return false
  let [.key release] := Route.subscribed subs ⟨.key up,false⟩ none | return false
  let .ok (d,last) := c.update release | return false
  for w in [WindowEvent.focus false,.unmapped,.disconnected,.closed] do
    let [.window event] := Route.subscribed subs ⟨.window w,false⟩ none | return false
    if (d.window event).pressed 39 then return false
  return first.down && !first.repeat && again.repeat && explicit.repeat &&
    c.pressed 38 && c.pressed 39 && !last.down && !last.repeat &&
    !d.pressed 38 && (d.window .expose).pressed 39

/-- Exercise frame observations, simulation and raw-key subscriptions together. -/
def suite : Suite where
  name := "app.gameLoop"
  run := do
    let a ← expect "R-NES-2 monotone subscription timestamps" timing
    let b ← expect "R-NES-2 fractional carry, overload and regression" fixed
    let c ← expect "R-NES-3 polling, edges, repeats and focus loss" keyboard
    return a + b + c

end Tests.App.GameLoop
