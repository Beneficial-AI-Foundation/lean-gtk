import LeanGtk.App.Route
import LeanGtk.Backend.X11.Translate
import LeanGtk.Event.SecureAction
import Tests.Kit.Suite

/-! # A pointer that rests in a window (Plan.md §4.6 H-3, H-8, §4.10 B-6)

The server reports no crossing when only the keyboard focus changes. Decoded X11 events go
through the translator, the validator and the router, as in the application loop.
-/

namespace Tests.X11.RestingPointer
open LeanGtk LeanGtk.X11 LeanGtk.X11.Wire

private def lim := {Limits.default with secureDelay := 50}
private abbrev Cfg := Route.Config Nat lim SecureAction.State

private def placed (r : Retained Nat) (x : Len) : LaidOut Nat lim :=
  { source := r, env := {}, style := {}, origin := ⟨x,0⟩, box := {size := ⟨10,10⟩}
    paragraph := none, textOrigin := ⟨x,0⟩, clip := none, children := #[] }

/-- One button from (0,0) to (10,10). A tap sends 1, hover sends 11 and 21. -/
private def scene : LaidOut Nat lim :=
  let button : Node Nat :=
    { kind := .button
      handlers := {onTap := some 1,onHover := some fun b => if b then 11 else 21} }
  let root := build (Node.group #[button])
  { placed root 0 with children := root.children.map (placed · 0) }

private def plain : Cfg := {}

/-- The dwell gate that the host installs, here with every button protected. -/
private def protect : Cfg :=
  { secure := fun id => id.kind == .button
    observe := fun g ctx now p => SecureAction.observe g ctx now p
    permit := fun g ctx now t p => SecureAction.permit g ctx now t p }

/-- One top level with its translator and router. -/
private structure Win where
  keys : Translate.State
  route : Route.State Nat lim SecureAction.State
  sent : List Nat := []

private def opened (cfg : Cfg) (id : UInt32 := 22) : Win :=
  { keys := {window := ⟨id,.window,1⟩}
    route := (Route.present cfg (.initial {}) 0 scene).state }

private def feed (cfg : Cfg) (w : Win) (now : Nat) (xs : List (UInt8 × EventData)) : Win :=
  xs.foldl (init := w) fun w (code,data) =>
    let b := Translate.step lim w.keys (.window w.keys.window 2 ⟨code,false,some 2,data⟩)
    let out := Route.batch cfg w.route now b.events
    {keys := b.state,route := out.state,sent := w.sent ++ out.messages}

private def spot (x : Int16) (id : UInt32 := 22) : EventLocation := ⟨100,1,id,0,0,0,x,4,0⟩
private def enter (id : UInt32 := 22) := ((7 : UInt8),EventData.crossing true 0 0 (spot 3 id) true false)
private def leave := ((8 : UInt8),EventData.crossing false 0 0 (spot 3) true false)
private def move (x : Int16) (id : UInt32 := 22) :=
  ((6 : UInt8),EventData.motion false (spot x id) true)
private def wheel := ((4 : UInt8),EventData.button true 5 (spot 3) true)
private def click (id : UInt32 := 22) := [((4 : UInt8),EventData.button true 1 (spot 3 id) true),
  (5,.button false 1 (spot 3 id) true)]
/-- The server's events when the root had the focus and this window gets it. -/
private def refocus := [((10 : UInt8),EventData.focus false 22 5 0),(9,.focus true 22 3 0)]
private def blur := ((10 : UInt8),EventData.focus false 22 3 0)

/-- Clicks arrive without any move, also when no crossing was reported. -/
private def clicks : Bool :=
  let taps := fun xs => (feed plain (opened plain) 1 xs).sent.filter (· == 1)
  taps click == [1] && taps (enter :: click) == [1] && taps (enter :: refocus ++ click) == [1] &&
    taps (enter :: refocus ++ click ++ click) == [1,1]

/-- The first real input after a focus change enters again. Nothing happens before it. -/
private def hover : Bool :=
  let a := feed plain (opened plain) 1 (enter :: refocus)
  let b := feed plain a 2 [move 5]
  let c := feed plain a 2 [wheel]
  let d := feed plain (feed plain a 2 (click)) 3 [move 15]
  a.sent == [11,21] && a.route.hover.isNone && b.sent == [11,21,11] &&
    b.route.pointer == some ⟨5,4⟩ && b.route.stream.last == ⟨5,4⟩ && c.route.stream.inside &&
    c.route.hover.isSome && d.route.hover.isNone && d.route.pointer == some ⟨15,4⟩

/-- Focus loss reports no pointer that has left, or that never came. -/
private def outside : Bool :=
  let gone := fun xs =>
    let w := feed plain (opened plain) 1 xs
    !w.route.stream.inside && w.route.hover.isNone && w.route.pointer.isNone
  gone [blur] && gone [enter,leave,blur] && gone [enter,blur,leave] &&
    gone [enter,(18,.unmap 22 22 false),blur] && gone [enter,leave,move 5,blur]

/-- After a focus change a protected button needs real input and then its whole dwell time. -/
private def dwell : Bool :=
  let taps := fun (w : Win) now => ((feed protect w now click).sent.filter (· == 1)).length
  let w := feed protect (feed protect (opened protect) 10 [enter]) 40 refocus
  let moved := feed protect w 100 [move 4]
  taps w 60 == 0 && taps w 500 == 0 && taps moved 149 == 0 && taps moved 150 == 1 &&
    taps (opened protect) 500 == 0

/-- Focus moves between two windows and the pointer rests in the second. -/
private def two : Bool :=
  let left := feed plain (opened plain) 1 [(9,.focus true 22 3 0)]
  let right := feed plain (opened plain 23) 1 [enter 23]
  let left := feed plain left 2 [blur]
  let right := feed plain right 2 [(9,.focus true 23 3 0)]
  let away := feed plain right 3 [(10,.focus false 23 3 0),move 6 23]
  left.route.hover.isNone && right.route.hover.isSome && away.route.hover.isSome &&
    (feed plain away 4 (click 23)).sent.getLast? == some 1 && !(feed plain left 4 []).route.stream.inside

/-- Clicks, hover, departures, protected dwell and two windows. -/
def suite : Suite where
  name := "x11.restingPointer"
  run := do
    let a ← expect "a click needs no earlier move" clicks
    let b ← expect "hover, motion and scroll survive a focus change" hover
    let c ← expect "no pointer is reported after it left" outside
    let d ← expect "a protected button waits its full delay after a focus change" dwell
    let e ← expect "two windows with the pointer in the second" two
    return a+b+c+d+e

end Tests.X11.RestingPointer
