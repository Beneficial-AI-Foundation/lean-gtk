import LeanGtk.Backend.Headless
import LeanGtk.View.Primitives
import Tests.Kit.Suite

/-! # Subscriptions of one window (Plan.md §5.7, §4.6 H-2, §4.7 V-9/V-10; issue #32)

The first program is the one of the issue: a board with an "About" window. The checks name what
`Spec/Correctness/WindowSubs.lean` states and run it on both runtimes. -/

namespace Tests.App.WindowSubs
open LeanGtk

private def lim : Limits := .default
private def about := WindowKey.named "about"
private def main : WindowRoster.Owner := ⟨.main,1⟩
private def other : WindowRoster.Owner := ⟨about,1⟩

/-- What a program was told, and by the subscription of which window. -/
private inductive Msg where
  | click (window : String) (at_ : Point)
  | key (window : String)
  | close (window : String)
  | none
  | tick (n : Nat)
  deriving DecidableEq

private abbrev Subs := List (LeanGtk.Sub Msg)
private abbrev Cfg := Runtime.Config Msg lim

private def pressed (name : String) (e : Event) (_ : UserActivation) : Msg :=
  match e.raw with
  | .pointer p => if p.action == .down 1 then .click name p.position else .none
  | _ => .none

private def asked (name : String) (e : WindowEvent) : Msg :=
  if e == .closeRequested then .close name else .none

/-- The example of the issue, with a scene that does not depend on the model. -/
private def board (subs : Subs) : Program (List Msg) Msg Empty Unit where
  init := ([],[])
  update m ms := (if m == .none then ms else ms ++ [m],[])
  scene _ := (Window "Board" (Text "board")).addWindow about "About" (Text "about")
  subscriptions _ := subs

private def spot : Point := ⟨Len.ofPx 30,Len.ofPx 14⟩
private def press : RawEvent := .pointer {action := .down 1,position := spot}
private def release : RawEvent := .pointer {action := .up 1,position := spot}
private def letter : RawEvent := .key {physical := 38,logical := .character 'a',down := true}
private def closing : RawEvent := .window .closeRequested

private def both (f : String → LeanGtk.Sub Msg) : Subs :=
  [.inWindow .main (f "board"),.inWindow about (f "about")]

-- The messages that these events lead to, with any number of windows, and the windows left open.
private def heard (subs : Subs) (cfg : Cfg) (events : List (WindowRoster.Owner × RawEvent)) :
    Option (List Msg × List WindowRoster.Owner) := do
  let r ← (Headless.Multi.replay (board subs) cfg (events.map fun (o,e) => .native o e)).toOption
  return (r.machine.state.model,r.machine.state.roster.owners)

-- The same with the runtime of the drivers that have one window, and whether that is closed.
private def single (subs : Subs) (cfg : Cfg) (events : List RawEvent) : Option (List Msg × Bool) := do
  let mut m ← (Headless.start (board subs) cfg).toOption
  for e in events do
    m ← (Headless.send (board subs) m (.native e)).toOption
  return (m.state.model,m.state.closed)

/-- A click at one place of both windows. Without the wrapper the two cannot be told apart. -/
private def clicks (cfg : Cfg) : Bool :=
  let events := [(other,press),(other,release),(main,press),(main,release)]
  heard (both fun n => .activated (pressed n)) cfg events ==
    some ([.click "about" spot,.click "board" spot],[main,other]) &&
  heard [.inWindow about (.activated (pressed "about"))] cfg events ==
    some ([.click "about" spot],[main,other]) &&
  heard [.activated (pressed "?")] cfg events ==
    some ([.click "?" spot,.click "?" spot],[main,other]) &&
  single (both fun n => .activated (pressed n)) cfg [press,release] ==
    some ([.click "board" spot],false)

private def keys (cfg : Cfg) : Bool :=
  let subs := both fun n => .rawKeys fun _ => .key n
  heard subs cfg [(other,letter)] == some ([.key "about"],[main,other]) &&
  heard subs cfg [(main,letter)] == some ([.key "board"],[main,other]) &&
  heard [.inWindow (.named "gone") (.rawKeys fun _ => .key "gone")] cfg [(other,letter),(main,letter)] ==
    some ([],[main,other]) &&
  single subs cfg [letter] == some ([.key "board"],false)

/-- A window whose close request nobody hears closes, also when another window's is heard. -/
private def closes (cfg : Cfg) : Bool :=
  let all := both fun n => .windowEvents (asked n)
  let one : Subs := [.inWindow about (.windowEvents (asked "about"))]
  heard all cfg [(other,closing),(main,closing)] ==
    some ([.close "about",.close "board"],[main,other]) &&
  heard one cfg [(other,closing)] == some ([.close "about"],[main,other]) &&
  heard one cfg [(main,closing)] == some ([],[other]) &&
  single all cfg [closing] == some ([.close "board"],false) &&
  single one cfg [closing] == some ([],true)

/-- All keys of nested wrappers have to match. -/
private def nested (cfg : Cfg) : Bool :=
  let sub : LeanGtk.Sub Msg := .rawKeys fun _ => .key "x"
  let events := [(other,letter),(main,letter)]
  heard [.inWindow about (.inWindow about sub)] cfg events == some ([.key "x"],[main,other]) &&
  heard [.inWindow .main (.inWindow about sub)] cfg events == some ([],[main,other]) &&
  heard [.inWindow about (.inWindow .main sub)] cfg events == some ([],[main,other]) &&
  single [.inWindow about (.inWindow .main sub)] cfg [letter] == some ([],false) &&
  single [.inWindow .main (.inWindow .main sub)] cfg [letter] == some ([.key "x"],false)

/-- Periods, frames and the appearance run as without a wrapper, even for a window that does not
exist, and a wrapped subscription before them does not move their timers. -/
private def shared (cfg : Cfg) : Bool := Id.run do
  let gone := WindowKey.named "gone"
  let plain : Subs := [.rawKeys fun _ => .none,.every 7 (.tick 1),.frames fun _ => .tick 2,
    .appearance fun _ => .tick 3]
  let wrapped : Subs := [.inWindow about (.rawKeys fun _ => .none),.inWindow gone (.every 7 (.tick 1)),
    .inWindow about (.inWindow gone (.frames fun _ => .tick 2)),.inWindow .main (.appearance fun _ => .tick 3)]
  let cfg := {cfg with host.interval := 5}
  let many (subs : Subs) := do
    let r ← (Headless.Multi.replay (board subs) cfg
      [.clock 5,.clock 7,.appearance {},.clock 14]).toOption
    return (r.machine.state.model,r.steps.back?.map fun (x : Headless.Multi.Sample Msg Empty) => x.output.plan.wakeAt,
      r.machine.state.global.commands.timers.entries.map Scheduler.Timer.recurring)
  let one (subs : Subs) := do
    let mut m ← (Headless.start (board subs) cfg).toOption
    for e in [HostInput.clock 5,.clock 7,.appearance {},.clock 14] do
      m ← (Headless.send (board subs) m e).toOption
    return (m.state.model,m.state.host.commands.timers.entries.map Scheduler.Timer.recurring)
  let some (told,_,timers) := many wrapped | return false
  let some (told1,timers1) := one wrapped | return false
  return many wrapped == many plain && one wrapped == one plain &&
    timers == [some (1,7)] && timers1 == [some (1,7)] &&
    [Msg.tick 1,.tick 2,.tick 3].all fun m => told.contains m && told1.contains m

/-- The subscription follows its key when the window closes and opens again, and follows the model. -/
private def reopened (cfg : Cfg) : Bool := Id.run do
  let p : Program (List Msg) Msg Empty Unit := {board [] with
    subscriptions := fun ms => if ms.length < 2 then [.inWindow about (.rawKeys fun _ => .key "first")]
      else [.inWindow .main (.rawKeys fun _ => .key "then")]}
  let .ok r := Headless.Multi.replay p cfg
    [.native other letter,.native other closing,.reopen about] | return false
  let some next := r.machine.state.roster.owner? about | return false
  let .ok r := Headless.Multi.send p r (.native main letter) | return false
  let .ok r := Headless.Multi.send p r (.native next letter) | return false
  let .ok r := Headless.Multi.send p r (.native next letter) | return false
  let .ok r := Headless.Multi.send p r (.native main letter) | return false
  return next.birth > other.birth &&
    r.machine.state.model == [.key "first",.key "first",.key "then"]

/-- Issue #32: which window an event came from. -/
def suite : Suite where
  name := "app.windowSubs"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse lim bytes | return ← expect "window subscription font" false
    let cfg : Cfg := {
      context := {fonts := .single face,constraints := .tight ⟨Len.ofPx 80,Len.ofPx 40⟩}
      target := {w := 80,h := 40}}
    let a ← expect "a click reaches only the subscription of its window" (clicks cfg)
    let b ← expect "a key reaches only the subscription of its window" (keys cfg)
    let c ← expect "a close request reaches only its window, and an unheard one closes it" (closes cfg)
    let d ← expect "nested wrappers need both keys" (nested cfg)
    let e ← expect "periods, frames and appearance ignore the wrapper" (shared cfg)
    let f ← expect "a wrapper follows the key and the model" (reopened cfg)
    return a+b+c+d+e+f

end Tests.App.WindowSubs
