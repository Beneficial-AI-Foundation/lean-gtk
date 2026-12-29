import LeanGtk.App.Route
import LeanGtk.Event.SecureAction
import Tests.Kit.Suite

/-! # Native input to application messages (Plan.md §3.3, §4.6, §4.7, §4.11) -/

namespace Tests.App.Route

open LeanGtk

private abbrev Cfg := Route.Config Nat .default
private abbrev Win := Route.State Nat .default
private abbrev Tree := LaidOut Nat .default

private def placed (r : Retained Nat) (x : Len) : Tree :=
  { source := r, env := {}, style := {}, origin := ⟨x,0⟩, box := {size := ⟨10,10⟩}
    paragraph := none, textOrigin := ⟨x,0⟩, clip := none, children := #[] }

private def scene (button : Nat := 1) (text : String := "") : Tree :=
  let control : Node Nat :=
    { kind := .button
      handlers := { onTap := some button, onHover := some fun b => if b then 11 else 21 } }
  let field : Node Nat :=
    { kind := .textField, props.text := text
      handlers.onChange := some fun str => 100 + str.length }
  let root := build { Node.group #[control,field] with
    handlers := { onAppear := some 88, onDisappear := some 89 } }
  let children := root.children.mapIdx fun i r => placed r (if i == 0 then 0 else 12)
  { placed root 0 with children, box.size := ⟨22,10⟩ }

private def initial : Win := (Route.present {} .empty 0 (scene 1)).state

private def pointer (action : PointerAction) (x : Len := 2) : RawEvent :=
  .pointer { action, position := ⟨x,3⟩ }

private def key (logical : LogicalKey) (modifiers : Modifiers := {}) : RawEvent :=
  .key { physical := 0, logical, down := true, modifiers }

private def clicks : Bool :=
  let cfg : Cfg := { subscriptions := [.activated (fun _ a => 300 + a.serial),
    .windowEvents (fun _ => 700)] }
  let a := Route.batch cfg initial 5 [pointer .enter,pointer (.down 1),
    pointer (.down 1),pointer (.up 1),pointer (.up 1)]
  let b := Route.batch cfg a.state 3 [pointer (.down 1),.window (.focus false)]
  a.messages == [11,300,1,301] && a.events.length == 3 && a.state.focus.isSome &&
    a.state.grab.isNone && b.messages == [302,21,700] && b.state.activation.now == 5 &&
    b.state.activation.issued == 3 && b.state.focus.isNone && b.state.grab.isNone &&
    b.state.hover.isNone && b.state.stream.held.isEmpty && b.errors.isEmpty

private def editing : Bool := Id.run do
  let cfg : Cfg := { shortcuts := Shortcut.build [
    {chord := {key := .character 'a', control := true}, message := 999},
    {chord := {key := .function 2}, message := 55}] }
  let a := Route.batch cfg initial 0 [key .tab,key .space,key .tab,.text (.preedit "?" 1)]
  let some ed := a.state.editor | return false
  let b := Route.batch cfg a.state 1 [.text (.commit "Ada"),key (.character 'a') {control := true},
    .text (.commit "Z"),key (.function 2)]
  let some field := b.state.editor | return false
  let c := Route.present cfg b.state 2 (scene 1 "Z")
  let d := Route.batch cfg c.state 3 [key .backspace,key .tab {shift := true},key .enter]
  let e := Route.native {cfg with subscriptions := [.rawKeys (fun _ => 90)]}
    d.state 4 (key (.character 'a') {control := true})
  return a.messages == [1] && ed.input.composition.isSome && ed.input.buffer.text == "" &&
    b.messages == [103,101,55] && field.input.buffer.text == "Z" &&
    d.messages == [100,1] && d.state.editor.isNone && e.messages == [999,90]

private def replacement : Bool := Id.run do
  let a := Route.present ({} : Cfg) .empty 0 (scene 1)
  let down := Route.native {} a.state 1 (pointer (.down 1))
  let some held := down.state.grab | return false
  let ticket : Lifecycle.Ticket := ⟨7,held.recipient.owner⟩
  let b := Route.present {} down.state 2 (scene 9)
  let up := Route.native {} b.state 3 (pointer (.up 1))
  let hiddenRoot :=
    { scene 1 with style.hidden := true
                   children := (scene 1).children.map fun t => {t with style.hidden := true} }
  let hidden := Route.present {} down.state 2 hiddenRoot
  let closed := Route.close {} down.state
  let again := Route.present {} closed.state 5 (scene 1)
  return a.messages == [88] && b.state.grab.isSome && up.messages == [9] &&
    hidden.state.grab.isNone && hidden.state.focus.isNone && closed.messages == [21,89] &&
    Lifecycle.deliver b.state.session ticket 42 == some 42 &&
    Lifecycle.deliver again.state.session ticket 42 == none

private def gestures : Bool :=
  let cfg : Cfg := { recognizers := fun _ => [.press {kind := .longPress, threshold := 5}]
                     onGesture := fun _ _ => some 81 }
  let a := Route.native cfg initial 2 (pointer (.down 1))
  let b := Route.clock cfg a.state 7
  let c := Route.native cfg b.state 8 (pointer (.up 1))
  let drag := Route.batch {cfg with recognizers := fun _ => [.drag 64]} initial 3
    [pointer .enter,pointer (.down 1),pointer .move 5,pointer (.up 1) 5]
  let hovering := Route.batch {cfg with recognizers := fun _ => [.hover]} initial 3
    [pointer .enter,pointer .move 5,pointer .leave]
  Route.deadline a.state == some 7 && b.messages == [81] && c.messages.isEmpty &&
    c.state.grab.isNone && drag.messages == [11,81,81] && hovering.messages == [11,81,81,21,81]

private def gate : Bool :=
  let cfg : Route.Config Nat .default Nat :=
    { secure := fun id => id.kind == .button
      observe := fun n _ _ p => if p.isSome then n + 1 else 0
      permit := fun n _ _ _ _ => n ≥ 3 }
  let s := (Route.present cfg (.initial 0) 0 (scene 1)).state
  let a := Route.batch cfg s 1 [pointer (.down 1),pointer (.up 1)]
  let b := Route.batch cfg a.state 2 [pointer (.down 1),pointer (.up 1),key .enter]
  let c := Route.present {cfg with secure := fun id => id.kind == .group} s 3 (scene 1)
  let d := Route.batch {cfg with secure := fun id => id.kind == .group}
    c.state 4 [pointer (.down 1),pointer (.up 1)]
  a.messages == [11] && a.state.grab.isNone && b.messages == [1] && d.messages == [11]

private def secureTiming : Bool :=
  let cfg : Route.Config Nat .default SecureAction.State :=
    { secure := fun id => id.kind == .button
      observe := SecureAction.observe
      permit := SecureAction.permit }
  let s := (Route.present cfg (.initial {}) 0 (scene 1)).state
  let entered := Route.native cfg s 0 (pointer .enter)
  let delay := Limits.default.secureDelay
  let early := Route.native cfg entered.state (delay - 1) (pointer (.down 1))
  let lateRelease := Route.native cfg early.state delay (pointer (.up 1))
  let accepted := Route.batch cfg lateRelease.state delay
    [pointer (.down 1), pointer (.up 1), key .enter]
  let away := Route.native cfg accepted.state (delay + 1) (pointer .move 15)
  let back := Route.batch cfg away.state (2 * delay)
    [pointer .move, pointer (.down 1), pointer (.up 1)]
  entered.messages == [11] && early.messages.isEmpty && lateRelease.messages.isEmpty &&
    accepted.messages == [1] && away.messages == [21] && back.messages == [11]

/-! ## A held press on a protected target (§4.6 H-4, H-8; review/PLAN.md §6, acceptance) -/

private abbrev Guard := Route.Config Nat .default SecureAction.State

private def guarding (secure : NodeId → Bool) : Guard :=
  { secure, observe := SecureAction.observe, permit := SecureAction.permit }

/-- The pointer enters at 0, and at the end of the rest there is a press, this step, and a release much later. -/
private def holds (first second : NodeId → Bool)
    (between : Guard → Route.State Nat .default SecureAction.State → Route.State Nat .default SecureAction.State) :
    List Nat × List Nat :=
  let delay := Limits.default.secureDelay
  let s := (Route.present (guarding first) (.initial {}) 0 (scene 1)).state
  let s := (Route.native (guarding first) s 0 (pointer .enter)).state
  let down := Route.native (guarding first) s delay (pointer (.down 1))
  let s := between (guarding second) down.state
  let up := Route.native (guarding second) s (20*delay) (pointer (.up 1))
  -- And one more click. It needs no new rest if the pointer has rested all the time.
  let again := Route.batch (guarding second) up.state (20*delay) [pointer (.down 1),pointer (.up 1)]
  (up.messages.filter (· < 10),again.messages.filter (· < 10))

private def policies : List (String × Bool) :=
  let none' : NodeId → Bool := fun _ => false
  let button : NodeId → Bool := fun id => id.kind == .button
  let group : NodeId → Bool := fun id => id.kind == .group
  let same := fun cfg s => (Route.present cfg s Limits.default.secureDelay (scene 1)).state
  let lost := fun cfg s => (Route.cancelPointer cfg s Limits.default.secureDelay).state
  let chord := fun cfg s =>
    (Route.batch cfg s Limits.default.secureDelay [pointer (.down 3),pointer (.up 3)]).state
  [ ("an approved press survives a new view",holds button button same == ([1],[1])),
    ("and so does a press without protection",holds none' none' same == ([1],[1])),
    -- Catches a repair that does not ask for the approval.
    ("a press that was not approved ends when its button becomes protected",
      holds none' button same == ([],[1])),
    -- Catches a repair that does not look at the views around the button.
    ("a press ends when a view around its button becomes protected",holds button group same == ([],[])),
    ("another mouse button does not end the press",holds button button chord == ([1],[1])),
    -- The rest is gone too: the pointer has to come again.
    ("a lost pointing device ends the press and the rest",holds button button lost == ([],[])) ]

/-- A long click with the right button is approved too, but it is no tap and approves nothing else. -/
private def secondary : Bool :=
  let cfg := guarding fun id => id.kind == .button
  let delay := Limits.default.secureDelay
  let play := fun time buttons =>
    let s := (Route.present cfg (.initial {}) 0 (scene 1)).state
    let s := (Route.native cfg s 0 (pointer .enter)).state
    (Route.batch cfg s time (buttons.map pointer)).messages
  let mixed := [.down 3,.down 1,.up 3,.up 1]
  play delay mixed == [] && play delay (mixed ++ [.down 1,.up 1]) == [1] &&
    play (delay-1) (mixed ++ [.down 1,.up 1]) == [] && play (delay-1) [.down 1,.down 3,.up 1,.up 3] == []

/-- The program ends a window by `close`, and no event of the display comes first that would let go. This
catches an end that does not tell the holder, tells it twice, or leaves the rest behind. -/
private def ends : Bool :=
  let button : NodeId → Bool := fun id => id.kind == .button
  let handler : EventDispatch.Handler Nat .default := fun target signal slot =>
    if slot.phase == .bubble && slot.node.id == target && (signal matches .cancel _) then {message := some 5}
    else EventDispatch.controls target signal slot
  let cfg : Guard := {guarding button with handler}
  let delay := Limits.default.secureDelay
  let s := (Route.present cfg (.initial {}) 0 (scene 1)).state
  let s := (Route.native cfg s 0 (pointer .enter)).state
  let held := (Route.native cfg s delay (pointer (.down 1))).state
  let closed := fun s => (Route.close cfg s).messages.filter (· < 10)
  held.grab.isSome && held.gate.dwell.isSome && closed held == [5] && closed s == [] &&
    (Route.close cfg held).state.gate.dwell.isNone

/-- The approval of a press ends with the press. This catches a release or a cancellation that leaves it. -/
private def approval : Bool :=
  let cfg := guarding fun id => id.kind == .button
  let delay := Limits.default.secureDelay
  let s := (Route.present cfg (.initial {}) 0 (scene 1)).state
  let s := (Route.native cfg s 0 (pointer .enter)).state
  let after := fun time events => (Route.batch cfg s time events).state.approved.isSome
  after delay [pointer (.down 1)] && !after (delay-1) [pointer (.down 1)] &&
    !after delay [pointer (.down 1),pointer (.up 1)] &&
    !after delay [pointer (.down 1),.window (.focus false)]

/-- Exercise validator repairs, controls, edit priority, lifetimes, arenas and gates. -/
def suite : Suite where
  name := "app.route"
  run := do
    let a ← expect "validated pointer and activation order" clicks
    let b ← expect "keyboard, IME, selection and shortcut priority" editing
    let c ← expect "changed handlers, removal and lifetime rejection" replacement
    let d ← expect "gesture competition, clock and hover" gestures
    let e ← expect "press gate, keyboard and protected ancestors" gate
    let f ← expect "secure dwell at press, late release and interrupted visibility" secureTiming
    let mut bad := a + b + c + d + e + f
    for (name,ok) in policies do bad := bad + (← expect s!"a held protected press: {name}" ok)
    bad := bad + (← expect "a held protected press: the right button approves no click" secondary)
    bad := bad + (← expect "a held protected press: a window that the program ends" ends)
    return bad + (← expect "a held protected press: the approval ends with it" approval)

end Tests.App.Route
