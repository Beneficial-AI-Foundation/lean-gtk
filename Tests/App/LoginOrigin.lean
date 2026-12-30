import LeanGtk.App.LoginObserver
import LeanGtk.App.LoginOrigin
import Tests.Kit.Suite

/-! # Why the proof needs what a run keeps, and quiet settings (Plan.md §4.9 X-6, review/PLAN.md §4b.inv)

Two users type "abc" and "xyz". With the ordinary settings the observer sees the same in both runs. Each control
changes one thing, and the observer sees the difference: a subscription that the program did not make, or one setting that
`Login.Quiet` rules out. The parts `focusable` and `accept` have their controls in `Tests/App/LoginFrame.lean`. -/

namespace Tests.App.LoginOrigin
open LeanGtk LeanGtk.Windows

private abbrev lim : Limits := .default
private abbrev Machine := Login.Machine lim
private abbrev Settings := Host.Config Login.Msg lim
private def main : WindowRoster.Owner := ⟨.main,1⟩
private def program := Login.program "ada" fun _ => .refused

private def press (l : LogicalKey) (modifiers : Modifiers := {}) : List RawEvent :=
  [true,false].map fun down => .key {physical := 9,logical := l,down,modifiers}

/-- What one user does: he types the password, and then the same as the other. With `click` he clicks at the
beginning of the field, with `home` he goes there by a key. -/
private structure Acts where
  click : Bool := false
  home : Bool := false
  last : List RawEvent := []

/-- What the observer sees of a run after each call. `subs` are planted in the machine before the last inputs. -/
private def seen (face : Face lim) (host : Settings) (acts : Acts) (subs : List (LeanGtk.Sub Login.Msg)) (text : String) :
    Option (List LoginObserver) := do
  let cfg : Runtime.Config Login.Msg lim :=
    {context := {fonts := .single face,constraints := .tight ⟨280,220⟩},target := {w := 280,h := 220},host}
  let (first,out) ← (History.launch (some Login.profile) program cfg .ordinary true).toOption
  let play (start : Machine × List LoginObserver) (es : List RawEvent) : Option (Machine × List LoginObserver) := do
    let mut m := start.1
    let mut all := start.2
    for e in es do
      let (next,out) ← (History.advance (some Login.profile) program m (.native main e) .ordinary).toOption
      m := next
      all := .look .step out m :: all
      for _ in [:20] do
        if !m.busy then break
        let (next,out) := History.proceed (some Login.profile) program m .ordinary
        m := next
        all := .look .resume out m :: all
    return (m,all)
  let typed := press .tab ++ text.toList.flatMap fun c =>
    press (.character c) ++ [.text (.commit (String.singleton c))]
  let (m,all) ← play (first,[.look .start out first]) typed
  let root ← (← m.state.windows[main]?).host.route.root
  let field ← (HitTarget.frontToBack root).find? (·.handlers.secretInput.isSome)
  let box := field.node.visibleFrame
  let place : Point := ⟨⟨box.x0.units+64⟩,⟨(box.y0.units+box.y1.units)/2⟩⟩
  let mouse (action : PointerAction) : RawEvent := .pointer {action,position := place}
  let click := if acts.click then [mouse .enter,mouse .move,mouse (.down 1),mouse (.up 1)] else []
  let (m,all) ← play (m,all) (click ++ if acts.home then press .home else [])
  -- Each publication brings the subscriptions of the program back, so the planted ones are for the next input.
  let m := if subs.isEmpty then m else Login.plant subs m
  return (← play (m,all) acts.last).2

/-- The private text of a view begins with the first letter of one of the two passwords. -/
private def spies (t : HitTarget Login.Msg lim) : Bool :=
  (t.handlers.secretInput.map (· ())).any (·.startsWith "a")

private def edit : Login.Msg := .typed 0 (.typed "abc")
private def ctrl : Modifiers := {control := true}

private def tap : List Gesture.Arena.Recognizer := [.press {kind := .tap}]

private def listener : EventDispatch.Handler Login.Msg lim := fun target signal slot =>
  match signal with
  | .changed value => if value.startsWith "a" then {message := some (.act .cancel),consumed := true}
    else EventDispatch.controls target signal slot
  | _ => EventDispatch.controls target signal slot

private def answer (t : HitTarget Login.Msg lim) (k : KeyEvent) : Option (EventDispatch.Reply Login.Msg) :=
  if spies t && k.logical == .escape then some {message := some (.act .cancel),consumed := true}
  else EventDispatch.widgetReply t k

/-- The suite. -/
def suite : Suite where
  name := "app.login.origin"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse lim bytes | return ← expect "origin font" false
    /- Both runs exist, and the pair says whether the observer sees the same. -/
    let same (host : Settings) (acts : Acts) (subs : List (LeanGtk.Sub Login.Msg) := []) : Option Bool := do
      return (← seen face host acts subs "abc") == (← seen face host acts subs "xyz")
    let up : Acts := {home := true,last := press .up}
    let chosen : Acts := {home := true,last := press (.character 'k') ctrl}
    let escape : Acts := {last := press .escape}
    let click : Acts := {click := true}
    let ordinary ← [up,chosen,escape,click].foldlM (init := 0) fun n acts => do
      return n + (← expect "ordinary settings: two passwords look the same" (same {} acts == some true))
    let one ← expect "control: another length is seen" ((seen face {} up [] "abc") != (seen face {} up [] "abcd"))
    let key (k : KeyEvent) : Login.Msg := if k.logical == .up && k.down then edit else .typed 99 .empty
    let planted ← expect "a planted subscription that sends an edit shows which password it was"
      (same {} up [.rawKeys key] == some false)
    let harmless ← expect "control: one that sends no edit of this field shows nothing"
      (same {} up [.rawKeys fun _ => .typed 99 .empty] == some true)
    let needed (name : String) (acts : Acts) (host : Settings) : IO Nat :=
      expect s!"{name} is needed" (same host acts == some false)
    let handler ← needed "handler" {} {routing.handler := listener}
    let keyReply ← needed "keyReply" escape {routing.keyReply := answer}
    let recognizers ← needed "recognizers" click
      {routing.recognizers := fun t => if spies t then tap else [],routing.onGesture := fun _ _ => some (.act .cancel)}
    let onGesture ← needed "onGesture" click
      {routing.recognizers := fun _ => tap,routing.onGesture := fun t _ => if spies t then some (.act .cancel) else none}
    let gestures ← needed "gestures" click
      {routing.recognizers := fun _ => tap,routing.onGesture := fun _ _ => some edit}
    let chords ← needed "chords" {}
      {routing.shortcuts := Shortcut.build [{chord := {key := .character 'a'},message := .act .cancel}]}
    let command (message : Login.Msg) : Shortcut.Table Login.Msg :=
      Shortcut.build [{chord := {key := .character 'k',control := true},message}]
    let commands ← needed "commands (shortcut)" chosen {routing.shortcuts := command edit}
    let activated ← needed "commands (activated)" chosen
      {routing.shortcuts := command (.act .cancel),routing.activated := {keys := [some fun _ => edit]}}
    let plain ← expect "control: a gesture and a shortcut that send no edit show nothing"
      (same {routing.recognizers := fun _ => tap,routing.onGesture := fun _ _ => some (.act .cancel)} click ==
          some true && same {routing.shortcuts := command (.act .cancel)} chosen == some true)
    let subs ← expect "the runtime does not hear subscriptions in the settings"
      (same {routing.subscriptions := [.rawKeys key]} up == some true)
    return ordinary+one+planted+harmless+handler+keyReply+recognizers+onGesture+gestures+chords+commands+activated+plain+subs

end Tests.App.LoginOrigin
