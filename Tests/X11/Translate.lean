import LeanGtk.Backend.X11.Translate
import LeanGtk.Backend.Headless
import LeanGtk.View.Primitives
import LeanGtk.View.Modifiers
import Tests.Kit.Suite

/-! # X11 event translation (Plan.md §4.10 B-6, §4.6 H-3) -/

namespace Tests.X11.Translate
open LeanGtk LeanGtk.X11 LeanGtk.X11.Translate LeanGtk.X11.Wire

private def h : Ids.Handle := ⟨22,.window,1⟩
private def initial : Translate.State := {window := h, scale := ⟨2,by decide⟩}
private def pos : EventLocation := ⟨100,1,22,0,0,0,20,-4,1⟩
private def msg (code : UInt8) (data : EventData) (sent := false) : Client.Message :=
  .window h 2 ⟨code,sent,some 2,data⟩

private def info : Setup.Info :=
  ⟨1,256,15,0,{},65535,false,false,32,32,8,9,#[⟨24,32,32⟩],#[]⟩

private def keys : ReplyData := .keyboardMapping 2 #[0x61,0x41,0x0101f308,0]

private def keyboard : Bool := Id.run do
  let .ok s := initial.install info 0 keys (.modifierMapping 0 {}) | return false
  let press := msg 2 (.key true 8 pos true)
  let a := step .default s press
  let [.key k,.text (.commit "A")] := a.events | return false
  let release := step .default a.state (msg 3 (.key false 8 pos true))
  let [.key up] := release.events | return false
  let [.key again,.text _] := (step .default release.state press).events | return false
  let focusLoss := step .default a.state (msg 10 (.focus false 22 0 0))
  let [.key fresh,.text _] := (step .default focusLoss.state press).events | return false
  let ctrl := msg 2 (.key true 8 {pos with state := 4} true)
  let [.key shortcut] := (step .default s ctrl).events | return false
  let rainbow := msg 2 (.key true 9 pos true)
  let [.key _,.text (.commit "🌈")] := (step .default s rainbow).events | return false
  let [.key _] := (step {Limits.default with paragraphBytes := 3} s rainbow).events
    | return false
  let notify := step .default s (.mapping 2 ⟨34,false,some 2,.mapping 1 8 2⟩)
  let .ok stale := notify.state.install info 0 keys (.modifierMapping 0 {}) | return false
  return k.down && !k.repeat && !up.down && again.repeat && !fresh.repeat &&
    shortcut.modifiers.control && notify.refresh && stale.keymap.isNone &&
    (step .default stale press).events.isEmpty && !(stale.install info 1 keys keys).isOk

private def pointer : Bool := Id.run do
  let enter := step .default initial (msg 7 (.crossing true 0 0 pos true true))
  let [.pointer p] := enter.events | return false
  let wheel := step .default initial (msg 4 (.button true 4 pos true))
  let [.scroll scroll] := wheel.events | return false
  let stop := step .default initial (msg 5 (.button false 4 pos true))
  let tiny := {Limits.default with side := 1}
  let [.pointer move] := (step tiny initial (msg 6 (.motion false pos true))).events
    | return false
  let press := step .default initial (msg 4 (.button true 1 pos true))
  let loss := step .default initial (msg 18 (.unmap 22 22 false))
  let batch := Validator.run .default {} (enter.events ++ press.events ++ loss.events)
  return p.position == ⟨10,-2⟩ && p.modifiers.shift && scroll.delta == ⟨0,-48⟩ &&
    stop.events.isEmpty && move.position == ⟨1,-1⟩ && batch.state.held.isEmpty &&
    !batch.state.inside && (batch.events.filter (·.synthetic)).length == 2

private def policies : Bool := Id.run do
  let raw : ByteArray := ⟨#[12,0,2,0,22,0,0,0] ++ Array.replicate 24 0⟩
  let .ok expose := ServerEvent.decode .default raw | return false
  let resize := msg 22 (.configure 22 22 0 ⟨0,0,90,80,0⟩ false)
  let [.window (.resized size)] := (step .default initial resize).events | return false
  let ignored := fun m => (step .default initial m).events.isEmpty
  return size == ⟨45,40⟩ &&
    (step .default initial (.window h 2 expose)).events == [.window .expose] &&
    ignored (.window h 0 expose) && ignored (.window {h with birth := 2} 2 expose) &&
    ignored (msg 2 (.key true 8 pos true) true) && ignored (msg 4 (.button true 1 pos true) true) &&
    ignored (msg 6 (.motion false pos false)) && ignored (msg 36 (.unknown 0 {})) &&
    ignored (msg 33 (.clientMessage 22 3 (.words 1 2 3 4 5)) true) &&
    ignored (msg 12 (.expose 22 ⟨1,2,3,4⟩ 1))

-- Keymap uses actual X11 Multi_key, apostrophe, e, dead_acute and j.
private def composeStart : Option Translate.State := do
  let keys := ReplyData.keyboardMapping 1 #[0xff20,39,101,0xfe51,106,0xff08,0xff09,0xff1b]
  (initial.install {info with maxKeycode := 15} 0 keys (.modifierMapping 0 {})).toOption

private def press (s : Translate.State) (code : UInt8) (down := true) : Translate.Batch :=
  step .default s (msg (if down then 2 else 3) (.key down code {pos with state := 0} true))

private def controls : Bool := Id.run do
  let some s := composeStart | return false
  let first := press s 8
  let released := press first.state 8 false
  let mid := press released.state 9
  let again := press mid.state 9
  let cancel := press again.state 13
  let lost := step .default mid.state (msg 10 (.focus false 22 0 0))
  let pointer := step .default mid.state (msg 4 (.button true 1 pos true))
  let remap := step .default mid.state (.mapping 2 ⟨34,false,some 2,.mapping 1 8 2⟩)
  let fake := step .default mid.state (.mapping 2 ⟨34,true,some 2,.mapping 1 8 2⟩)
  let [.key up] := released.events | return false
  let [.key held] := again.events | return false
  let [.text .cancel,.pointer _] := pointer.events | return false
  let [.key _,.text (.commit "e")] := (press lost.state 10).events | return false
  return !up.down && released.state.compose == .multi && held.repeat &&
    again.state.compose == .prefixKey 39 && cancel.state.compose == .idle &&
    pointer.state.compose == .idle && lost.state.compose == .idle &&
    remap.events == [.text .cancel] && remap.refresh && remap.state.compose == .idle &&
    fake.events.isEmpty && fake.state.compose == mid.state.compose

private def limits := {Limits.default with eventQueue := 2,msgsPerFrame := 1}
private inductive Message where
  | value (s : String)
  | raw (code : UInt32)
  | swap
  deriving DecidableEq, Repr

private abbrev App := Program (Bool × String) Message Empty Unit
private abbrev Cfg := Runtime.Config Message limits
private def owner : WindowRoster.Owner := ⟨.main,1⟩
private def tab : RawEvent := .key {physical := 2,logical := .tab,down := true}

-- Two raw observers and a change callback overflow the two-entry FIFO.
-- Force one message per step so the commit must survive retry and pump.
private def app (replace := false) : App where
  init := ((false,""),[])
  update msg model := (match msg with
    | .value s => ((model.1,s),[])
    | .swap => ((true,""),[])
    | .raw _ => (model,[]))
  subscriptions _ := [.rawKeys (fun k =>
      if replace && k.composition == .start then .swap else .raw k.physical),
    .rawKeys (fun k => .raw k.physical)]
  scene model := Window "compose" ((TextField "Name" ⟨model.2,.value⟩).id
    (if model.1 then "new" else "old"))

private def completed (cfg : Cfg) (first : UInt8) (mid : Option UInt8) (last : UInt8)
    (expected : String) : Bool := Id.run do
  let some s := composeStart | return false
  let a := press s first
  let b := (mid.map (press a.state ·)).getD {state := a.state}
  let c := press b.state last
  let [.key start] := a.events | return false
  let [.key finish] := c.events | return false
  let inputs := (tab :: a.events ++ b.events).map (Windows.Input.native owner)
  let .ok ready := Headless.Multi.replay app cfg inputs | return false
  let some st := ready.machine.state.lookup .main | return false
  let some ed := st.host.route.editor | return false
  let .ok done := Headless.Multi.send app ready (.native owner (.key finish)) | return false
  let some result := done.machine.state.lookup .main | return false
  let some after := result.host.route.editor | return false
  let msgs := done.steps.toList.flatMap fun sample => sample.output.processed.map Prod.snd
  return start.composition == .start && finish.composition == .continuation &&
    ed.input.composition.isSome && ed.input.history.length == 0 && ed.input.buffer.text.isEmpty &&
    after.compose == .idle && after.input.composition.isNone && after.input.history.length == 1 &&
    after.input.buffer.text == expected && done.machine.state.model.2 == expected &&
    done.steps.size == 3 && msgs == [.value expected,.raw last.toUInt32,.raw last.toUInt32] &&
    done.steps.all (·.output.errors.isEmpty)

private def replaced (cfg : Cfg) : Bool := Id.run do
  let some s := composeStart | return false
  let a := press s 11
  let b := press a.state 10
  let inputs := (tab :: a.events ++ [tab] ++ b.events).map (Windows.Input.native owner)
  let .ok done := Headless.Multi.replay (app true) cfg inputs | return false
  let some result := done.machine.state.lookup .main | return false
  let some ed := result.host.route.editor | return false
  return done.machine.state.model == (true,"") && ed.input.history.length == 0 &&
    ed.compose == .idle && ed.input.composition.isNone

/-- Translation, refresh, stream repair, scale, stale handles and synthetic rejection. -/
def suite : Suite where
  name := "x11.translate"
  run := do
    let a ← expect "keyboard repeat and mapping refresh" keyboard
    let b ← expect "pointer, scroll, clamp and repairs" pointer
    let c ← expect "window identity, scale and filtering" policies
    let d ← expect "Compose interruption, repeat, focus, pointer and mapping" controls
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse limits bytes | return a+b+c+d+(← expect "compose font" false)
    let cfg : Cfg := {context := {fonts := .single face,constraints := .tight ⟨100,40⟩}
                      target := {w := 100,h := 40}}
    let e ← expect "Multi_key under backpressure" (completed cfg 8 (some 9) 10 "é")
    let f ← expect "dead key multi-scalar commit as one edit" (completed cfg 11 none 12 "j́")
    let g ← expect "a replacement editor never inherits an in-progress key" (replaced cfg)
    return a+b+c+d+e+f+g

end Tests.X11.Translate
