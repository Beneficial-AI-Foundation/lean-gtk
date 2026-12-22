import LeanGtk.Backend.X11.Translate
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

/-- Translation, refresh, stream repair, scale, stale handles and synthetic rejection. -/
def suite : Suite where
  name := "x11.translate"
  run := do
    let a ← expect "keyboard repeat and mapping refresh" keyboard
    let b ← expect "pointer, scroll, clamp and repairs" pointer
    let c ← expect "window identity, scale and filtering" policies
    return a+b+c

end Tests.X11.Translate
