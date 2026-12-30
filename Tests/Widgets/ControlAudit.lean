import LeanGtk.A11y.Actions
import LeanGtk.App.Route
import LeanGtk.Widgets.Button
import LeanGtk.Widgets.Slider
import LeanGtk.Widgets.SecureField
import Tests.Kit.Suite

/-! # Cross-channel control audit on real widget layouts (Plan.md §4.9 X-2, X-8) -/

namespace Tests.Widgets.ControlAudit

open LeanGtk

private abbrev Fonts := LayoutFonts .default
private abbrev Root (μ : Type) := LaidOut μ .default

private def place {μ : Type} (fonts : Fonts) (v : View μ) : Result (Root μ) := do
  let t ← (build v.one).toLayout fonts
  return (← t.place .unbounded ⟨4,6⟩).root

private def key (k : LogicalKey) : RawEvent := .key (EventDispatch.press 0 k)

private def send {μ : Type} (t : Root μ) (events : List RawEvent) : List μ :=
  let cfg : Route.Config μ .default := {}
  (Route.batch cfg (Route.present cfg .empty 0 t).state 1 events).messages

private def names (fonts : Fonts) : Bool := Id.run do
  let blank := String.ofList [' ', '\t', Char.ofNat 0x00A0, Char.ofNat 0x200B, Char.ofNat 0x3000]
  if A11y.nonblank blank then return false
  for (v,name) in [(Button "Save" 1,"Save"),(Button blank 1,"Button"),
      (IconButton .plus blank 1,"Button"),((Icon .plus).onTap 1,"Button"),
      ((Text "Send").onTap 1,"Send")] do
    let .ok t := place fonts (v.accessibilityLabel blank) | return false
    let e := A11y.describe none {} t
    if e.role != .button || e.name != name then return false
    let .ok (.message 1) := A11y.perform t t.id .activate | return false
    for k in [LogicalKey.enter,.space] do
      if send t [key .tab,key k] != [1] then return false
  return true

private def rangeParity (fonts : Fonts) : Bool := Id.run do
  let .ok t := place fonts (Slider "Volume" ⟨14,id⟩ 0 30 1 120) | return false
  let pos : Point := ⟨64,14⟩
  let pointer := fun action => RawEvent.pointer {action,position := pos}
  let scroll : ScrollEvent := {position := pos,delta := ⟨0,-40⟩}
  let actions : List (A11y.Action × List RawEvent × Rat) :=
    [(.minimum,[key .tab,key .home],0),(.maximum,[key .tab,key .end],30),
     (.pageUp,[key .tab,key .pageUp],24),(.pageDown,[key .tab,key .pageDown],4),
     (.point pos,[pointer (.down 1)],15),(.wheel scroll.delta,[pointer .enter,.scroll scroll],15),
     (.increment,[key .tab,key .right],15),(.decrement,[key .tab,key .down],13)]
  for (a,events,expected) in actions do
    let .ok (.message m) := A11y.perform t t.id a | return false
    if m != expected || send t events != [m] ||
        (A11y.perform t t.id a {secure := fun _ => true}).isOk then return false
  let .ok low := place fonts (Slider "Volume" ⟨(0 : Rat),id⟩ 0 30 1) | return false
  return !(A11y.perform low low.id .minimum).isOk &&
    !(A11y.perform low low.id .pageDown).isOk

private def edits (fonts : Fonts) : Bool := Id.run do
  let b : Binding String String := ⟨"",id⟩
  for (v,name) in [(TextField.singleLine " " b,"Text field"),(SecureField "" b,"Password")] do
    let .ok t := place fonts (v.accessibilityLabel "") | return false
    -- Assistive technology cannot set a password, and the error is the same for every value.
    let set (value : String) := match A11y.perform t t.id (.setValue value) with
      | .ok (.message text) => text
      | .ok (.focus _) => "focus"
      | .error e => toString e
    let refusal := toString (Error.unsupported "unavailable accessibility action")
    let plain := t.source.handlers.secretInput.isNone
    if (A11y.describe none {} t).name != name || plain != (name == "Text field") ||
        ["Tea","","x"].any (fun s => set s != if plain then s else refusal) ||
        send t [key .tab,.text (.commit "Tea")] != ["Tea"] then return false
  return true

/-- Names, all discrete adjustments, continuous samples and editor changes. -/
def suite : Suite where
  name := "widgets.control-audit"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/Inter-Regular.ttf"
    let .ok face := Face.parse .default bytes | return ← expect "audit font" false
    let fonts := LayoutFonts.single face
    let a ← expect "blank overrides and image-only controls" (names fonts)
    let b ← expect "adjustments and protected samples" (rangeParity fonts)
    let c ← expect "plain and protected editor parity" (edits fonts)
    return a+b+c

end Tests.Widgets.ControlAudit
