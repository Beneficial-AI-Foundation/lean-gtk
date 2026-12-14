import LeanGtk.Widgets.Progress
import LeanGtk.Widgets.Stepper
import LeanGtk.A11y.Actions
import LeanGtk.App.Route
import LeanGtk.Tree.Paint
import Tests.Kit.Suite

/-! # Adjustments, endpoint actions and indicators (Plan.md §4.9, §5.5) -/

namespace Tests.Widgets.Adjustment

open LeanGtk

private abbrev Fonts := LayoutFonts .default
private abbrev Root := LaidOut Rat .default
private abbrev Cfg := Route.Config Rat .default

private def place (fonts : Fonts) (v : View Rat) : Result Root := do
  let t ← (build v.one).toLayout fonts
  return (← t.place .unbounded ⟨4,6⟩).root

private def key (k : LogicalKey) : RawEvent :=
  .key {physical := 0,logical := k,down := true}

private def ptr (a : PointerAction) (x : Len) : RawEvent :=
  .pointer {action := a,position := ⟨x,14⟩}

private def send (root : Root) (events : List RawEvent) :=
  let cfg : Cfg := {}
  Route.batch cfg (Route.present cfg .empty 0 root).state 1 events

private def rangeChecks : Bool :=
  let r := Slider.range 10 0 3
  r.adjust 10 .decrement == some 9 && r.adjust 9 .increment == some 10 &&
    r.adjust 9 (.point ⟨109,1⟩ ⟨120,20⟩) == some 10 &&
    r.adjust 9 (.point ⟨10,1⟩ ⟨120,20⟩) == some 0 &&
    r.adjust 3 .pageUp == some 10 && r.adjust 3 .pageDown == some 0 &&
    r.adjust 3 (.wheel ⟨0,0⟩) == none && (Slider.range 0 0 0).adjust 5 .increment == none &&
    Stepper.adjust (-9) 3 2 (-1) .increment == some 1 &&
    Stepper.adjust 10 0 3 10 .decrement == some 9

private def slider (fonts : Fonts) : Bool := Id.run do
  let .ok t := place fonts (Slider "Volume" ⟨4,id⟩ 0 10 1 120) | return false
  let .ok (.message inc) := A11y.perform t t.id .increment | return false
  let .ok (.message dec) := A11y.perform t t.id .decrement | return false
  let .ok focused := t.paint .one {focused := some t.id} | return false
  let [.clip .., .border ..] := focused.root.own | return false
  let a := A11y.describe none {} t
  if inc != 5 || dec != 3 || a.role != .slider || a.name != "Volume" ||
      a.value != some (toString (4 : Rat)) || !decide (Target.Meets t.box.size) then return false
  for (k,n) in [(LogicalKey.right,inc),(.left,dec),(.home,0),(.end,10),
      (.up,inc),(.down,dec),(.pageUp,10),(.pageDown,0)] do
    if (send t [key .tab,key k]).messages != [n] then return false
  let wheel : RawEvent := .scroll {position := ⟨14,10⟩,delta := ⟨0,-48⟩}
  let drag := send t [ptr (.down 1) 64,ptr .move 250,ptr (.up 1) 250]
  let back := send t [ptr (.down 1) 64,ptr .move 54,ptr (.up 1) 54]
  let .ok off := place fonts ((Slider "Volume" ⟨4,id⟩ 0 10 1).disabled) | return false
  return back.messages == [inc,4] && drag.messages == [inc,10] && drag.state.grab.isNone &&
    (send t [ptr .enter 64,ptr .move 64]).messages.isEmpty && (send t [ptr .enter 14,wheel]).messages == [inc] &&
    !(A11y.perform off off.id .increment).isOk && (send off [key .tab,key .right]).messages.isEmpty

private def stepper (fonts : Fonts) : Bool := Id.run do
  let .ok t := place fonts (Stepper "Copies" ⟨1,fun x => x⟩ 1 5 2) | return false
  let some minus := t.locate [1] | return false
  let some plus := t.locate [3] | return false
  let .ok (.message a) := A11y.perform t t.id .increment | return false
  let .ok (.message b) := A11y.perform t plus.id .activate | return false
  let keys := send t [key .tab,key .up]
  let space := send t [key .tab,key .tab,key .space]
  return a == 3 && a == b && (A11y.describe none {} t).role == .spinButton &&
    (A11y.describe none {} minus).disabled && !(A11y.perform t minus.id .activate).isOk &&
    !(A11y.perform t t.id .decrement).isOk && keys.messages == [a] && space.messages == [a] &&
    space.state.focus == some plus.id

private def indicators (fonts : Fonts) : Bool := Id.run do
  for (v,p) in [(ProgressView "Files" 3 4,"75%"),(Gauge "Load" 2,"100%"),
      (ProgressView "Empty" 5 0,"0%"),(Gauge "Missing" (-1),"0%")] do
    let .ok t := place fonts v | return false
    let .ok out := t.paint | return false
    let item := A11y.describe none {} t
    if item.role != .progressBar || item.value != some p || !item.actions.isEmpty ||
        out.root.children.size != 2 || decide out.visualBounds.IsEmpty then return false
  return true

/-- Use routed native events and accessibility actions on the same installed geometry. -/
def suite : Suite where
  name := "widgets.adjustment"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse .default bytes | return ← expect "adjustment font" false
    let fonts := LayoutFonts.single face
    let a ← expect "reversed range and endpoint snapping" rangeChecks
    let b ← expect "slider drag, keyboard, wheel and accessibility" (slider fonts)
    let c ← expect "stepper actions and disabled endpoints" (stepper fonts)
    let d ← expect "indicator presentation values" (indicators fonts)
    return a + b + c + d

end Tests.Widgets.Adjustment
