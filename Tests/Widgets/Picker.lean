import LeanGtk.Widgets.Picker
import LeanGtk.App.Route
import LeanGtk.A11y.Actions
import LeanGtk.Tree.Paint
import Tests.Kit.Suite

/-! # Picker layout, gestures, keyboard and accessibility (Plan.md §4.9, §5.5) -/

namespace Tests.Widgets.Picker
open LeanGtk

private abbrev Root := LaidOut Nat .default
private abbrev Fonts := LayoutFonts .default
private def items : Array (Nat × String) := #[(10,"One"),(20,"Two"),(30,"Three")]

private def view (style : PickerStyle) (options := items) (value : Nat := 20) : View Nat :=
  LeanGtk.Picker "Count" ⟨value,id⟩ options style (some Storable.encode)

private def layout (fonts : Fonts) (v : View Nat) : Result Root := do
  let tree ← (build v.one).toLayout fonts
  return (← tree.place .unbounded).root

private def send (t : Root) (events : List RawEvent) : List Nat :=
  let cfg : Route.Config Nat .default := {}
  let s := (Route.present cfg .empty 0 t).state
  (Route.batch cfg s 1 events).messages

private def key (k : LogicalKey) : RawEvent :=
  .key {physical := 0,logical := k,down := true}

private def click (t : Root) : List RawEvent :=
  let p : Point := ⟨t.frame.x0 + 8,t.frame.y0 + 8⟩
  [.pointer ⟨.enter,p,{},none⟩,.pointer ⟨.down 1,p,{},none⟩,.pointer ⟨.up 1,p,{},none⟩]

private def checkStyle (fonts : Fonts) (style : PickerStyle) : Bool := Id.run do
  let .ok root := layout fonts (view style) | return false
  let some first := root.locate [1,0] | return false
  let some second := root.locate [1,1] | return false
  let some third := root.locate [1,2] | return false
  if style == .segmented then
    if first.frame.x1 != second.frame.x0 || second.frame.x1 != third.frame.x0 then return false
  else if first.frame.y1 ≥ second.frame.y0 || second.frame.y1 ≥ third.frame.y0 then return false
  if (Focus.Scope.ofTree root).order != [first.id,second.id,third.id] then return false
  for n in [first,second,third] do
    if n.frame.width < 24 || n.frame.height < 24 then return false
    if n.source.props.draw.isSome != (n.id == second.id) then return false
  let .ok _ := root.paint | return false
  let .ok (.message 30) := A11y.perform root third.id .activate | return false
  let desc := A11y.describe none {} second
  if desc.name != "Two" || desc.role != .radioButton || desc.checked != some true ||
      (A11y.describe none {} root).value != some "Two" then return false
  for (k,v) in [(LogicalKey.right,30),(.left,10),(.home,10),(.end,30),(.enter,10),(.space,10)] do
    if send root [key .tab,key k] != [v] then return false
  let .ok off := layout fonts ((view style).disabled) | return false
  let .ok reordered := layout fonts (view style items.reverse) | return false
  let some moved := reordered.locate [1,2] | return false
  return moved.id == first.id && send root (click third) == [30] &&
    send root [key .tab,key .tab,key .tab,key .space] == [30] &&
    (send off [key .tab,key .enter]).isEmpty && (send off (click third)).isEmpty

private def edges : Bool := Id.run do
  let opts : Array (Nat × String) := #[(5," "), (5,"Again")]
  let duplicate := Picker.choices (μ := Nat) ⟨5,id⟩ opts .inline none
  let absent := Picker.choices (μ := Nat) ⟨6,id⟩ opts .segmented none
  let some first := duplicate[0]? | return false
  let some second := duplicate[1]? | return false
  let some other := absent[1]? | return false
  return first.props.label == "Option" && first.props.checked == some true &&
    second.props.checked == some false && absent.all (·.props.checked == some false) &&
    other.handlers.onAdjust.bind (· .increment) == some 5 &&
    (Picker.choices (μ := Nat) ⟨6,id⟩ #[] .inline none).isEmpty

/-- Both picker styles use real hit testing, focus traversal, dispatch and layout. -/
def suite : Suite where
  name := "widgets.picker"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/Inter-Regular.ttf"
    let .ok face := Face.parse .default bytes | return ← expect "picker layout font" false
    let fonts := LayoutFonts.single face
    let a ← expect "inline picker" (checkStyle fonts .inline)
    let b ← expect "segmented picker" (checkStyle fonts .segmented)
    let c ← expect "empty, missing and duplicate selections" edges
    return a+b+c

end Tests.Widgets.Picker
