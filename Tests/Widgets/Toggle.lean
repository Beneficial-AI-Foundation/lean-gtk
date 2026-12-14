import LeanGtk.Widgets.Toggle
import LeanGtk.A11y.Actions
import LeanGtk.App.Route
import LeanGtk.Tree.Paint
import Tests.Kit.Suite

/-! # Boolean and radio control integration (Plan.md §4.9 X-2, X-4, X-8) -/

namespace Tests.Widgets.Toggle

open LeanGtk

private abbrev Fonts := LayoutFonts .default
private abbrev Root := LaidOut Nat .default

private def place (fonts : Fonts) (v : View Nat) : Result Root := do
  let t ← (build v.one).toLayout fonts
  return (← t.place .unbounded).root

private def key (k : LogicalKey) : RawEvent :=
  .key {physical := 0,logical := k,down := true}

private def send (root : Root) (events : List RawEvent) :=
  let cfg : Route.Config Nat .default := {}
  Route.batch cfg (Route.present cfg .empty 0 root).state 1 events

private def click (root item : Root) : List Nat :=
  let pointer := fun action =>
    RawEvent.pointer {action,position := ⟨item.frame.x0 + 3,item.frame.y0 + 3⟩}
  (send root [pointer (.down 1),pointer (.up 1)]).messages

private def booleans (fonts : Fonts) : Bool := Id.run do
  for state in [false,true] do
    let b : Binding Bool Nat := ⟨state,fun x => if x then 1 else 0⟩
    for (role,v) in [(A11y.Role.switch,LeanGtk.Toggle "Sync" b),(.checkBox,Checkbox "Sync" b)] do
      let .ok t := place fonts v | return false
      let e := A11y.describe none {} t
      let .ok (.message expected) := A11y.perform t t.id .activate | return false
      if e.role != role || e.name != "Sync" || e.checked != some state ||
          expected != b.set (!state) || click t t != [expected] ||
          !decide (Target.Meets t.box.size) then return false
      for k in [LogicalKey.enter,.space] do
        if (send t [key .tab,key k]).messages != [expected] then return false
      let .ok off := place fonts v.disabled | return false
      if !(click off off).isEmpty || (A11y.perform off off.id .activate).isOk ||
          !(send off [key .tab,key .space]).messages.isEmpty then return false
      let .ok p := t.paint | return false
      let .roundedRect _ _ (.solid color) :: _ := p.root.own | return false
      if color != Theme.light.color (if state then .accent else .control) then return false
  return true

private def options : Array (Nat × String) := #[(10,"Left"),(20,"Centre"),(30,"Right")]

private def radios (fonts : Fonts) : Bool := Id.run do
  let group := RadioGroup "Alignment" (Binding.mk 20 id) options (some Storable.encode)
  let .ok root := place fonts group | return false
  let some first := root.locate [1] | return false
  let some middle := root.locate [2] | return false
  let some last := root.locate [3] | return false
  if [first,middle,last].map (·.source.props.checked) != [some false,some true,some false] then
    return false
  let .ok (.message 30) := A11y.perform root last.id .activate | return false
  let .ok (.message 10) := A11y.perform root middle.id .decrement | return false
  let .ok (.message 30) := A11y.perform root middle.id .increment | return false
  let e := A11y.describe none {} last
  let enter := send root [key .tab,key .tab,key .tab,key .enter]
  return e.role == .radioButton && e.name == "Right" && click root last == [30] &&
    enter.messages == [30] && enter.state.focus == some last.id &&
    (send root [key .tab,key .left]).messages == [10] &&
    (send root [key .tab,key .end]).messages == [30]

private def edgeCases (fonts : Fonts) : Bool := Id.run do
  let b : Binding Nat Nat := ⟨10,id⟩
  let dup := RadioGroup "" b #[(10,""),(10,"Two")]
  let .ok root := place fonts dup | return false
  let some a := root.locate [1] | return false
  let some c := root.locate [2] | return false
  let .ok empty := place fonts (RadioGroup "None" b #[]) | return false
  return a.source.props.checked == some true && c.source.props.checked == some false &&
    !(A11y.nameOf a.source).isEmpty && !(A11y.nameOf root.source).isEmpty &&
    (Focus.Scope.ofTree empty).order.isEmpty && RadioGroup.selected options 0 == none

/-- Compare activation paths and the checked state of each rendered snapshot. -/
def suite : Suite where
  name := "widgets.toggle"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse .default bytes | return ← expect "toggle font" false
    let fonts := LayoutFonts.single face
    let a ← expect "switch and checkbox state, colour and activation" (booleans fonts)
    let b ← expect "exclusive selection and radio controls" (radios fonts)
    let c ← expect "empty, missing and duplicate options" (edgeCases fonts)
    return a + b + c

end Tests.Widgets.Toggle
