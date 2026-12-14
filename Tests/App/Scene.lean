import LeanGtk.App.Program
import LeanGtk.View.Primitives
import Tests.Kit.Suite

/-! # Single and multi-window declarations (Plan.md §5.2, §5.7, §7 phase 10) -/

namespace Tests.App.Scene
open LeanGtk

private def single : Bool := Id.run do
  let p := App.simple (init := 4) (view := fun n => Button "Next" (fun _ => n+1))
  let scene := p.scene 4
  let .ok checked := p.windows 4 | return false
  let [w] := checked.windows | return false
  let some action := scene.content.one.handlers.onTap | return false
  return w.key == .main && scene.title == "" && w.options == {} &&
    w.content.one.props.label == "Next" && (p.update action 4).1 == 5

private def app : Program Bool Nat Empty Unit where
  init := (false,[])
  update _ s := (!s,[])
  scene swapped :=
    let base := Window "Notes" (Text "Workspace")
    let a := (WindowSpec.mk (if swapped then "Renamed" else "Document") (Button "A" 7)
      (.number 3) {initial := some ⟨640,480⟩,fullScreen := swapped})
    let b := WindowSpec.mk "Document" (Button "B" 9) (.named "3") {}
    {base with additional := if swapped then #[b,a] else #[a,b]}

private def order : Bool := Id.run do
  let .ok before := app.windows false | return false
  let .ok after := app.windows (app.update 7 false).1 | return false
  let some a := before.lookup (.number 3) | return false
  let some b := after.lookup (.number 3) | return false
  let some c := after.lookup (.named "3") | return false
  return before.windows.map WindowSpec.key == [.main,.number 3,.named "3"] &&
    after.windows.map WindowSpec.key == [.main,.named "3",.number 3] &&
    a.title == "Document" && b.title == "Renamed" && !a.options.fullScreen && b.options.fullScreen &&
    a.content.one.handlers.onTap == some 7 && b.content.one.handlers.onTap == some 7 &&
    c.content.one.handlers.onTap == some 9 && (after.lookup (.number 4)).isNone

private def invalid : Bool := Id.run do
  let base : LeanGtk.Scene Nat := Window "Main" (Button "Edit" 2)
  let add := base.addWindow (.named "editor") "Edit" (Text "OK")
  let small := {Limits.default with paragraphBytes := 6}
  let nul := String.singleton (Char.ofNat 0)
  let .error (.invalidArgument reason) :=
    (add.addWindow (.named "editor") "Other" (Text "")).checked | return false
  return reason.contains "duplicate" && !(base.addWindow .main "" (Text "")).checked.isOk &&
    !(base.addWindow (.named "  ") "" (Text "")).checked.isOk &&
    !(base.addWindow (.number 0) nul (Text "")).checked.isOk &&
    !(add.checked {Limits.default with children := 1}).isOk &&
    !((base.addWindow (.number 0) "🌈🌈" (Text "")).checked small).isOk &&
    !((base.addWindow (.number 0) "" (Text "🌈🌈")).checked small).isOk &&
    !((base.addWindow (.named "🌈🌈") "" (Text "")).checked small).isOk &&
    (add.checked small).isOk

private def sizes : Bool := Id.run do
  let options : WindowOptions := {minimum := some ⟨100,50⟩,maximum := some ⟨400,200⟩}
  let size : Size := ⟨80,250⟩
  let .ok clamped := options.openingSize size | return false
  let .ok exact := ({options with initial := some ⟨400,50⟩}).openingSize size | return false
  let scene : LeanGtk.Scene Nat := Window "Main" (Text "")
  let valid := fun opts => (scene.addWindow (.number 7) "" (Text "X") opts).checked.isOk
  return clamped == ⟨100,200⟩ && exact == ⟨400,50⟩ &&
    !valid {options with minimum := some ⟨401,50⟩} &&
    !valid {options with maximum := some ⟨300,49⟩} &&
    !valid {options with initial := some size} && !valid {initial := some ⟨0,20⟩} &&
    !valid {minimum := some ⟨10,-1⟩} && !valid {maximum := some ⟨10,Len.mk 1⟩} &&
    !(options.openingSize size {Limits.default with side := 799} ⟨2,by decide⟩).isOk &&
    (options.openingSize size {Limits.default with side := 800} ⟨2,by decide⟩).isOk

/-- Scene identity, invalid siblings and scaled window size boundaries. -/
def suite : Suite where
  name := "app.scene"
  run := do
    let a ← expect "Window and App.simple" single
    let b ← expect "stable window identity across reordering and renaming" order
    let c ← expect "reject the entire invalid scene" invalid
    let d ← expect "initial sizes, bounds and device scale" sizes
    return a+b+c+d

end Tests.App.Scene
