import LeanGtk.App.Runtime
import LeanGtk.Widgets.Fast.Editor
import Tests.Kit.Suite

/-! # Controlled editor routing and frame parity (Plan.md §4.12 P-3, §8.3 S5) -/

namespace Tests.Widgets.PreparedControl
open LeanGtk

-- Preserve three-argument constructor calls as well as named records.
example (layout : (lim : Limits) → Option (EditorLayout lim))
    (paint : Option EditorVisual → Bool → Size → IRect → Scale → Rgba → DisplayList) :
    EditorControl := EditorControl.mk none layout paint

private abbrev Fonts := Fallback .default
private abbrev Model (fonts : Fonts) := IncrementalEditor.Model fonts
private abbrev State (fonts : Fonts) := Runtime.State (Model fonts) String .default
private def viewport : Size := ⟨160,64⟩

private def prepare {fonts : Fonts} (cache : IncrementalEditor.Cache fonts) (text : String) :=
  IncrementalEditor.ofString cache text viewport 12 16

-- Both models have the same geometry. Only the installed widget changes.
private def program (fonts : Fonts) (fast : Bool) : Program (Model fonts) String Empty Unit where
  init := (prepare ({} : IncrementalEditor.Cache fonts) "",[])
  update text model := (prepare model.cache text,[])
  scene model := Window "Typing" <| Id.run do
    let .ok e := model.result | return Text "Invalid editor"
    if fast then return TextEditor.editablePrepared "Document" e id
    return TextEditor.editable "Document" e.layout id

private def same {fonts : Fonts} (a b : State fonts) (ao bo : HostOutput String Empty) :
    Bool := Id.run do
  let some x := a.front | return false
  let some y := b.front | return false
  let editor := fun s : State fonts => (Route.activeEditor s.host.route).map Route.visual
  return ao.errors.isEmpty && bo.errors.isEmpty && ao.published == bo.published &&
    ao.present.size == bo.present.size && a.model.text == b.model.text &&
    a.model.result.isOk && b.model.result.isOk && editor a == editor b &&
    x.surface.bytes == y.surface.bytes

private def compareFrames (fonts : Fonts) (text : String) (events : List RawEvent)
    (expected : String) : Bool := Id.run do
  let cfg : Runtime.Config String .default :=
    {context := {fonts := .single fonts.primary, constraints := .tight viewport}
     target := {w := 160, h := 64}}
  let initial := prepare ({} : IncrementalEditor.Cache fonts) text
  let plain := program fonts false
  let fast := program fonts true
  let (a,ao) := Runtime.startOwned plain cfg initial
  let (b,bo) := Runtime.startOwned fast cfg initial
  unless ao.published && same a b ao bo do return false
  let mut left := a
  let mut right := b
  let tab : KeyEvent := {physical := 23,logical := .tab,down := true}
  for event in RawEvent.key tab :: .key {tab with down := false} :: events do
    let (a,ao) := Runtime.step plain left (.native event)
    let (b,bo) := Runtime.step fast right (.native event)
    unless same a b ao bo do return false
    if b.model.text != right.model.text then
      let some before := right.front | return false
      let some after := b.front | return false
      unless bo.published && !bo.present.isEmpty && before.surface.bytes != after.surface.bytes do
        return false
    left := a
    right := b
  return right.model.text == expected && (Route.activeEditor right.host.route).isSome

/-- Compare real routed visual state and every frame after focus, input and preedit. -/
def suite : Suite where
  name := "widgets.preparedControl"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok font := Face.parse .default bytes | return ← expect "parse mono" false
    let run := compareFrames {primary := font}
    let text := String.intercalate "\n" (List.replicate 10000 "a")
    let key : KeyEvent := {physical := 53,logical := .character 'x',down := true}
    let n ← expect "S5 commit, focus and scroll" (run text
      [.key key,.text (.commit "x"),.key {key with down := false}] (text.push 'x'))
    let select : KeyEvent := {physical := 113,logical := .left,down := true,modifiers := {shift := true}}
    return n + (← expect "selection and IME replacement" (run "abc"
      [.key select,.key {select with down := false},.text (.preedit "xy" 1),.text (.commit "d")] "abd"))

end Tests.Widgets.PreparedControl
