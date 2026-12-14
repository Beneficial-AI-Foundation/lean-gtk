import LeanGtk.Backend.Headless
import LeanGtk.Widgets.TextEditor
import LeanGtk.View.Builder
import LeanGtk.View.Modifiers
import Tests.Kit.Suite

/-! # Retained multiline editing scripts (Plan.md §4.4 T-3, §4.6 H-7, H-10) -/

namespace Tests.App.Editor
open LeanGtk

private def lim := {Limits.default with msgsPerFrame := 1}

private structure Model where
  value : String
  changes : Nat := 0
  shortcuts : Nat := 0
  key : Bool := false
  disabled : Bool := false

private inductive Msg where
  | changed (value : String)
  | shortcut
  | replace
  | remount
  | disable

private abbrev Machine := Headless.Machine Model Msg Empty lim
private abbrev App := Program Model Msg Empty Unit
private abbrev Settings := Runtime.Config Msg lim
private def size : Size := ⟨96,60⟩
private def ctrl : Modifiers := {control := true}

private def view (font : Face lim) (m : Model) : View Msg := Id.run do
  let .ok b := TextBuffer.ofString lim m.value | return Spacer
  let .ok e := EditorLayout.make {primary := font} b size 16 20 | return Spacer
  let v := TextEditor.editable "Notes" e id
  return ((View.map Msg.changed v).disabled m.disabled).id m.key

private def program (font : Face lim) (value : String) (tabs : Bool := false) : App where
  init := ({value},[])
  scene m := Window "Document" (if !tabs then view font m else
    VStack (spacing := 0) do
      view font m
      Button "Next" Msg.shortcut)
  update msg m :=
    match msg with
    | .changed s => ({m with value := s,changes := m.changes+1},[])
    | .shortcut => ({m with shortcuts := m.shortcuts+1},[])
    | .replace => ({m with value := "other"},[])
    | .remount => ({m with key := !m.key},[])
    | .disable => ({m with disabled := true},[])

private def config (font : Face lim) (h : Nat := 60) : Settings :=
  let shortcuts := Shortcut.build [
    ⟨{key := .character 'z',control := true},.shortcut,.window,true,false⟩,
    ⟨{key := .character 's',control := true},.shortcut,.window,true,false⟩,
    ⟨{key := .function 2},.replace,.window,true,false⟩,
    ⟨{key := .function 3},.remount,.window,true,false⟩,
    ⟨{key := .function 4},.disable,.window,true,false⟩]
  {context := {fonts := .single font,constraints := .tight ⟨96,Len.ofPx h⟩}
   host.routing.shortcuts := shortcuts, target := {w := 96,h}}

private def send (p : App) (m : Machine) (raw : RawEvent) : Option Machine := do
  let next ← (Headless.send p m (.native raw)).toOption
  guard (next.steps.all (·.output.errors.isEmpty))
  return next

private def key (p : App) (m : Machine) (logical : LogicalKey) (modifiers : Modifiers := {})
    (composition : CompositionKey := .plain) : Option Machine := do
  let k : KeyEvent := {physical := 25,logical,down := true,modifiers,composition}
  let next ← send p m (.key k)
  send p next (.key {k with down := false,composition := .plain})

private def boot (p : App) (cfg : Settings) : Option Machine := do
  let m ← (Headless.start p cfg).toOption
  let next ← key p m .tab
  guard (Route.activeEditor next.state.host.route).isSome
  return next

private def edits (font : Face lim) : Bool := Id.run do
  let p := program font "" true
  let some a := boot p (config font 108) | return false
  let id := a.state.host.route.focus
  let some physical := key p a (.character 'x') | return false
  let some first := send p physical (.text (.commit "x")) | return false
  let some second := key p first (.character 'y') | return false
  let some typed := send p second (.text (.commit "y")) | return false
  let some saved := key p typed (.character 's') ctrl | return false
  let some next := key p saved .tab ctrl | return false
  let some back := key p next .tab {shift := true} | return false
  let some undo := key p back (.character 'z') ctrl | return false
  let some redo := key p undo (.character 'z') {ctrl with shift := true} | return false
  let some line := key p redo .enter | return false
  let some tab := key p line .tab | return false
  let some prev := key p tab .tab {shift := true} | return false
  return physical.state.model.changes == 0 && typed.state.model.value == "xy" &&
    typed.state.model.changes == 2 && saved.state.model.shortcuts == 1 &&
    next.state.host.route.focus != id && next.state.host.route.focus.isSome &&
    back.state.host.route.focus == id && undo.state.model.value == "" &&
    undo.state.model.shortcuts == 1 && redo.state.model.value == "xy" &&
    tab.state.model.value == "xy\n\t" && tab.state.host.route.focus == id &&
    prev.state.host.route.focus == next.state.host.route.focus

private def pointer (p : App) (m : Machine) (action : PointerAction) (x y : Len) :=
  send p m (.pointer {action, position := ⟨x,y⟩})

private def selection (font : Face lim) : Bool := Id.run do
  let p := program font "one two\nthree"
  let .ok initial := Headless.start p (config font) | return false
  let some entered := pointer p initial .enter 4 10 | return false
  let some down := pointer p entered (.down 1) 1 10 | return false
  let some move := pointer p down .move 120 10 | return false
  let some up := pointer p move (.up 1) 120 100 | return false
  let some start := Route.activeEditor down.state.host.route | return false
  let some held := Route.activeEditor move.state.host.route | return false
  let some final := Route.activeEditor up.state.host.route | return false
  let some replaced := send p up (.text (.commit "z")) | return false
  let some undo := key p replaced (.character 'z') ctrl | return false
  let some restored := Route.activeEditor undo.state.host.route | return false
  let some blur := send p move (.window (.focus false)) | return false
  return start.drag.isSome && held.drag.isSome && held.buffer.selected == "one two" &&
    final.drag.isNone && final.buffer.selected == initial.state.model.value &&
    replaced.state.model.value == "z" && restored.buffer.selected == final.buffer.selected &&
    blur.state.host.route.grab.isNone && blur.state.host.route.focus.isNone &&
    blur.state.host.route.multiline.all (·.2.drag.isNone)

private def composition (font : Face lim) : Bool := Id.run do
  let p := program font "a"
  let some m := boot p (config font) | return false
  let some pre := send p m (.text (.preedit "bc" 1)) | return false
  let some after := send p pre (.text (.preedit "bc" 2)) | return false
  let some cancel := key p after .escape | return false
  let .ok startPixels := m.surface | return false
  let .ok beforePixels := pre.surface | return false
  let .ok afterPixels := after.surface | return false
  let .ok backPixels := cancel.surface | return false
  let some dead := key p cancel (.other 0xfe51) {} .start | return false
  let some composed := key p dead (.character 'e') {} .continuation | return false
  let some hidden := send p pre (.window (.focus false)) | return false
  let some done := send p pre (.text (.commit "bc")) | return false
  return pre.state.model.value == "a" && pre.state.model.changes == 0 &&
    beforePixels.bytes != startPixels.bytes && afterPixels.bytes != beforePixels.bytes &&
    startPixels.bytes == backPixels.bytes && dead.state.model.changes == 0 &&
    composed.state.model.value == "aé" && composed.state.model.changes == 1 &&
    hidden.state.host.route.multiline.all (·.2.preedit.isNone) &&
    done.state.model.value == "abc" && done.state.model.changes == 1

private def lifetime (font : Face lim) : Bool := Id.run do
  let p := program font "hi"
  let some m := boot p (config font) | return false
  let some edit := send p m (.text (.commit "!")) | return false
  let some replaced := key p edit (.function 2) | return false
  let some undo := key p replaced (.character 'z') ctrl | return false
  let some changed := key p edit (.function 3) | return false
  let some refocus := key p changed .tab | return false
  let some fresh := key p refocus (.character 'z') ctrl | return false
  let some disabled := key p edit (.function 4) | return false
  let some miss := send p disabled (.text (.commit "?")) | return false
  return undo.state.model.value == "other" && changed.state.host.route.multiline.isEmpty &&
    fresh.state.model.value == "hi!" && fresh.state.model.changes == 1 &&
    disabled.state.host.route.focus.isNone && miss.state.model.value == "hi!"

private def resize (font : Face lim) : Bool := Id.run do
  let p := program font "\n\n\n"
  let some a := boot p (config font) | return false
  let some b := send p a (.window (.resized ⟨48,40⟩)) | return false
  let some c := send p b (.text (.preedit "xx" 2)) | return false
  let some d := send p c (.text .cancel) | return false
  let some ed := Route.activeEditor b.state.host.route | return false
  let .ok top := a.surface | return false
  let .ok short := b.surface | return false
  let .ok overlay := c.surface | return false
  let .ok clear := d.surface | return false
  -- Monospace metrics exceed the 20px minimum. Four rows at 1353/64
  -- logical pixels leave 2852/64 pixels above the 40px viewport.
  let ink := top.get 0 41
  let paper := top.get 1 41
  return paper != ink && short.w == 48 && short.h == 40 && short.get 0 21 == ink &&
    short.get 0 16 == paper && ed.scroll.y.units == 2852 && overlay.get 0 21 == paper &&
    overlay.get 19 21 == ink && overlay.get 2 39 == ink && short.bytes == clear.bytes

/-- Exercise the actual host queue, renderer and focused window session. -/
def suite : Suite where
  name := "app.editor"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok font := Face.parse lim bytes | return ← expect "editor runtime font" false
    let a ← expect "editing, binding and shortcut priority" (edits font)
    let b ← expect "captured selection and exact undo" (selection font)
    let c ← expect "preedit painting, cancellation and Compose" (composition font)
    let d ← expect "external replacement, remount and disable" (lifetime font)
    let e ← expect "resized scroll, caret and preedit underline pixels" (resize font)
    return a+b+c+d+e

end Tests.App.Editor
