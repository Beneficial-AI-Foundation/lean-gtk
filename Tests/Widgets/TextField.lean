import LeanGtk.App.Field
import Tests.Kit.Suite

/-! # Grapheme-aware plain-field editing, painting and clipboard (Plan.md §5.5) -/

namespace Tests.Widgets.TextField

open LeanGtk
open LeanGtk.TextField

private def press (c : Char) : KeyEvent :=
  {physical := 4, logical := .character c, down := true, modifiers := {control := true}}

private def binding : Bool := Id.run do
  let node := (singleLine "a\nb" (⟨"c\rd",id⟩ : Binding String String)).one
  let some change := node.handlers.onChange | return false
  return node.props.label == "a b" && node.props.text == "c d" &&
    change "One\r\nTwo\u2028Three" == "One Two Three" &&
    shortcut (press 'C') == some .copy && shortcut (press 'x') == some .cut &&
    shortcut (press 'v') == some .paste && (shortcut {press 'c' with «repeat» := true}).isNone &&
    (shortcut {press 'x' with «repeat» := true}).isNone &&
    shortcut {press 'v' with «repeat» := true} == some .paste

private def clipboard : Bool := Id.run do
  let (s,some token) := Activation.State.initial.observe {raw := .key (press 'x')} | return false
  let .ok b := TextBuffer.ofString .default "ae\u0301z" | return false
  let initial := TextInput.start b
  if (copy initial id).isSome then return false
  let .ok selected := initial.edit (.select 2 1) | return false
  let some write := (copyCmd selected token : Option (Cmd String Unit)) | return false
  let .ok (.privileged _ (.clipboardWrite copied)) := Cmd.execute .default s write | return false
  let .error _ := Cmd.execute .default (s.tick .default (Limits.default.activationWindow + 1)) write
    | return false
  let .ok (some (_,cutState)) := (cutCmd selected token :
    Result (Option (Cmd String Unit × TextInput Limits.default))) | return false
  let .clipboardRead k := (pasteCmd id : Cmd String Unit) | return false
  let .ok pasted := insert selected (k "b\r\nc") | return false
  return copied == "e\u0301" && cutState.buffer.text == "az" && pasted.buffer.text == "ab cz" &&
    pasted.history.undo.current.selected == copied

private def geometry (face : Face Limits.default) : Bool := Id.run do
  let .ok t := TextLeaf.ofString {primary := face} 16 "one two three" | return false
  let p := Field.paragraph t {} 40
  let frame : Rect := ⟨0,0,56,36⟩
  let origin : Point := ⟨8,4⟩
  let selection := some (13,13)
  let .ok (.clip _ (.container [_,.roundedRect caret _ _])) :=
    Field.paint p frame origin .one .light .transparent selection | return false
  let .ok (.clip _ (.container [_,.clip (.rect range) _])) :=
    Field.paint p frame origin .one .dark .transparent (some (13,12)) | return false
  return p.lines.length == 1 && caret.x1 == 48 && caret.width == 1 &&
    decide (range.x0 < range.x1) && Field.hit p frame origin selection ⟨48,12⟩ == 13 &&
    Field.hit p frame origin none ⟨8,12⟩ == 0

/-- Run without host clipboard access or native window state. -/
def suite : Suite where
  name := "widgets.textfield"
  run := do
    let a ← expect "mandatory breaks and shortcut arbitration" binding
    let b ← expect "selection, gated cut, paste and undo" clipboard
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse .default bytes | return ← expect "field font" false
    let c ← expect "single-line viewport, pointer, selection and caret" (geometry face)
    return a+b+c

end Tests.Widgets.TextField
