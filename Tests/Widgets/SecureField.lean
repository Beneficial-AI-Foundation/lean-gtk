import LeanGtk.Widgets.SecureField
import LeanGtk.App.Field
import LeanGtk.View.Map
import Tests.Kit.Suite

/-! # Secure field public output and editing (Plan.md §4.9 X-6) -/

namespace Tests.Widgets.SecureField

open LeanGtk

private def view (value : String) : View String :=
  LeanGtk.SecureField "Password" ⟨value,id⟩

private def declaration : Bool := Id.run do
  let value := "e\u0301🔒"
  let node := (view value).one.mapMessages String.length
  let some get := node.handlers.secretInput | return false
  let some edit := node.handlers.onChange | return false
  let r := build node
  return get () == value && edit "abc" == 3 && r.props.text == "••" &&
    A11y.roleOf r == .secureField && A11y.valueOf r == some "••" &&
    LeanGtk.SecureField.debug r == "SecureField Password ••"

private def copy : Bool := Id.run do
  let .ok b := TextBuffer.ofString .default "do not copy" | return false
  let input : TextInput Limits.default := {TextInput.start b with secret := true}
  let .ok updated := input.run [.preedit "edit" 1,.commit "edit"] | return false
  let .ok selected := updated.edit .selectAll | return false
  let (_,some act) := Activation.State.initial.observe
    {raw := .key {physical := 5, logical := .character 'c',down := true}} | return false
  let .ok none := (TextField.cutCmd selected act :
    Result (Option (Cmd Unit Unit × TextInput Limits.default))) | return false
  return selected.secret && !selected.buffer.selected.isEmpty &&
    (TextField.copyCmd selected act : Option (Cmd Unit Unit)).isNone

private def sample (fonts : LayoutFonts Limits.default) (value : String) :
    Result (ByteArray × A11y.Tree × String) := do
  let r := build (view value).one
  let tree ← r.toLayout fonts
  let laid ← tree.place (.tight ⟨110,36⟩)
  let painted ← laid.root.paint .one {focused := some r.id,selection := some (2,1)}
  let buffer ← Surface.new .default 110 36
  let surface := painted.render (.ofRect ⟨0,0,110,36⟩) buffer
  return (surface.bytes,A11y.derive laid.root (some r.id),LeanGtk.SecureField.debug r)

private def identical (face : Face Limits.default) : Bool := Id.run do
  let .ok (left,a,da) := sample (.single face) "e\u0301🔒" | return false
  let .ok (right,b,db) := sample (.single face) "42" | return false
  let .ok (longer,_,dc) := sample (.single face) "420" | return false
  return left == right && a == b && da == db && da != dc && left != longer

/-- Include selection, painting, accessible narration, diagnostics and the activation gate. -/
def suite : Suite where
  name := "widgets.securefield"
  run := do
    let a ← expect "mask and message mapping" declaration
    let b ← expect "copy and cut issue no requests after editing" copy
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse .default bytes | return ← expect "secure field font" false
    let c ← expect "equal grapheme counts give equal pixels and public values" (identical face)
    return a+b+c

end Tests.Widgets.SecureField
