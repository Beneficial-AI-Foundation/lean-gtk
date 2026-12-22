import LeanGtk.A11y.Actions
import LeanGtk.App.Runtime
import LeanGtk.View.Builder
import LeanGtk.View.Modifiers
import LeanGtk.View.Primitives
import Tests.Kit.Suite

/-! # Accessibility on current runtime presentations (Plan.md §4.9 X-1, X-3, X-4) -/

namespace Tests.A11y.Tree

open LeanGtk
open LeanGtk.A11y

private def program : Program Nat Nat Empty Unit where
  init := (0,[])
  update msg _ := (msg,[])
  scene n := Window "Options" (VStack do
    Text "Preferences"
    ViewM.emit {
      kind := .button
      props := {
        label := "Details",accessibilityRole := some .disclosure,
        accessibilityLabel := some "Account details", expanded := some (n == 7),
        checked := some (n != 0), accessibilityValue := some (toString n)}
      handlers.onTap := some (if n == 0 then 7 else 8) }
    TextField "Name" ⟨"Ada",String.length⟩
    Button "Disabled" 2 |>.disabled
    Button "Hidden" 3 |>.hidden)

private abbrev Fonts := LayoutFonts .default

private def buildWindow (f : Fonts) :=
  Runtime.start program (lim := .default)
    {context := {fonts := f,constraints := .tight ⟨200,210⟩,origin := ⟨8,10⟩},
     target := {w := 220,h := 230}}

private def projection (fonts : Fonts) : Bool := Id.run do
  let (s,_) := buildWindow fonts
  let some root := s.host.route.root | return false
  let tree := derive root s.host.route.focus
  let [parent,label,toggle,field,off,secret] := tree.entries | return false
  let some placed := root.locate [1] | return false
  let .ok (.message 7) := perform root toggle.id .activate | return false
  let .ok (.focus target) := perform root field.id .focus | return false
  let .ok (.message 4) := perform root field.id (.setValue "Nora") | return false
  let .error _ := perform root off.id .activate | return false
  let .error _ := perform root secret.id .activate | return false
  return tree.root == parent.id && tree.entries.map Entry.id == (Focus.nodes root).map LaidOut.id &&
    parent.children == #[label.id,toggle.id,field.id,off.id,secret.id] &&
    toggle.bounds == placed.frame && toggle.visibleBounds == placed.visibleFrame &&
    toggle.name == "Account details" && toggle.value == some "0" &&
    toggle.role == .disclosure && toggle.expanded == some false && !toggle.focused &&
    off.disabled && off.actions.isEmpty && secret.hidden && secret.actions.isEmpty &&
    label.name == "Preferences" && field.name == "Name" && field.value == some "Ada" &&
    target == field.id && s.host.route.scope.order == [toggle.id,field.id]

private def changed (fonts : Fonts) : Bool := Id.run do
  let (s,_) := buildWindow fonts
  let some before := s.host.route.root | return false
  let some button := before.locate [1] | return false
  let key := fun (k : LogicalKey) (code : UInt32) =>
    HostInput.native (μ := Nat) (ρ := Unit) (.key {physical := code,logical := k,down := true})
  let (focused,_) := Runtime.step program s (key .tab 1)
  let (updated,out) := Runtime.step program focused (key .enter 2)
  let some after := updated.host.route.root | return false
  let some info := (derive after updated.host.route.focus).lookup button.id | return false
  let .ok (.message 8) := perform after button.id .activate | return false
  let protectedPolicy : Policy Nat := {secure := fun id => id == button.id}
  let .error _ := perform after button.id .activate protectedPolicy | return false
  let duplicate := {after with children := #[button,button]}
  let .error _ := perform duplicate button.id .activate | return false
  let .error _ := perform {after with children := #[]} button.id .activate | return false
  return out.published && updated.model == 7 && info.focused && info.checked == some true &&
    info.expanded == some true && info.value == some "7" &&
    ((derive duplicate).lookup button.id).isNone

private def secure : Bool :=
  let node : Node Nat :=
    {kind := .textField,props := {
      text := "éx",label := "Password",
      accessibilityRole := some .secureField, accessibilityValue := some "private"}}
  let r := build node
  nameOf r == "Password" && valueOf r == some "••" && valueOf r == valueOf {r with props.text := "AB"}

/-- Check live control state, topology, identity collisions and secure masking. -/
def suite : Suite where
  name := "a11y.tree"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse .default bytes | return ← expect "accessibility font" false
    let a ← expect "focus order, geometry and supported actions" (projection (.single face))
    let b ← expect "fresh handlers, state and revocation" (changed (.single face))
    let c ← expect "mask graphemes and reject raw overrides" secure
    return a+b+c

end Tests.A11y.Tree
