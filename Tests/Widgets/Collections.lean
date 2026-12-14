import LeanGtk.Widgets.Disclosure
import LeanGtk.Widgets.Form
import LeanGtk.A11y.Actions
import LeanGtk.App.Route
import LeanGtk.Tree.Keyed
import LeanGtk.Tree.Paint
import Tests.Kit.Suite

/-! # Eager collections, form sections and keyboard disclosure (Plan.md §4.7 V-3, §4.9 X-8) -/

namespace Tests.Widgets.Collections

open LeanGtk

private abbrev Fonts := LayoutFonts .default
private abbrev Root := LaidOut Nat .default

private def place (fonts : Fonts) (view : View Nat) (c : Constraints := .unbounded) :
    Result Root := do
  let t ← (build view.one).toLayout fonts
  return (← t.place c).root

private def keys (root : Root) (events : List LogicalKey) : List Nat :=
  let cfg : Route.Config Nat .default := {}
  let state := (Route.present cfg .empty 0 root).state
  (Route.batch cfg state 1 (events.map fun k =>
    .key {physical := 1,logical := k,down := true})).messages

private def rows (items : Array Nat) : View Nat :=
  View.List items (key := id) (label := "Files") fun n => Button (toString n) n

private def keyed (fonts : Fonts) : Bool := Id.run do
  let .ok a := place fonts (rows #[1,2,3]) (.tight ⟨140,54⟩) | return false
  let .ok b := place fonts (rows #[2,3,1]) | return false
  let some old := a.locate [0,0] | return false
  let some moved := b.locate [2,0] | return false
  let some last := a.locate [2] | return false
  let .ok choice := place fonts (ListView.selectable #[1,2,3] id ⟨2,id⟩ toString) | return false
  let some active := choice.locate [1,0] | return false
  let .ok empty := place fonts (rows #[]) | return false
  return A11y.roleOf a.source == .list && A11y.nameOf a.source == "Files" &&
    a.children.size == 3 && A11y.roleOf last.source == .listItem && old.id == moved.id &&
    decide (a.box.scrollState.axis.maxOffset > 0) && decide last.visibleFrame.IsEmpty &&
    active.source.props.checked == some true && keys choice [.tab,.tab,.space] == [1] &&
    (Keyed.duplicate? (rows #[1,1]).one.children).isSome && empty.children.isEmpty

private def disclosure (fonts : Fonts) : Bool := Id.run do
  for visible in [false,true] do
    let b : Binding Bool Nat := ⟨visible,fun next => if next then 1 else 0⟩
    let group := DisclosureGroup "Details" b (Button "More" 99)
    let .ok t := place fonts group | return false
    let some header := t.locate [0] | return false
    let entry := A11y.describe none {} header
    let .ok (.message msg) := A11y.perform t header.id .activate | return false
    let .ok (.message change) := A11y.perform t header.id
      (if visible then .decrement else .increment) | return false
    if msg != b.set (!visible) || change != msg || entry.expanded != some visible ||
        entry.role != .disclosure || entry.name != "Details" then return false
    if (A11y.nodes t).any (fun x => A11y.nameOf x.source == "More") != visible then return false
    if keys t [.tab,.enter] != [msg] || keys t [.tab,if visible then .left else .right] != [msg]
      then return false
    if keys t [.tab,.tab,.space] != [if visible then 99 else msg] then return false
  return true

private def form (fonts : Fonts) : Bool := Id.run do
  let content : View Nat := Form (label := "Account") do
    (Section "Profile" (footer := "Required") do
      TextField "Name" ⟨"",String.length⟩
      Button "Save" 42).id "profile"
    Button "Cancel" 0
  let .ok root := place fonts content | return false
  let some heading := root.locate [0,0,0] | return false
  let some footer := root.locate [0,0,3] | return false
  let .ok _ := root.paint | return false
  return A11y.roleOf heading.source == .heading && A11y.nameOf heading.source == "Profile" &&
    A11y.nameOf footer.source == "Required" && A11y.nameOf root.source == "Account" &&
    (root.source.children[0]?.bind (·.key)) == some (.string "profile") &&
    keys root [.tab,.tab,.tab,.enter] == [42]

private def outline (fonts : Fonts) : Bool := Id.run do
  let roots : Array (OutlineNode Nat) := #[⟨1,#[⟨2,#[⟨3,#[]⟩]⟩,⟨4,#[]⟩]⟩,⟨5,#[]⟩]
  let shown := fun n => (⟨true,fun _ => n⟩ : Binding Bool Nat)
  let .ok full := place fonts (OutlineGroup roots id toString shown id) | return false
  let .ok short := place fonts (OutlineGroup roots id toString
    (fun n => ⟨n != 2, fun _ => n⟩) id) | return false
  let some nested := full.locate [2,0] | return false
  let some root := full.locate [0,0] | return false
  let some last := full.locate [4] | return false
  let some still := short.locate [3] | return false
  return full.children.size == 5 && short.children.size == 4 && still.id == last.id &&
    nested.origin.x == root.origin.x + 32 && keys full [.tab,.tab,.tab,.tab,.enter] == [3] &&
    keys short [.tab,.tab,.tab,.tab,.enter] == [4]

/-- Check real layout, clipping, painting, accessibility and keyboard dispatch. -/
def suite : Suite where
  name := "widgets.collections"
  run := do
    let bytes ← IO.FS.readBinFile "assets/fonts/JetBrainsMono-Regular.ttf"
    let .ok face := Face.parse .default bytes | return ← expect "collection font" false
    let fonts := LayoutFonts.single face
    let a ← expect "eager viewport, keys and selection" (keyed fonts)
    let b ← expect "disclosure visibility, focus and actions" (disclosure fonts)
    let c ← expect "form sections and keyboard submission" (form fonts)
    let d ← expect "outline indentation and stable identities" (outline fonts)
    return a+b+c+d

end Tests.Widgets.Collections
