import LeanGtk.App.MenuCommands
import Tests.Kit.Suite

/-! # Command snapshots and menu layers (Plan.md §4.6 H-7) -/

namespace Tests.App.MenuCommands
open LeanGtk LeanGtk.MenuCommands

private def pane : Shortcut.Scope := .subtree {path := IdPath.root.child 0,kind := .group}
private def chord : Shortcut.Chord := {key := .character 's',control := true}
private def event : Event := {raw := .key {logical := .character 'S',physical := 12,down := true,modifiers := {control := true}}}

private def cmds : List (Command Bool Nat) :=
  [{group := "File",key := "save",title := "Save",message := 1,shortcut := some chord},
   {group := "Edit",key := "saveHere",title := "Save here",message := 2,
    enabled := id,shortcut := some chord,scope := pane},
   {group := "Edit",key := "duplicate",title := "",message := 3,enabled := fun _ => false,
    shortcut := some {chord with key := .character 'S'},scope := pane},
   {group := "File",key := "close",title := "Close",message := 4}]

private def arbitration : Bool :=
  let off := LeanGtk.MenuCommands.build false cmds
  let on := LeanGtk.MenuCommands.build true cmds
  let decline : Shortcut.Handler Nat := fun _ => none
  let widget : Shortcut.Handler Nat := fun _ => some (some 9)
  let scopes := [pane,.window]
  let cfg := on.install ({} : Route.Config Nat Limits.default)
  cfg.shortcuts.conflicts == [⟨pane,chord⟩] && off.shortcuts.conflicts == cfg.shortcuts.conflicts &&
  on.route scopes decline widget event == some ⟨.shortcut pane,some 2⟩ &&
  off.route scopes decline widget event == some ⟨.shortcut .window,some 1⟩ &&
  off.route [pane] decline widget event == some ⟨.widget,some 9⟩ &&
  on.route scopes (fun _ => some none) widget event == some ⟨.text,none⟩ &&
  on.route scopes decline widget {event with synthetic := true} == none

private def rows : Bool := Id.run do
  let groups := (LeanGtk.MenuCommands.build false cmds).groups
  let [file,edit] := groups | return false
  let menu := (Menu edit.title edit.items).one
  let some row := menu.children[0]? | return false
  let enabled := (LeanGtk.MenuCommands.build true cmds).items (·.scope == pane)
  let some active := (Menu "Local" enabled).one.children[0]? | return false
  return file.items.map (·.key) == ["save","close"] && menu.props.accessibilityRole == some .menu &&
    row.props.disabled && row.handlers.onTap.isNone && row.props.accessibilityValue == some "Ctrl+S" &&
    !active.props.disabled && active.handlers.onTap == some 2

private def bar : Bool := Id.run do
  let groups := (LeanGtk.MenuCommands.build true cmds).groups
  let openFile : Binding (Option String) Nat := ⟨some "File",fun k => if k.isNone then 0 else 1⟩
  let headings := (MenuBar openFile groups).one.children
  let some file := headings[0]? | return false
  let some edit := headings[1]? | return false
  let anchor := fun (_ : String) => some (⟨0,0,60,24⟩ : Rect)
  let some layer := MenuBar.popup openFile.get groups anchor ⟨160,100⟩ | return false
  let tree := (Layer.stack ⟨320,240⟩ (MenuBar openFile groups) #[layer]).one
  return file.handlers.onTap == some 0 && edit.handlers.onTap == some 1 &&
    tree.children.size == 2 && (MenuBar.popup (some "gone") groups anchor ⟨120,80⟩).isNone

/-- Menu snapshots exercise both keyboard and pointer activation paths. -/
def suite : Suite where
  name := "app.menuCommands"
  run := do
    let a ← expect "model changes, scopes, IME and duplicate chords" arbitration
    let b ← expect "grouping, subset and disabled commands" rows
    let c ← expect "open, switch, close and layer placement" bar
    return a+b+c

end Tests.App.MenuCommands
