import LeanGtk.Widgets.Menu

/-! # In-window menu bar (Plan.md §4.6 H-7, R-PDF-5) -/

namespace LeanGtk

variable {μ : Type}

/-- Stable identifier, localized heading and its current command list. -/
structure MenuBar.Group (μ : Type) where
  /-- Identity of the menu. The binding of the open menu holds this key. -/
  key : String
  /-- The heading in the bar. A blank title becomes "Menu". -/
  title : String
  /-- The rows, from top to bottom. -/
  items : List (Menu.Item μ)

/-- Toggle the bound group by its stable key. A second press closes it. -/
def MenuBar.heading (opened : Binding (Option String) μ) (g : Group μ) : Node μ :=
  let active := opened.get == some g.key
  let title := if g.title.trimAscii.isEmpty then "Menu" else g.title
  let action := opened.set (if active then none else some g.key)
  {kind := .button, key := some (.string g.key)
   props := {label := title, buttonStyle := some (if active then .standard else .plain)
             checked := some active, accessibilityRole := some .menuItem}
   handlers := {onTap := some action}}

/-- A row of named menu buttons. Supply distinct group keys. -/
def MenuBar (opened : Binding (Option String) μ) (groups : List (MenuBar.Group μ)) : View μ :=
  .emit {kind := .hstack
         props := {accessibilityRole := some .menu, accessibilityLabel := some "Menu bar"}
         children := (groups.map (MenuBar.heading opened)).toArray}

/-- Place the current group's popup at its measured heading. A stale key or
missing anchor contributes no layer. The model decides when to dismiss.
Rows from `MenuCommands.Table.groups` keep their command, so that a click or a key on
a row sends `MenuCommands.Command.activated` if the table is in force. -/
def MenuBar.popup (opened : Option String) (groups : List (Group μ))
    (anchor : String → Option Rect) (size : Size) : Option (Layer μ) := do
  let key ← opened
  let g ← groups.find? (·.key == key)
  return ContextMenu ("menu:" ++ key) g.title (← anchor key) size g.items

end LeanGtk
