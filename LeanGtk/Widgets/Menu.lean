import LeanGtk.Event.Shortcut
import LeanGtk.Widgets.Layer
import LeanGtk.Widgets.Button

/-! # Menu rows and context popovers (Plan.md §4.6 H-7, §4.9 X-2, R-PDF-5) -/

namespace LeanGtk

variable {μ : Type}

namespace Menu

/-- The command that a menu row stands for. `MenuCommands.Table.items` and `Table.groups` fill it in, and
for a row written by hand the default instance says that there is none. It is a class only so that
`⟨key,title,message,enabled,shortcut⟩` still makes a `Menu.Item`. -/
class Origin where
  /-- The place of the command in its table. -/
  command : Option CommandRef := none

/-- A row that belongs to no table. -/
instance : Origin := {}

/-- A command as rendered in one snapshot. Keys are stable within a menu. -/
structure Item (μ : Type) where
  /-- Identity of the row within its menu. -/
  key : String
  /-- Text of the row, and its accessible name. A blank title becomes "Menu item". -/
  title : String
  /-- Sent when the row is chosen. -/
  message : μ
  /-- Whether the row can be chosen. -/
  enabled : Bool := true
  /-- Keys shown in the row. Showing them does not make them work; `MenuCommands` does both. -/
  shortcut : Option Shortcut.Chord := none
  /-- Where the row comes from, for `MenuCommands.Command.activated`. -/
  [origin : Origin]

private def keyName : LogicalKey → String
  | .character c => String.singleton c.toUpper
  | .enter => "Enter" | .escape => "Esc" | .space => "Space" | .tab => "Tab"
  | .backspace => "Backspace" | .delete => "Delete" | .insert => "Insert"
  | .left => "Left" | .right => "Right" | .up => "Up" | .down => "Down"
  | .home => "Home" | .end => "End" | .pageUp => "Page Up" | .pageDown => "Page Down"
  | .shift => "Shift" | .control => "Ctrl" | .alt => "Alt" | .meta => "Meta"
  | .capsLock => "Caps Lock" | .numLock => "Num Lock"
  | .function n => "F" ++ toString n
  | .other n => "Key " ++ toString n.toNat

/-- Display the actual chord, without lock flags. -/
def hint (c : Shortcut.Chord) : String :=
  (if c.control then "Ctrl+" else "") ++ (if c.alt then "Alt+" else "") ++
  (if c.shift then "Shift+" else "") ++ (if c.meta then "Meta+" else "") ++ keyName c.key

/-- Disabled commands have no invocation handler, including for accessibility. -/
def Item.node (item : Item μ) : Node μ :=
  let title := if item.title.trimAscii.isEmpty then "Menu item" else item.title
  let label := match item.shortcut with
    | none => title
    | some c => title ++ "    " ++ hint c
  { kind := .button, key := some (.string item.key)
    props := {label, disabled := !item.enabled, buttonStyle := some .plain
              accessibilityRole := some .menuItem, accessibilityLabel := some title
              accessibilityValue := item.shortcut.map hint
              command := item.origin.command}
    handlers := {onTap := if item.enabled then some item.message else none} }

end Menu

/-- A named list of keyboard and pointer targets in command order. -/
def Menu (title : String) (items : List (Menu.Item μ)) : View μ :=
  let name := if title.trimAscii.isEmpty then "Menu" else title
  .emit { kind := .vstack
          props := {accessibilityRole := some .menu, accessibilityLabel := some name
                    alignment := {horizontal := .leading}, spacing := 2}
          children := (items.map Menu.Item.node).toArray }

/-- Open a command list beside a selection, pointer rect or menu bar heading.
Pass the layer to Layer.stack while the menu is open. -/
def ContextMenu (key title : String) (anchor : Rect) (size : Size)
    (items : List (Menu.Item μ)) : Layer μ :=
  .popover key anchor size (Menu title items) .below 0

end LeanGtk
