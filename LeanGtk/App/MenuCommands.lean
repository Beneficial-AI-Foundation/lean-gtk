import LeanGtk.Widgets.MenuBar
import LeanGtk.App.Route

/-! # Command snapshots for menus and keyboard routing (Plan.md §4.6 H-7)

Build once per presented model. Use groups for the menu bar, a filtered
list of items for a context menu and install the same snapshot on the route.
Changing the model does not retroactively change a presented command.
-/

namespace LeanGtk.MenuCommands

variable {σ μ α : Type} {lim : Limits}

/-- The application selects its platform chord before building the table.
Keys must be unique within each rendered menu. -/
structure Command (σ μ : Type) where
  /-- Key of the menu that lists the command. `Table.groups` can translate it to a title. -/
  group : String
  /-- Identity of the row within its menu. -/
  key : String
  /-- Text of the row, and its accessible name. -/
  title : String
  /-- Sent when the command is chosen or its shortcut is pressed. -/
  message : μ
  /-- Whether the command is available in a model. The default is always. -/
  enabled : σ → Bool := fun _ => true
  /-- Keys that trigger the command. The row shows them. -/
  shortcut : Option Shortcut.Chord := none
  /-- Where the shortcut works. The default is the whole window. -/
  scope : Shortcut.Scope := .window
  /-- Whether holding the shortcut sends the message again and again. -/
  allowRepeat : Bool := false
  /-- If set, a choice that counts as a user action sends this message with its token in place of
  `message`, so that the program can answer with `Cmd.openDialog` or another privileged command.

  Today this holds only for the menu bar of macOS (`Mac.Service.Config.menu`), for a row that the user
  chose with the mouse or a key. The shortcut of the command, and a `MenuBar` or context menu inside
  the window, still send `message` on every system.

  `message` is also sent when macOS does not say that a mouse or key event caused the choice, as when
  a script or VoiceOver's own press action chose the row. So give `message` a way that needs no token:
  for a file, show the `FileChooser` inside the window. -/
  activated : Option (UserActivation → μ) := none

/-- A model-free row shared by direct and keyboard invocation. -/
structure Row (μ : Type) where
  group : String
  item : Menu.Item μ
  scope : Shortcut.Scope
  allowRepeat : Bool
  /-- `Command.activated`. -/
  activated : Option (UserActivation → μ) := none

/-- Evaluate enablement once, without retaining a model in the row. -/
def Command.row (cmd : Command σ μ) (model : σ) : Row μ :=
  ⟨cmd.group,⟨cmd.key,cmd.title,cmd.message,cmd.enabled model,cmd.shortcut⟩,
   cmd.scope,cmd.allowRepeat,cmd.activated⟩

/-- Disabled bindings remain in conflict detection. -/
def Row.binding (r : Row μ) : Option (Shortcut.Binding μ) :=
  r.item.shortcut.map fun c => ⟨c,r.item.message,r.scope,r.item.enabled,r.allowRepeat⟩

/-- Snapshot of the declarations and their scope-specific diagnostics. -/
structure Table (μ : Type) where
  private mk ::
  /-- The commands in declaration order, with `enabled` already evaluated. -/
  rows : List (Row μ)
  /-- The shortcuts of the rows. `shortcuts.conflicts` lists chords that were declared twice in a
  scope. -/
  shortcuts : Shortcut.Table μ

/-- Compile in declaration order. All duplicates appear in shortcuts.conflicts
by normalized address, independently of which menus are visible. -/
def build (model : σ) (cmds : List (Command σ μ)) : Table μ :=
  let rows := cmds.map (·.row model)
  ⟨rows,Shortcut.build (rows.filterMap Row.binding)⟩

/-- Select rows in declaration order for menus and contextual subsets. -/
def Table.items (t : Table μ) (includeRow : Row μ → Bool) : List (Menu.Item μ) :=
  (t.rows.filter includeRow).map Row.item

/-- Group by stable key in first-declaration order with localized titles. -/
def Table.groups (t : Table μ) (title : String → String := id) : List (MenuBar.Group μ) :=
  (t.rows.map Row.group).eraseDups.map fun key =>
    ⟨key,title key,t.items (·.group == key)⟩

/-- Replace the keyboard table on the window's existing routing policy. -/
def Table.install (t : Table μ) (cfg : Route.Config μ lim α) : Route.Config μ lim α :=
  {cfg with shortcuts := t.shortcuts}

/-- Resolve against active scopes with the same exclusive arbitration as Route. -/
def Table.route (t : Table μ) (scopes : List Shortcut.Scope) (text widget : Shortcut.Handler μ)
    (event : Event) : Option (Shortcut.Delivery μ) :=
  Shortcut.routeEvent t.shortcuts scopes text widget event

end LeanGtk.MenuCommands
