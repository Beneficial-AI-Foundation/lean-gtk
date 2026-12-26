import LeanGtk.Widgets.List
import LeanGtk.Widgets.TextField
import LeanGtk.View.Builder
import LeanGtk.View.Modifiers

/-! # File chooser presentation (Plan.md §4.11 C-3, R-PDF-7)

Rows identify a single child by name, never by its potentially stale position.
The application state machine supplies validation and tags each message with
the current directory request. This view has no directory access.
-/

namespace LeanGtk.FileChooser

/-- The two entry kinds supported by the chooser. -/
inductive Kind where
  /-- A file. It can be selected, but not in a dialog that chooses folders. -/
  | file
  /-- A folder. Selecting it opens it. -/
  | directory
  deriving DecidableEq, Repr

/-- A displayable basename supplied by the host. -/
structure Entry where
  /-- The name without its folder. -/
  name : String
  /-- File or folder. -/
  kind : Kind
  deriving DecidableEq, Repr

/-- Only a ready listing may be selected. -/
inductive Listing where
  /-- The host has not answered yet. -/
  | loading
  /-- The folder could not be listed, or its entries were rejected. -/
  | failed (reason : Error)
  /-- The entries, in the order in which the host gave them. -/
  | ready (entries : Array Entry)
  deriving DecidableEq, Repr

/-- A confirmation includes the selection shown when the button was drawn. -/
inductive Action where
  /-- Open the folder or select the file with this name. -/
  | select (name : String)
  /-- Set the file name in a save dialog. -/
  | edit (name : String)
  /-- Go back to the folder before this one. -/
  | parent
  /-- List the current folder again. -/
  | retry
  /-- Accept the choice with this name. -/
  | confirm (name : String)
  /-- Close the chooser without a choice. -/
  | cancel
  deriving DecidableEq, Repr

/-- Presentation data computed from the active dialog. -/
structure Model where
  /-- Heading of the dialog. -/
  title : String
  /-- The current folder, shown as text. -/
  directory : String
  /-- The entries, or why there are none. -/
  listing : Listing
  /-- The selected or typed file name. -/
  name : String
  /-- Title of the button that confirms. -/
  accept : String
  /-- Whether that button can be used. -/
  canConfirm : Bool
  /-- Whether the "Up" button can be used. -/
  canGoUp : Bool
  /-- Show a field for the file name. -/
  save : Bool
  /-- Disable the rows of files. -/
  directoriesOnly : Bool
  /-- The types of files that are offered, without the dot, or none for every file. The host has left the
  other files out of `listing`. -/
  types : List String := []

/-- What a person is told about the types: ".png, .jpg". -/
def Model.endings (m : Model) : String := ", ".intercalate (m.types.map ("." ++ ·))

private def rows {μ : Type} (m : Model) (send : Action → μ) : View μ :=
  match m.listing with
  | .loading => Text "Loading folder…"
  | .failed _ => VStack (alignment := .leading) do
    Text "Could not list this folder."
    Button "Try again" (send .retry)
  | .ready entries =>
    if entries.isEmpty then
      Text (if m.types.isEmpty then "Empty folder" else "No folders or files with " ++ m.endings)
    else ListView entries Entry.name (fun entry =>
      let folder := entry.kind == .directory
      let label := if folder then entry.name ++ "/" else entry.name
      let style := if !folder && m.name == entry.name then ButtonStyle.prominent else .plain
      Button.styled label (send (.select entry.name)) style
        |>.accessibilityLabel (if folder then "Folder " ++ entry.name else entry.name)
        |>.disabled (!folder && m.directoriesOnly)) "Folder contents"

/-- An eager scrolling list with fixed navigation and explicit accept/cancel
buttons. The save dialog has an editable basename. -/
def view {μ : Type} (m : Model) (send : Action → μ) (listHeight : Len := 192) : View μ :=
  (VStack (alignment := .leading) do
    (Text m.title).font .headline
    HStack do
      (Button "Up" (send .parent)).disabled (!m.canGoUp)
      (Text m.directory).font .caption
    (rows m send).frame (height := some (max 0 listHeight))
      (alignment := {horizontal := .leading, vertical := .top}) |>.clipped
    if m.save then
      TextField.singleLine "File name" ⟨m.name,fun s => send (.edit s)⟩
    if m.save && !m.types.isEmpty then
      (Text ("The name must end with " ++ m.endings)).font .caption
    HStack do
      Button "Cancel" (send .cancel)
      (Button.prominent m.accept (send (.confirm m.name))).disabled (!m.canConfirm))
    |>.padding 12 |>.background .surface

end LeanGtk.FileChooser
