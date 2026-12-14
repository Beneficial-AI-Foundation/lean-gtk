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
  | file | directory
  deriving DecidableEq, Repr

/-- A displayable basename supplied by the host. -/
structure Entry where
  name : String
  kind : Kind
  deriving DecidableEq, Repr

/-- Only a ready listing may be selected. -/
inductive Listing where
  | loading
  | failed (reason : Error)
  | ready (entries : Array Entry)
  deriving DecidableEq, Repr

/-- A confirmation includes the selection shown when the button was drawn. -/
inductive Action where
  | select (name : String)
  | edit (name : String)
  | parent
  | retry
  | confirm (name : String)
  | cancel
  deriving DecidableEq, Repr

/-- Presentation data computed from the active dialog. -/
structure Model where
  title : String
  directory : String
  listing : Listing
  name : String
  accept : String
  canConfirm : Bool
  canGoUp : Bool
  save : Bool
  directoriesOnly : Bool

private def rows {μ : Type} (m : Model) (send : Action → μ) : View μ :=
  match m.listing with
  | .loading => Text "Loading folder…"
  | .failed _ => VStack (alignment := .leading) do
    Text "Could not list this folder."
    Button "Try again" (send .retry)
  | .ready entries =>
    if entries.isEmpty then Text "Empty folder"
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
    HStack do
      Button "Cancel" (send .cancel)
      (Button.prominent m.accept (send (.confirm m.name))).disabled (!m.canConfirm))
    |>.padding 12 |>.background .surface

end LeanGtk.FileChooser
