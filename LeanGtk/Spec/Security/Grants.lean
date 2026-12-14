import LeanGtk.App.Fs

/-! # File chooser grants (Plan.md §4.11 C-3) -/

namespace LeanGtk.Spec
open FileChooser

/-- PRIMARY SPEC
C-3. A successful chooser returns exactly the selected path and originating
dialog, and only in response to confirmation of the current selection.
Every possible outgoing filesystem request asks for a directory listing. -/
def chooser_grant : Prop :=
  (∀ (s : State) (i : Input) (g : Grant),
    step s i = .finished (some g) ↔
      i = .user s.ticket (.confirm s.name) ∧
      s.candidate = some g.path ∧ g.dialog = s.ticket.dialog) ∧
  ∀ request : FsRequest, ∃ ticket, request = .list ticket

/-- PRIMARY SPEC
C-3. The granted path belongs to the displayed directory. Opening requires
a listed file, saving may create a new basename, and choosing a directory
returns that directory. No loading or failed listing can produce a grant. -/
def chooser_path : Prop :=
  ∀ (s : State) (i : Input) (g : Grant), step s i = .finished (some g) →
    ∃ entries, s.listing = .ready entries ∧
      match g.dialog.mode with
      | .directory => g.path = s.ticket.directory
      | .openFile => g.path = child s.ticket.directory s.name ∧ basename s.name = true ∧
        entries.contains ⟨s.name,.file⟩ = true
      | .saveFile => g.path = child s.ticket.directory s.name ∧ basename s.name = true ∧
        entries.contains ⟨s.name,.directory⟩ = false

end LeanGtk.Spec
