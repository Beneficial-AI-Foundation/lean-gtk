import LeanGtk.App.Fs
import LeanGtk.Backend.Mac.Panels
import LeanGtk.Backend.Win.Dialog

/-! # File types of a dialog (Plan.md §4.11 C-1 and C-3, docs/requests-plan.md §5.8)

The types are part of the request, so a grant carries them. These statements say what a list must be
before a host sees it, what AppKit is told, and what a grant for a request with types names. That the
panel of the system shows only such files is outside them: AppKit does that. So is the content of a file,
which its name does not tell. What the dialog of Windows is told is in
`Security/WinDialogTypes`, and the portal in `Security/PortalDialog`. -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
C-1, C-3. On every system, a batch of commands gives the host only dialogs with a list of at most 16
types, each of 1 to 16 ASCII letters or digits. A dialog with any other list is denied with a reason that
hosts count as a refusal, and changes nothing. A list that is empty is always good. -/
def dialog_types_checked : Prop :=
  ∀ (μ ε : Type) (lim : Limits) (a : Activation.State) (session : Lifecycle.Session μ)
    (owner : Option Lifecycle.Owner),
    (∀ (s : Commands.State μ lim) (cmds : List (Cmd μ ε)),
      ∀ r ∈ (Commands.run a session s cmds owner).records, ∀ token d,
        r.request = .privileged token (.openDialog d) →
        d.types.length ≤ 16 ∧ ∀ t ∈ d.types,
          t ≠ "" ∧ t.utf8ByteSize ≤ 16 ∧ ∀ c ∈ t.toList, c.isAlphanum = true) ∧
    (∀ (s : Commands.State μ lim) token d, d.validTypes = false →
      ∃ reason, Commands.refusable reason = true ∧
        Commands.issue a session owner s (.openDialog token d : Cmd μ ε) = some (s,.denied reason)) ∧
    ∀ d : DialogRequest, d.types = [] → d.validTypes = true

/-- PRIMARY SPEC
C-3. When a panel is submitted to AppKit, the bytes after the header are the title and the types of
exactly the request that waits for the answer. No two requests for files that can be submitted and differ
in title or types give the same bytes, so a title cannot be read as a type. A request without types, or
for a folder, gives its title alone, as before there were types. -/
def dialog_types_packet : Prop :=
  (∀ (μ ε : Type) (lim : Limits) (s next : Mac.Panels.State lim) (c : Mac.Transfer.Clock lim)
    (r : Commands.Receipt μ ε) (p : Mac.Transfer.Packet), s.dispatch c r = .ok (next,p) →
    ∃ d, next.pending = some d ∧ d.validTypes = true ∧ d.title.contains '\x00' = false ∧
      p.bytes.extract 32 p.bytes.size = (Mac.Transfer.panelText d).toUTF8) ∧
  (∀ d e : DialogRequest, d.mode ≠ .directory → e.mode ≠ .directory →
    d.validTypes = true → e.validTypes = true →
    d.title.contains '\x00' = false → e.title.contains '\x00' = false →
    (Mac.Transfer.panelText d).toUTF8 = (Mac.Transfer.panelText e).toUTF8 →
    d.title = e.title ∧ d.types = e.types) ∧
  ∀ d : DialogRequest, d.types = [] ∨ d.mode = .directory → Mac.Transfer.panelText d = d.title

/-- PRIMARY SPEC
C-3. A grant from the macOS panel, from the file dialog of Windows or from the toolkit's own chooser, for
a request for files with types, names a path that ends with a dot and one of these types, in upper or
lower case. Without types, and for a folder, no path is refused for its type. -/
def dialog_types_grant : Prop :=
  (∀ g : Grant,
    ((∃ (lim : Limits) (s next : Mac.Panels.State lim) (b : ByteArray),
        s.receive b = .ok (next,some (.selected g))) ∨
      (∃ (lim : Limits) (d : DialogRequest) (b : ByteArray), Win.Dialog.selection lim d b = .ok g) ∨
      ∃ (s : FileChooser.State) (i : FileChooser.Input), FileChooser.step s i = .finished (some g)) →
    g.dialog.mode ≠ .directory → g.dialog.types ≠ [] →
    ∃ t ∈ g.dialog.types, ∃ stem, g.path.toLower = stem ++ "." ++ t.toLower) ∧
  ∀ (d : DialogRequest) (path : String), d.types = [] ∨ d.mode = .directory → d.allows path = true

end LeanGtk.Spec
