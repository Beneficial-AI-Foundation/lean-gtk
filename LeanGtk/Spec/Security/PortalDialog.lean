import LeanGtk.Backend.Portal.FileChooser

/-! # The file dialog of the desktop portal (Plan.md §4.10 B-1 and B-2, §4.11 C-3)

These statements are about the calls and the answers. That a call is only sent for an `openDialog` that
the runtime accepted and that is still backed by a user action (C-1) is not said here: it belongs to the
loop that sends it (row 23.26, `Security/PortalDialogLoop`). Nor do they say what the portal shows. -/

namespace LeanGtk.Spec
open Portal.FileChooser DBus DBus.Wire

/-- PRIMARY SPEC
B-2, C-3. If the bus client writes the call that was prepared for a dialog, then the bytes decode to one
method call to the given portal with exactly the parent, title and options of that dialog. The method is
`SaveFile` for a file to write and `OpenFile` otherwise. The options are the token and, for a folder, the
option `directory`, which is only sent to a portal of version 3 or later; for files with types, one filter
with one pattern for each type; otherwise nothing more. The title has at most 4096 bytes and no zero byte,
and the types are ones that can be used. -/
def portal_dialog_call : Prop :=
  ∀ (lim : Limits) (owner caller token parent : String) (d : DialogRequest) (version : UInt32) (r : Request),
    prepare lim owner caller token d parent version = .ok r →
    d.title.utf8ByteSize ≤ 4096 ∧ d.title.contains '\x00' = false ∧ d.validTypes = true ∧
    (d.mode = .directory → 3 ≤ version) ∧
    ∀ (bus : Limits) (c : Client.State bus) (w : Client.Write bus), c.call r.call = .ok w →
      ∃ (m : Message) (options : List (Atom × Wire.Value)),
        Message.decode bus w.bytes = .ok m ∧ m.kind = 1 ∧ m.serial = w.serial ∧
        Export.text m 1 = some "/org/freedesktop/portal/desktop" ∧
        Export.text m 2 = some "org.freedesktop.portal.FileChooser" ∧
        Export.text m 3 = some (if d.mode = .saveFile then "SaveFile" else "OpenFile") ∧
        Export.text m 6 = some owner ∧ Export.text m 8 = some "ssa{sv}" ∧
        m.body = [.atom (.string parent),.atom (.string d.title),
          .dict ((.string "handle_token",.variant "s" (.atom (.string token))) :: options)] ∧
        (d.mode = .directory → options = [(.string "directory",.variant "b" (.atom (.boolean true)))]) ∧
        (d.mode ≠ .directory → d.types = [] → options = []) ∧
        (d.mode ≠ .directory → d.types ≠ [] → ∃ name, options =
          [(.string "filters",.variant "a(sa(us))" (.array [.record [.atom (.string name),
            .array (d.types.map fun t => .record [.atom (.uint32 0),.atom (.string (glob t))])]]))])

/-- PRIMARY SPEC
B-1. Whatever message the bus codec accepts, reading it as the answer to a dialog gives a result and never
an error. The message lies within the limits of the codec. The result is `none` exactly if the message is
not the signal that the request waits for. Otherwise it names the dialog of the request, and a path in it
has at most as many bytes as the limit for a drop allows. -/
def portal_dialog_decode : Prop :=
  ∀ (lim : Limits) (p : Pending) (sender : String) (b : ByteArray) (m : Message),
    Message.decode lim b = .ok m →
    Message.Progress lim 0 b 0 (.done m b.size) ∧
    (p.answer lim (.signal sender m) = none ↔ p.rule.accepts sender m = false) ∧
    ∀ c, p.answer lim (.signal sender m) = some c → c.dialog = p.dialog ∧
      ∀ g, c = .selected g → g.path.utf8ByteSize ≤ lim.clipboard

/-- PRIMARY SPEC
C-3. A grant from the portal needs all of this: a call prepared for a dialog, a reply that confirmed its
handle, and a `Response` signal from the same portal on that handle with the code 0 and exactly one URI.
The grant names exactly that dialog. Its path is what `FileDrop.path?` reads from the URI, so the file is on
this machine, and it passes `FileDrop.validPath`. For a dialog for files with types it ends with a dot and
one of the types, in upper or lower case, and it never ends with a slash unless a folder was asked for. -/
def portal_dialog_grant : Prop :=
  ∀ (lim limits : Limits) (owner caller token parent : String) (d : DialogRequest) (version : UInt32)
    (r : Request) (serial : UInt32) (reply event : Session.Event) (p : Pending) (g : Grant),
    prepare lim owner caller token d parent version = .ok r → r.confirm serial reply = .ok p →
    p.answer limits event = some (.selected g) →
    g.dialog = d ∧
    ∃ m results uri, event = .signal owner m ∧ m.kind = 4 ∧ Export.text m 1 = some r.handle ∧
      Export.text m 2 = some "org.freedesktop.portal.Request" ∧ Export.text m 3 = some "Response" ∧
      m.body = [.atom (.uint32 0),.dict results] ∧
      uris results = [.variant "as" (.array [.atom (.string uri)])] ∧
      FileDrop.path? uri = some g.path ∧ FileDrop.validPath g.path = true ∧ d.allows g.path = true ∧
      (d.mode ≠ .directory → g.path.endsWith "/" = false) ∧
      (d.mode ≠ .directory → d.types ≠ [] →
        ∃ t ∈ d.types, ∃ stem, g.path.toLower = stem ++ "." ++ t.toLower)

/-- PRIMARY SPEC
C-3. The answer to a dialog is one of three. It is `cancelled` exactly if the portal says so with the code
1. With the code 0 it is the grant or `failed`. Any other code, and arguments of another form, give
`failed`. Each names the dialog of the request. -/
def portal_dialog_outcomes : Prop :=
  ∀ (lim : Limits) (p : Pending) (sender : String) (m : Message), p.rule.accepts sender m = true →
    ∃ c, p.answer lim (.signal sender m) = some c ∧
      ((∃ g, c = .selected g ∧ g.dialog = p.dialog) ∨ c = .cancelled p.dialog ∨
        ∃ reason, c = .failed p.dialog reason) ∧
      (c = .cancelled p.dialog ↔ ∃ results, m.body = [.atom (.uint32 1),.dict results]) ∧
      ((¬ ∃ code results, m.body = [.atom (.uint32 code),.dict results] ∧ (code = 0 ∨ code = 1)) →
        ∃ reason, c = .failed p.dialog reason)

end LeanGtk.Spec
