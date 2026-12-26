import LeanGtk.Backend.DBus.Session
import LeanGtk.Core.FileDrop
import LeanGtk.App.Fs

/-! # The file dialog of the desktop (Plan.md §4.10 B-1 and B-2, §4.11 C-1 and C-3)

The calls and answers of
[FileChooser](https://flatpak.github.io/xdg-desktop-portal/docs/doc-org.freedesktop.portal.FileChooser.html)
for one `DialogRequest` (docs/requests-plan.md §5.8, part 4). Nothing here talks to the bus, and a prepared
call is no permission: the host must still check the user activation when it sends the call.

**How the loop uses this** (row 23.26), in the order of `OpenUri`:

1. Resolve `org.freedesktop.portal.Desktop` to its unique name. For a folder also send `askVersion` and
   read the answer with `readVersion`: before version 3 the portal ignores the option `directory` and would
   offer files. `prepare` refuses a folder unless it is given version 3 or later.
2. `prepare` with a fresh token gives the `rule` to subscribe to and the `call` to send afterwards.
3. Give the reply of the call to `Request.confirm`. A `Response` can come before that reply, so keep it.
4. Give signals to `Pending.answer`. `none` is a signal for somebody else; go on waiting. A `Completion`
   ends the request.

An error of `prepare`, `readVersion` or `confirm`, a failed call and a lost portal are `.failed` for the
dialog. None of them ends the loop.

**What ties an answer to its request.** The sender is the unique name of the portal, which the bus writes
and no other program can forge, and the path is the handle that the portal returned for this very call. The
token only makes the path new, so that a late answer to an older request does not fit. It is not a secret.

**What a choice means.** Exactly one `file:` URI of this machine, read by `FileDrop`, with a type that the
request allows. The filter only helps the user: the portal may return a file that does not match it. A grant
names a path and opens nothing. In a sandbox the path lies in the document store below `/run/user`; the file
name is kept there. -/

namespace LeanGtk.Portal.FileChooser
open DBus DBus.Wire

private def path := "/org/freedesktop/portal/desktop"
private def iface := "org.freedesktop.portal.FileChooser"
private def bad := Error.protocol "FileChooser"

/-- The first version of the interface in which `OpenFile` can choose a folder. -/
def folderVersion : UInt32 := 3

/-- Ask the portal for the version of its file chooser. Only a dialog for a folder needs it. -/
def askVersion (owner : String) : Result Client.Call := do
  if !validUniqueName owner then throw (.invalidArgument "resolve the file chooser portal first")
  return {destination := owner,path := path,interface := some "org.freedesktop.DBus.Properties",
          member := "Get",signature := "ss",body := [.atom (.string iface),.atom (.string "version")]}

/-- Read the reply to `askVersion`. -/
def readVersion (owner : String) (serial : UInt32) (event : Session.Event) : Result UInt32 := do
  let .returned id m := event | throw (bad "no version")
  let some (.atom (.uint32 reply)) := Message.lookup m.fields 5 | throw (bad "no version")
  let [.variant "u" (.atom (.uint32 version))] := m.body | throw (bad "no version")
  if serial == 0 || id != serial || reply != serial || m.kind != 2 ||
      Export.text m 7 != some owner || Export.text m 8 != some "v" then throw (bad "no version")
  return version

/-- The name of an X11 window as the parent of a dialog. Zero is no window. -/
def parentWindow (window : UInt32) : String :=
  if window == 0 then "" else "x11:" ++ String.ofList (Nat.toDigits 16 window.toNat)

private def hex (c : Char) : Bool := c.isDigit || ('a' ≤ c.toLower && c.toLower ≤ 'f')

private def validParent (parent : String) : Bool :=
  parent.isEmpty || (parent.startsWith "x11:" && 4 < parent.utf8ByteSize && parent.utf8ByteSize ≤ 12 &&
    (parent.drop 4).toString.toList.all hex && !(parent.drop 4).toString.toList.all (· == '0'))

private def validTitle (title : String) : Bool := title.utf8ByteSize ≤ 4096 && !title.contains '\x00'

private def validPeers (owner caller : String) : Bool := validUniqueName owner && validUniqueName caller

private def validToken (token : String) : Bool :=
  !token.isEmpty && token.utf8ByteSize ≤ 255 && token.toList.all fun c => c.isAlphanum || c == '_'

/-- The pattern for one type of file. Patterns are case-sensitive, so each letter stands there in both
cases, in the form that the documentation of the portal gives: `*.[pP][nN][gG]`. -/
def glob (type : String) : String :=
  "*." ++ String.ofList (type.toList.flatMap fun c =>
    if c.isAlpha then ['[',c.toLower,c.toUpper,']'] else [c])

/-- The one filter of a dialog. Its name, which the user sees, lists the endings: `*.png *.jpg`. It needs
no translation. -/
def filter (types : List String) : Wire.Value :=
  .record [.atom (.string (" ".intercalate (types.map ("*." ++ ·)))),
    .array (types.map fun t => .record [.atom (.uint32 0),.atom (.string (glob t))])]

/-- The options of a call. The dialog is modal and chooses a single file without being told. -/
def options (d : DialogRequest) (token : String) : List (Atom × Wire.Value) :=
  (.string "handle_token",.variant "s" (.atom (.string token))) ::
    if d.mode = .directory then [(.string "directory",.variant "b" (.atom (.boolean true)))]
    else if d.types = [] then []
    else [(.string "filters",.variant "a(sa(us))" (.array [filter d.types]))]

/-- The method for a mode. A folder is chosen with `OpenFile` and an option. -/
def method : DialogMode → String
  | .saveFile => "SaveFile"
  | .openFile | .directory => "OpenFile"

/-- One call, the signal that answers it, and the dialog that both belong to. -/
structure Request where
  private mk ::
  /-- The dialog of the program. -/
  dialog : DialogRequest
  /-- The method call. Send it after the bus has confirmed `rule`. -/
  call : Client.Call
  /-- The signal to subscribe to. -/
  rule : Session.Rule
  /-- The path that the portal must return. -/
  handle : String

private def checkCall (lim : Limits) (owner caller token : String) (d : DialogRequest) (parent : String)
    (version : UInt32) : Result Unit :=
  if lim.paragraphBytes < d.title.utf8ByteSize then
    .error (.limitExceeded .paragraphBytes d.title.utf8ByteSize lim.paragraphBytes)
  else if validTitle d.title = false then .error (.invalidArgument "invalid dialog title")
  else if d.validTypes = false then d.checkTypes
  else if validPeers owner caller = false then .error (.invalidArgument "invalid FileChooser peer")
  else if validToken token = false then .error (.invalidArgument "invalid FileChooser token")
  else if validParent parent = false then .error (.invalidArgument "invalid FileChooser parent")
  else if d.mode = .directory ∧ version < folderVersion then
    .error (.unsupported "this portal cannot choose a folder")
  else .ok ()

/-- Prepare the call for a dialog. `owner` is the unique name of the portal and `caller` the one of this
connection. The token must be new for each request. The title has at most 4096 bytes. `version` is the
answer to `askVersion`; only a folder needs it. -/
def prepare (lim : Limits) (owner caller token : String) (d : DialogRequest) (parent := "")
    (version : UInt32 := 0) : Result Request := do
  checkCall lim owner caller token d parent version
  let handle := path ++ "/request/" ++ (caller.drop 1).toString.replace "." "_" ++ "/" ++ token
  let rule : Session.Rule := ⟨owner,"org.freedesktop.portal.Request","Response",some handle,"ua{sv}"⟩
  let _ ← rule.render lim
  return {
    dialog := d,rule,handle
    call := {
      destination := owner,path := path,interface := some iface,member := method d.mode
      signature := "ssa{sv}"
      body := [.atom (.string parent),.atom (.string d.title),.dict (options d token)]}}

/-- A dialog that the portal has accepted and the user has not answered. -/
structure Pending where
  private mk ::
  /-- The dialog of the program. -/
  dialog : DialogRequest
  /-- The signal that answers it. -/
  rule : Session.Rule

/-- Read the reply to the call. A portal before 0.9 returns another path; that is refused, as for
`OpenUri`. -/
def Request.confirm (r : Request) (serial : UInt32) (event : Session.Event) : Result Pending := do
  let .returned id m := event | throw (bad "no request")
  let some (.atom (.uint32 reply)) := Message.lookup m.fields 5 | throw (bad "no request")
  let [.atom (.objectPath handle)] := m.body | throw (bad "no request")
  if serial == 0 || serial != id || serial != reply || m.kind != 2 || handle != r.handle ||
      Export.text m 7 != some r.rule.sender || Export.text m 8 != some "o" then
    throw (bad "unexpected request")
  return ⟨r.dialog,r.rule⟩

/-- How a dialog ended. The host maps it to a message of the program. -/
inductive Completion where
  /-- The user chose this. -/
  | selected (grant : Grant)
  /-- The user closed the dialog without a choice. -/
  | cancelled (dialog : DialogRequest)
  /-- There was no dialog, or its answer cannot be used. -/
  | failed (dialog : DialogRequest) (reason : Error)
  deriving DecidableEq, Repr

/-- The dialog that ended. -/
def Completion.dialog : Completion → DialogRequest
  | .selected g => g.dialog
  | .cancelled d | .failed d _ => d

/-- The values of the key `uris`. The bus codec refuses a key that is there twice, and so does `chosen`. -/
def uris (results : List (Atom × Wire.Value)) : List Wire.Value :=
  (results.filter fun e => e.1 == .string "uris").map (·.2)

/-- The one choice in the results of a successful response. Other keys are ignored. -/
def chosen (lim : Limits) (d : DialogRequest) (results : List (Atom × Wire.Value)) : Result Grant :=
  match uris results with
  | [.variant "as" (.array [.atom (.string uri)])] => do
    let files ← FileDrop.decode lim uri.toUTF8
    let [file] := files.files.toList | throw (bad "not one file")
    -- A list of URIs can hold comments. The text must be the URI itself.
    if FileDrop.path? uri ≠ some file.path then throw (bad "not one URI")
    if d.mode ≠ .directory ∧ file.path.endsWith "/" = true then throw (bad "a folder in place of a file")
    if d.allows file.path = false then throw (.invalidArgument "chosen file has another type")
    return ⟨file.path,d⟩
  | [] => .error (bad "no uris")
  | [.variant "as" (.array [])] => .error (bad "no file")
  | [.variant "as" (.array (_ :: _ :: _))] => .error (bad "more than one file")
  | _ => .error (bad "malformed uris")

/-- What the arguments of a `Response` say. 0 is success, 1 is cancelled by the user, and every other
number means that the dialog ended in another way. -/
def outcome (lim : Limits) (d : DialogRequest) : List Wire.Value → Completion
  | [.atom (.uint32 code),.dict results] =>
    if code = 0 then match chosen lim d results with
      | .ok g => .selected g
      | .error e => .failed d e
    else if code = 1 then .cancelled d
    else .failed d (bad "the dialog ended without an answer")
  | _ => .failed d (bad "malformed response")

/-- `none` if the event is not the response to this request. Otherwise the request has ended. -/
def Pending.answer (lim : Limits) (p : Pending) : Session.Event → Option Completion
  | .signal sender m => if p.rule.accepts sender m then some (outcome lim p.dialog m.body) else none
  | _ => none

/-- What a successful `prepare` has checked and built. -/
theorem prepare_ok {lim : Limits} {owner caller token parent : String} {d : DialogRequest}
    {version : UInt32} {r : Request} (ok : prepare lim owner caller token d parent version = .ok r) :
    r.dialog = d ∧
    r.rule = ⟨owner,"org.freedesktop.portal.Request","Response",some r.handle,"ua{sv}"⟩ ∧
    r.call = {
      destination := owner,path := "/org/freedesktop/portal/desktop"
      interface := some "org.freedesktop.portal.FileChooser",member := method d.mode
      signature := "ssa{sv}"
      body := [.atom (.string parent),.atom (.string d.title),.dict (options d token)]} ∧
    d.title.utf8ByteSize ≤ 4096 ∧ d.title.contains '\x00' = false ∧ d.validTypes = true ∧
    (d.mode = .directory → folderVersion ≤ version) := by
  simp only [prepare,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i checked
  split at ok <;> try contradiction
  cases ok
  refine ⟨rfl,rfl,rfl,?_⟩
  simp only [checkCall,DialogRequest.checkTypes] at checked
  repeat' first | contradiction | split at checked
  all_goals simp_all [validTitle]

/-- Confirming keeps the dialog and the signal. -/
theorem Request.confirm_ok {r : Request} {serial : UInt32} {e : Session.Event} {p : Pending}
    (ok : r.confirm serial e = .ok p) : p.dialog = r.dialog ∧ p.rule = r.rule := by
  simp only [confirm,bind,Except.bind,pure,Except.pure] at ok
  repeat' first | contradiction | split at ok
  all_goals cases ok
  all_goals exact ⟨rfl,rfl⟩

/-- Everything that `chosen` has checked. -/
theorem chosen_ok {lim : Limits} {d : DialogRequest} {results : List (Atom × Wire.Value)} {g : Grant}
    (ok : chosen lim d results = .ok g) :
    ∃ uri, uris results = [.variant "as" (.array [.atom (.string uri)])] ∧
      FileDrop.path? uri = some g.path ∧ FileDrop.validPath g.path = true ∧
      g.path.utf8ByteSize ≤ lim.clipboard ∧ g.dialog = d ∧ d.allows g.path = true ∧
      (d.mode ≠ .directory → g.path.endsWith "/" = false) := by
  unfold chosen at ok
  split at ok <;> try contradiction
  rename_i uri single
  refine ⟨uri,single,?_⟩
  simp only [bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i files _
  split at ok <;> try contradiction
  rename_i file one
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  cases ok
  have size := files.bounded
  rw [one] at size
  simp_all [file.valid]

end LeanGtk.Portal.FileChooser
