import LeanGtk.App.Cmd
import LeanGtk.Widgets.FileChooser
import Std.Data.HashSet.Basic

/-! # Host-interpreted directory browsing (Plan.md §4.11 C-3, R-PDF-7)

After the normal activation gate yields a privileged openDialog, the host
starts a chooser with a fresh dialog id and its own starting directory. It
interprets each list request and echoes the ticket. The host owns path
resolution, allowed roots, symlinks, overwrite policy and all file access.
These slash-separated names can equally describe a virtual document store.
-/

namespace LeanGtk

/-- A choice and its provenance, never a handle or an assertion of authority.
The originating dialog includes its identifier and open/save/directory mode. -/
structure Grant where
  /-- The path that the user chose. The file was not opened or checked. -/
  path : String
  /-- The request that the choice answers. -/
  dialog : DialogRequest
  deriving DecidableEq, Repr

/-- The generation distinguishes a revisit or a retry at the same path. -/
structure FileChooser.Ticket where
  /-- The request that opened the chooser. -/
  dialog : DialogRequest
  /-- Counts the listings that the chooser has asked for. The first is 0. -/
  generation : Nat
  /-- The folder to list, as a path of the host. -/
  directory : String
  deriving DecidableEq, Repr

/-- Listing is the only host operation a chooser can request. -/
inductive FsRequest where
  /-- List the ticket's folder. Answer with `FileChooser.Input.reply` and the same ticket. -/
  | list (ticket : FileChooser.Ticket)
  deriving DecidableEq, Repr

namespace FileChooser

/-- Hosts report denial or failure as none. User events are scoped like
responses so a delayed row click cannot navigate a different folder. -/
inductive Input where
  /-- The entries of the ticket's folder, or `none` if the host could not list it. An answer to an
  old ticket is ignored. -/
  | reply (ticket : Ticket) (entries : Option (Array Entry))
  /-- What the user did in the chooser. An action on an old listing is ignored. -/
  | user (ticket : Ticket) (action : Action)
  deriving DecidableEq, Repr

/-- Back navigation pops a previous prefix length, stopping at the host root. -/
structure State where
  /-- The current folder and listing request. -/
  ticket : Ticket
  /-- Bounds for names, paths and the number of entries. -/
  limits : Limits
  /-- Lengths, in characters, of the paths to go back to. The nearest comes first. Empty in the
  starting folder. -/
  parents : List Nat := []
  /-- What is known of the current folder. -/
  listing : Listing := .loading
  /-- The selected file, or the name typed in a save dialog. -/
  name : String := ""

/-- A transition either continues with optional host work or finishes.
A terminal none is cancellation. Discard the session after either finish. -/
inductive Output where
  /-- The chooser goes on with this state. Give the request, if there is one, to the host. -/
  | active (state : State) (request : Option FsRequest := none)
  /-- The user confirmed a choice, or cancelled (`none`). -/
  | finished (choice : Option Grant)

private def printable (s : String) : Bool :=
  !s.trimAscii.isEmpty && s.all fun c =>
    let n := c.toNat
    n ≥ 32 && !(127 ≤ n && n ≤ 159) && !(0x2028 ≤ n && n ≤ 0x202E) &&
      !(0x2066 ≤ n && n ≤ 0x2069)

/-- A literal single component. Reject dot traversal, both path separators,
controls and explicit bidi overrides. Never silently trim or rewrite a name. -/
def basename (s : String) : Bool :=
  s != "." && s != ".." && !s.contains '/' && !s.contains '\\' && printable s

/-- Resolve one approved name in the host's slash-separated namespace. -/
def child (directory name : String) : String :=
  directory ++ (if directory.endsWith "/" then "" else "/") ++ name

private def checkName (s : State) (name : String) : Result Unit := do
  s.limits.check .paragraphBytes name.utf8ByteSize
  if !basename name then throw (.invalidArgument "file chooser basename")
  let dir := s.ticket.directory
  let bytes := dir.utf8ByteSize + (if dir.endsWith "/" then 0 else 1) + name.utf8ByteSize
  s.limits.check .paragraphBytes bytes

private def valid (s : State) (name : String) : Bool := (checkName s name).isOk

private def validate (s : State) (entries : Option (Array Entry)) : Result (Array Entry) := do
  let some entries := entries | throw (.notFound "directory listing")
  s.limits.check .children entries.size
  let mut seen : Std.HashSet String := ∅
  for e in entries do
    checkName s e.name
    if seen.contains e.name then throw (.invalidArgument "duplicate file chooser entry")
    seen := seen.insert e.name
  return entries

/-- Start at the host-selected root after activation. Use a fresh id while
any replies from a previous chooser could still arrive. -/
def start (dialog : DialogRequest) (directory : String) (limits : Limits := .default) :
    Result Output := do
  limits.check .paragraphBytes directory.utf8ByteSize
  limits.check .paragraphBytes dialog.title.utf8ByteSize
  if !printable directory then throw (.invalidArgument "file chooser root")
  dialog.checkTypes
  let ticket : Ticket := ⟨dialog,0,directory⟩
  return .active {ticket,limits} (some (.list ticket))

/-- A selection must belong to a successful listing. Saving may also name
a new child. A directory choice names the current folder itself. A file
must have one of the types of the request, if it has any (`DialogRequest.allows`). -/
def State.candidate (s : State) : Option String := do
  let .ready entries := s.listing | none
  let directory := s.ticket.directory
  match s.ticket.dialog.mode with
  | .directory => return directory
  | .openFile =>
    if valid s s.name && entries.contains ⟨s.name,.file⟩ &&
        s.ticket.dialog.allows (child directory s.name) then
      return child directory s.name
    else none
  | .saveFile =>
    if valid s s.name && !entries.contains ⟨s.name,.directory⟩ &&
        s.ticket.dialog.allows (child directory s.name) then
      return child directory s.name
    else none

private theorem valid_basename (s : State) (name : String) (h : valid s name = true) :
    basename name = true := by
  cases hb : basename name with
  | true => rfl
  | false =>
    cases hc : s.limits.check .paragraphBytes name.utf8ByteSize <;>
      simp [valid,checkName,hc,hb,Except.isOk,bind,Except.bind] at h <;> contradiction

/-- The path presented to the host is exactly the mode's validated choice. -/
theorem State.candidate_path (s : State) (path : String) (h : s.candidate = some path) :
    ∃ entries, s.listing = .ready entries ∧
      match s.ticket.dialog.mode with
      | .directory => path = s.ticket.directory
      | .openFile => path = child s.ticket.directory s.name ∧ basename s.name = true ∧
        entries.contains ⟨s.name,.file⟩ = true
      | .saveFile => path = child s.ticket.directory s.name ∧ basename s.name = true ∧
        entries.contains ⟨s.name,.directory⟩ = false := by
  cases hl : s.listing with
  | loading | failed => simp [State.candidate,hl] at h
  | ready entries =>
    refine ⟨entries,rfl,?_⟩
    cases hm : s.ticket.dialog.mode <;> simp [State.candidate,hl,hm] at h ⊢
    all_goals grind [valid_basename]

/-- The choice has a type that the request allows. -/
theorem State.candidate_allows (s : State) (path : String) (h : s.candidate = some path) :
    s.ticket.dialog.allows path = true := by
  cases hl : s.listing with
  | loading | failed => simp [State.candidate,hl] at h
  | ready entries =>
    cases hm : s.ticket.dialog.mode <;> simp [State.candidate,hl,hm] at h
    · grind
    · grind
    · simp [DialogRequest.allows,hm]

/-- What the chooser shows of a listing: every folder, and the files that the request allows. -/
def State.shown (s : State) : Listing :=
  match s.listing with
  | .ready entries => .ready (entries.filter fun e => e.kind == .directory || s.ticket.dialog.allows e.name)
  | other => other

private def request (s : State) (directory : String) (parents : List Nat) :
    State × Option FsRequest :=
  let ticket := {s.ticket with directory,generation := s.ticket.generation + 1}
  ({ticket,limits := s.limits,parents},some (.list ticket))

private def browse (s : State) (i : Input) : State × Option FsRequest := Id.run do
  let stay := (s,none)
  let dir := s.ticket.directory
  match i with
  | .reply ticket entries =>
    if ticket != s.ticket || s.listing != .loading then return stay
    let listing := match validate s entries with
      | .error reason => Listing.failed reason
      | .ok rows => .ready rows
    return ({s with listing},none)
  | .user ticket action =>
    if ticket != s.ticket then return stay
    match action with
    | .retry => return request s dir s.parents
    | .parent =>
      let n :: rest := s.parents | return stay
      return request s (dir.take n).toString rest
    | .edit name =>
      if s.ticket.dialog.mode != .saveFile then return stay
      let dirBytes := dir.utf8ByteSize + (if dir.endsWith "/" then 0 else 1)
      if let .error reason := s.limits.check .paragraphBytes (dirBytes + name.utf8ByteSize) then
        return ({s with listing := .failed reason,name := ""},none)
      return ({s with name},none)
    | .select name =>
      let .ready entries := s.listing | return stay
      if !valid s name then return stay
      if entries.contains ⟨name,.directory⟩ then
        return request s (child dir name) (dir.length :: s.parents)
      if s.ticket.dialog.mode == .directory || !entries.contains ⟨name,.file⟩ ||
          !s.ticket.dialog.allows name then return stay
      return ({s with name},none)
    | .cancel | .confirm _ => return stay

/-- Only explicit confirmation of the currently displayed selection can
return a grant. A listing reply by itself can never finish a chooser. -/
def step (s : State) (i : Input) : Output :=
  if i = .user s.ticket .cancel then .finished none
  else if i = .user s.ticket (.confirm s.name) then
    match s.candidate with
    | some path => .finished (some ⟨path,s.ticket.dialog⟩)
    | none => .active s
  else
    let (next,work) := browse s i
    .active next work

/-- Render a chooser and tag its controls with the current request. -/
def State.view {μ : Type} (s : State) (send : Input → μ) (listHeight : Len := 192) : View μ :=
  let dialog := s.ticket.dialog
  let (title,accept) := match dialog.mode with
    | .openFile => ("Open file","Open")
    | .saveFile => ("Save file","Save")
    | .directory => ("Choose folder","Choose")
  FileChooser.view {
    title := if dialog.title.trimAscii.isEmpty then title else dialog.title
    directory := s.ticket.directory,listing := s.shown,name := s.name,accept
    canConfirm := s.candidate.isSome,canGoUp := !s.parents.isEmpty
    save := dialog.mode == .saveFile,directoriesOnly := dialog.mode == .directory
    types := if dialog.mode == .directory then [] else dialog.types }
    (fun a => send (.user s.ticket a)) listHeight

end FileChooser
end LeanGtk
