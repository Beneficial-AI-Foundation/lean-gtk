import LeanGtk.Backend.Mac.Pasteboard
import LeanGtk.App.Fs

/-! # Native file panel provenance (Plan.md §3.4, §4.11 C-1, C-3, C-5)

Use the LPN1 format documented in Mac.Pasteboard. An independent serial
identifies each panel, even when the application reuses a dialog ID.
Only a confirmed single local selection may produce a success. The shim
must use file, directory or save mode as requested and transmit the exact
absolute path. It owns overwrite confirmation. The application owns every
decision about allowed roots, symlinks, sandbox access and file operations.
A Grant records the user's choice and its provenance, never an open file.

A path that `validPath` refuses, such as a name with a line break, answers `.failed` like a panel that
could not open, and `State.refusal` keeps the reason for `Loop.Stats`. It does not end the run.

The types of files of a request (`DialogRequest.types`) go to AppKit with the title, and the panel offers
only such files. `selection` checks the path again, because the panel is outside what is proved and lets
more through: AppKit knows types rather than names, so a list with `jpg` can also offer `a.jpeg`, and an
alias is reported under its own name. Such a path answers `.failed`. What has the right name can still be
a package, which is a folder, or hold anything, so the program must check what it reads.
-/
namespace LeanGtk.Mac.Panels
open LeanGtk.Mac.Transfer

variable {μ ε : Type} {lim : Limits}

/-- One in-flight panel. The original application ID and title remain
with the dialog, and the platform cannot substitute a different origin. -/
structure State (lim : Limits) where
  private mk ::
  serial : UInt64
  pending : Option DialogRequest
  /-- Why the path of the panel that ended last was refused. -/
  refusal : Option Error := none

/-- Initialize once for the lifetime of the host. -/
def State.empty (lim : Limits) : State lim := {serial := 0,pending := none}

/-- Keep the unsubmitted receipt at the producer when busy. On expiry
or refusal no panel is created. -/
def State.dispatch (s : State lim) (c : Clock lim) (r : Commands.Receipt μ ε) :
    Result (State lim × Packet) := do
  if s.pending.isSome then throw (.invalidArgument "panel busy")
  let .privileged _ (.openDialog dialog) := r.request | throw Cmd.denied
  let packet ← submit c s.serial r
  return ({serial := packet.serial,pending := some dialog},packet)

/-- A panel is only submitted for a request with a list of types that can be used, and AppKit gets the
title and these types. -/
theorem State.dispatch_types {s next : State lim} {c : Clock lim} {r : Commands.Receipt μ ε} {p : Packet}
    (ok : s.dispatch c r = .ok (next,p)) :
    ∃ t d, r.request = .privileged t (.openDialog d) ∧ next.pending = some d ∧ d.validTypes = true ∧
      d.title.contains '\x00' = false ∧ p.bytes.extract 32 p.bytes.size = (panelText d).toUTF8 := by
  simp only [dispatch,bind,Except.bind,pure,Except.pure] at ok
  repeat' first | contradiction | split at ok
  all_goals cases ok
  rename_i request _ sent
  exact ⟨_,_,request,rfl,submit_panel request sent⟩

/-- A completed selection, user or host cancellation, or refusal.
The host can map these values to application messages. -/
inductive Completion where
  | selected (grant : Grant)
  | cancelled (dialog : DialogRequest)
  | failed (dialog : DialogRequest)
  deriving DecidableEq, Repr

/-- Revoke locally before asking AppKit to dismiss the matching panel.
Queued completions for this serial are now inert. On teardown discard
the local completion as well, so nothing reaches a new window. -/
def State.cancel (s : State lim) (serial : UInt64) :
    State lim × Option (Packet × Completion) := Id.run do
  let some d := s.pending | return (s,none)
  if serial != s.serial then return (s,none)
  return ({serial := s.serial,pending := none},some (revoke (.panel d.mode) serial,.cancelled d))

/-- An absolute local name using the file chooser's component policy.
The filesystem root is a directory only. No decoding of URLs, expansion,
trimming, normalization or traversal is performed. -/
def validPath (mode : DialogMode) (path : String) : Bool := Id.run do
  if path == "/" then return mode == .directory
  if !path.startsWith "/" then return false
  for component in (path.drop 1).split '/' do
    if !FileChooser.basename component.toString then return false
  return true

private def selection (lim : Limits) (d : DialogRequest) (b : ByteArray) : Result Grant := do
  check lim .paragraphBytes b.size
  let some path := String.fromUTF8? b | throw (.malformed "panel" 0 "invalid path UTF-8")
  if !validPath d.mode path then throw (.invalidArgument "invalid local panel path")
  if !d.allows path then throw (.invalidArgument "panel path has another file type")
  return ⟨path,d⟩

/-- Match the serial and exact dialog mode before interpreting any path.
A user can deliberate past the activation deadline. Only opening the
panel requires the current activation. A path that is refused ends the panel
with `.failed`, and `refusal` says why. -/
def State.receive (s : State lim) (b : ByteArray) :
    Result (State lim × Option Completion) := do
  let reply ← decode lim b
  let .panel mode := reply.op | throw (.protocol "panel" "unexpected service")
  if reply.serial > s.serial then throw (.protocol "panel" "future reply")
  let some d := s.pending | return (s,none)
  if reply.serial != s.serial then return (s,none)
  if mode != d.mode then throw (.protocol "panel" "mode mismatch")
  let done : State lim := {serial := s.serial,pending := none}
  match reply.outcome with
  | .cancelled => return (done,some (.cancelled d))
  | .failed => return (done,some (.failed d))
  | .success bytes => match selection lim d bytes with
    | .ok grant => return (done,some (.selected grant))
    | .error e => return ({done with refusal := some e},some (.failed d))

private theorem selection_ok (lim : Limits) (d : DialogRequest) (b : ByteArray) (g : Grant)
    (ok : selection lim d b = .ok g) :
    g.dialog = d ∧ validPath g.dialog.mode g.path = true ∧ g.dialog.allows g.path = true := by
  simp only [selection,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  cases ok
  simp_all

/-- Selection preserves the exact originating dialog, checks the path,
and consumes the pending panel in the same transition. -/
theorem State.grant_origin (s next : State lim) (b : ByteArray) (g : Grant)
    (ok : s.receive b = .ok (next,some (.selected g))) :
    s.pending = some g.dialog ∧ validPath g.dialog.mode g.path = true ∧ next.pending = none := by
  simp only [receive,bind,Except.bind,pure,Except.pure] at ok
  repeat' first | contradiction | split at ok
  all_goals cases ok
  rename_i accepted
  obtain ⟨eq,valid,_⟩ := selection_ok _ _ _ _ accepted
  exact ⟨by rw [eq]; assumption,valid,rfl⟩

/-- The path of a grant has one of the types of its request, if there are any. -/
theorem State.grant_allows (s next : State lim) (b : ByteArray) (g : Grant)
    (ok : s.receive b = .ok (next,some (.selected g))) : g.dialog.allows g.path = true := by
  simp only [receive,bind,Except.bind,pure,Except.pure] at ok
  repeat' first | contradiction | split at ok
  all_goals cases ok
  rename_i accepted
  exact (selection_ok _ _ _ _ accepted).2.2

/-- The answer for the open panel ends it, whatever path it names. It is the grant for that path, or
`.failed` for the same dialog with the reason in `refusal`. It is never an error, so it cannot end
the run, and the next panel can open. -/
theorem State.receive_ends (s : State lim) (b path : ByteArray) (d : DialogRequest) (reply : Reply)
    (read : decode lim b = .ok reply) (op : reply.op = .panel d.mode) (serial : reply.serial = s.serial)
    (success : reply.outcome = .success path) (waiting : s.pending = some d) :
    ∃ next, next.pending = none ∧ next.serial = s.serial ∧
      ((∃ g, g.dialog = d ∧ next.refusal = none ∧ s.receive b = .ok (next,some (.selected g))) ∨
       (∃ e, next.refusal = some e ∧ s.receive b = .ok (next,some (.failed d)))) := by
  cases chosen : selection lim d path with
  | ok g =>
    exact ⟨{serial := s.serial,pending := none},rfl,rfl,.inl ⟨g,(selection_ok _ _ _ _ chosen).1,rfl,by
      simp [receive,read,op,serial,success,waiting,chosen,bind,Except.bind,pure,Except.pure]⟩⟩
  | error e =>
    exact ⟨{serial := s.serial,pending := none,refusal := some e},rfl,rfl,.inr ⟨e,rfl,by
      simp [receive,read,op,serial,success,waiting,chosen,bind,Except.bind,pure,Except.pure]⟩⟩

end LeanGtk.Mac.Panels
