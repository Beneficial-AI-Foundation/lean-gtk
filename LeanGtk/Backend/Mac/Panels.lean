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

/-- Initialize once for the lifetime of the host. -/
def State.empty (lim : Limits) : State lim := ⟨0,none⟩

/-- Keep the unsubmitted receipt at the producer when busy. On expiry
or refusal no panel is created. -/
def State.dispatch (s : State lim) (c : Clock lim) (r : Commands.Receipt μ ε) :
    Result (State lim × Packet) := do
  if s.pending.isSome then throw (.invalidArgument "panel busy")
  let .privileged _ (.openDialog dialog) := r.request | throw Cmd.denied
  let packet ← submit c s.serial r
  return (⟨packet.serial,some dialog⟩,packet)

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
  return (⟨s.serial,none⟩,some (revoke (.panel d.mode) serial,.cancelled d))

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
  return ⟨path,d⟩

/-- Match the serial and exact dialog mode before interpreting any path.
A user can deliberate past the activation deadline. Only opening the
panel requires the current activation. -/
def State.receive (s : State lim) (b : ByteArray) :
    Result (State lim × Option Completion) := do
  let reply ← decode lim b
  let .panel mode := reply.op | throw (.protocol "panel" "unexpected service")
  if reply.serial > s.serial then throw (.protocol "panel" "future reply")
  let some d := s.pending | return (s,none)
  if reply.serial != s.serial then return (s,none)
  if mode != d.mode then throw (.protocol "panel" "mode mismatch")
  let done : State lim := ⟨s.serial,none⟩
  match reply.outcome with
  | .cancelled => return (done,some (.cancelled d))
  | .failed => return (done,some (.failed d))
  | .success bytes => return (done,some (.selected (← selection lim d bytes)))

private theorem selection_ok (lim : Limits) (d : DialogRequest) (b : ByteArray) (g : Grant)
    (ok : selection lim d b = .ok g) :
    g.dialog = d ∧ validPath g.dialog.mode g.path = true := by
  simp only [selection,bind,Except.bind,pure,Except.pure] at ok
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
  obtain ⟨eq,valid⟩ := selection_ok _ _ _ _ accepted
  exact ⟨by rw [eq]; assumption,valid,rfl⟩

end LeanGtk.Mac.Panels
