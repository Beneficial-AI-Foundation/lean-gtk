import LeanGtk.Backend.Mac.Panels
import LeanGtk.Backend.Win.Drop

/-! # File dialogs of Windows (Plan.md §4.11 C-1, C-3; docs/windows.md)

The shim shows the dialog on a thread of its own and reports its end with one record. The answer
uses `Mac.Panels.Completion`, so a program handles it in one way on both systems. A `Grant` records
what the user chose; no file is opened.

The types of a request become one filter of the dialog. The user can type any other name, so the
answer is compared with the types once more (docs/requests-plan.md §5.8).
-/

namespace LeanGtk.Win.Dialog

variable {μ ε : Type} {lim : Limits}

/-- How a dialog ended. -/
inductive Outcome where
  /-- The user chose a file or folder; its path can be fetched. -/
  | chosen
  /-- The user closed it without a choice. -/
  | cancelled
  /-- It was not shown, because the user input is too long ago or Windows refused. -/
  | failed
  deriving DecidableEq, Repr

/-- Read a record with tag 17: the number of the dialog and how it ended, and nothing else. `none`
for other records. -/
def notice? (b : ByteArray) : Result (Option (UInt32 × Outcome)) := do
  if b.extract 0 4 != ⟨#[17, 0, 0, 0]⟩ then return none
  let (r, rest) ← Event.parse b
  let bad := .malformed "Win32" 0 "dialog record"
  if rest.pos != 136 || b.size != 136 || r.code == 0 || r != { tag := 17, code := r.code, x := r.x } then
    throw bad
  match r.x with
  | 1 => return some (r.code, .chosen)
  | 2 => return some (r.code, .cancelled)
  | 3 => return some (r.code, .failed)
  | _ => throw bad

/-- The number of a mode in the shim. -/
def mode : DialogMode → UInt32
  | .openFile => 0
  | .saveFile => 1
  | .directory => 2

/-- The filter of the dialog, which is also its name for the user: `*.png;*.jpg`. Empty for every file, and
for a folder. -/
def pattern (d : DialogRequest) : String :=
  if d.mode = .directory then "" else ";".intercalate (d.types.map ("*." ++ ·))

/-- What a file to write gets as its extension if the user types none: the first type, without the dot.
Empty for nothing. -/
def extension (d : DialogRequest) : String :=
  if d.mode = .saveFile then d.types.head?.getD "" else ""

/-- The number of the next dialog. It is never 0. -/
def following (serial : UInt32) : UInt32 := if serial == 0xffffffff then 1 else serial + 1

/-- The last check before a dialog: the permission, as for a copy, the title and the types. The number is the
last moment at which the user input counts. -/
def prepare (c : Mac.Transfer.Clock lim) (r : Commands.Receipt μ ε) (act : UserActivation)
    (d : DialogRequest) : Result UInt64 := do
  if d.title.utf8ByteSize > 4096 || d.title.contains (Char.ofNat 0) then
    throw (.invalidArgument "invalid dialog title")
  Mac.Transfer.check lim .paragraphBytes d.title.utf8ByteSize
  d.checkTypes
  c.authorize r act (.openDialog d)

/-- A checked dialog comes from a real, recent user input. -/
theorem prepare_ok (c : Mac.Transfer.Clock lim) (r : Commands.Receipt μ ε) (act : UserActivation)
    (d : DialogRequest) (out : UInt64) (ok : prepare c r act d = .ok out) :
    ∃ time, c.ledger.Recorded act time ∧ time ≤ c.ledger.now ∧
      c.ledger.now ≤ time + lim.activationWindow ∧
      out.toNat = c.epoch + (time + lim.activationWindow) := by
  simp only [prepare, bind, Except.bind] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  exact c.authorize_recorded r act _ _ ok

/-- A checked dialog has a list of types that can be used. -/
theorem prepare_types (c : Mac.Transfer.Clock lim) (r : Commands.Receipt μ ε) (act : UserActivation)
    (d : DialogRequest) (out : UInt64) (ok : prepare c r act d = .ok out) : d.validTypes = true := by
  simp only [prepare, bind, Except.bind, DialogRequest.checkTypes] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | simp_all

/-- Whether a dialog may answer with this name: on a drive with a letter, and every part passes the
check of the toolkit's own file chooser. The drive alone is a folder. -/
def validPath (mode : DialogMode) (name : String) : Bool :=
  Drop.onDrive name &&
    ((name.drop 3).isEmpty && mode == .directory ||
      ((name.drop 3).split '\\').all fun part => FileChooser.basename part.toString)

/-- The grant for the path that the user chose, with the separator of the toolkit. Nothing is
repaired: a half of a character makes the path wrong. A file must have one of the types of the request, if it has
any. -/
def selection (lim : Limits) (d : DialogRequest) (b : ByteArray) : Result Grant := do
  let text := Clipboard.units b
  if text.dropped != 0 || text.high.isSome then
    throw (.malformed "Win32 dialog" 0 "half a character in a path")
  Mac.Transfer.check lim .paragraphBytes text.text.utf8ByteSize
  if !validPath d.mode text.text then throw (.invalidArgument "not a path on a drive with a letter")
  if !d.allows (Drop.slashes text.text) then throw (.invalidArgument "chosen file has another type")
  return ⟨Drop.slashes text.text, d⟩

/-- A grant names exactly the chosen path and the request that it answers. -/
theorem selection_ok (lim : Limits) (d : DialogRequest) (b : ByteArray) (g : Grant)
    (ok : selection lim d b = .ok g) :
    g.dialog = d ∧ (Clipboard.units b).dropped = 0 ∧ (Clipboard.units b).high = none ∧
      validPath d.mode (Clipboard.units b).text = true ∧
      g.path = Drop.slashes (Clipboard.units b).text := by
  simp only [selection, bind, Except.bind, pure, Except.pure] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; simp_all)

/-- The path of a grant has one of the types of its request, if there are any. -/
theorem selection_allows (lim : Limits) (d : DialogRequest) (b : ByteArray) (g : Grant)
    (ok : selection lim d b = .ok g) : g.dialog.allows g.path = true := by
  simp only [selection, bind, Except.bind, pure, Except.pure] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; simp_all)

end LeanGtk.Win.Dialog
