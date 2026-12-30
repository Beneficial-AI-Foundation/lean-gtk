import LeanGtk.Backend.Mac.Ax
import LeanGtk.Backend.Win.Backend

/-! # Accessibility on Windows (Plan.md §4.9 X-1–4, X-6, X-8, §4.10 B-9; docs/windows.md)

A screen reader asks the window through UI Automation, and the shim answers from a copy of the tree
that the loop gave it. The tree, its handles and the checks of an action are those of `Mac.Ax`, which
do not depend on the system. Two things differ. The tree is sent only from the moment when a program
asks for it, since most users have none that does. And a request that cannot be carried out is
refused and counted; it does not end the run, because any program of the user may send one.
-/

namespace LeanGtk.Win.Uia
open LeanGtk.Mac

variable {σ μ ε ρ : Type} {lim : Limits}

/-- What a record says. -/
inductive Notice where
  /-- A program asked the window for its tree. -/
  | asked
  /-- The shim keeps a request for an action. -/
  | request
  deriving DecidableEq, Repr

/-- Read a record with tag 20. It says which of the two in `code`, and nothing else. `none` for the
other records. -/
def notice? (b : ByteArray) : Result (Option Notice) := do
  if b.extract 0 4 != ⟨#[20, 0, 0, 0]⟩ then return none
  let (r, rest) ← Event.parse b
  if rest.pos != 136 || b.size != 136 || r.code == 0 || r.code > 2 ||
      r != { tag := 20, code := r.code } then
    throw (.malformed "Win32" 0 "accessibility record")
  return some (if r.code = 1 then .asked else .request)

/-- What the loop remembers about accessibility. -/
structure State (lim : Limits) where
  /-- Some program has asked for the tree. -/
  wanted : Bool := false
  /-- The handles of the tree that was made last. -/
  snapshot : Ax.Snapshot lim := .empty lim
  /-- There is a tree with this snapshot, and not an empty one. -/
  shown : Bool := false
  /-- A tree that the shim does not have yet. -/
  publication : Option Ax.Publication := none
  /-- The shim keeps requests. -/
  waiting : Bool := false

/-- The tree that the shim gets next. Without a question there is none. -/
def State.due (s : State lim) : Option Ax.Publication := if s.wanted then s.publication else none

/-- Take a record. -/
def State.take (s : State lim) : Notice → State lim
  | .asked => { s with wanted := true }
  | .request => { s with waiting := true }

/-- An empty tree, if the shim has another one. -/
def State.clear (s : State lim) : Result (State lim) := do
  if !s.shown then return { s with publication := none }
  let (snapshot, bytes) ← s.snapshot.clear
  return { s with snapshot, shown := false, publication := some ⟨snapshot.revision, #[], bytes⟩ }

/-- After a step of the program. A new picture has a new tree, and so has the first question. Without a view,
also after one was withdrawn, there is no tree. If the
tree breaks a limit, there is none, and the reason is given. -/
def State.follow (s : State lim) (rt : Runtime.State σ μ lim) (published : Bool) :
    Result (State lim × Option Error) := do
  if !s.wanted then return (s, none)
  if rt.closed || rt.closing || rt.front.isNone ||
      !published && rt.host.route.root.isNone then return (← s.clear, none)
  if s.shown && !published then return (s, none)
  match s.snapshot.prepare rt with
  | .ok (snapshot, publication) =>
    return ({ s with snapshot, shown := true, publication := some publication }, none)
  | .error e => return (← s.clear, some e)

/-- The action of a request, if its view is still there and offers it now. `none` if the view is gone.
Windows moves the focus to a control before it presses it, and that already makes a new tree. So a
request may be for an older one. -/
def State.action (s : State lim) (rt : Runtime.State σ μ lim) (bytes : ByteArray) :
    Result (Option (Ax.Delivery μ)) :=
  if s.shown then s.snapshot.late rt bytes
  else do let _ ← Ax.Request.decode lim bytes; return none

/-- Carry out an action, when no other work of the runtime waits. Neither kind counts as a real input
of the user, so it opens no protected request. -/
def act (s : Backend.State σ μ ε ρ lim) (d : Ax.Delivery μ) :
    Result (Backend.State σ μ ε ρ lim × LeanGtk.Backend.Output μ ε) :=
  match d with
  | .message pending => s.resume pending
  | .focus id => s.focus id

end LeanGtk.Win.Uia
