import LeanGtk.Backend.X11.Sequence

/-! # Connection-local X11 atoms (Plan.md §4.10 B-3)

Remember the name of each InternAtom request by absolute serial. Neither
the wrapping wire sequence nor caller tags uniquely identify these names.
An absent atom from an only-if-exists probe is never cached.
-/

namespace LeanGtk.X11.Atoms
open Wire

/-- Pending atom request. Names are arbitrary protocol bytes. -/
inductive Query where
  | intern (onlyIfExists : Bool) (name : ByteArray)
  | name (id : UInt32)

/-- Aggregate size of the byte strings retained by the connection. -/
def nameBytes (entries : List (ByteArray × UInt32)) (pending : List (Nat × Query)) : Nat :=
  let used := entries.foldl (fun n e => n + e.1.size) 0
  pending.foldl (fun n e => match e.2 with
    | .intern _ name => n + name.size
    | .name _ => n) used

/-- Bound both entry counts and the total number of retained name bytes. -/
structure Cache (lim : Limits) where
  entries : List (ByteArray × UInt32) := []
  pending : List (Nat × Query) := []
  entryBound : entries.length ≤ lim.eventQueue := by simp
  queryBound : pending.length ≤ lim.eventQueue := by simp
  bytesBound : nameBytes entries pending ≤ lim.displayReply := by simp [LeanGtk.X11.Atoms.nameBytes]

namespace Cache

variable {lim : Limits}

/-- Find an already interned atom without sending a request. -/
def lookup (c : Cache lim) (name : ByteArray) : Option UInt32 :=
  c.entries.lookup name

/-- Look up the known name of an atom. -/
def name? (c : Cache lim) (id : UInt32) : Option ByteArray :=
  (c.entries.find? (fun e => e.2 == id)).map Prod.fst

private def checked (lim : Limits) (entries : List (ByteArray × UInt32))
    (pending : List (Nat × Query)) : Result (Cache lim) :=
  if h : entries.length ≤ lim.eventQueue ∧ pending.length ≤ lim.eventQueue ∧
      nameBytes entries pending ≤ lim.displayReply then
    .ok ⟨entries,pending,h.1,h.2.1,h.2.2⟩
  else .error (.protocol "X11" "atom cache limit")

/-- Install a correlation only after the sequence queue accepted the real request. -/
def issued (c : Cache lim) (n : Nat) (op : Sequence.Operation) : Result (Cache lim) :=
  match op with
  | .window (.internAtom only name) => checked lim c.entries ((n,.intern only name) :: c.pending)
  | .window (.getAtomName id) => checked lim c.entries ((n,.name id) :: c.pending)
  | _ => .ok c

private def remember (c : Cache lim) (n : Nat) (name : ByteArray) (id : UInt32) :
    Result (Cache lim) :=
  if id == 0 || (c.lookup name).any (· != id) || (c.name? id).any (· != name) then
    .error (.protocol "X11" "conflicting atom binding")
  else
    let entries := if (c.lookup name).isSome then c.entries else (name,id) :: c.entries
    checked lim entries (c.pending.filter (·.1 != n))

/-- Apply the exact matched response. Do not populate the cache on a failed probe. -/
def delivered (c : Cache lim) (d : Sequence.Delivery) : Result (Cache lim) :=
  let n := d.state.acknowledged
  match d.response with
  | .reply ⟨_,.atom id⟩ =>
    match c.pending.lookup n with
    | some (.intern only name) =>
      if only && id == 0 then checked lim c.entries (c.pending.filter (·.1 != n))
      else c.remember n name id
    | _ => .error (.protocol "X11" "unmatched InternAtom")
  | .reply ⟨_,.atomName name⟩ =>
    match c.pending.lookup n with
    | some (.name id) => c.remember n name id
    | _ => .error (.protocol "X11" "unmatched GetAtomName")
  | .error _ => checked lim c.entries (c.pending.filter (·.1 != n))
  | _ => .ok c

end Cache
end LeanGtk.X11.Atoms
