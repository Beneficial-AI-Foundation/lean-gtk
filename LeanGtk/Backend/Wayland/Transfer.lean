import LeanGtk.App.Clipboard

/-! # Clipboard transfers through a pipe, pure (Plan.md §4.10 B-7; docs/wayland-clipboard-plan.md §5.4)

What the loop must remember about pipes, and nothing else: no wire and no descriptor. One read
(`Incoming`), at most 8 writes (`Sinks`) and at most 16 reads that wait their turn (`Waiting`).

A read or a write moves only through `step`, which takes the time and what the pipe did. It looks at
the time first: from its latest time on, every step refuses. That time is fixed at the start
(`Limits.activationWindow` later) and no step moves it, so a peer that sends a byte now and then does
not keep a transfer alive. Every end is a value: `Step.done`, or `Step.refused` with the reason.
-/

namespace LeanGtk.Wayland.Transfer
open Clipboard (Payload)

variable {lim : Limits} {μ : Type}

/-- What is left after one step of a transfer: it goes on, it is complete, or it failed. -/
inductive Step (α β : Type) where
  /-- The transfer is still open. -/
  | more (next : α)
  /-- The transfer is complete. Close the descriptor. -/
  | done (result : β)
  /-- The transfer failed. Close the descriptor. -/
  | refused (why : Error)

/-- The reason of a transfer that reached its latest time. -/
def late : Error := .protocol "Wayland" "clipboard transfer timed out"

/-! ## One read -/

/-- An open read: the bytes so far, and the time in nanoseconds at which it ends at the latest. -/
structure Incoming (lim : Limits) where
  /-- Everything read so far, in order and not yet checked as text. -/
  bytes : ByteArray
  /-- The absolute time at which the read is refused. -/
  latest : Nat
  /-- The limit holds at every moment, not only at the end. -/
  bounded : bytes.size ≤ lim.clipboard

namespace Incoming

/-- What the pipe of a read did. -/
inductive Event where
  /-- Some bytes came. -/
  | bytes (chunk : ByteArray)
  /-- The writer closed the pipe. Without any byte before, the text is empty. -/
  | stop
  /-- The system call failed. -/
  | failed (why : Error)
  /-- Nothing happened; only the time is looked at. -/
  | idle

/-- A read whose `receive` is sent at `now`. The time spent in `Waiting` does not count. -/
def start (lim : Limits) (now : Nat) : Incoming lim :=
  ⟨.empty,now + lim.activationWindow,by simp⟩

/-- The latest time has come. -/
def expired (r : Incoming lim) (now : Nat) : Bool := r.latest ≤ now

/-- Go on with what the pipe did at the time `now`. The buffer is extended in place when the caller
holds no second reference to `r`. Bytes over the limit are never stored. -/
def step (r : Incoming lim) (now : Nat) (e : Event) : Step (Incoming lim) ByteArray :=
  match r with
  | ⟨bytes,latest,bounded⟩ =>
    if latest ≤ now then .refused late
    else match e with
      | .bytes chunk =>
        if fits : bytes.size + chunk.size ≤ lim.clipboard then
          .more ⟨bytes ++ chunk,latest,by simpa [ByteArray.size_append] using fits⟩
        else .refused (.limitExceeded .clipboard (bytes.size + chunk.size) lim.clipboard)
      | .stop => .done bytes
      | .failed why => .refused why
      | .idle => .more ⟨bytes,latest,bounded⟩

end Incoming

/-! ## Writes -/

/-- The original activation and inclusive deadline of a successful copy.
The backend translates the runtime clock into connection time before
passing a grant to a sink. -/
structure Grant where
  token : UserActivation
  deadline : Instant

/-- An open write: a text, how much of it the pipe has taken, and the time in nanoseconds at which it
ends at the latest. -/
structure Outgoing (lim : Limits) where
  /-- The whole text. It is never cut or copied. -/
  payload : Payload lim
  /-- The next write starts at this byte of the payload. -/
  offset : Nat
  /-- The absolute time at which the write is refused. -/
  latest : Nat
  /-- The offset is a place in the payload. -/
  inside : offset ≤ payload.bytes.size
  /-- Immutable even if another copy replaces the live source. -/
  grant : Option Grant := none

namespace Outgoing

/-- What the pipe of a write did. -/
inductive Event where
  /-- The pipe took the next `count` bytes from the offset. -/
  | wrote (count : Nat)
  /-- The system call failed, or the reader is gone. -/
  | failed (why : Error)
  /-- Nothing happened; only the time is looked at. -/
  | idle

/-- A write that begins at `now`. -/
def start (payload : Payload lim) (now : Nat) : Outgoing lim :=
  ⟨payload,0,now + lim.activationWindow,Nat.zero_le _,none⟩

/-- How many bytes are still to be written. When it is 0 (an empty text), there is nothing to write:
report `wrote 0`, which completes the transfer. -/
def remaining (o : Outgoing lim) : Nat := o.payload.bytes.size - o.offset

/-- The latest time has come. -/
def expired (o : Outgoing lim) (now : Nat) : Bool := o.latest ≤ now

/-- Go on with what the pipe did at the time `now`. A count beyond the end of the payload is a fault
of the caller and is refused. -/
def step (o : Outgoing lim) (now : Nat) (e : Event) : Step (Outgoing lim) Unit :=
  if o.latest ≤ now then .refused late
  else match e with
    | .wrote count =>
      if fits : o.offset + count ≤ o.payload.bytes.size then
        if o.offset + count = o.payload.bytes.size then .done ()
        else .more {o with offset := o.offset + count,inside := fits}
      else .refused (.invalidArgument "clipboard write count exceeds the text")
    | .failed why => .refused why
    | .idle => .more o

end Outgoing

/-- The open writes, each with the key of its descriptor. -/
structure Sinks (lim : Limits) where
  /-- Oldest first. -/
  entries : List (UInt64 × Outgoing lim) := []
  /-- Never more than 8 at once. -/
  bounded : entries.length ≤ 8 := by simp
  /-- A key names one write. -/
  distinct : (entries.map (·.1)).Nodup := by simp

namespace Sinks

/-- The open write with this key. -/
def find (s : Sinks lim) (key : UInt64) : Option (Outgoing lim) := s.entries.lookup key

/-- Begin a write at `now`. A ninth write, or a key that is in use, is refused: close its descriptor. -/
def add (s : Sinks lim) (key : UInt64) (payload : Payload lim) (now : Nat)
    (grant : Option Grant := none) : Result (Sinks lim) :=
  if room : s.entries.length < 8 then
    if fresh : key ∉ s.entries.map (·.1) then
      .ok ⟨s.entries ++ [(key,{Outgoing.start payload now with grant})],by
        rw [List.length_append]; exact room,by
        simpa [List.nodup_append,s.distinct] using fun a o h (same : a = key) =>
          fresh (List.mem_map.mpr ⟨(a,o),h,same⟩)⟩
    else .error (.invalidArgument "clipboard descriptor key in use")
  else .error (.invalidArgument "more than 8 clipboard readers at once")

/-- Forget one write. -/
def remove (s : Sinks lim) (key : UInt64) : Sinks lim :=
  ⟨s.entries.filter (·.1 != key),Nat.le_trans (List.length_filter_le ..) s.bounded,
    s.distinct.sublist (List.filter_sublist.map _)⟩

private def put (s : Sinks lim) (key : UInt64) (o : Outgoing lim) : Sinks lim :=
  let entries := s.entries.map fun x => if x.1 == key then (x.1,o) else x
  have same : entries.map (·.1) = s.entries.map (·.1) := by
    simp only [entries,List.map_map]
    apply List.map_congr_left
    intro x _
    simp only [Function.comp]
    split <;> rfl
  ⟨entries,by simpa [entries] using s.bounded,same ▸ s.distinct⟩

/-- Go on with one write. `none` for a key that is not open. The second part says how the write
ended, if it did; it is then forgotten, and the caller closes its descriptor. -/
def step (s : Sinks lim) (key : UInt64) (now : Nat) (e : Outgoing.Event) :
    Option (Sinks lim × Option (Result Unit)) :=
  (s.find key).map fun o => match o.step now e with
    | .more next => (s.put key next,none)
    | .done _ => (s.remove key,some (.ok ()))
    | .refused why => (s.remove key,some (.error why))

/-- Forget every write whose latest time has come, and give their keys: close those descriptors.
Each of them was refused as `late`. -/
def expire (s : Sinks lim) (now : Nat) : Sinks lim × List UInt64 :=
  (⟨s.entries.filter (!·.2.expired now),Nat.le_trans (List.length_filter_le ..) s.bounded,
    s.distinct.sublist (List.filter_sublist.map _)⟩,
   (s.entries.filter (·.2.expired now)).map (·.1))

/-- The earliest latest time of the open writes, for the timeout of `poll`. -/
def earliest (s : Sinks lim) : Option Nat := (s.entries.map (·.2.latest)).min?

/-- Reading a key back from a changed list, by the key alone. -/
private theorem lookup_filter (l : List (UInt64 × Outgoing lim)) (key other : UInt64) :
    (l.filter (·.1 != key)).lookup other = if other = key then none else l.lookup other := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨k,o⟩ := x
    by_cases hk : k = key
    · subst hk
      rw [List.filter_cons_of_neg (by simp),ih,List.lookup_cons]
      by_cases ho : other = k
      · simp [ho]
      · simp [ho,beq_eq_false_iff_ne.mpr ho]
    · rw [List.filter_cons_of_pos (by simpa using hk),List.lookup_cons,List.lookup_cons,ih]
      by_cases ho : other = k
      · subst ho; simp [hk]
      · simp [beq_eq_false_iff_ne.mpr ho]

private theorem lookup_put (l : List (UInt64 × Outgoing lim)) (key other : UInt64)
    (o : Outgoing lim) (found : (l.lookup key).isSome) :
    (l.map fun x => if x.1 == key then (x.1,o) else x).lookup other =
      if other = key then some o else l.lookup other := by
  induction l with
  | nil => simp at found
  | cons x l ih =>
    obtain ⟨k,p⟩ := x
    by_cases hk : k = key
    · subst hk
      by_cases ho : other = k
      · simp [ho]
      · by_cases rest : (l.lookup k).isSome
        · simpa [ho,beq_eq_false_iff_ne.mpr ho,List.lookup_cons] using ih rest
        · have gone : ∀ x ∈ l, (x.1 == k) = false := by
            intro x hx
            have ne := List.lookup_eq_none_iff.mp (Option.not_isSome_iff_eq_none.mp rest) x hx
            rw [BEq.comm]; simpa using ne
          rw [List.map_cons,List.map_congr_left (g := id) fun x hx => by simp [gone x hx]]
          simp [ho,beq_eq_false_iff_ne.mpr ho,List.lookup_cons]
    · have rest : (l.lookup key).isSome := by
        simpa [List.lookup_cons,beq_eq_false_iff_ne.mpr (Ne.symm hk)] using found
      rw [List.map_cons,List.lookup_cons,List.lookup_cons]
      by_cases ho : other = k
      · subst ho; simp [hk]
      · simpa [hk,beq_eq_false_iff_ne.mpr ho] using ih rest

/-- A forgotten key is gone, and every other write is as before. -/
theorem find_remove (s : Sinks lim) (key other : UInt64) :
    (s.remove key).find other = if other = key then none else s.find other :=
  lookup_filter ..

/-- What a step does to every key: the stepped write goes on or is gone, the others stay. -/
theorem step_find (s t : Sinks lim) (key : UInt64) (now : Nat) (e : Outgoing.Event)
    (ended : Option (Result Unit)) (h : s.step key now e = some (t,ended)) :
    ∃ o, s.find key = some o ∧ (∀ other, other ≠ key → t.find other = s.find other) ∧
      match o.step now e with
      | .more next => t.find key = some next ∧ ended = none
      | .done _ => t.find key = none ∧ ended = some (.ok ())
      | .refused why => t.find key = none ∧ ended = some (.error why) := by
  unfold step at h
  cases found : s.find key with
  | none => simp [found] at h
  | some o =>
    refine ⟨o,rfl,?_⟩
    simp only [found,Option.map_some,Option.some.injEq] at h
    cases result : o.step now e with
    | more next =>
      simp only [result,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      have all (other) : (s.put key next).find other =
          if other = key then some next else s.find other :=
        lookup_put s.entries key other next (by change (s.find key).isSome; simp [found])
      exact ⟨fun other ne => by rw [all,ite_eq_right ne],by rw [all,ite_eq_left rfl],rfl⟩
    | done _ | refused _ =>
      simp only [result,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨fun other ne => by simp [find_remove,ne],by simp [find_remove],rfl⟩

end Sinks

/-! ## Reads that wait -/

/-- Who asked for a read, and so who gets its text. -/
inductive Reader (μ : Type) (lim : Limits) where
  /-- The program, with the message it wants (`Cmd.clipboardRead`). -/
  | paste (deliver : Payload lim → μ)
  /-- A text field, with the ticket that goes back to it (`HostInput.pasted`). -/
  | field (ticket : Nat)

/-- The reason that is reported when the read of this reader failed for the reason `why`. The program is told
what went wrong. For a text field the reason is always the same, because `why` can have the size of the text,
and with the number of characters that is something about a password. -/
def Reader.told : Reader μ lim → Error → Error
  | .paste _,why => why
  | .field _,_ => LeanGtk.Clipboard.noText

/-- For a read of the program that is the reason itself. -/
theorem Reader.told_program (deliver : Payload lim → μ) (why : Error) :
    (Reader.paste deliver : Reader μ lim).told why = why := rfl

/-- For a text field no reason makes a difference. -/
theorem Reader.told_field (ticket : Nat) (why : Error) :
    (Reader.field ticket : Reader μ lim).told why = LeanGtk.Clipboard.noText := rfl

/-- The reads that wait until the open one has ended. They have no latest time yet. -/
structure Waiting (μ : Type) (lim : Limits) where
  /-- Oldest first. -/
  readers : List (Reader μ lim) := []
  /-- Never more than 16 at once. -/
  bounded : readers.length ≤ 16 := by simp

namespace Waiting

/-- Wait behind the others. A seventeenth read is refused. -/
def add (w : Waiting μ lim) (reader : Reader μ lim) : Result (Waiting μ lim) :=
  if room : w.readers.length < 16 then
    .ok ⟨w.readers ++ [reader],by rw [List.length_append]; exact room⟩
  else .error (.invalidArgument "more than 16 clipboard reads wait")

/-- Take the oldest read. -/
def next : Waiting μ lim → Option (Reader μ lim × Waiting μ lim)
  | ⟨[],_⟩ => none
  | ⟨reader :: rest,h⟩ => some (reader,⟨rest,Nat.le_of_succ_le h⟩)

end Waiting

end LeanGtk.Wayland.Transfer
