import LeanGtk.Backend.Wayland.Transfer

/-! # Clipboard transfers on Wayland are bounded and end (Plan.md §4.10 B-7;
docs/wayland-clipboard-plan.md §5.4)

A history is a list of what a pipe did, each with the time at which the loop said so. The times are
arbitrary: nothing here assumes that they grow.
-/

namespace LeanGtk.Spec
open Clipboard (Payload)
open Wayland.Transfer

namespace WaylandTransfer
variable {lim : Limits}

/-- The bytes that one event of a read brings. -/
def got : Incoming.Event → ByteArray
  | .bytes chunk => chunk
  | _ => .empty

/-- All bytes of a history, in order. -/
def received : List (Nat × Incoming.Event) → ByteArray
  | [] => .empty
  | (_,e) :: rest => got e ++ received rest

/-- Follow a read until it ends or the history is over. -/
def readAll (r : Incoming lim) : List (Nat × Incoming.Event) → Step (Incoming lim) ByteArray
  | [] => .more r
  | (now,e) :: rest => match r.step now e with
    | .more next => readAll next rest
    | ended => ended

/-- The bytes that one event of a write puts into the pipe: as many as the event says, from the offset
at that moment. -/
def put (o : Outgoing lim) : Outgoing.Event → ByteArray
  | .wrote count => o.payload.bytes.extract o.offset (o.offset + count)
  | _ => .empty

/-- Follow a write until it ends or the history is over, with everything the pipe took. -/
def writeAll (o : Outgoing lim) :
    List (Nat × Outgoing.Event) → ByteArray × Step (Outgoing lim) Unit
  | [] => (.empty,.more o)
  | (now,e) :: rest => match o.step now e with
    | .more next => (put o e ++ (writeAll next rest).1,(writeAll next rest).2)
    | ended => (put o e,ended)

end WaylandTransfer
open WaylandTransfer

/-- PRIMARY SPEC
B-7. An open read never holds more bytes than the clipboard limit, and neither does a finished one.
There are never more than 8 open writes, each with its own key, and never more than 16 waiting reads.
One more is refused with an error; below the bound it is accepted, behind the others, and the oldest
waiting read is taken first. -/
def wayland_transfer_bounded : Prop :=
  ∀ (lim : Limits) (μ : Type),
    (∀ r : Incoming lim, r.bytes.size ≤ lim.clipboard ∧
      ∀ now e text, r.step now e = .done text → text.size ≤ lim.clipboard) ∧
    (∀ s : Sinks lim, s.entries.length ≤ 8 ∧ (s.entries.map (·.1)).Nodup ∧
      ∀ key payload now, match s.add key payload now with
        | .ok t => s.entries.length < 8 ∧ t.entries = s.entries ++ [(key,.start payload now)]
        | .error _ => s.entries.length = 8 ∨ key ∈ s.entries.map (·.1)) ∧
    (∀ w : Waiting μ lim, w.readers.length ≤ 16 ∧
      (∀ reader, match w.add reader with
        | .ok v => w.readers.length < 16 ∧ v.readers = w.readers ++ [reader]
        | .error _ => w.readers.length = 16) ∧
      match w.next with
      | some (reader,v) => w.readers = reader :: v.readers
      | none => w.readers = [])

/-- PRIMARY SPEC
B-7. A transfer has the activation window from its start, and no step moves its latest time. A read
stays open only before that time and keeps every byte in order. It ends with exactly the bytes it
received when the writer closes the pipe, and otherwise it is refused for one of three reasons: the
latest time, a failed call, or more bytes than the limit. So a history that reaches the latest time
has ended, whatever the peer did. A write ends in the same way, by its last byte, the latest time, a
failed call, or a count that cannot be true. Of several writes, a step ends or moves only the one
it names; looking at the time ends exactly the late ones, and the time to wake up is the earliest
of their latest times. -/
def wayland_transfer_ends : Prop :=
  ∀ lim : Limits,
    (∀ now, (Incoming.start lim now).latest = now + lim.activationWindow ∧
      (Incoming.start lim now).bytes = .empty) ∧
    (∀ (payload : Payload lim) now,
      (Outgoing.start payload now).latest = now + lim.activationWindow) ∧
    (∀ (r : Incoming lim) now e, match r.step now e with
      | .more next => now < r.latest ∧ next.latest = r.latest ∧ next.bytes = r.bytes ++ got e
      | .done text => now < r.latest ∧ e = .stop ∧ text = r.bytes
      | .refused why => (r.latest ≤ now ∧ why = late) ∨ (now < r.latest ∧ (e = .failed why ∨
          ∃ chunk, e = .bytes chunk ∧ lim.clipboard < r.bytes.size + chunk.size ∧
            why = .limitExceeded .clipboard (r.bytes.size + chunk.size) lim.clipboard))) ∧
    (∀ (r : Incoming lim) history, match readAll r history with
      | .more next => next.latest = r.latest ∧ next.bytes = r.bytes ++ received history ∧
          ∀ x ∈ history, x.1 < r.latest
      | .done text => ∃ before now after, history = before ++ (now,.stop) :: after ∧
          text = r.bytes ++ received before
      | .refused _ => True) ∧
    (∀ (o : Outgoing lim) now e, match o.step now e with
      | .more next => now < o.latest ∧ next.latest = o.latest
      | .done _ => now < o.latest ∧ e = .wrote o.remaining
      | .refused why => (o.latest ≤ now ∧ why = late) ∨ (now < o.latest ∧ (e = .failed why ∨
          ∃ count, e = .wrote count ∧ o.remaining < count))) ∧
    (∀ (o : Outgoing lim) history next, (writeAll o history).2 = .more next →
      next.latest = o.latest ∧ ∀ x ∈ history, x.1 < o.latest) ∧
    (∀ (s t : Sinks lim) key now e ended, s.step key now e = some (t,ended) →
      ∃ o, s.find key = some o ∧ (∀ other, other ≠ key → t.find other = s.find other) ∧
        match o.step now e with
        | .more next => t.find key = some next ∧ ended = none
        | .done _ => t.find key = none ∧ ended = some (.ok ())
        | .refused why => t.find key = none ∧ ended = some (.error why)) ∧
    (∀ (s : Sinks lim) now,
      (∀ x, x ∈ (s.expire now).1.entries ↔ x ∈ s.entries ∧ now < x.2.latest) ∧
      (∀ key, key ∈ (s.expire now).2 ↔ ∃ o, (key,o) ∈ s.entries ∧ o.latest ≤ now)) ∧
    (∀ s : Sinks lim, match s.earliest with
      | none => s.entries = []
      | some t => (∃ x ∈ s.entries, x.2.latest = t) ∧ ∀ x ∈ s.entries, t ≤ x.2.latest)

/-- PRIMARY SPEC
B-7. Whatever the pipe of a write does, the bytes it took are a prefix of the text, in order: while
the write is open, exactly the bytes before the offset; when it is done, the whole text. -/
def wayland_sink_prefix : Prop :=
  ∀ (lim : Limits) (payload : Payload lim) now history,
    (∃ rest, (writeAll (.start payload now) history).1 ++ rest = payload.bytes) ∧
    match (writeAll (.start payload now) history).2 with
    | .more o => o.payload = payload ∧
        (writeAll (.start payload now) history).1 = payload.bytes.extract 0 o.offset
    | .done _ => (writeAll (.start payload now) history).1 = payload.bytes
    | .refused _ => True

end LeanGtk.Spec
