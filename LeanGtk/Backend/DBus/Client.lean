import LeanGtk.Backend.DBus.Wire.Message
import Std.Data.TreeMap.Basic

/-! # Pure message-bus client (Plan.md §3.7, §4.10 B-3)

[D-Bus Hello](https://dbus.freedesktop.org/doc/dbus-specification.html#bus-messages-hello).
Start only after transport authentication. The message bus supplies trusted
sender names. Keep just the expected sender per outstanding serial. Match
errors from the bus itself too, e.g. failure to route a call. No socket
access, implicit name resolution, signal subscriptions or descriptor passing.
-/

namespace LeanGtk.DBus.Client
open Wire

/-- The driver is the one peer identified by a well-known sender name. -/
def bus := "org.freedesktop.DBus"

/-- The pending Hello must complete before user traffic is enabled. -/
inductive Phase where
  | greeting
  | live (uniqueName : String)
  | closed
  deriving DecidableEq, Repr

/-- Outstanding serials are scoped to this authenticated connection. -/
structure State (lim : Limits) where
  private mk ::
  phase : Phase
  next : UInt32
  private pending : Std.TreeMap UInt32 String
  bounded : pending.size ≤ lim.eventQueue ∧ pending.size < 65536

variable {lim : Limits}

/-- Number of calls still expecting a reply, including Hello. -/
def State.outstanding (s : State lim) : Nat := s.pending.size

/-- Every transition preserves both local and protocol tracking bounds. -/
theorem State.outstanding_lt (s : State lim) :
    s.outstanding ≤ lim.eventQueue ∧ s.outstanding < 65536 := s.bounded

/-- A successful send transition. Commit the new state when queuing the
bytes, retaining serial as the correlation token for a tracked call. -/
structure Write (lim : Limits) where
  state : State lim
  serial : UInt32
  bytes : ByteArray

/-- For a well-known destination, supply its resolved unique owner. A
change of owner cannot redirect a reply to an outstanding serial. -/
structure Call where
  destination : String
  owner : Option String := none
  path : String
  interface : Option String := none
  member : String
  signature : String := ""
  body : List Wire.Value := []
  noReply : Bool := false

private def str (k : UInt8) (s : String) := Message.field k "s" (.atom (.string s))

private def Call.message (c : Call) (serial : UInt32) : Message :=
  let fields := [Message.field 1 "o" (.atom (.objectPath c.path)),str 3 c.member,str 6 c.destination]
  let fields := match c.interface with
    | some name => str 2 name :: fields
    | none => fields
  let fields := if c.signature.isEmpty then fields
    else Message.field 8 "g" (.atom (.signature c.signature)) :: fields
  ⟨.little,1,if c.noReply then 1 else 0,serial,fields,c.body⟩

private def Call.peer (c : Call) : Result String := do
  if c.destination == bus || validUniqueName c.destination then
    if c.owner.isSome && c.owner != some c.destination then
      throw (.invalidArgument "inconsistent D-Bus owner")
    return c.destination
  let some owner := c.owner | throw (.invalidArgument "resolve D-Bus owner first")
  if !validUniqueName owner then throw (.invalidArgument "expected unique D-Bus owner")
  return owner

/-- Zero is reserved on the wire. -/
def successor (serial : UInt32) : UInt32 :=
  if serial == 0xffffffff then 1 else serial + 1

private def fresh (s : State lim) : Result UInt32 := do
  let mut candidate := s.next
  -- At most one collision per distinct outstanding key before a free slot.
  for _ in [:s.outstanding+1] do
    if candidate != 0 && !s.pending.contains candidate then return candidate
    candidate := successor candidate
  throw (.protocol "D-Bus" "serial space exhausted")

private def checked (lim : Limits) (phase : Phase) (next : UInt32)
    (table : Std.TreeMap UInt32 String) : Result (State lim) :=
  if h : table.size ≤ lim.eventQueue then
    if cap : table.size < 65536 then .ok ⟨phase,next,table,h,cap⟩
    else .error (.protocol "D-Bus" "too many outstanding calls")
  else .error (.limitExceeded .eventQueue table.size lim.eventQueue)

/-- First binary message on a new bus connection. -/
def hello (lim : Limits) : Result (Write lim) := do
  let call : Call := {
    destination := bus, path := "/org/freedesktop/DBus",
    interface := some bus, member := "Hello" }
  let state ← checked lim .greeting 2 ((∅ : Std.TreeMap UInt32 String).insert 1 bus)
  return ⟨state,1,← Message.encode lim (call.message 1)⟩

/-- Marshal a call, reserving its serial only if a reply is requested. -/
def State.call (s : State lim) (c : Call) : Result (Write lim) := do
  let .live _ := s.phase | throw (.protocol "D-Bus" "connection not registered")
  if c.destination == bus && c.member == "Hello" then throw (.invalidArgument "duplicate Hello")
  let serial ← fresh s
  let table ← if c.noReply then pure s.pending else do
    pure (s.pending.insert serial (← c.peer))
  let state ← checked lim s.phase (successor serial) table
  return ⟨state,serial,← Message.encode lim (c.message serial)⟩

/-- Share the serial allocator with exported method replies and signals.
The bus assigns SENDER. The supplied serial is overwritten. -/
def State.emit (s : State lim) (m : Message) : Result (Write lim) := do
  let .live _ := s.phase | throw (.protocol "D-Bus" "connection not registered")
  if m.kind < 2 || m.kind > 4 || (Message.lookup m.fields 7).isSome then
    throw (.invalidArgument "expected a reply, error or signal without SENDER")
  let serial ← fresh s
  let state ← checked lim s.phase (successor serial) s.pending
  return ⟨state,serial,← Message.encode lim { m with serial }⟩

/-- A timed-out call can no longer receive a response. -/
def State.cancel (s : State lim) (serial : UInt32) : Result (State lim) := do
  let .live _ := s.phase | throw (.protocol "D-Bus" "connection not registered")
  checked lim s.phase s.next (s.pending.erase serial)

/-- Drop all pending metadata at disconnect. -/
def State.close (s : State lim) : State lim :=
  ⟨.closed,s.next,∅,by change 0 ≤ lim.eventQueue ∧ 0 < 65536; omega⟩

/-- Dispatch one message. Errors preserve the complete error body and
name. A failed Hello produces a failure with a closed connection. -/
inductive Event where
  | registered (name : String)
  | returned (serial : UInt32) (message : Message)
  | failed (serial : UInt32) (message : Message)
  | signal (sender : String) (message : Message)
  | method (sender : String) (message : Message)
  | ignored

private def stringField (m : Message) (k : UInt8) : Option String := do
  let some (.atom (.string name)) := Message.lookup m.fields k | none
  return name

/-- The original request's expected sender, indexed by the reply serial. -/
def State.expected (s : State lim) (serial : UInt32) : Option String := s.pending.get? serial

/-- The REPLY_SERIAL names a pending call and the sender is its peer,
or the bus reporting a routing failure. -/
def Matched (s : State lim) (m : Message) (serial : UInt32) : Prop :=
  Message.lookup m.fields 5 = some (.atom (.uint32 serial)) ∧
  ∃ peer sender, s.expected serial = some peer ∧ stringField m 7 = some sender ∧
    (sender = peer ∨ (sender = bus ∧ m.kind = 3))

/-- Every delivered result carries the exact message, type and matching serial. -/
def Correlated (s : State lim) (m : Message) : Event → Prop
  | .returned serial msg => msg = m ∧ m.kind = 2 ∧ Matched s m serial
  | .failed serial msg => msg = m ∧ m.kind = 3 ∧ Matched s m serial
  | .registered _ => m.kind = 2 ∧ ∃ serial, Matched s m serial
  | _ => True

private def dispatch (s : State lim) (m : Message) :
    Result (State lim × {ev : Event // Correlated s m ev}) := do
  if s.phase == .closed then throw (.protocol "D-Bus" "closed connection")
  let ignoreEvent : State lim × {ev : Event // Correlated s m ev} := (s,⟨.ignored,trivial⟩)
  if m.kind > 4 then return ignoreEvent
  match hs : stringField m 7 with
  | none => throw (.protocol "D-Bus" "missing bus sender")
  | some sender =>
    if sender != bus && !validUniqueName sender then throw (.protocol "D-Bus" "invalid bus sender")
    let dest := stringField m 6
    if hk : m.kind = 2 ∨ m.kind = 3 then
      match hr : Message.lookup m.fields 5 with
      | some (.atom (.uint32 serial)) =>
        match hp : s.expected serial with
        | none => return ignoreEvent
        | some peer =>
          if good : sender = peer ∨ (sender = bus ∧ m.kind = 3) then
            have matched : Matched s m serial := ⟨hr,peer,sender,hp,hs,good⟩
            if s.phase == .greeting then
              if he : m.kind = 3 then return (s.close,⟨.failed serial m,rfl,he,matched⟩)
              else
                let [.atom (.string name)] := m.body | throw (.protocol "D-Bus" "invalid Hello body")
                if !validUniqueName name || (dest.isSome && dest != some name) then
                  throw (.protocol "D-Bus" "invalid Hello name")
                let state ← checked lim (.live name) s.next ∅
                return (state,⟨.registered name,hk.resolve_right he,serial,matched⟩)
            let .live name := s.phase | return ignoreEvent
            if dest != some name then return ignoreEvent
            let state ← s.cancel serial
            if he : m.kind = 2 then return (state,⟨.returned serial m,rfl,he,matched⟩)
            else return (state,⟨.failed serial m,rfl,hk.resolve_left he,matched⟩)
          else return ignoreEvent
      | _ => throw (.protocol "D-Bus" "missing reply serial")
    let .live name := s.phase | return ignoreEvent
    if let some d := dest then
      if validUniqueName d && d != name then return ignoreEvent
    if m.kind == 4 then return (s,⟨.signal sender m,trivial⟩)
    if dest.isNone then return ignoreEvent
    return (s,⟨.method sender m,trivial⟩)

/-- Stream progress uses absolute byte offsets. Incomplete input never
changes the pending set. -/
inductive Progress (lim : Limits) where
  | need (endOffset : Nat)
  | done (state : State lim) (event : Event) (next : Nat)

/-- Decode and dispatch only validated messages from this bus, with zero FDs. -/
def State.receive (s : State lim) (b : ByteArray) (start : Nat := 0) : Result (Progress lim) := do
  match ← Message.scan lim b start with
  | .need n => return .need n
  | .done m n =>
    let (state,event) ← dispatch s m
    return .done state event.val n

/-- On successful dispatch, the checked wire message and the prior pending
table justify the delivered event, even with an arbitrary stream offset. -/
theorem State.receive_correlated {s next : State lim} {b : ByteArray} {start pos : Nat} {ev : Event}
    (ok : s.receive b start = .ok (.done next ev pos)) :
    ∃ m, Message.scan lim b start = .ok (.done m pos) ∧ Correlated s m ev := by
  simp only [State.receive,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i raw h
  cases raw with
  | need => cases ok
  | done m pos =>
    dsimp only at ok
    split at ok <;> try contradiction
    next pair hp =>
      obtain ⟨st,event⟩ := pair
      cases ok
      exact ⟨m,h,event.property⟩

/-- The bus-assigned identity, unavailable before Hello or after retirement. -/
def Phase.name? : Phase → Option String
  | .live name => some name
  | _ => none

private theorem checked_phase {phase : Phase} {n : UInt32} {table : Std.TreeMap UInt32 String}
    {s : State lim} (ok : checked lim phase n table = .ok s) : s.phase = phase := by
  unfold checked at ok
  repeat' first | contradiction | split at ok
  cases ok; rfl

/-- A new binary connection has no registered identity. -/
theorem hello_phase {w : Write lim} (ok : hello lim = .ok w) : w.state.phase = .greeting := by
  simp only [hello,bind,Except.bind,pure,Except.pure] at ok
  repeat' first | contradiction | split at ok
  cases ok
  exact checked_phase (by assumption)

/-- Reserving a call serial does not change the connection phase. -/
theorem State.call_phase {s : State lim} {c : Call} {w : Write lim}
    (ok : s.call c = .ok w) : w.state.phase = s.phase := by
  simp only [State.call,bind,Except.bind,pure,Except.pure] at ok
  repeat' first | contradiction | split at ok
  all_goals cases ok; apply checked_phase; assumption

/-- Method replies and signals retain the current identity. -/
theorem State.emit_phase {s : State lim} {m : Message} {w : Write lim}
    (ok : s.emit m = .ok w) : w.state.phase = s.phase := by
  simp only [State.emit,bind,Except.bind,pure,Except.pure] at ok
  repeat' first | contradiction | split at ok
  all_goals cases ok; apply checked_phase; assumption

/-- Forgetting a serial cannot replace the bus identity. -/
theorem State.cancel_phase {s t : State lim} {serial : UInt32}
    (ok : s.cancel serial = .ok t) : t.phase = s.phase := by
  unfold State.cancel at ok
  split at ok <;> try contradiction
  exact checked_phase ok

/-- Registration is the sole transition acquiring a bus name. -/
def NameStep (s t : State lim) : Event → Prop
  | .registered name => s.phase = .greeting ∧ t.phase = .live name
  | _ => t.phase.name? = s.phase.name?

private theorem dispatch_name {s t : State lim} {m : Message}
    {event : {ev : Event // Correlated s m ev}} (ok : dispatch s m = .ok (t,event)) :
    NameStep s t event.val := by
  have thrown (β : Type) (e : Error) : (throw e : Result β) = .error e := rfl
  by_cases closed : (s.phase == .closed) = true
  · simp [dispatch,closed,thrown,bind,Except.bind] at ok
  simp only [dispatch,closed,thrown,bind,Except.bind,pure,Except.pure] at ok
  repeat' first | contradiction | split at ok
  all_goals cases ok
  all_goals first
    | rfl
    | exact congrArg Phase.name? (State.cancel_phase (by assumption))
    | exact ⟨by simpa using ‹(s.phase == .greeting) = true›,checked_phase (by assumption)⟩
    | change none = s.phase.name?
      rw [eq_of_beq ‹(s.phase == .greeting) = true›]
      rfl

/-- Only a checked registration transitions to a live name. A failed
Hello may close the connection but cannot acquire an identity. -/
theorem State.receive_name {s t : State lim} {b : ByteArray} {start pos : Nat} {ev : Event}
    (ok : s.receive b start = .ok (.done t ev pos)) :
    NameStep s t ev := by
  simp only [State.receive,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i raw h
  cases raw with
  | need => cases ok
  | done m pos =>
    dsimp only at ok
    split at ok <;> try contradiction
    next pair hp =>
      obtain ⟨st,event⟩ := pair
      cases ok
      exact dispatch_name hp

/-! ## Where a signal comes from -/

private theorem dispatch_signal {s t : State lim} {m msg : Message} {sender : String}
    {event : {ev : Event // Correlated s m ev}} (ok : dispatch s m = .ok (t,event))
    (is : event.val = .signal sender msg) : msg = m ∧ m.kind = 4 ∧ stringField m 7 = some sender := by
  have thrown (β : Type) (e : Error) : (throw e : Result β) = .error e := rfl
  simp only [dispatch,thrown,bind,Except.bind,pure,Except.pure] at ok
  repeat' first | contradiction | split at ok
  all_goals cases ok
  all_goals first
    | (cases is; done)
    | (cases is; exact ⟨rfl,eq_of_beq (by assumption),by assumption⟩)

/-- A signal event is the message that was read at this place of the stream, with the sender that the bus
wrote into it. -/
theorem State.receive_signal {s next : State lim} {b : ByteArray} {start pos : Nat} {sender : String}
    {m : Message} (ok : s.receive b start = .ok (.done next (.signal sender m) pos)) :
    Message.scan lim b start = .ok (.done m pos) ∧ m.kind = 4 ∧
      Message.lookup m.fields 7 = some (.atom (.string sender)) := by
  simp only [State.receive,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i raw h
  cases raw with
  | need => cases ok
  | done read stop =>
    dsimp only at ok
    split at ok <;> try contradiction
    next pair hp =>
      obtain ⟨st,event⟩ := pair
      simp only [Except.ok.injEq,Progress.done.injEq] at ok
      obtain ⟨_,is,rfl⟩ := ok
      obtain ⟨rfl,kind,name⟩ := dispatch_signal hp is
      refine ⟨h,kind,?_⟩
      unfold stringField at name
      simp only [pure] at name
      split at name <;> cases name
      assumption

end LeanGtk.DBus.Client
