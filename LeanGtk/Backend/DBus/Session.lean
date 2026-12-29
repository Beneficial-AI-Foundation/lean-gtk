import LeanGtk.Backend.DBus.Auth
import LeanGtk.Backend.DBus.Export

/-! # Authenticated D-Bus session (Plan.md §3.4, §3.7, §4.9, §4.10)

[Match rules](https://dbus.freedesktop.org/doc/dbus-specification.html#message-bus-routing-match-rules).
Each feed processes one authentication step or one checked binary message.
A driver commits the resulting state together with the bytes to send and
drains buffered messages before reading more. Calls to GetNameOwner return
an explicit unique identity for calls and subscriptions. Never silently
follow a well-known name after a change of ownership.
-/

namespace LeanGtk.DBus.Session
open Wire

/-- A narrow signal filter. Pin the bus or a unique sender, and check the
body signature locally as it is not a match key on the bus. -/
structure Rule where
  sender : String
  interface : String
  member : String
  path : Option String := none
  signature : String := ""
  deriving DecidableEq, Repr

/-- Restrict quoting to validated names and paths, none of which can
contain an apostrophe. The same text is used for RemoveMatch. -/
def Rule.render (r : Rule) (lim : Limits) : Result String := do
  if r.sender != Client.bus && !validUniqueName r.sender then
    throw (.invalidArgument "expected a resolved signal sender")
  if !validInterface r.interface || !validMember r.member then
    throw (.invalidArgument "invalid signal interface or member")
  let _ ← Signature.ofString r.signature
  let mut text := s!"type='signal',sender='{r.sender}',interface='{r.interface}',member='{r.member}'"
  if let some p := r.path then
    lim.check .displayReply p.utf8ByteSize
    if !validObjectPath p then throw (.invalidArgument "invalid signal path")
    text := text ++ s!",path='{p}'"
  lim.check .displayReply text.utf8ByteSize
  return text

/-- Verify the bus-selected sender and all local constraints even for
directed messages, which need no bus match to reach the connection. -/
def Rule.accepts (r : Rule) (sender : String) (m : Message) : Bool :=
  m.kind == 4 && sender == r.sender && Export.text m 7 == some sender &&
  Export.text m 2 == some r.interface && Export.text m 3 == some r.member &&
  (r.path.isNone || Export.text m 1 == r.path) && (Export.text m 8).getD "" == r.signature

private inductive Operation where
  | owner (name : String)
  | change (rule : Rule) (adding : Bool)

private inductive Phase (lim : Limits) where
  | auth (waiting : Auth.Waiting)
  | binary (client : Client.State lim)

/-- The unread slice, client state, pending control operations, active
filters and immutable method handlers for one authenticated bus. -/
structure State (lim : Limits) where
  private mk ::
  private phase : Phase lim
  private input : ByteArray := ByteArray.empty
  private pos : Nat := 0
  private controls : List (UInt32 × Operation) := []
  private rules : List Rule := []
  private methods : Export.Table := Export.empty

variable {lim : Limits}

/-- Open a session on the supplied connected endpoint and emit EXTERNAL. -/
def start (lim : Limits) (address : Address) (uid : UInt32) : Result (State lim × ByteArray) := do
  let (bytes,waiting) ← Auth.start lim address uid
  return ({phase := .auth waiting},bytes)

/-- Bytes still to be parsed after the last successful transition. -/
def State.buffered (s : State lim) : Nat := s.input.size - s.pos

/-- Maximum bytes to read next. Drain existing frames before another read. -/
def State.capacity (s : State lim) : Nat := lim.displayReply - s.buffered

/-- The name becomes available only after successful Hello. -/
def State.uniqueName (s : State lim) : Option String :=
  match s.phase with
  | .binary client => match client.phase with
    | .live name => some name
    | _ => none
  | _ => none

/-- Replace exports atomically, including refreshed application snapshots. -/
def State.expose (s : State lim) (methods : List Export.Method) : Result (State lim) := do
  return {s with methods := ← Export.build lim methods}

/-- Pair each write with the matching state. Keep the serial to identify
requests, owner resolutions or match-rule updates that later fail. -/
structure Write (lim : Limits) where
  state : State lim
  serial : UInt32
  bytes : ByteArray

private def live (s : State lim) : Result (Client.State lim) := do
  let .binary c := s.phase | throw (.protocol "D-Bus" "authentication incomplete")
  let .live _ := c.phase | throw (.protocol "D-Bus" "registration incomplete")
  return c

/-- Send an ordinary call. Use a resolved unique destination or a pinned
owner for tracked calls to services other than the bus. -/
def State.call (s : State lim) (request : Client.Call) : Result (Write lim) := do
  let c ← live s
  let w ← c.call request
  return ⟨{s with phase := .binary w.state},w.serial,w.bytes⟩

/-- Cancel tracking of a user call. Bus control operations must finish
to keep the local subscription set consistent with the daemon. -/
def State.cancel (s : State lim) (serial : UInt32) : Result (State lim) := do
  if s.controls.any (fun entry => entry.1 == serial) then
    throw (.invalidArgument "cannot cancel D-Bus control operation")
  let c ← live s
  return {s with phase := .binary (← c.cancel serial)}

/-- Emit a signal after checking path, interface, member, signature and
argument types. The authenticated bus supplies the sender. -/
def State.emit (s : State lim) (path interface member : String) (signature : String := "")
    (body : List Wire.Value := []) (destination : Option String := none) : Result (Write lim) := do
  let c ← live s
  let fields := [Message.field 1 "o" (.atom (.objectPath path)),
    Message.field 2 "s" (.atom (.string interface)),Message.field 3 "s" (.atom (.string member))]
  let fields := match destination with
    | some dest => Message.field 6 "s" (.atom (.string dest)) :: fields
    | none => fields
  let w ← c.emit ⟨.little,4,1,0,Export.withSignature signature fields,body⟩
  return ⟨{s with phase := .binary w.state},w.serial,w.bytes⟩

private def control (s : State lim) (member arg : String) (op : Operation) : Result (Write lim) := do
  let w ← s.call {
    destination := Client.bus, path := "/org/freedesktop/DBus", interface := some Client.bus,
    member, signature := "s", body := [.atom (.string arg)] }
  return {w with state := {w.state with controls := (w.serial,op)::s.controls}}

/-- Ask the bus for the current unique owner. The result is a snapshot,
never a long-lived assertion about a well-known name. -/
def State.resolve (s : State lim) (name : String) : Result (Write lim) := do
  if !validWellKnownName name || name == Client.bus then
    throw (.invalidArgument "expected a service name other than the bus")
  control s "GetNameOwner" name (.owner name)

private def change (s : State lim) (rule : Rule) (add : Bool) : Result (Write lim) := do
  let arg ← rule.render lim
  let mut count := s.rules.length
  let mut bytes := 0
  for r in s.rules do
    bytes := bytes + (r.path.getD "").utf8ByteSize
  for (_,op) in s.controls do
    if let .change pending adding := op then
      if pending == rule then throw (.invalidArgument "D-Bus rule change in progress")
      if adding then
        count := count + 1
        bytes := bytes + (pending.path.getD "").utf8ByteSize
  if s.rules.contains rule == add then throw (.invalidArgument "D-Bus rule already in requested state")
  if add then
    lim.check .eventQueue (count+1)
    lim.check .displayReply (bytes + (rule.path.getD "").utf8ByteSize)
  control s (if add then "AddMatch" else "RemoveMatch") arg (.change rule add)

/-- Begin a subscription. It takes effect only after the bus acknowledges it. -/
def State.subscribe (s : State lim) (rule : Rule) := change s rule true

/-- Keep checking signals against the rule until removal is acknowledged. -/
def State.unsubscribe (s : State lim) (rule : Rule) := change s rule false

/-- One user-visible event at a time, including the action selected by
a handler. A failure contains the complete error response. -/
inductive Event where
  | need
  | authenticated (guid : String)
  | registered (name : String)
  | owner (serial : UInt32) (name uniqueName : String)
  | changed (serial : UInt32) (rule : Rule) (active : Bool)
  | returned (serial : UInt32) (message : Message)
  | failed (serial : UInt32) (message : Message)
  | signal (sender : String) (message : Message)
  | action (id : UInt32) (sender : String) (message : Message)
  | ignored

/-- Commit state, send the returned bytes in order, and deliver the event. -/
structure Step (lim : Limits) where
  state : State lim
  event : Event
  send : ByteArray := ByteArray.empty

private def done (s : State lim) (event : Event) (send := ByteArray.empty) : Step lim :=
  ⟨s,event,send⟩

private def finish (s : State lim) (serial : UInt32) (m : Message) (failed : Bool) :
    Result (Step lim) := do
  let op := s.controls.find? (fun entry => entry.1 == serial)
  let s := {s with controls := s.controls.filter (fun entry => entry.1 != serial)}
  if failed then return done s (.failed serial m)
  match op with
  | none => return done s (.returned serial m)
  | some (_,.owner name) =>
    let [.atom (.string owner)] := m.body | throw (.protocol "D-Bus" "invalid GetNameOwner response")
    if !validUniqueName owner then throw (.protocol "D-Bus" "invalid service owner")
    return done s (.owner serial name owner)
  | some (_,.change rule adding) =>
    if !m.body.isEmpty then throw (.protocol "D-Bus" "invalid match reply")
    let rules := if adding then rule :: s.rules else s.rules.erase rule
    return done {s with rules} (.changed serial rule adding)

private def dispatch (s : State lim) (c : Client.State lim) (ev : Client.Event) :
    Result (Step lim) := do
  let s := {s with phase := .binary c}
  match ev with
  | .ignored => return done s .ignored
  | .registered name => return done s (.registered name)
  | .returned serial m => finish s serial m false
  | .failed serial m => finish s serial m true
  | .signal sender m =>
    if s.rules.any (fun r => r.accepts sender m) then return done s (.signal sender m)
    return done s .ignored
  | .method sender m =>
    let response := s.methods.route sender m
    let event := match response.action with
      | none => Event.ignored
      | some id => .action id sender m
    match response.reply with
    | none => return done s event
    | some reply =>
      let w ← c.emit reply
      return done {s with phase := .binary w.state} event w.bytes

private def append (s : State lim) (chunk : ByteArray) : State lim :=
  if chunk.size == 0 then s
  else
    let pre := if s.pos == 0 then s.input else s.input.extract s.pos s.input.size
    {s with input := pre ++ chunk,pos := 0}

/-- Process at most one checked message. Feed an empty chunk to drain
coalesced input until need. A socket EOF is handled separately. -/
def State.feed (s : State lim) (chunk : ByteArray) : Result (Step lim) := do
  lim.check .displayReply (s.buffered + chunk.size)
  match s.phase with
  | .auth waiting =>
    match ← Auth.feed lim waiting chunk with
    | .more next => return done {s with phase := .auth next} .need
    | .ready id beginBytes rest =>
      let w ← Client.hello lim
      lim.check .displayReply (beginBytes.size+w.bytes.size)
      return done {s with phase := .binary w.state,input := rest} (.authenticated id)
        (beginBytes ++ w.bytes)
  | .binary c =>
    let s := append s chunk
    match ← c.receive s.input s.pos with
    | .need _ => return done s .need
    | .done next event pos =>
      let s := if pos == s.input.size then {s with input := ByteArray.empty,pos := 0}
        else {s with pos}
      dispatch s next event

/-- End the session after draining all complete frames. A truncated
handshake, frame or outstanding reply is reported to the driver. -/
def State.eof (s : State lim) : Result Unit := do
  match s.phase with
  | .auth waiting => let _ ← Auth.eof waiting
  | .binary c =>
    if s.buffered != 0 then throw (.protocol "D-Bus" "truncated message")
    if c.outstanding != 0 then throw (.protocol "D-Bus" "disconnect with unanswered calls")

/-! ## Identity over one authenticated connection -/

variable {s t : State lim} {w : Write lim}

/-- A connection still waiting for authentication has no registered name. -/
theorem start_name {address : Address} {uid : UInt32} {bytes : ByteArray}
    (ok : start lim address uid = .ok (s,bytes)) : s.uniqueName = none := by
  simp only [start,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  cases ok; rfl

private theorem live_phase {c : Client.State lim} (ok : live s = .ok c) :
    s.phase = .binary c := by
  unfold live at ok
  repeat' first | contradiction | split at ok
  all_goals cases ok; assumption

/-- Replacing the exported method table retains the connection identity. -/
theorem State.expose_name {methods : List Export.Method}
    (ok : s.expose methods = .ok t) : t.uniqueName = s.uniqueName := by
  simp only [State.expose,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  cases ok; rfl

/-- A method call cannot replace the registered identity. -/
theorem State.call_name {c : Client.Call} (ok : s.call c = .ok w) :
    w.state.uniqueName = s.uniqueName := by
  simp only [State.call,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i client active
  split at ok <;> try contradiction
  rename_i sent issued
  cases ok
  simp only [State.uniqueName,live_phase active,Client.State.call_phase issued]

/-- A cancellation drops tracking, preserving the registered name. -/
theorem State.cancel_name {serial : UInt32} (ok : s.cancel serial = .ok t) :
    t.uniqueName = s.uniqueName := by
  simp only [State.cancel,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · contradiction
  split at ok <;> try contradiction
  rename_i client active
  split at ok <;> try contradiction
  rename_i next retired
  cases ok
  simp only [State.uniqueName,live_phase active,Client.State.cancel_phase retired]

/-- Emitting a signal preserves the registered identity. -/
theorem State.emit_name {path intf member signature : String} {body : List Value}
    {dest : Option String} (ok : s.emit path intf member signature body dest = .ok w) :
    w.state.uniqueName = s.uniqueName := by
  simp only [State.emit,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i client active
  split at ok <;> try contradiction
  rename_i sent issued
  cases ok
  simp only [State.uniqueName,live_phase active,Client.State.emit_phase issued]

private theorem control_name {member arg : String} {op : Operation}
    (ok : control s member arg op = .ok w) : w.state.uniqueName = s.uniqueName := by
  simp only [control,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i sent issued
  cases ok
  exact State.call_name (w := sent) issued

/-- Resolving a peer does not change our own bus name. -/
theorem State.resolve_name {name : String} (ok : s.resolve name = .ok w) :
    w.state.uniqueName = s.uniqueName := by
  simp only [State.resolve,bind,Except.bind] at ok
  split at ok <;> try contradiction
  exact control_name ok

/-- Adding and removing match rules preserve the registered name. -/
theorem rule_name {rule : Rule} {add : Bool}
    (ok : (if add then s.subscribe rule else s.unsubscribe rule) = .ok w) :
    w.state.uniqueName = s.uniqueName := by
  cases add <;> simp only [Bool.false_eq_true,↓reduceIte,State.subscribe,State.unsubscribe,
    change,bind,Except.bind,pure,Except.pure] at ok
  all_goals repeat' first | contradiction | exact control_name ok | split at ok

/-- Only successful registration gains a name. No event can change an
existing name and no protocol response accompanies registration or need. -/
def Identity (before : Option String) (r : Step lim) : Prop :=
  match r.event with
  | .registered name => before = none ∧ r.state.uniqueName = some name ∧ r.send = .empty
  | .need => r.state.uniqueName = before ∧ r.send = .empty
  | _ => r.state.uniqueName = before

private theorem finish_identity {serial : UInt32} {m : Message} {failed : Bool}
    {r : Step lim} (ok : finish s serial m failed = .ok r) : Identity s.uniqueName r := by
  simp only [finish,bind,Except.bind,pure,Except.pure] at ok
  repeat' first | contradiction | split at ok
  all_goals cases ok; rfl

private theorem dispatch_identity {client next : Client.State lim} {event : Client.Event}
    {r : Step lim} (ok : dispatch s next event = .ok r)
    (name : Client.NameStep client next event) : Identity client.phase.name? r := by
  cases event <;> simp only [Client.NameStep] at name
  case registered =>
    cases ok
    simp only [Identity,done,State.uniqueName,name.1,name.2,Client.Phase.name?,and_self]
  all_goals
    simp only [dispatch,bind,Except.bind,pure,Except.pure] at ok
    first
    | rw [← name]; exact finish_identity ok
    | repeat' first | contradiction | split at ok
  all_goals
    cases ok
    first
    | exact name
    | simp only [Identity,done,State.uniqueName]
      rw [Client.State.emit_phase (s := next) (by assumption)]
      exact name

private theorem append_name (s : State lim) (chunk : ByteArray) :
    (append s chunk).uniqueName = s.uniqueName := by
  unfold append; split <;> rfl

/-- The registered identity is acquired on exactly the Hello event and
retained through every later checked session feed. -/
theorem State.feed_identity {chunk : ByteArray} {r : Step lim}
    (ok : s.feed chunk = .ok r) : Identity s.uniqueName r := by
  simp only [State.feed,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok
  · rename_i waiting auth
    have empty : s.uniqueName = none := by simp [State.uniqueName,auth]
    rw [empty]
    split at ok <;> try contradiction
    split at ok
    · cases ok; exact ⟨rfl,rfl⟩
    · split at ok <;> try contradiction
      rename_i write hello
      split at ok <;> try contradiction
      cases ok
      simp only [Identity,done,State.uniqueName,Client.hello_phase hello]
  · rename_i client phase
    have old : s.uniqueName = client.phase.name? := by
      simp only [State.uniqueName,phase]
      cases client.phase <;> rfl
    split at ok <;> try contradiction
    rename_i progress received
    cases progress with
    | need =>
      cases ok
      exact ⟨append_name _ _,rfl⟩
    | done next event pos =>
      rw [old]
      exact dispatch_identity ok (Client.State.receive_name received)

/-! ## Distinguishing a protocol reply from a service call -/

private theorem emit_not_call {c : Client.State lim} {m decoded : Message}
    {sent : Client.Write lim} (emit : c.emit m = .ok sent)
    (read : Message.decode lim sent.bytes = .ok decoded) : decoded.kind ≠ 1 := by
  simp only [Client.State.emit,bind,Except.bind,pure,Except.pure] at emit
  split at emit <;> try contradiction
  split at emit <;> try contradiction
  rename_i valid
  split at emit <;> try contradiction
  split at emit <;> try contradiction
  split at emit <;> try contradiction
  rename_i bytes encoded
  cases emit
  cases Except.ok.inj ((Message.encoded encoded).2.2.symm.trans read)
  intro eq
  change m.kind = 1 at eq
  simp [eq] at valid

private theorem finish_empty {serial : UInt32} {m : Message} {failed : Bool}
    {r : Step lim} (ok : finish s serial m failed = .ok r) : r.send = .empty := by
  simp only [finish,bind,Except.bind,pure,Except.pure] at ok
  repeat' first | contradiction | split at ok
  all_goals cases ok; rfl

private theorem dispatch_not_call {client : Client.State lim} {event : Client.Event}
    {r : Step lim} {decoded : Message} (ok : dispatch s client event = .ok r)
    (sent : r.send ≠ .empty) (read : Message.decode lim r.send = .ok decoded) :
    decoded.kind ≠ 1 := by
  cases event <;> simp only [dispatch,bind,Except.bind,pure,Except.pure] at ok
  all_goals first
    | exact (sent (finish_empty ok)).elim
    | repeat' first | contradiction | split at ok
  all_goals cases ok
  all_goals first | exact (sent rfl).elim | exact emit_not_call (by assumption) read

/-- A nonempty protocol response that decodes to a method call must
precede registration. A registered session can answer an incoming
method even on an ignored event, but its reply is never another call. -/
theorem State.feed_call_before_registration {chunk : ByteArray} {r : Step lim}
    {decoded : Message} (ok : s.feed chunk = .ok r) (sent : r.send ≠ .empty)
    (read : Message.decode lim r.send = .ok decoded) (call : decoded.kind = 1) :
    s.uniqueName = none := by
  simp only [State.feed,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok
  · rename_i waiting auth
    simp [State.uniqueName,auth]
  · split at ok <;> try contradiction
    split at ok
    · cases ok; exact (sent rfl).elim
    · exact (dispatch_not_call ok sent read call).elim

/-! ## Where a signal comes from -/

/-- The bytes that were received and not read yet. -/
def State.unread (s : State lim) : ByteArray := s.input.extract s.pos s.input.size

private theorem extract_all (b : ByteArray) : b.extract 0 b.size = b := by simp

private theorem append_unread (s : State lim) (chunk : ByteArray) :
    (append s chunk).unread = s.unread ++ chunk := by
  unfold append
  split
  · rename_i none_
    have : chunk = .empty := ByteArray.size_eq_zero_iff.mp (eq_of_beq none_)
    simp [this]
  · dsimp only
    split
    · rename_i zero
      exact (extract_all _).trans (by simp [State.unread,eq_of_beq zero])
    · exact extract_all _

private theorem dispatch_signal {c : Client.State lim} {ev : Client.Event} {r : Step lim}
    {sender : String} {m : Message} (ok : dispatch s c ev = .ok r) (is : r.event = .signal sender m) :
    ev = .signal sender m ∧ r.state.unread = s.unread ∧ ∃ rule : Rule, rule.accepts sender m = true := by
  cases ev with
  | signal who msg =>
    simp only [dispatch,pure,Except.pure] at ok
    split at ok
    · rename_i found
      cases ok
      cases is
      obtain ⟨rule,_,good⟩ := List.any_eq_true.mp found
      exact ⟨rfl,rfl,rule,good⟩
    · cases ok; cases is
  | returned | failed =>
    simp only [dispatch,finish,bind,Except.bind,pure,Except.pure] at ok
    repeat' first | contradiction | split at ok
    all_goals cases ok; cases is
  | method who msg =>
    simp only [dispatch,bind,Except.bind,pure,Except.pure] at ok
    repeat' first | contradiction | split at ok
    all_goals
      cases ok
      simp only [done] at is
      first | (cases is; done) | (split at is <;> cases is)
  | registered | ignored => cases ok; cases is

/-- A signal that reaches the service is one whole message at the start of the unread bytes, and what is
unread afterwards is the rest. Its sender is the one that the bus wrote, and it matches a rule that the
bus has acknowledged. -/
theorem State.feed_signal {chunk : ByteArray} {r : Step lim} {sender : String} {m : Message}
    (ok : s.feed chunk = .ok r) (is : r.event = .signal sender m) :
    ∃ b start stop, s.unread ++ chunk = b.extract start b.size ∧
      Message.scan lim b start = .ok (.done m stop) ∧ r.state.unread = b.extract stop b.size ∧
      Export.text m 7 = some sender ∧ ∃ rule : Rule, rule.accepts sender m = true := by
  simp only [State.feed,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok
  · split at ok <;> try contradiction
    split at ok
    · cases ok; cases is
    · split at ok <;> try contradiction
      split at ok <;> try contradiction
      cases ok; cases is
  · split at ok <;> try contradiction
    rename_i progress received
    cases progress with
    | need => cases ok; cases is
    | done next event pos =>
      dsimp only at ok
      obtain ⟨rfl,rest,rule⟩ := dispatch_signal ok is
      obtain ⟨scan,_,name⟩ := Client.State.receive_signal received
      refine ⟨_,_,_,(append_unread s chunk).symm,scan,rest.trans ?_,by simp [Export.text,name],rule⟩
      split
      · rename_i full
        simp [State.unread,eq_of_beq full]
      · rfl

end LeanGtk.DBus.Session
