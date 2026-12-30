import LeanGtk.Core.Depth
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

-- Each of them is a pending call, so the check fails only where `call` would.
private def control (s : State lim) (member arg : String) (op : Operation) : Result (Write lim) := do
  lim.check .eventQueue (s.controls.length + 1)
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

/-! ## What a session keeps (Plan.md §4.1 S-6) -/

/-- The rules that the bus was asked to add and has not confirmed. -/
private def adding (controls : List (UInt32 × Operation)) : List Rule := controls.filterMap fun
  | (_,.change rule true) => some rule
  | _ => none

/-- The bytes of the path of a rule. Its names and its signature have at most 255 bytes each. -/
def Rule.pathBytes (r : Rule) : Nat := (r.path.getD "").utf8ByteSize

/-- A session keeps at most `displayReply` bytes that it received, `eventQueue` own requests to the bus, as many
rules, active or requested, whose paths have at most `displayReply` bytes together, and one table of methods. -/
structure State.Small (s : State lim) : Prop where
  private mk ::
  /-- The buffer, with the part that was read already. -/
  input : s.input.size ≤ lim.displayReply
  private controls : s.controls.length ≤ lim.eventQueue
  private rules : s.rules.length + (adding s.controls).length ≤ lim.eventQueue
  private paths : (s.rules.map Rule.pathBytes).sum + ((adding s.controls).map Rule.pathBytes).sum ≤ lim.displayReply
  /-- The exported methods. -/
  methods : ∃ t : Export.Table, s.methods = t ∧ t.Small lim

/-- What the application asked the bus and still waits for, and the rules, with the bytes of their paths. -/
def State.counts (s : State lim) : Nat × Nat × Nat :=
  (s.controls.length,s.rules.length + (adding s.controls).length,
    (s.rules.map Rule.pathBytes).sum + ((adding s.controls).map Rule.pathBytes).sum)

/-- The bytes of the buffer. -/
def State.inputBytes (s : State lim) : Nat := s.input.size

/-- The table of the exported methods. -/
def State.exports (s : State lim) : Export.Table := s.methods

/-- The bounds in terms of the public measures. -/
theorem State.Small.bounds (h : s.Small) :
    s.inputBytes ≤ lim.displayReply ∧ s.counts.1 ≤ lim.eventQueue ∧ s.counts.2.1 ≤ lim.eventQueue ∧
      s.counts.2.2 ≤ lim.displayReply ∧ s.exports.Small lim := by
  obtain ⟨_,rfl,small⟩ := h.methods
  exact ⟨h.input,h.controls,h.rules,h.paths,small⟩

/-- A new session. -/
theorem start_small {address : Address} {uid : UInt32} {bytes : ByteArray}
    (ok : start lim address uid = .ok (s,bytes)) : s.Small ∧ bytes.size ≤ lim.displayReply := by
  simp only [start,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i first
  cases ok
  exact ⟨⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,_,rfl,.inl rfl⟩,Auth.start_size first⟩

/-- New exports take the place of the old ones. -/
theorem State.expose_small {methods : List Export.Method} (h : s.Small) (ok : s.expose methods = .ok t) :
    t.Small := by
  simp only [State.expose,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  cases ok
  exact ⟨h.input,h.controls,h.rules,h.paths,_,rfl,Export.build_small (by assumption)⟩

/-- A call changes only the client. -/
theorem State.call_small {c : Client.Call} (h : s.Small) (ok : s.call c = .ok w) : w.state.Small := by
  simp only [State.call,bind,Except.bind,pure,Except.pure] at ok
  repeat' first | contradiction | split at ok
  cases ok
  exact {h with}

/-- So does the end of a call. -/
theorem State.cancel_small {serial : UInt32} (h : s.Small) (ok : s.cancel serial = .ok t) : t.Small := by
  simp only [State.cancel,bind,Except.bind,pure,Except.pure] at ok
  repeat' first | contradiction | split at ok
  cases ok
  exact {h with}

/-- So does a signal. -/
theorem State.emit_small {path intf member signature : String} {body : List Value}
    {dest : Option String} (h : s.Small) (ok : s.emit path intf member signature body dest = .ok w) :
    w.state.Small := by
  simp only [State.emit,bind,Except.bind,pure,Except.pure] at ok
  repeat' first | contradiction | split at ok
  all_goals
    cases ok
    exact {h with}

private theorem control_small {member arg : String} {op : Operation} (h : s.Small)
    (rules : s.rules.length + (adding ((0,op) :: s.controls)).length ≤ lim.eventQueue)
    (paths : (s.rules.map Rule.pathBytes).sum + ((adding ((0,op) :: s.controls)).map Rule.pathBytes).sum ≤
      lim.displayReply)
    (ok : control s member arg op = .ok w) : w.state.Small := by
  simp only [control,State.call,bind,Except.bind,pure,Except.pure] at ok
  repeat' first | contradiction | split at ok
  rename_i room _ _ called
  have room := (Limits.check_eq_ok_iff ..).mp room
  cases ok
  repeat' first | contradiction | split at called
  cases called
  have same (n : UInt32) : adding ((n,op) :: s.controls) = adding ((0,op) :: s.controls) := by
    cases op with
    | owner => rfl
    | change _ add => cases add <;> rfl
  exact ⟨h.input,room,by dsimp only; rw [same]; exact rules,by dsimp only; rw [same]; exact paths,h.methods⟩

/-- The question for an owner is one request more. -/
theorem State.resolve_small {name : String} (h : s.Small) (ok : s.resolve name = .ok w) : w.state.Small := by
  simp only [State.resolve,bind,Except.bind] at ok
  split at ok <;> try contradiction
  exact control_small (op := .owner name) h h.rules h.paths ok

private theorem change_small {rule : Rule} {add : Bool} (h : s.Small) (ok : change s rule add = .ok w) :
    w.state.Small := by
  simp only [change,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i one
  have one := Nested.loop_ok (fun front (a : Nat) => a = (front.map Rule.pathBytes).sum) rfl (by
    intro front r a t _ h step
    cases step
    refine ⟨_,rfl,?_⟩
    simp [h,Rule.pathBytes]) one
  split at ok <;> try contradiction
  rename_i two
  have two := Nested.loop_ok (fun front (a : Nat × Nat) =>
      a.1 = s.rules.length + (adding front).length ∧
      a.2 = (s.rules.map Rule.pathBytes).sum + ((adding front).map Rule.pathBytes).sum) ⟨rfl,one⟩ (by
    intro front r a t _ h step
    obtain ⟨n,op⟩ := r
    simp only [adding,List.filterMap_append,List.length_append,List.map_append,List.sum_append] at h ⊢
    repeat' first | contradiction | split at step
    all_goals
      cases step
      refine ⟨_,rfl,?_⟩
      simp_all [Rule.pathBytes,Nat.add_assoc]) two
  split at ok <;> try contradiction
  split at ok
  · split at ok <;> try contradiction
    rename_i count
    split at ok <;> try contradiction
    rename_i bytes
    have count : _ ≤ lim.eventQueue := (Limits.check_eq_ok_iff ..).mp count
    have bytes : _ ≤ lim.displayReply := (Limits.check_eq_ok_iff ..).mp bytes
    cases show add = true by assumption
    refine control_small h ?_ ?_ ok <;>
      simp only [adding,List.filterMap_cons,List.length_cons,List.map_cons,List.sum_cons,Rule.pathBytes] at * <;> omega
  · rename_i no
    cases add with
    | true => exact absurd rfl no
    | false => exact control_small (op := .change rule false) h h.rules h.paths ok

/-- A rule is asked for only if there is room for it. -/
theorem State.subscribe_small {rule : Rule} (h : s.Small) (ok : s.subscribe rule = .ok w) : w.state.Small :=
  change_small h ok

/-- A rule stays until the bus has confirmed that it is gone. -/
theorem State.unsubscribe_small {rule : Rule} (h : s.Small) (ok : s.unsubscribe rule = .ok w) : w.state.Small :=
  change_small h ok

-- An answered request leaves the list, and a confirmed rule changes from one list to the other.
private theorem answered (f : Rule → Nat) (controls : List (UInt32 × Operation)) (serial : UInt32) :
    ((adding (controls.filter fun x => x.1 != serial)).map f).sum ≤ ((adding controls).map f).sum ∧
    ∀ rule n, controls.find? (fun x => x.1 == serial) = some (n,.change rule true) →
      f rule + ((adding (controls.filter fun x => x.1 != serial)).map f).sum ≤ ((adding controls).map f).sum := by
  induction controls with
  | nil => simp [adding]
  | cons x xs ih =>
    obtain ⟨n,op⟩ := x
    obtain ⟨less,found⟩ := ih
    by_cases same : n = serial
    · subst same
      simp only [List.filter_cons,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,List.find?_cons,beq_self_eq_true,
        Option.some.injEq,Prod.mk.injEq]
      have split : ((adding ((n,op) :: xs)).map f).sum =
          ((adding [(n,op)]).map f).sum + ((adding xs).map f).sum := by
        rw [show (n,op) :: xs = [(n,op)] ++ xs from rfl]
        simp only [adding,List.filterMap_append,List.map_append,List.sum_append]
      rw [split]
      refine ⟨by omega,?_⟩
      rintro rule _ ⟨rfl,rfl⟩
      simp only [adding,List.filterMap_cons,List.filterMap_nil,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      exact Nat.add_le_add_left less _
    · have one : (n != serial) = true := by simpa using same
      have two : (n == serial) = false := by simpa using same
      simp only [List.filter_cons,one,↓reduceIte,List.find?_cons,two]
      have split (ys : List (UInt32 × Operation)) : ((adding ((n,op) :: ys)).map f).sum =
          ((adding [(n,op)]).map f).sum + ((adding ys).map f).sum := by
        rw [show (n,op) :: ys = [(n,op)] ++ ys from rfl]
        simp only [adding,List.filterMap_append,List.map_append,List.sum_append]
      rw [split xs,split (xs.filter fun x => x.1 != serial)]
      refine ⟨by omega,fun rule m at' => ?_⟩
      have := found rule m at'
      omega

private theorem finish_small {serial : UInt32} {m : Message} {failed : Bool} {r : Step lim} (h : s.Small)
    (ok : finish s serial m failed = .ok r) : r.state.Small := by
  have ones (xs : List Rule) : (xs.map fun _ => 1).sum = xs.length := by induction xs <;> simp_all [Nat.add_comm]
  have few := answered (fun _ => 1) s.controls serial
  have small := answered Rule.pathBytes s.controls serial
  simp only [ones] at few
  have rest : (s.controls.filter fun x => x.1 != serial).length ≤ lim.eventQueue :=
    Nat.le_trans (List.length_filter_le ..) h.controls
  have rules := h.rules
  have paths := h.paths
  have less : State.Small {s with controls := s.controls.filter fun x => x.1 != serial} :=
    ⟨h.input,rest,by dsimp only; omega,by dsimp only; omega,h.methods⟩
  simp only [finish,bind,Except.bind,pure,Except.pure] at ok
  repeat' first | contradiction | split at ok
  all_goals cases ok
  all_goals first | exact less | skip
  · rename_i rule adds found _ yes
    cases yes
    have few := few.2 rule _ found
    have small := small.2 rule _ found
    refine ⟨h.input,rest,?_,?_,h.methods⟩ <;>
      simp only [done,List.length_cons,List.map_cons,List.sum_cons] <;> omega
  · rename_i rule _ _ _ _
    have gone : (s.rules.erase rule).length ≤ s.rules.length := List.length_erase_le
    have bytes : ((s.rules.erase rule).map Rule.pathBytes).sum ≤ (s.rules.map Rule.pathBytes).sum := by
      generalize s.rules = xs
      induction xs with
      | nil => simp
      | cons x xs ih =>
        rw [List.erase_cons]
        split <;> simp only [List.map_cons,List.sum_cons] <;> omega
    exact ⟨h.input,rest,by simp only [done]; omega,by simp only [done]; omega,h.methods⟩

private theorem dispatch_small {c : Client.State lim} {ev : Client.Event} {r : Step lim} (h : s.Small)
    (ok : dispatch s c ev = .ok r) : r.state.Small := by
  have moved : State.Small {s with phase := .binary c} := {h with}
  cases ev with
  | returned | failed => exact finish_small moved ok
  | registered | ignored => cases ok; exact moved
  | signal => simp only [dispatch,pure,Except.pure] at ok; split at ok <;> cases ok <;> exact moved
  | method =>
    simp only [dispatch,bind,Except.bind,pure,Except.pure] at ok
    repeat' first | contradiction | split at ok
    all_goals
      cases ok
      exact {h with}

/-- One message at a time, however the bytes arrive. -/
theorem State.feed_small {chunk : ByteArray} {r : Step lim} (h : s.Small) (ok : s.feed chunk = .ok r) :
    r.state.Small := by
  simp only [State.feed,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i room
  have room : _ ≤ lim.displayReply := (Limits.check_eq_ok_iff ..).mp room
  split at ok
  · split at ok <;> try contradiction
    rename_i fed
    split at ok
    · cases ok; exact {h with}
    · split at ok <;> try contradiction
      split at ok <;> try contradiction
      cases ok
      have := Auth.feed_rest fed
      exact ⟨by simp only [done]; omega,h.controls,h.rules,h.paths,h.methods⟩
  · have grown : (append s chunk).Small := by
      unfold append
      split
      · exact h
      · refine ⟨?_,h.controls,h.rules,h.paths,h.methods⟩
        unfold State.buffered at room
        split
        · rename_i zero
          have := eq_of_beq zero
          rw [ByteArray.size_append]
          omega
        · rw [ByteArray.size_append,ByteArray.size_extract]
          omega
    split at ok <;> try contradiction
    split at ok
    · cases ok; exact grown
    · refine dispatch_small ?_ ok
      split
      · exact ⟨Nat.zero_le _,grown.controls,grown.rules,grown.paths,grown.methods⟩
      · exact {grown with}

/-- The calls that wait for an answer of the bus. -/
def State.outstanding (s : State lim) : Nat :=
  match s.phase with
  | .binary c => c.outstanding
  | .auth _ => 0

/-- The client refuses a call over the limit. -/
theorem State.outstanding_le (s : State lim) : s.outstanding ≤ lim.eventQueue := by
  unfold State.outstanding
  split
  · exact (Client.State.outstanding_lt _).1
  · exact Nat.zero_le _

end LeanGtk.DBus.Session
