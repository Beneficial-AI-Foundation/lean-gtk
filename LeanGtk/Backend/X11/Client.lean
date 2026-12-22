import LeanGtk.Backend.X11.Atoms
import LeanGtk.Backend.X11.Resources
import LeanGtk.Backend.X11.Wire.Event

/-! # Pure byte-stream X11 client (Plan.md §3.4, §4.10 B-3, B-4, B-5)

Keep one immutable state per connection. Commit a write when its whole packet
enters the transport queue. A synchronization packet substitutes for the
caller request: wait for its response and retry. A receive error terminates
the stream. A matched X11 error is delivered with its tag and closes the
connection because a failed allocation or release invalidates later assumptions.
-/

namespace LeanGtk.X11.Client
open Wire Bytes
open Ids (Handle)

/-- Per-connection extension handshake. Only the response to our own query
can authorize the extension opcode. -/
structure Big where
  query : Option Nat := none
  opcode : Option UInt8 := none
  enable : Option Nat := none
  maxWords : Option UInt32 := none

/-- Ask whether BIG-REQUESTS is supported. -/
def queryBig : Sequence.Operation := .graphics (.queryExtension "BIG-REQUESTS".toUTF8)

private def Big.issued (b : Big) (serial : Nat) (op : Sequence.Operation) : Result Big :=
  match op with
  | .graphics (.queryExtension name) =>
    if name != "BIG-REQUESTS".toUTF8 then .ok b
    else if b.query.isSome || b.opcode.isSome then .error (.invalidArgument "duplicate BIG query")
    else .ok {b with query := some serial}
  | .graphics (.bigRequestsEnable k) =>
    if b.opcode == some k && b.enable.isNone && b.maxWords.isNone then
      .ok {b with enable := some serial}
    else .error (.invalidArgument "unnegotiated BIG opcode")
  | _ => .ok b

private def Big.delivered (b : Big) (d : Sequence.Delivery) : Result Big :=
  let n := some d.state.acknowledged
  match d.response with
  | .reply ⟨_,.extension present k ..⟩ =>
    if b.query != n then .ok b
    else if present && k < 128 then .error (.protocol "X11" "invalid BIG opcode")
    else .ok {b with query := none, opcode := if present then some k else none}
  | .reply ⟨_,.bigRequests maxWords⟩ =>
    if b.enable == n then .ok {b with enable := none, maxWords := some maxWords}
    else .error (.protocol "X11" "unexpected BIG enable")
  | _ => .ok b

/-- A single established connection. Request queues and resources use the
same absolute serials. Events never advance the reply watermark. -/
structure State (lim : Limits) where
  info : Setup.Info
  choice : Setup.Choice
  ids : Ids.State lim
  seq : Sequence.State := {}
  atoms : Atoms.Cache lim := {}
  big : Big := {}
  closed : Bool := false

variable {lim : Limits}

/-- Start after a successful setup and select a packed TrueColor visual. -/
def start (lim : Limits) (info : Setup.Info) (screen : Nat := 0) : Result (State lim) := do
  let choice ← Setup.choose info screen
  let ids ← Ids.init lim info
  return {info,choice,ids}

/-- Number of additional setup bytes needed. Inspect only the eight-byte
prefix before bounding the complete server reply. -/
def setupNeed (lim : Limits) (r : Reader) : Result Nat := do
  if lim.displayReply < 8 then throw (.limitExceeded .displayReply 8 lim.displayReply)
  if r.remaining < 8 then return 8 - r.remaining
  let (_,s) ← r.skip 6
  let (n,_) ← s.u16le
  let size := 8 + 4*n.toNat
  if size > lim.displayReply then throw (.limitExceeded .displayReply size lim.displayReply)
  return size - r.remaining

/-- Decode one complete setup reply, leaving subsequent packets unread.
Send Setup.request before calling this decoder. -/
def connect (lim : Limits) (r : Reader) (screen : Nat := 0) : Result (State lim × Reader) := do
  let (reply,next) ← Setup.read lim r
  match reply with
  | .success info => return (← start lim info screen,next)
  | .failed .. => throw (.protocol "X11" "setup rejected")
  | .authenticate .. => throw (.unsupported "X11 authorization continuation")

/-- Append a bounded transport fragment to an incomplete frame. The caller
retains any further bytes for the next read. -/
def append (lim : Limits) (r : Reader) (bytes : ByteArray) : Result Reader :=
  if r.remaining + bytes.size > lim.displayReply then
    .error (.limitExceeded .displayReply (r.remaining + bytes.size) lim.displayReply)
  else .ok (Reader.ofBytes (r.bytes.extract r.pos r.stop ++ bytes) "X11")

/-- The negotiated limits to pass to the presentation chunker. -/
def State.caps (s : State lim) : Request.Caps := ⟨s.info.maxRequestLength,s.big.maxWords⟩

/-- Stop accepting writes and reads. The transport closes its own descriptor. -/
def State.close (s : State lim) : State lim := {s with closed := true}

/-- State and the actual correlated packet returned by the resource guard. -/
structure Write (lim : Limits) where
  state : State lim
  out : Resources.Submitted lim

/-- The bytes to queue in order. -/
def Write.bytes (w : Write lim) : ByteArray := w.out.sent.bytes

/-- True for a forced barrier. The caller's original operation is still pending. -/
def Write.retry (w : Write lim) : Bool := w.out.sent.entry.sync

/-- New authority, available only when the creation actually entered the queue. -/
def Write.created (w : Write lim) : Option Handle := w.out.created

/-- Submit one typed request with all referenced local generations. Supply zero
for new IDs. None means blocked. An error commits no serial or resource. -/
def State.issue (s : State lim) (op : Sequence.Operation) (auth : List Handle := [])
    (tag : Nat := 0) : Result (Option (Write lim)) := do
  if s.closed then throw (.protocol "X11" "closed connection")
  let some out ← Resources.issue s.info s.ids s.seq s.caps op auth tag | return none
  let big ← s.big.issued out.sent.serial out.op
  let atoms ← s.atoms.issued out.sent.serial out.op
  let state := {s with ids := out.ids, seq := out.sent.state, big, atoms}
  return some ⟨state,out⟩

/-- Atom lookup may be answered locally, queued, or blocked on a barrier. -/
inductive Lookup (lim : Limits) where
  | cached (id : UInt32)
  | sent (write : Write lim)
  | blocked

/-- Consult this connection's atom cache before issuing InternAtom. -/
def State.intern (s : State lim) (name : ByteArray) (tag : Nat := 0)
    (onlyIfExists : Bool := false) : Result (Lookup lim) := do
  if s.closed then throw (.protocol "X11" "closed connection")
  if let some id := s.atoms.lookup name then return .cached id
  let some w ← s.issue (.window (.internAtom onlyIfExists name)) [] tag | return .blocked
  return .sent w

/-- The subject window of an event, distinct from a notifying parent or
selection requestor. KeymapNotify has no serial and is ignored. -/
def windowId : EventData → Option UInt32
  | .key _ _ p _ | .button _ _ p _ | .motion _ p _ | .crossing _ _ _ p _ _ => some p.event
  | .focus _ w .. | .expose w .. | .visibility w .. | .create _ w ..
  | .destroy _ w | .unmap _ w _ | .map _ w _ | .mapRequest _ w
  | .reparent _ w .. | .configure _ w .. | .configureRequest _ w ..
  | .gravity _ w .. | .resizeRequest w .. | .circulate _ _ w _
  | .property w .. | .selectionClear _ w _ | .selectionRequest _ w ..
  | .selectionNotify _ w .. | .colormap w .. | .clientMessage w ..
  | .graphicsExposure w .. | .noExposure w .. => some w
  | .keymap .. | .mapping .. | .generic .. | .unknown .. => none

/-- Lift the wire sequence into the current connection's absolute window.
An event may describe the last acknowledged request itself. -/
def eventSerial (seq : Sequence.State) (event : ServerEvent) : Option Nat :=
  match event.sequence with
  | none => none
  | some wire =>
    let n := seq.acknowledged + (wire - seq.acknowledged.toUInt16).toNat
    if n < seq.next ∧ n.toUInt16 = wire then some n else none

/-- Exactly one decoded packet. Unknown extensions and stale notifications
are consumed without delivering an event to the toolkit. -/
inductive Message where
  | response (delivery : Sequence.Delivery)
  | window (handle : Handle) (serial : Nat) (event : ServerEvent)
  | mapping (serial : Nat) (event : ServerEvent)
  | ignored

private def mapping : EventData → Bool
  | .mapping .. => true
  | _ => false

/-- Filter events by generation before the backend-specific input translation. -/
def State.route (s : State lim) (event : ServerEvent) : Message :=
  match eventSerial s.seq event with
  | none => .ignored
  | some n =>
    if mapping event.data then
      if event.sent then .ignored else .mapping n event
    else match windowId event.data with
      | none => .ignored
      | some id =>
        match s.ids.window? id n with
        | none => .ignored
        | some h => .window h n event

-- Destruction that we already issued has no live target. Unexpected loss
-- invalidates the connection. Window managers normally reparent top-level
-- windows to foreign frames. Moving tracked children would invalidate the
-- ancestry used by DestroyWindow, so fail closed there.
private def State.lost (s : State lim) : Message → Bool
  | .window h _ e =>
    !e.sent && match e.data with
    | .destroy .. => true
    | .reparent _ _ parent .. =>
      s.ids.grant.accepts parent ||
        s.ids.rows.any (fun r => r.handle == h && !r.ancestors.isEmpty)
    | _ => false
  | _ => false

/-- Successful packet reception advances a bounded amount. A partial frame
requires more bytes and does not commit any change. -/
inductive Progress (lim : Limits) where
  | need (additional : Nat)
  | ready (state : State lim) (message : Message) (next : Reader)

private def terminal : Sequence.Response → Bool
  | .error _ => true
  | .reply _ => false

/-- Consume one stream packet. Keep the input cursor unchanged on need.
For malformed input the caller discards the connection. Matched protocol
errors are reported with the request tag and a closed successor state. -/
def State.receive (s : State lim) (r : Reader) : Result (Progress lim) := do
  if s.closed then throw (.protocol "X11" "closed connection")
  match ← Packet.inspect lim r with
  | .need n => return .need n
  | .ready p _ =>
    if p.kind.eventHeader?.isSome then
      let (event,next) ← ServerEvent.read lim r
      let msg := s.route event
      return .ready {s with closed := s.lost msg} msg next
    else
      let (d,next) ← s.seq.read lim r
      let atoms ← s.atoms.delivered d
      let big ← s.big.delivered d
      let ids := s.ids.acknowledge d.state.acknowledged
      let state := {s with seq := d.state, ids, atoms, big, closed := terminal d.response}
      return .ready state (.response d) next

/-- Commit exactly the resource guard's packet, queue, and table. -/
theorem State.issue_ok (s : State lim) (op : Sequence.Operation) (auth : List Handle)
    (tag : Nat) (w : Write lim) (ok : s.issue op auth tag = .ok (some w)) :
    s.closed = false ∧ Resources.issue s.info s.ids s.seq s.caps op auth tag = .ok (some w.out) ∧
    w.state.seq = w.out.sent.state ∧ w.state.ids = w.out.ids ∧
    w.state.info = s.info ∧ w.state.closed = false := by
  simp only [issue,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · contradiction
  rename_i live
  simp only [Bool.not_eq_true] at live
  split at ok <;> try contradiction
  split at ok
  case h_2 => cases ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  cases ok
  exact ⟨live,by assumption,rfl,rfl,rfl,live⟩

/-- A routed event has a unique in-window serial, and its window still
belongs to the generation that was alive at that serial. -/
theorem State.route_window (s : State lim) (e ev : ServerEvent) (h : Handle) (n : Nat)
    (ok : s.route e = .window h n ev) :
    e = ev ∧ s.seq.acknowledged ≤ n ∧ n < s.seq.next ∧ e.sequence = some n.toUInt16 ∧
    windowId e.data = some h.id ∧ s.ids.Live h ∧ h.kind = .window ∧ h.birth ≤ n := by
  unfold route at ok
  split at ok <;> try contradiction
  rename_i i serial
  split at ok
  · split at ok <;> contradiction
  split at ok <;> try contradiction
  rename_i id win
  split at ok <;> try contradiction
  rename_i handle found
  cases ok
  obtain ⟨live,eq,kind,birth⟩ := s.ids.window_ok _ _ _ found
  simp only [eventSerial] at serial
  split at serial <;> try contradiction
  rename_i w wire
  split at serial <;> try contradiction
  rename_i cond
  cases serial
  exact ⟨rfl,Nat.le_add_right _ _,cond.1,by rw [wire,cond.2],by rw [eq,win],live,kind,birth⟩

/-- The exact decoder used for a read and the corresponding committed states.
Incoming events cannot acknowledge requests. -/
def Read (s : State lim) (r : Reader) : Progress lim → Prop
  | .need n => Packet.inspect lim r = .ok (.need n)
  | .ready t m next =>
    (∃ d, s.seq.read lim r = .ok (d,next) ∧ m = .response d ∧
      t.seq = d.state ∧ t.ids = s.ids.acknowledge d.state.acknowledged ∧
      ∀ err, d.response = .error err → t.closed = true) ∨
    (∃ e, ServerEvent.read lim r = .ok (e,next) ∧ m = s.route e ∧
      t.seq = s.seq ∧ t.ids = s.ids)

/-- Recover the actual sequence or event decoder and its resource transition. -/
theorem State.receive_ok (s : State lim) (r : Reader) (p : Progress lim)
    (ok : s.receive r = .ok p) : s.closed = false ∧ Read s r p := by
  simp only [receive,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · contradiction
  rename_i live
  refine ⟨by simpa using live,?_⟩
  split at ok <;> try contradiction
  split at ok
  · cases ok
    exact (by assumption : Packet.inspect lim r = _)
  split at ok
  · split at ok <;> try contradiction
    cases ok
    exact Or.inr ⟨_,by assumption,rfl,rfl,rfl⟩
  · split at ok <;> try contradiction
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    cases ok
    refine Or.inl ⟨_,by assumption,rfl,rfl,rfl,?_⟩
    intro err e
    simp [e,terminal]

end LeanGtk.X11.Client
