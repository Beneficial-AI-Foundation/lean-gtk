import LeanGtk.Backend.X11.XdndPeer
import LeanGtk.Backend.X11.SettingsWatch
import LeanGtk.Backend.X11.PresentExt

/-! # Pure byte-stream X11 client (Plan.md §3.4, §4.10 B-3, B-4, B-5)

Keep one immutable state per connection. Commit a write when its whole packet
enters the transport queue. A synchronization packet substitutes for the
caller request: wait for its response and retry. A receive error terminates
the stream. A matched X11 error is delivered with its tag and closes the
connection because a failed allocation or release invalidates later assumptions.
The exceptions are in separate receivers; `receivePeers` is the outermost.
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

/-- Negotiated RandR codes and absolute request serials on this connection.
A subscription becomes effective at SelectInput, before the first snapshot. -/
structure Monitors where
  query : Option Nat := none
  extension? : Option RandR.Extension := none
  version : Option RandR.Version := none
  selected : Option Nat := none

private def Monitors.issued (m : Monitors) (root : UInt32) (serial : Nat)
    (op : Sequence.Operation) : Result Monitors := do
  match op with
  | .graphics (.queryExtension name) =>
    if name != "RANDR".toUTF8 then return m
    if m.query.isSome || m.extension?.isSome then throw (.invalidArgument "duplicate RandR query")
    return {m with query := some serial}
  | .randr ext target version request =>
    if target != root || m.extension? != some ext || m.version != version then
      throw (.invalidArgument "unnegotiated RandR request")
    match request with
    | .queryVersion =>
      if version.isSome then throw (.invalidArgument "RandR version already negotiated")
      return m
    | .selectInput enable => return {m with selected := if enable then some serial else none}
    | .getMonitors => return m
  | _ => return m

private def Monitors.delivered (m : Monitors) (big : Big) (d : Sequence.Delivery) :
    Result Monitors := do
  let m ← match d.response with
    | .reply ⟨_,data@(.extension ..)⟩ =>
      if m.query == some d.state.acknowledged then do
        pure {m with query := none,extension? := ← RandR.discover data}
      else pure m
    | .reply ⟨_,.randr (.version v)⟩ => pure {m with version := some v}
    | _ => pure m
  if m.extension?.any (fun ext => big.opcode == some ext.opcode) then
    throw (.protocol "RandR" "conflicting extension opcodes")
  return m

/-- Negotiated MIT-SHM codes and version. Only a supported version permits a segment. -/
structure Sharing where
  query : Option Nat := none
  extension? : Option Shm.Extension := none
  version : Option Shm.Version := none

/-- Segments may be attached and drawn from. -/
def Sharing.ready? (m : Sharing) : Option Shm.Extension :=
  if m.version.any Shm.Version.supported then m.extension? else none

private def Sharing.issued (m : Sharing) (serial : Nat) (op : Sequence.Operation) :
    Result Sharing := do
  match op with
  | .graphics (.queryExtension name) =>
    if name != "MIT-SHM".toUTF8 then return m
    if m.query.isSome || m.extension?.isSome then throw (.invalidArgument "duplicate MIT-SHM query")
    return {m with query := some serial}
  | .shm ext request =>
    let allowed := match request with
      | .queryVersion => m.extension? == some ext && m.version.isNone
      | _ => m.ready? == some ext
    if !allowed then throw (.invalidArgument "unnegotiated MIT-SHM request")
    return m
  | _ => return m

private def Sharing.delivered (m : Sharing) (big : Big) (monitors : Monitors)
    (d : Sequence.Delivery) : Result Sharing := do
  let m ← match d.response with
    | .reply ⟨_,data@(.extension ..)⟩ =>
      if m.query == some d.state.acknowledged then do
        pure {m with query := none,extension? := ← Shm.discover data}
      else pure m
    | .reply ⟨_,.shm v⟩ => pure {m with version := some v}
    | _ => pure m
  if m.extension?.any (fun ext => big.opcode == some ext.opcode ||
      monitors.extension?.any (·.opcode == ext.opcode)) then
    throw (.protocol "MIT-SHM" "conflicting extension opcodes")
  return m

/-- Negotiated Present code and version. Only a supported version permits a request. -/
structure Presenting where
  query : Option Nat := none
  extension? : Option PresentExt.Extension := none
  version : Option PresentExt.Version := none

/-- Completion events may be selected and requested. -/
def Presenting.ready? (m : Presenting) : Option PresentExt.Extension :=
  if m.version.any PresentExt.Version.supported then m.extension? else none

private def Presenting.issued (m : Presenting) (serial : Nat) (op : Sequence.Operation) :
    Result Presenting := do
  match op with
  | .graphics (.queryExtension name) =>
    if name != "Present".toUTF8 then return m
    if m.query.isSome || m.extension?.isSome then throw (.invalidArgument "duplicate Present query")
    return {m with query := some serial}
  | .present ext request =>
    let allowed := match request with
      | .queryVersion => m.extension? == some ext && m.version.isNone
      | _ => m.ready? == some ext
    if !allowed then throw (.invalidArgument "unnegotiated Present request")
    return m
  | _ => return m

private def Presenting.delivered (m : Presenting) (big : Big) (monitors : Monitors)
    (shm : Sharing) (d : Sequence.Delivery) : Result Presenting := do
  let m ← match d.response with
    | .reply ⟨_,data@(.extension ..)⟩ =>
      if m.query == some d.state.acknowledged then do
        pure {m with query := none,extension? := ← PresentExt.discover data}
      else pure m
    | .reply ⟨_,.present v⟩ => pure {m with version := some v}
    | _ => pure m
  if m.extension?.any (fun ext => big.opcode == some ext.opcode ||
      monitors.extension?.any (·.opcode == ext.opcode) ||
      shm.extension?.any (·.opcode == ext.opcode)) then
    throw (.protocol "Present" "conflicting extension opcodes")
  return m

/-- A single established connection. Request queues and resources use the
same absolute serials. Events never advance the reply watermark. -/
structure State (lim : Limits) where
  info : Setup.Info
  choice : Setup.Choice
  ids : Ids.State lim
  seq : Sequence.State := {}
  atoms : Atoms.Cache lim := {}
  big : Big := {}
  monitors : Monitors := {}
  shm : Sharing := {}
  present : Presenting := {}
  closed : Bool := false
  peers : SelectionPeer.State lim := .empty
  xdnd : XdndPeer.State lim := .empty
  settings : Option (SettingsWatch.State lim) := none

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
def State.close (s : State lim) : State lim := {s with closed := true, peers := .empty, xdnd := .empty, settings := none}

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
  let monitors ← s.monitors.issued s.choice.screen.root out.sent.serial out.op
  let shm ← s.shm.issued out.sent.serial out.op
  let present ← s.present.issued out.sent.serial out.op
  let atoms ← s.atoms.issued out.sent.serial out.op
  let state := {s with
    ids := out.ids, seq := out.sent.state, big, monitors, shm, present, atoms,
    xdnd := s.xdnd.issued out.ids atoms out.sent.serial out.op,
    peers := s.peers.issued out.ids out.op}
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

/-- Exactly one decoded packet. Unknown extensions and stale notifications
are consumed without delivering an event to the toolkit. -/
inductive Message where
  | response (delivery : Sequence.Delivery)
  | window (handle : Handle) (serial : Nat) (event : ServerEvent)
  | mapping (serial : Nat) (event : ServerEvent)
  | monitor (serial : Nat) (change : RandR.Change)
  | ignored

private def mapping : EventData → Bool
  | .mapping .. => true
  | _ => false

private def State.monitorChange (s : State lim) (event : ServerEvent) (n : Nat) :
    Option RandR.Change := do
  guard ((← s.monitors.selected) ≤ n)
  RandR.change? (← s.monitors.extension?) s.choice.screen.root event

/-- Filter events by generation before the backend-specific input translation. -/
def State.route (s : State lim) (event : ServerEvent) : Message :=
  match eventSerial s.seq event with
  | none => .ignored
  | some n =>
    if mapping event.data then
      if event.sent then .ignored else .mapping n event
    else if let some change := s.monitorChange event n then .monitor n change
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
      match decoded : ServerEvent.read lim r with
      | .error err => throw err
      | .ok (event,next) =>
        let peers ← s.peers.observe s.info s.ids s.seq event decoded
        let msg := s.route event
        return .ready {s with
          settings := s.settings.map fun w =>
            ((eventSerial s.seq event).map fun n => w.observe n event).getD w
          closed := s.lost msg,
          xdnd := if s.lost msg then .empty else
            s.xdnd.observe s.info s.ids s.atoms s.seq event decoded
          peers := if s.lost msg then .empty else peers} msg next
    else
      match decoded : s.seq.read lim r with
      | .error err => throw err
      | .ok (d,next) =>
        let atoms ← s.atoms.delivered d
        let big ← s.big.delivered d
        let monitors ← s.monitors.delivered big d
        let shm ← s.shm.delivered big monitors d
        let present ← s.present.delivered big monitors shm d
        let ids := s.ids.acknowledge d.state.acknowledged
        let state := {s with
          seq := d.state, ids, atoms, big, monitors, shm, present, closed := terminal d.response
          xdnd := s.xdnd.delivered d decoded
          peers := s.peers.delivered d decoded}
        return .ready state (.response d) next

/-- Keep the ordinary client terminal on errors. This dedicated receiver
also accepts a correlated BadWindow on the foreign manager only. No
allocation or retirement can be attributed to a settings request. -/
def State.receiveSettings (s : State lim) (r : Reader) : Result (Progress lim) := do
  let progress ← s.receive r
  let .ready t msg next := progress | return progress
  let some watch := t.settings | return .ready t msg next
  if let .response d := msg then
    if watch.matchesDelivery d then
      if t.closed && !watch.recoverable d then return .ready t msg next
      let settings := (watch.delivered d).coordinate s.peers.watching?
      -- A watch reply cannot complete a clipboard or XDND transaction.
      -- Keep both intact even when the settings window disappeared.
      let peers := s.peers.share settings.shared
      return .ready {t with closed := false,settings := some settings,peers,xdnd := s.xdnd}
        .ignored next
  return .ready {t with peers := t.peers.share watch.shared} msg next

/-- An error for one of our own MIT-SHM requests. The sequence table has already matched the
error to its request, and no other extension in use has the same opcode. -/
def State.refused (s : State lim) (d : Sequence.Delivery) : Bool :=
  terminal d.response && s.shm.extension?.any (·.opcode == d.entry.opcode)

/-- Also survive a refusal of shared memory, as a remote server or one in another namespace
gives. The caller sees the error and goes on with PutImage. Every other error still closes. -/
def State.receiveShared (s : State lim) (r : Reader) : Result (Progress lim) := do
  let progress ← s.receiveSettings r
  let .ready t (.response d) next := progress | return progress
  return .ready {t with closed := t.closed && !s.refused d} (.response d) next

/-- The only difference to `receiveSettings` is that the connection stays open after an error
whose own request had the major opcode of the negotiated MIT-SHM extension. -/
theorem State.receiveShared_ok (s t : State lim) (r next : Reader) (msg : Message)
    (ok : s.receiveShared r = .ok (.ready t msg next)) :
    ∃ u, s.receiveSettings r = .ok (.ready u msg next) ∧ t = {u with closed := t.closed} ∧
      (t.closed = u.closed ∨ (u.closed = true ∧ ∃ d err ext, msg = .response d ∧
        d.response = .error err ∧ s.shm.extension? = some ext ∧ d.entry.opcode = ext.opcode)) := by
  simp only [receiveShared,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i progress read
  split at ok
  · rename_i u d rest
    cases ok
    refine ⟨u,read,rfl,?_⟩
    cases closed : u.closed
    · exact .inl (by simp)
    cases own : s.refused d
    · exact .inl (by simp)
    refine .inr ⟨rfl,d,?_⟩
    simp only [refused,Bool.and_eq_true,Option.any_eq_true,beq_iff_eq] at own
    obtain ⟨bad,ext,he,eq⟩ := own
    cases hd : d.response with
    | reply x => rw [hd] at bad; simp [terminal] at bad
    | error err => exact ⟨err,ext,rfl,rfl,he,eq.symm⟩
  · cases ok
    exact ⟨t,read,rfl,.inl rfl⟩

/-- The window of another program that this error is about. The request itself named it, and it is
neither a root nor an ID that this connection can ever own, so no resource of ours depends on it.
The settings watch judges its own requests, because a failure there can leave the server grabbed. -/
def State.stranger? (s : State lim) (d : Sequence.Delivery) : Option UInt32 := do
  let .error _ := d.response | none
  let peer ← d.entry.subject
  guard (SelectionPeer.foreign s.info s.ids.grant peer &&
    !s.settings.any (·.matchesDelivery d))
  return peer

/-- Also survive an error for a request to another program's window. Such a window can close at any
time, so any program on the display could otherwise end this one. Only its own transfer ends.
Clipboard ownership, drop targets and transfers with other windows stay. -/
def State.receivePeers (s : State lim) (r : Reader) : Result (Progress lim) := do
  match ← s.receiveShared r with
  | .ready t (.response d) next =>
    match s.stranger? d with
    | none => return .ready t (.response d) next
    | some peer =>
      return .ready {t with
        closed := false
        peers := s.peers.leave peer d.response.gone
        xdnd := s.xdnd.leave peer} .ignored next
  | progress => return progress

/-- The four conditions of `stranger?`. -/
theorem State.stranger_iff (s : State lim) (d : Sequence.Delivery) (peer : UInt32) :
    s.stranger? d = some peer ↔ (∃ err, d.response = .error err) ∧ d.entry.subject = some peer ∧
      SelectionPeer.foreign s.info s.ids.grant peer = true ∧
      s.settings.any (·.matchesDelivery d) = false := by
  unfold stranger?
  cases hd : d.response with
  | reply x => simp
  | error err =>
    cases hs : d.entry.subject with
    | none => simp
    | some w =>
      simp only [bind,Option.bind,guard,pure,failure]
      constructor
      · intro h
        split at h <;> try contradiction
        rename_i ok
        split at ok <;> try contradiction
        rename_i both
        cases h
        simp only [Bool.and_eq_true,Bool.not_eq_true'] at both
        exact ⟨⟨err,rfl⟩,rfl,both.1,both.2⟩
      · rintro ⟨_,eq,a,b⟩
        cases eq
        simp [a,b]

/-- `receivePeers` is `receiveShared`, except for an error about a window of another program. -/
theorem State.receivePeers_ok (s t : State lim) (r next : Reader) (msg : Message)
    (ok : s.receivePeers r = .ok (.ready t msg next)) :
    ∃ u m, s.receiveShared r = .ok (.ready u m next) ∧
      ((t = u ∧ msg = m ∧ ∀ d, m = .response d → s.stranger? d = none) ∨
        ∃ d peer, m = .response d ∧ s.stranger? d = some peer ∧ msg = .ignored ∧
          t = {u with
            closed := false
            peers := s.peers.leave peer d.response.gone
            xdnd := s.xdnd.leave peer}) := by
  simp only [receivePeers,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i progress read
  split at ok
  · rename_i u d rest
    split at ok
    · rename_i none
      cases ok
      exact ⟨_,_,read,.inl ⟨rfl,rfl,by intro e h; cases h; exact none⟩⟩
    · rename_i peer found
      cases ok
      exact ⟨_,_,read,.inr ⟨d,peer,rfl,found,rfl,rfl⟩⟩
  · rename_i other
    cases ok
    exact ⟨_,_,read,.inl ⟨rfl,rfl,by intro d h; subst h; exact (other _ _ _ rfl).elim⟩⟩

/-- An error for one of our own Present requests. No other extension in use has its opcode. -/
def State.unpaced (s : State lim) (d : Sequence.Delivery) : Bool :=
  terminal d.response && s.present.extension?.any (·.opcode == d.entry.opcode)

/-- Its two conditions: an error, and the opcode of the negotiated extension. -/
theorem State.unpaced_ok (s : State lim) (d : Sequence.Delivery) (own : s.unpaced d = true) :
    ∃ err ext, d.response = .error err ∧ s.present.extension? = some ext ∧
      d.entry.opcode = ext.opcode := by
  simp only [unpaced,Bool.and_eq_true,Option.any_eq_true,beq_iff_eq] at own
  obtain ⟨bad,ext,he,eq⟩ := own
  cases hd : d.response with
  | reply x => rw [hd] at bad; simp [terminal] at bad
  | error err => exact ⟨err,ext,rfl,he,eq.symm⟩

/-- Issue a closed watcher batch on the ordinary sequence queue. -/
def State.pollSettings (s : State lim) : Result (Option (State lim × ByteArray)) := do
  if s.closed then return none
  let some watch := s.settings | return none
  let some w ← (watch.coordinate s.peers.watching?).poll s.seq s.caps | return none
  return some ({s with seq := w.seq,settings := some w.state,
                        peers := s.peers.share w.state.shared},w.bytes)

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
  split at ok <;> try contradiction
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
    split at ok <;> try contradiction
    cases ok
    exact Or.inr ⟨_,by assumption,rfl,rfl,rfl⟩
  · split at ok <;> try contradiction
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    cases ok
    refine Or.inl ⟨_,by assumption,rfl,rfl,rfl,?_⟩
    intro err e
    simp [e,terminal]


/-- Accept only the pending conversion of this exact owner generation.
The session must supply its confirmed board or none for a refusal, e.g.
when a timestamp falls outside the ownership interval. -/
def State.answerSelection (s : State lim) (owner : Handle)
    (board : Option (Selection.Board lim)) : Result (State lim) := do
  if s.closed || !s.ids.live owner then throw (.notFound "selection owner")
  let peers ← s.peers.answer s.atoms s.caps owner board
  return {s with peers}

/-- A deadline expires the active offer. Drain any required watch removal
through issueSelection before abandoning the connection's peer queue. -/
def State.cancelSelection (s : State lim) : State lim := {s with peers := s.peers.cancel}

/-- Commit the bytes with this successor. A forced barrier leaves the
planned action pending. No handle or general foreign operation is returned. -/
structure SelectionWrite (lim : Limits) where
  state : State lim
  sent : Sequence.Sent

/-- Only the next phase of the server-authorized exchange is issuable.
None means no work yet or a pending sync. Send a check after the initial
property write and wait for its matching reply before success notification. -/
def State.issueSelection (s : State lim) (tag : Nat := 0) :
    Result (Option (SelectionWrite lim)) := do
  if s.closed then throw (.protocol "X11" "closed connection")
  let some step := s.peers.step? s.seq.next | return none
  if !SelectionPeer.foreign s.info s.ids.grant step.address.peer then
    throw (.protocol "X11" "invalid selection requestor")
  if !(step.action.cleanup || s.ids.live step.address.owner) then
    throw (.notFound "expired selection owner")
  let some sent ← s.seq.issue lim s.caps (step.action.operation step.address) tag | return none
  let peers := if sent.entry.sync then s.peers else step.after
  return some ⟨{s with seq := sent.state,peers},sent⟩

/-- A selection decision changes only the isolated peer queue. -/
theorem State.answerSelection_ids (s t : State lim) (owner : Handle)
    (board : Option (Selection.Board lim)) (ok : s.answerSelection owner board = .ok t) :
    t.ids = s.ids := by
  simp only [answerSelection,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> cases ok
  rfl

/-- Associate the committed bytes with a real pending peer action. The
address retains its decoded request witness, is disjoint from every locally
assignable XID, and names no local resource. Only unwatch survives revocation. -/
theorem State.issueSelection_ok (s : State lim) (tag : Nat) (w : SelectionWrite lim)
    (ok : s.issueSelection tag = .ok (some w)) :
    s.closed = false ∧ w.state.ids = s.ids ∧ w.state.seq = w.sent.state ∧
    ∃ step, s.peers.step? s.seq.next = some step ∧
      s.ids.grant.accepts step.address.peer = false ∧
      (step.action.cleanup = true ∨ s.ids.Live step.address.owner) ∧
      s.seq.issue lim s.caps (step.action.operation step.address) tag = .ok (some w.sent) ∧
      (if w.sent.entry.sync then
        w.state.peers = s.peers ∧ WindowRequest.getInputFocus.encode lim s.caps = .ok w.sent.bytes
       else w.state.peers = step.after ∧
        Resources.encoded lim s.caps (step.action.operation step.address) = .ok w.sent.bytes) := by
  simp only [issueSelection,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try solve | cases ok
  rename_i alive
  split at ok <;> try solve | cases ok
  rename_i step plan
  split at ok <;> try solve | cases ok
  rename_i valid
  split at ok <;> try solve | cases ok
  rename_i allowed
  split at ok <;> try solve | cases ok
  rename_i issued eq
  split at ok <;> try solve | cases ok
  cases ok
  refine ⟨by simpa using alive,rfl,rfl,step,plan,SelectionPeer.disjoint (by simpa using valid),
    by cases h : step.action.cleanup <;> simp [h,Ids.State.live_iff] at allowed ⊢; exact allowed,eq,?_⟩
  dsimp only
  split
  · rename_i sync
    exact ⟨rfl,(Sequence.State.issue_ok eq).2.2.2.2.2.2.2 sync⟩
  · rename_i normal
    exact ⟨rfl,Resources.packet_ok eq (by simpa using normal)⟩


/-- A completed scoped peer write, preserving the local resource table. -/
structure XdndWrite (lim : Limits) where
  state : State lim
  sent : Sequence.Sent

/-- No caller-supplied wire fields or destination. A barrier leaves this
action pending. Retry when Client.receive unlocks the shared queue. -/
def State.issueXdnd (s : State lim) (tag : Nat := 0) : Result (Option (XdndWrite lim)) := do
  if s.closed then throw (.protocol "X11" "closed connection")
  let some step := s.xdnd.step? s.seq.next | return none
  if !SelectionPeer.foreign s.info s.ids.grant step.address.source then
    throw (.protocol "X11" "invalid XDND source")
  if !s.ids.live step.address.window then throw (.notFound "expired XDND target")
  let op := step.action.operation step.address s.choice.screen.root
  let some sent ← s.seq.issue lim s.caps op tag | return none
  let xdnd := if sent.entry.sync then s.xdnd else step.after
  return some ⟨{s with seq := sent.state,xdnd},sent⟩

/-- Abandon a peer on timeout or unmap. No effect on the clipboard. -/
def State.cancelXdnd (s : State lim) : State lim := {s with xdnd := s.xdnd.cancel}

/-- Feed a queued input through the actual XDND receiver. Scope the
presentation by the current live generation and commit any drop once. -/
def State.driveXdnd {μ : Type} (s : State lim) (ctx : Xdnd.Context μ lim)
    (toPoint : Int16 → Int16 → Option Point) (cmd : XdndPeer.Drive := .next) :
    Option (State lim × Option (FileDrop.Drop lim)) := do
  guard (!s.closed && s.ids.live ctx.address.window)
  let update ← s.xdnd.drive ctx toPoint cmd
  return ({s with xdnd := update.state},update.delivery)

/-- A local transition cannot mint or retire a resource. -/
theorem State.driveXdnd_ids {μ : Type} (s t : State lim) (ctx : Xdnd.Context μ lim)
    (toPoint : Int16 → Int16 → Option Point) (cmd : XdndPeer.Drive) (delivery)
    (h : s.driveXdnd ctx toPoint cmd = some (t,delivery)) : t.ids = s.ids := by
  simp only [driveXdnd,bind,Option.bind,pure] at h
  split at h <;> try contradiction
  split at h <;> cases h
  rfl

/-- A session can deliver this drop directly to the current application
owner. The consumed ticket has an accepted Drop witness and passed all
selection, byte budget, deadline and target rechecks. -/
theorem State.driveXdnd_completed {μ : Type} (s t : State lim) (ctx : Xdnd.Context μ lim)
    (toPoint : Int16 → Int16 → Option Point) (cmd : XdndPeer.Drive) (d : FileDrop.Drop lim)
    (h : s.driveXdnd ctx toPoint cmd = some (t,some d)) :
    ∃ before e r, Xdnd.Delivered ctx before e d r ∧ XdndPeer.Origin lim r := by
  simp only [driveXdnd,bind,Option.bind,pure] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i u ready
  simp only [Option.some.injEq,Prod.mk.injEq] at h
  exact s.xdnd.drive_completed ctx toPoint cmd u d ready h.2

/-- Actual writes come only from decoded peer addresses disjoint from our
grant. The target window is still live at submission, even on retry. -/
theorem State.issueXdnd_ok (s : State lim) (tag : Nat) (w : XdndWrite lim)
    (ok : s.issueXdnd tag = .ok (some w)) :
    s.closed = false ∧ w.state.ids = s.ids ∧ w.state.seq = w.sent.state ∧
    ∃ step, s.xdnd.step? s.seq.next = some step ∧
      s.ids.grant.accepts step.address.source = false ∧ s.ids.Live step.address.window ∧
      s.seq.issue lim s.caps (step.action.operation step.address s.choice.screen.root) tag =
        .ok (some w.sent) ∧
      (if w.sent.entry.sync then
        w.state.xdnd = s.xdnd ∧ WindowRequest.getInputFocus.encode lim s.caps = .ok w.sent.bytes
       else w.state.xdnd = step.after ∧
         Resources.encoded lim s.caps (step.action.operation step.address s.choice.screen.root) =
           .ok w.sent.bytes) := by
  simp only [issueXdnd,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try solve | cases ok
  rename_i alive
  split at ok <;> try solve | cases ok
  rename_i step plan
  split at ok <;> try solve | cases ok
  rename_i valid
  split at ok <;> try solve | cases ok
  rename_i allowed
  split at ok <;> try solve | cases ok
  rename_i issued eq
  split at ok <;> try solve | cases ok
  cases ok
  refine ⟨by simpa using alive,rfl,rfl,step,plan,SelectionPeer.disjoint (by simpa using valid),
    by simpa [Ids.State.live_iff] using allowed,eq,?_⟩
  dsimp only
  split
  · rename_i sync
    exact ⟨rfl,(Sequence.State.issue_ok eq).2.2.2.2.2.2.2 sync⟩
  · rename_i normal
    exact ⟨rfl,Resources.packet_ok eq (by simpa using normal)⟩

end LeanGtk.X11.Client
