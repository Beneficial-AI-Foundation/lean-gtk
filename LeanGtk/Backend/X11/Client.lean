import LeanGtk.Backend.X11.XdndPeer
import LeanGtk.Backend.X11.SettingsWatch
import LeanGtk.Backend.X11.PresentExt

/-! # Pure byte-stream X11 client (Plan.md §3.4, §4.10 B-3, B-4, B-5)

Keep one immutable state per connection. Commit a write when its whole packet
enters the transport queue. A synchronization packet substitutes for the
caller request: wait for its response and retry. A receive error terminates
the stream. A matched X11 error is delivered with its tag and closes the
connection because a failed allocation or release invalidates later assumptions.
The exceptions are in separate receivers; `receiveKeyed` is the outermost.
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

/-- Negotiated XKB codes. `version` is there only after a positive answer: a server that has no
XKB, or refuses it, leaves the same state as a client that never asked. -/
structure Keyboard where
  query : Option Nat := none
  extension? : Option Xkb.Extension := none
  version : Option Xkb.Version := none
  /-- Serial of the first `SelectEvents`. -/
  selected : Option Nat := none

/-- XKB is on: the server agreed, and it was asked to report changes of the layout. From then on
the state of every event holds the layout in bits 13 and 14. -/
def Keyboard.ready? (m : Keyboard) : Option Xkb.Extension :=
  if m.version.isSome && m.selected.isSome then m.extension? else none

/-- Ask whether the server has XKB. -/
def queryKeyboard : Sequence.Operation := .graphics (.queryExtension Xkb.name.toUTF8)

/-- An operation of the keyboard negotiation, or the question for the extension. -/
def aboutKeyboard : Sequence.Operation → Bool
  | .graphics (.queryExtension name) => name == Xkb.name.toUTF8
  | .xkb .. | .keySymbols .. => true
  | _ => false

private def Keyboard.issued (m : Keyboard) (serial : Nat) (op : Sequence.Operation) :
    Result Keyboard := do
  if !aboutKeyboard op then return m
  match op with
  | .xkb ext (.useExtension ..) =>
    if m.extension? != some ext || m.version.isSome then
      throw (.invalidArgument "unnegotiated XKB request")
    return m
  | .xkb ext (.selectEvents _) =>
    if m.extension? != some ext || m.version.isNone then
      throw (.invalidArgument "unnegotiated XKB request")
    return {m with selected := m.selected <|> some serial}
  | .keySymbols ext .. =>
    if m.ready? != some ext then throw (.invalidArgument "unnegotiated XKB request")
    return m
  | _ =>
    if m.query.isSome || m.extension?.isSome then throw (.invalidArgument "duplicate XKB query")
    return {m with query := some serial}

private def discoverKeyboard : ReplyData → Result (Option Xkb.Extension)
  | .extension false .. => .ok none
  | .extension true op event _ =>
    let e : Xkb.Extension := ⟨op,event⟩
    if e.valid then .ok (some e) else .error (.protocol "XKB" "invalid extension codes")
  | _ => .error (.protocol "XKB" "expected QueryExtension reply")

private def Keyboard.delivered (m : Keyboard) (big : Big) (monitors : Monitors) (shm : Sharing)
    (present : Presenting) (d : Sequence.Delivery) : Result Keyboard := do
  let m ← match d.response with
    | .reply ⟨_,data@(.extension ..)⟩ =>
      if m.query == some d.state.acknowledged then do
        pure {m with query := none,extension? := ← discoverKeyboard data}
      else pure m
    | .reply ⟨_,.xkb v⟩ =>
      pure (if v.supported && m.extension?.isSome then {m with version := some v} else {})
    | .error _ =>
      -- A refused `UseExtension` is a negative answer. After a refused `SelectEvents` the server
      -- still puts the layout into every state, so XKB stays on.
      pure (if m.version.isNone && m.extension?.any (·.opcode == d.entry.opcode) then {} else m)
    | _ => pure m
  if m.extension?.any (fun ext => big.opcode == some ext.opcode ||
      monitors.extension?.any (·.opcode == ext.opcode) ||
      shm.extension?.any (·.opcode == ext.opcode) ||
      present.extension?.any (·.opcode == ext.opcode)) then
    throw (.protocol "XKB" "conflicting extension opcodes")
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
  xkb : Keyboard := {}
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
  let xkb ← s.xkb.issued out.sent.serial out.op
  let atoms ← s.atoms.issued out.sent.serial out.op
  let state := {s with
    ids := out.ids, seq := out.sent.state, big, monitors, shm, present, xkb, atoms,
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
  /-- With XKB on, the keyboard has another layout. For a change of the whole layout
  it comes in place of `mapping`, for a change of one key beside it. -/
  | keyboard (serial : Nat) (notice : Xkb.Notice)
  | monitor (serial : Nat) (change : RandR.Change)
  | ignored

private def mapping : EventData → Bool
  | .mapping .. => true
  | _ => false

private def State.monitorChange (s : State lim) (event : ServerEvent) (n : Nat) :
    Option RandR.Change := do
  let first ← s.monitors.selected
  guard (0 < first ∧ first ≤ n ∧ s.monitors.version.any RandR.Version.supported)
  RandR.change? (← s.monitors.extension?) s.choice.screen.root event

/-- Filter events by generation before the backend-specific input translation. This is the whole
reading of a connection without XKB, and the reference for `route`. -/
def State.routeCore (s : State lim) (event : ServerEvent) : Message :=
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

/-- Byte 1 of an event that the core decoder does not know, as all events of extensions. -/
def detail? : EventData → Option UInt8
  | .unknown detail _ => some detail
  | _ => none

/-- A change of the layout that XKB reports, after our `SelectEvents`. All events of XKB have one
code, and the kind is in byte 1. Another kind, or an event that a client sent, is no change. -/
def State.notice? (s : State lim) (event : ServerEvent) : Option (Nat × Xkb.Notice) := do
  let n ← eventSerial s.seq event
  guard ((← s.xkb.selected) ≤ n)
  return (n,← Xkb.notice? (← s.xkb.ready?) event.code event.sent (← detail? event.data))

/-- `routeCore`, and the two events of XKB among those that it ignores. -/
def State.route (s : State lim) (event : ServerEvent) : Message :=
  match s.routeCore event with
  | .ignored => match s.notice? event with
    | some (n,notice) => .keyboard n notice
    | none => .ignored
  | msg => msg

/-- The reference has no notices of XKB. -/
theorem State.routeCore_ne_keyboard (s : State lim) (event : ServerEvent) (n : Nat)
    (k : Xkb.Notice) : s.routeCore event ≠ .keyboard n k := by
  unfold routeCore
  repeat' split
  all_goals simp

/-- Every message but a notice of XKB is the one of the reference. -/
theorem State.route_core (s : State lim) (event : ServerEvent) (msg : Message)
    (other : ∀ n k, msg ≠ .keyboard n k) (ok : s.route event = msg) :
    s.routeCore event = msg := by
  unfold route at ok
  split at ok
  · split at ok
    · exact absurd ok.symm (other _ _)
    · rename_i core _ _; exact core.trans ok
  · exact ok

/-- What `notice?` asks for. -/
theorem State.notice_iff (s : State lim) (event : ServerEvent) (n : Nat) (k : Xkb.Notice) :
    s.notice? event = some (n,k) ↔ eventSerial s.seq event = some n ∧
      (∃ first, s.xkb.selected = some first ∧ first ≤ n) ∧
      ∃ ext, s.xkb.ready? = some ext ∧ ext.valid ∧ event.sent = false ∧
        event.code = ext.firstEvent ∧ detail? event.data = some k.kind := by
  unfold notice?
  cases h₁ : eventSerial s.seq event with
  | none => simp
  | some m =>
    cases h₂ : s.xkb.selected with
    | none => simp
    | some first =>
      by_cases le : first ≤ m
      · cases h₃ : s.xkb.ready? with
        | none => simp [guard]
        | some ext =>
          cases h₄ : detail? event.data with
          | none => simp [guard]
          | some kind =>
            simp only [bind,Option.bind,guard,le,↓reduceIte,pure]
            cases found : Xkb.notice? ext event.code event.sent kind with
            | none =>
              simp only [reduceCtorEq,Option.some.injEq,false_iff]
              rintro ⟨rfl,_,e,rfl,a,b,c,rfl⟩
              exact absurd ((Xkb.notice_iff _ _ _ _ k).2 ⟨a,b,c,rfl⟩) (by simp [found])
            | some q =>
              obtain ⟨a,b,c,d⟩ := (Xkb.notice_iff _ _ _ _ q).1 found
              simp only [Option.some.injEq,Prod.mk.injEq]
              constructor
              · rintro ⟨rfl,rfl⟩
                exact ⟨rfl,⟨_,rfl,le⟩,_,rfl,a,b,c,d⟩
              · rintro ⟨rfl,_,e,rfl,_,_,_,same⟩
                refine ⟨rfl,?_⟩
                have := d.symm.trans same
                cases q <;> cases k <;> first | rfl | exact absurd this (by decide)
      · simp only [bind,Option.bind,guard,le,↓reduceIte,failure,reduceCtorEq,Option.some.injEq,
          false_iff]
        rintro ⟨rfl,⟨_,rfl,h⟩,_⟩
        exact le h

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
        let xkb ← s.xkb.delivered big monitors shm present d
        let ids := s.ids.acknowledge d.state.acknowledged
        let state := {s with
          seq := d.state, ids, atoms, big, monitors, shm, present, xkb, closed := terminal d.response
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
    -- The manager watch never issues RandR requests. A stale watch serial
    -- cannot suppress a monitor reply or consume it as a property answer.
    if watch.matchesDelivery d && !(d.entry.reply matches some (.randr _)) then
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

/-- An error for one of our own XKB requests. No other extension in use has its opcode. -/
def State.unkeyed (s : State lim) (d : Sequence.Delivery) : Bool :=
  terminal d.response && s.xkb.extension?.any (·.opcode == d.entry.opcode)

/-- Its conditions: an error, and the opcode of the negotiated extension. -/
theorem State.unkeyed_iff (s : State lim) (d : Sequence.Delivery) :
    s.unkeyed d = true ↔ ∃ err ext, d.response = .error err ∧ s.xkb.extension? = some ext ∧
      d.entry.opcode = ext.opcode := by
  simp only [unkeyed,Bool.and_eq_true,Option.any_eq_true,beq_iff_eq]
  cases d.response with
  | reply x => simp [terminal]
  | error err => simp [terminal,eq_comm]

/-- Also survive a refusal of XKB, for example by an access rule of the server. The keyboard is
then read without it (after `UseExtension`), or changes of the layout are not reported (after
`SelectEvents`). The caller goes on as after a packet that it ignores. -/
def State.receiveKeyed (s : State lim) (r : Reader) : Result (Progress lim) := do
  match ← s.receivePeers r with
  | .ready t (.response d) next =>
    if s.unkeyed d then return .ready {t with closed := false} .ignored next
    return .ready t (.response d) next
  | progress => return progress

/-- `receiveKeyed` is `receivePeers`, except for an error for a request to the negotiated XKB
extension. -/
theorem State.receiveKeyed_ok (s t : State lim) (r next : Reader) (msg : Message)
    (ok : s.receiveKeyed r = .ok (.ready t msg next)) :
    ∃ u m, s.receivePeers r = .ok (.ready u m next) ∧
      ((t = u ∧ msg = m) ∨ ∃ d err ext, m = .response d ∧ d.response = .error err ∧
        s.xkb.extension? = some ext ∧ d.entry.opcode = ext.opcode ∧ msg = .ignored ∧
        t = {u with closed := false}) := by
  simp only [receiveKeyed,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i progress read
  split at ok
  · rename_i u d rest
    split at ok
    · rename_i own
      cases ok
      obtain ⟨err,ext,bad,he,eq⟩ := (s.unkeyed_iff d).1 own
      exact ⟨_,_,read,.inr ⟨d,err,ext,rfl,bad,he,eq,rfl,rfl⟩⟩
    · cases ok; exact ⟨_,_,read,.inl ⟨rfl,rfl⟩⟩
  · cases ok; exact ⟨_,_,read,.inl ⟨rfl,rfl⟩⟩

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
  split at ok <;> try contradiction
  cases ok
  exact ⟨live,by assumption,rfl,rfl,rfl,live⟩

/-- The question that a barrier asks is one or two words long. -/
theorem fence_size {caps : Request.Caps} {b : ByteArray}
    (ok : WindowRequest.getInputFocus.encode lim caps = .ok b) : b.size ≤ 8 ∧ b.size ≤ lim.displayReply := by
  obtain ⟨_,l,_,_,_,_,_,fits,size,_⟩ := WindowRequest.wire _ _ _ _ ok
  have : (WindowRequest.fields .getInputFocus).bodySize = 0 := rfl
  have : l.headerSize ≤ 8 := by cases l <;> simp [Request.Length.headerSize]
  exact ⟨by omega,fits⟩

/-- The packet that hands over a segment has at most four words. -/
theorem State.issue_attach_size {s : State lim} {e : Shm.Extension} {w : Write lim}
    (ok : s.issue (.shm e (.attachFd 0)) = .ok (some w)) (made : w.created.isSome = true) :
    w.bytes.size ≤ 16 := by
  obtain ⟨_,_,encoded,rest⟩ := Resources.issue_ok _ _ _ _ _ _ _ _ (s.issue_ok _ _ _ _ ok).2.1
  have normal : w.out.sent.entry.sync = false := by
    cases sync : w.out.sent.entry.sync with
    | false => rfl
    | true =>
      rw [ite_eq_left sync] at rest
      simp [Write.created,rest.2.1] at made
  obtain ⟨id,op⟩ := Resources.issue_attach (s.issue_ok _ _ _ _ ok).2.1 normal
  rw [op] at encoded
  obtain ⟨_,_,l,_,_,_,_,_,_,size,_⟩ := Shm.Operation.wire encoded
  have : ((Shm.Operation.attachFd id).fields e.opcode).bodySize = 8 := by
    simp [Shm.Operation.fields,Fields.bodySize,Fields.w32,Fields.w16,Fields.w8]
    rfl
  have : l.headerSize ≤ 8 := by cases l <;> simp [Request.Length.headerSize]
  unfold Write.bytes
  omega

/-- The answer that follows the segments is asked for with one or two words. -/
theorem State.issue_fence_size {s : State lim} {w : Write lim}
    (ok : s.issue (.window .getInputFocus) = .ok (some w)) : w.bytes.size ≤ 8 := by
  have issued := (s.issue_ok _ _ _ _ ok).2.1
  obtain ⟨_,_,encoded,rest⟩ := Resources.issue_ok _ _ _ _ _ _ _ _ issued
  have op : w.out.op = .window .getInputFocus := by
    cases sync : w.out.sent.entry.sync with
    | true => rw [ite_eq_left sync] at rest; exact rest.2.2
    | false =>
      obtain ⟨a,op,code⟩ := Resources.issue_window_opcode issued sync
      rw [op]
      cases a <;> first | rfl | (simp [WindowRequest.opcode] at code)
  rw [op] at encoded
  exact (fence_size encoded).1

private theorem fence_issued {seq : Sequence.State} {caps : Request.Caps} {x : Sequence.Sent}
    (ok : seq.issue lim caps (.window .getInputFocus) 0 = .ok (some x)) :
    x.bytes.size ≤ lim.displayReply := by
  cases sync : x.entry.sync with
  | true => exact (fence_size ((Sequence.State.issue_ok ok).2.2.2.2.2.2.2 sync)).2
  | false => exact (fence_size (Resources.packet_ok ok sync)).2

private theorem watch_size {s : SettingsWatch.State lim} {seq : Sequence.State} {caps : Request.Caps}
    {w : SettingsWatch.Write lim} (ok : s.poll seq caps = .ok (some w)) :
    w.bytes.size ≤ lim.displayReply := by
  simp only [SettingsWatch.State.poll,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; done)
    | (cases ok; exact fence_issued (by assumption))
    | (cases ok; exact (Limits.check_eq_ok_iff ..).mp (by assumption))

/-- The settings watch keeps its whole batch within the display limit. -/
theorem State.pollSettings_size {s t : State lim} {b : ByteArray}
    (ok : s.pollSettings = .ok (some (t,b))) : b.size ≤ lim.displayReply := by
  simp only [State.pollSettings,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · cases ok
  split at ok
  case h_2 => cases ok
  split at ok <;> try contradiction
  rename_i poll
  split at ok <;> cases ok
  exact watch_size poll

/-- A routed event has a unique in-window serial, and its window still
belongs to the generation that was alive at that serial. -/
theorem State.route_window (s : State lim) (e ev : ServerEvent) (h : Handle) (n : Nat)
    (ok : s.route e = .window h n ev) :
    e = ev ∧ s.seq.acknowledged ≤ n ∧ n < s.seq.next ∧ e.sequence = some n.toUInt16 ∧
    windowId e.data = some h.id ∧ s.ids.Live h ∧ h.kind = .window ∧ h.birth ≤ n := by
  have ok := s.route_core e _ (by simp) ok
  unfold routeCore at ok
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
    split at ok <;> try contradiction
    cases ok
    refine Or.inl ⟨_,by assumption,rfl,rfl,rfl,?_⟩
    intro err e
    simp [e,terminal]


private theorem decoded_shrinks {s : State lim} {r next : Reader} {t : State lim} {m : Message}
    (read : Read s r (.ready t m next)) : next.bytes = r.bytes ∧ next.remaining < r.remaining := by
  have packet {p : Packet} {u : Reader} (ok : Packet.read lim r = .ok (p,u)) :
      u.bytes = r.bytes ∧ u.remaining < r.remaining :=
    have h := Packet.inspect_ok (Packet.read_ok ok)
    ⟨h.1.bytes,h.2.2.2.2.2.2.2⟩
  rcases read with ⟨d,ok,_⟩ | ⟨e,ok,_⟩
  · unfold Sequence.State.read at ok
    dsimp only at ok
    repeat' split at ok
    all_goals try contradiction
    · cases ok
      have reply := ‹Reply.read lim _ r = .ok _›
      unfold Reply.read at reply
      repeat' split at reply
      all_goals first | contradiction | skip
      dsimp only at reply
      split at reply <;> cases reply
      exact packet (by assumption)
    · cases ok
      have reply := ‹ServerError.read lim r = .ok _›
      unfold ServerError.read at reply
      repeat' split at reply
      all_goals first | contradiction | (cases reply; exact packet (by assumption))
  · unfold ServerEvent.read at ok
    repeat' split at ok
    all_goals first | contradiction | skip
    dsimp only at ok
    split at ok <;> cases ok
    exact packet (by assumption)

/-- Each packet that this connection takes leaves fewer bytes unread, of the same array. -/
theorem State.receiveKeyed_shrinks {s t : State lim} {r next : Reader} {msg : Message}
    (ok : s.receiveKeyed r = .ok (.ready t msg next)) : next.bytes = r.bytes ∧ next.remaining < r.remaining := by
  obtain ⟨_,_,ok,_⟩ := State.receiveKeyed_ok _ _ _ _ _ ok
  obtain ⟨_,_,ok,_⟩ := State.receivePeers_ok _ _ _ _ _ ok
  obtain ⟨_,ok,_⟩ := State.receiveShared_ok _ _ _ _ _ ok
  simp only [receiveSettings,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i progress first
  have k := (State.receive_ok _ _ _ first).2
  repeat' split at ok
  all_goals cases ok
  all_goals exact decoded_shrinks k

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

/-! ## What XKB changes -/

private theorem Keyboard.issued_other {m : Keyboard} {n : Nat} {op : Sequence.Operation}
    (h : aboutKeyboard op = false) : m.issued n op = .ok m := by
  simp [Keyboard.issued,h,pure,Except.pure]

private theorem Keyboard.delivered_off (big : Big) (monitors : Monitors) (shm : Sharing)
    (present : Presenting) (d : Sequence.Delivery) :
    ({} : Keyboard).delivered big monitors shm present d = .ok {} := by
  unfold Keyboard.delivered
  split <;> simp [bind,Except.bind,pure,Except.pure]

private theorem negotiates_of_about {op : Sequence.Operation} (h : aboutKeyboard op = true) :
    Resources.negotiates op = true := by
  unfold aboutKeyboard at h
  split at h <;> first | rfl | cases h

/-- A committed request that is not about XKB leaves its state alone, and is not one after all. -/
private theorem State.issued_about {s : State lim} {op : Sequence.Operation} {auth : List Handle}
    {tag : Nat} {out : Resources.Submitted lim}
    (ok : Resources.issue s.info s.ids s.seq s.caps op auth tag = .ok (some out))
    (h : aboutKeyboard op = false) : aboutKeyboard out.op = false := by
  cases sync : out.sent.entry.sync with
  | true =>
    have valid := (Resources.issue_ok _ _ _ _ _ _ _ _ ok).2.2.2
    rw [ite_eq_left sync] at valid
    rw [valid.2.2]
    rfl
  | false =>
    cases about : aboutKeyboard out.op with
    | false => rfl
    | true =>
      have same := Resources.issue_negotiates _ _ _ _ _ _ _ _ ok sync
        (.inr (negotiates_of_about about))
      rw [same,h] at about
      cases about

/-- A request that is not about XKB is issued in the same way whatever is known about XKB. -/
theorem State.issue_apart (s : State lim) (m : Keyboard) (op : Sequence.Operation)
    (auth : List Handle) (tag : Nat) (w : Option (Write lim)) (h : aboutKeyboard op = false)
    (ok : s.issue op auth tag = .ok w) :
    State.issue {s with xkb := m} op auth tag =
      .ok (w.map fun w => {w with state := {w.state with xkb := m}}) := by
  simp only [issue,bind,Except.bind,pure,Except.pure] at ok ⊢
  split at ok
  · contradiction
  rename_i live
  simp only [live,Bool.false_eq_true,↓reduceIte]
  have caps (c : Bool) : State.caps {s with xkb := m,closed := c} = s.caps := rfl
  rw [caps]
  split at ok <;> try contradiction
  rename_i result issued
  cases result with
  | none => cases ok; rfl
  | some out =>
    have about := s.issued_about issued h
    simp only [Keyboard.issued_other about] at ok ⊢
    repeat' split at ok
    all_goals first | contradiction | skip
    cases ok
    simp only [*]
    rfl

/-- The same message as the reference has. -/
theorem State.route_off (s : State lim) (event : ServerEvent) :
    State.route {s with xkb := {}} event = s.routeCore event := by
  have core : State.routeCore {s with xkb := {}} event = s.routeCore event := rfl
  have none : State.notice? {s with xkb := {}} event = none := by
    unfold notice?
    cases eventSerial s.seq event <;> rfl
  unfold route
  rw [core,none]
  split <;> simp_all

/-- A packet read without XKB: the same state of everything else, and the reference's message. -/
theorem State.receive_apart (s : State lim) (r : Reader) :
    (∀ n, s.receive r = .ok (.need n) → State.receive {s with xkb := {}} r = .ok (.need n)) ∧
    ∀ t msg next, s.receive r = .ok (.ready t msg next) →
      State.receive {s with xkb := {}} r = .ok (.ready {t with xkb := {}}
        (match msg with | .keyboard .. => .ignored | msg => msg) next) := by
  have lost (e : ServerEvent) : State.lost {s with xkb := {}} (s.routeCore e) = s.lost (s.route e) := by
    show s.lost (s.routeCore e) = _
    unfold route
    split
    · rename_i core
      rw [core]
      split <;> rfl
    · rfl
  have msg (e : ServerEvent) :
      (match s.route e with | .keyboard .. => Message.ignored | msg => msg) = s.routeCore e := by
    unfold route
    cases core : s.routeCore e with
    | keyboard n k => exact absurd core (s.routeCore_ne_keyboard _ _ _)
    | ignored => dsimp only; cases s.notice? e <;> rfl
    | _ => rfl
  constructor
  · intro n ok
    simp only [receive,bind,Except.bind,pure,Except.pure] at ok ⊢
    repeat' split at ok
    all_goals first | contradiction | skip
    all_goals cases ok
    rename_i live _ _ inspected
    simp only [live,Bool.false_eq_true,↓reduceIte]
  · intro t m next ok
    simp only [receive,bind,Except.bind,pure,Except.pure] at ok ⊢
    split at ok
    · contradiction
    rename_i live
    rw [ite_eq_right live]
    split at ok <;> try contradiction
    rename_i inspected
    split at ok
    · cases ok
    split at ok
    · rename_i isEvent
      simp only [isEvent,↓reduceIte]
      split at ok <;> try contradiction
      rename_i event rest decoded
      split at ok <;> try contradiction
      rename_i peers seen
      cases ok
      simp only [s.route_off,lost,msg]
    · rename_i isEvent
      simp only [isEvent]
      split at ok <;> try contradiction
      rename_i d rest decoded
      repeat' split at ok
      all_goals first | contradiction | skip
      cases ok
      simp only [Keyboard.delivered_off,Bool.false_eq_true,↓reduceIte]

/-- Without XKB, no packet turns it on. -/
theorem State.receive_off (s t : State lim) (r next : Reader) (msg : Message) (off : s.xkb = {})
    (ok : s.receive r = .ok (.ready t msg next)) : t.xkb = {} ∧ ∀ n k, msg ≠ .keyboard n k := by
  have same : {s with xkb := {}} = s := by rw [← off]
  have apart := (s.receive_apart r).2 _ _ _ ok
  rw [same,ok] at apart
  injection apart with apart
  injection apart with st m
  refine ⟨by rw [st],?_⟩
  rintro n k rfl
  cases m

/-- Without XKB, no request to it can be made. Only a barrier may be sent instead. -/
theorem State.issue_off (s : State lim) (ext : Xkb.Extension) (op : Xkb.Operation)
    (auth : List Handle) (tag : Nat) (w : Write lim) (off : s.xkb = {})
    (ok : s.issue (.xkb ext op) auth tag = .ok (some w)) : w.retry = true := by
  cases sync : w.retry with
  | true => rfl
  | false =>
    have issued := (s.issue_ok _ _ _ _ ok).2.1
    have same := Resources.issue_negotiates _ _ _ _ _ _ _ _ issued sync (.inl rfl)
    simp only [issue,issued,bind,Except.bind,off,same] at ok
    have none : ({} : Keyboard).issued w.out.sent.serial (.xkb ext op) =
        .error (.invalidArgument "unnegotiated XKB request") := by
      cases op <;> rfl
    simp only [none] at ok
    repeat' split at ok
    all_goals contradiction

/-- `XkbGetMap` is sent only while XKB is on, to the extension that the server named. Only a barrier
may be sent instead. -/
theorem State.issue_symbols (s : State lim) (ext : Xkb.Extension) (first last : UInt8)
    (auth : List Handle) (tag : Nat) (w : Write lim)
    (ok : s.issue (.keySymbols ext first last) auth tag = .ok (some w)) :
    w.retry = true ∨ s.xkb.ready? = some ext := by
  cases sync : w.retry with
  | true => exact .inl rfl
  | false =>
    right
    have issued := (s.issue_ok _ _ _ _ ok).2.1
    have same := Resources.issue_negotiates _ _ _ _ _ _ _ _ issued sync (.inl rfl)
    simp only [issue,issued,bind,Except.bind,same] at ok
    repeat' split at ok
    all_goals first | contradiction | skip
    rename_i _ step _ _ _
    simp only [Keyboard.issued,aboutKeyboard,bind,Except.bind,pure,Except.pure] at step
    simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte] at step
    split at step
    · cases step
    · rename_i on
      simpa using on

/-- XKB becomes ready by a `SelectEvents` that is sent after the positive answer, and only so. -/
theorem State.issue_ready (s : State lim) (op : Sequence.Operation) (auth : List Handle)
    (tag : Nat) (w : Write lim) (ok : s.issue op auth tag = .ok (some w))
    (before : s.xkb.ready? = none) (ext : Xkb.Extension)
    (after : w.state.xkb.ready? = some ext) :
    ∃ v selection, s.xkb.version = some v ∧ s.xkb.extension? = some ext ∧
      w.out.op = .xkb ext (.selectEvents selection) := by
  have step : s.xkb.issued w.out.sent.serial w.out.op = .ok w.state.xkb := by
    simp only [issue,bind,Except.bind,pure,Except.pure] at ok
    repeat' split at ok
    all_goals first | contradiction | skip
    all_goals cases ok
    assumption
  revert step after
  generalize w.out.op = actual
  generalize w.state.xkb = m
  intro after step
  simp only [Keyboard.issued,bind,Except.bind,pure,Except.pure] at step
  split at step
  · cases step; rw [before] at after; cases after
  split at step
  · split at step <;> cases step
    rw [before] at after; cases after
  · rename_i selection _
    split at step
    · cases step
    rename_i allowed
    cases step
    simp only [Bool.or_eq_true,bne_iff_ne,ne_eq,not_or,Decidable.not_not,Option.isNone_iff_eq_none]
      at allowed
    obtain ⟨he,hv⟩ := allowed
    obtain ⟨v,hv⟩ := Option.ne_none_iff_exists'.mp hv
    simp only [Keyboard.ready?] at after
    split at after
    · rw [he] at after
      cases after
      exact ⟨v,selection,hv,he,rfl⟩
    · cases after
  · split at step <;> cases step
    rw [before] at after; cases after
  · split at step
    · cases step
    cases step
    have : s.xkb.ready? = some ext := after
    rw [before] at this; cases this

/-- Each negative answer leaves the state of a client that never asked. -/
theorem State.receive_refused (s t : State lim) (r next : Reader) (d : Sequence.Delivery)
    (ok : s.receive r = .ok (.ready t (.response d) next))
    (version : s.xkb.version = none) (selected : s.xkb.selected = none)
    (no : (s.xkb.extension? = none ∧ s.xkb.query = some d.state.acknowledged ∧
        ∃ n op event error, d.response = .reply ⟨n,.extension false op event error⟩) ∨
      (∃ n v, d.response = .reply ⟨n,.xkb v⟩ ∧ v.supported = false) ∨
      ∃ err ext, d.response = .error err ∧ s.xkb.extension? = some ext ∧
        d.entry.opcode = ext.opcode) : t.xkb = {} := by
  have step : ∃ big monitors shm present,
      s.xkb.delivered big monitors shm present d = .ok t.xkb := by
    simp only [receive,bind,Except.bind,pure,Except.pure] at ok
    split at ok
    · contradiction
    split at ok <;> try contradiction
    split at ok
    · cases ok
    split at ok
    · split at ok <;> try contradiction
      split at ok <;> try contradiction
      rename_i event rest _ _ _ _ _
      exfalso
      injection ok with ok
      injection ok with _ bad _
      unfold route at bad
      split at bad
      · split at bad <;> cases bad
      · revert bad
        unfold routeCore
        repeat' split
        all_goals simp
    · repeat' split at ok
      all_goals first | contradiction | skip
      cases ok
      exact ⟨_,_,_,_,by assumption⟩
  obtain ⟨big,monitors,shm,present,step⟩ := step
  generalize t.xkb = m at step
  cases hk : s.xkb with
  | mk query extension? version' selected' =>
    simp only [hk] at version selected no step
    subst version selected
    simp only [Keyboard.delivered,bind,Except.bind,pure,Except.pure] at step
    rcases no with ⟨rfl,rfl,n,op,event,error,eq⟩ | ⟨n,v,eq,bad⟩ | ⟨err,ext,eq,rfl,same⟩
    · simp [eq,discoverKeyboard] at step
      exact step.symm
    · simp [eq,bad] at step
      exact step.symm
    · simp [eq,same] at step
      exact step.symm

/-- Only the first query for RANDR can enter the connection. A
synchronization in place of the query leaves discovery pending at the caller. -/
theorem State.issue_randr_discovery (s : State lim) (auth : List Handle) (tag : Nat)
    (w : Write lim) (ok : s.issue (.graphics RandR.query) auth tag = .ok (some w))
    (normal : w.retry = false) :
    s.monitors.query = none ∧ s.monitors.extension? = none ∧
    w.state.monitors = {s.monitors with query := some s.seq.next} ∧ w.out.sent.serial = s.seq.next ∧
    w.out.op = .graphics RandR.query := by
  obtain ⟨live,issued,_⟩ := s.issue_ok _ _ _ _ ok
  have same := Resources.issue_negotiates _ _ _ _ _ _ _ _ issued normal (.inl rfl)
  have serial := (Resources.issue_ok _ _ _ _ _ _ _ _ issued).2.1
  have commit : s.monitors.issued s.choice.screen.root w.out.sent.serial (.graphics RandR.query) =
      .ok w.state.monitors := by
    rw [← same]
    simp only [issue,live,Bool.false_eq_true,↓reduceIte,bind,Except.bind,pure,Except.pure] at ok
    repeat' split at ok <;> try contradiction
    all_goals cases ok <;> assumption
  simp only [Monitors.issued,RandR.query,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,
    bind,Except.bind,pure,Except.pure] at commit
  split at commit <;> try contradiction
  rename_i fresh
  simp at fresh
  exact ⟨fresh.1,fresh.2,by rw [← Except.ok.inj commit,serial],serial,same⟩

/-- The query field records the exact submitted serial, with no previous endpoint. -/
theorem State.issue_randr_query (s : State lim) (auth : List Handle) (tag : Nat)
    (w : Write lim) (ok : s.issue (.graphics RandR.query) auth tag = .ok (some w))
    (normal : w.retry = false) :
    s.monitors.query = none ∧ s.monitors.extension? = none ∧
    w.state.monitors.query = some s.seq.next ∧ w.out.sent.serial = s.seq.next ∧
    w.out.op = .graphics RandR.query := by
  obtain ⟨q,e,m,n,op⟩ := s.issue_randr_discovery auth tag w ok normal
  exact ⟨q,e,by rw [m],n,op⟩

/-- A non-barrier RandR operation has the negotiated endpoint, version
and fixed wire fields. SelectInput records its own absolute serial. -/
def Negotiated (s : State lim) (ext : RandR.Extension) (root : UInt32)
    (v : Option RandR.Version) (op : RandR.Operation) (w : Write lim) : Prop :=
  s.monitors.extension? = some ext ∧ ext.valid = true ∧ root = s.choice.screen.root ∧
  root ≠ 0 ∧ s.monitors.version = v ∧
  (op = .queryVersion → v = none) ∧ (op ≠ .queryVersion → v.any RandR.Version.supported) ∧
  w.out.sent.serial = s.seq.next ∧ w.out.sent.entry.reply = op.expected.map ReplyKind.randr ∧
  w.state.seq.pending = s.seq.pending ++ [w.out.sent.entry] ∧
  RandR.decodeOperation lim s.caps ext w.bytes = .ok (op.target root,op) ∧
  w.state.monitors = match op with
    | .selectInput on => {s.monitors with selected := if on then some s.seq.next else none}
    | _ => s.monitors

/-- A successful issue sends either the barrier or this connection's actual
RandR request, including the selected screen root and active-monitor flag. -/
theorem State.issue_randr (s : State lim) (ext : RandR.Extension) (root : UInt32)
    (v : Option RandR.Version) (op : RandR.Operation) (auth : List Handle) (tag : Nat)
    (w : Write lim) (ok : s.issue (.randr ext root v op) auth tag = .ok (some w))
    (normal : w.retry = false) : Negotiated s ext root v op w := by
  obtain ⟨live,issued,queue,_⟩ := s.issue_ok _ _ _ _ ok
  have same := Resources.issue_randr issued normal
  obtain ⟨sent,serial,encoded,_⟩ := Resources.issue_ok _ _ _ _ _ _ _ _ issued
  rw [same] at sent encoded
  obtain ⟨valid,nonzero,supported,_,decoded⟩ := RandR.encode_wire encoded
  obtain ⟨_,items,_,_,_,_,entry,_⟩ := Sequence.State.issue_ok sent
  split at entry
  · rw [Write.retry,entry] at normal; cases normal
  have commit : s.monitors.issued s.choice.screen.root w.out.sent.serial (.randr ext root v op) =
      .ok w.state.monitors := by
    rw [← same]
    simp only [issue,live,Bool.false_eq_true,↓reduceIte,bind,Except.bind,pure,Except.pure] at ok
    repeat' split at ok <;> try contradiction
    all_goals cases ok <;> assumption
  simp only [Monitors.issued,bind,Except.bind,pure,Except.pure] at commit
  split at commit <;> try contradiction
  rename_i checked
  simp at checked
  refine ⟨checked.1.2,valid,checked.1.1,nonzero,checked.2,?_,supported,serial,
    by rw [entry]; rfl,by rw [queue,items],decoded,?_⟩
  · rintro rfl
    simp only at commit
    split at commit <;> try contradiction
    simpa using (by assumption : ¬ v.isSome = true)
  · rw [← serial]
    cases op <;> simp only at commit
    case queryVersion =>
      split at commit <;> try contradiction
      exact (Except.ok.inj commit).symm
    all_goals exact (Except.ok.inj commit).symm

private theorem State.received_monitors {s t : State lim} {r next : Reader} {d : Sequence.Delivery}
    (ok : s.receive r = .ok (.ready t (.response d) next)) :
    s.seq.read lim r = .ok (d,next) ∧ t.closed = terminal d.response ∧
    t.settings = s.settings ∧ t.seq = d.state ∧ t.choice = s.choice ∧
    s.monitors.delivered t.big d = .ok t.monitors := by
  simp only [receive,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok
  · cases ok
  split at ok
  · split at ok <;> try contradiction
    split at ok <;> try contradiction
    injection ok with ok
    injection ok with _ bad _
    have impossible := s.route_core _ _ (by simp) bad
    unfold routeCore at impossible
    revert impossible
    repeat' split
    all_goals simp
  · repeat' split at ok <;> try contradiction
    cases ok
    exact ⟨by assumption,rfl,rfl,rfl,rfl,by assumption⟩

/-- The extension answer affects discovery only at the connection's full
pending query serial. Present codes must pass the RandR extension check. -/
theorem State.randr_discovery {s t : State lim} {r next : Reader} {d : Sequence.Delivery}
    {seq : UInt16} {present : Bool} {major first err : UInt8}
    (ok : s.receive r = .ok (.ready t (.response d) next))
    (value : d.response = .reply ⟨seq,.extension present major first err⟩) :
    (s.monitors.query = some d.state.acknowledged →
      t.monitors.query = none ∧
      t.monitors.extension? = (if present then some ⟨major,first⟩ else none) ∧
      (present → RandR.Extension.valid ⟨major,first⟩ = true)) ∧
    (s.monitors.query ≠ some d.state.acknowledged → t.monitors = s.monitors) := by
  obtain ⟨_,_,_,_,_,h⟩ := received_monitors ok
  simp only [Monitors.delivered,value,bind,Except.bind,pure,Except.pure] at h
  by_cases query : s.monitors.query = some d.state.acknowledged
  · simp only [query,beq_self_eq_true,↓reduceIte] at h
    cases present
    · simp only [RandR.discover] at h
      split at h <;> try contradiction
      simp [← Except.ok.inj h,query]
    · cases valid : RandR.Extension.valid ⟨major,first⟩ <;>
        simp only [RandR.discover,valid,Bool.false_eq_true,↓reduceIte] at h
      · contradiction
      split at h <;> try contradiction
      simp [← Except.ok.inj h,query]
  · simp only [beq_iff_eq,query,↓reduceIte] at h
    split at h <;> try contradiction
    exact ⟨fun yes => absurd yes query,fun _ => (Except.ok.inj h).symm⟩

/-- On the initial discovery path the extension answer leaves no stale
version or selection serial, even when the extension is absent. -/
theorem State.discovery_metadata {s t : State lim} {r next : Reader} {d : Sequence.Delivery}
    {seq : UInt16} {present : Bool} {major first err : UInt8}
    (ok : s.receive r = .ok (.ready t (.response d) next))
    (value : d.response = .reply ⟨seq,.extension present major first err⟩)
    (source : s.monitors = {query := some d.state.acknowledged}) :
    t.monitors = {extension? := if present then some ⟨major,first⟩ else none} ∧
      (present → RandR.Extension.valid ⟨major,first⟩ = true) := by
  have valid := ((randr_discovery ok value).1 (by rw [source])).2.2
  refine ⟨?_,valid⟩
  obtain ⟨_,_,_,_,_,h⟩ := received_monitors ok
  cases present
  · simp only [Monitors.delivered,value,source,beq_self_eq_true,↓reduceIte,RandR.discover,
      bind,Except.bind,pure,Except.pure] at h
    split at h <;> try contradiction
    exact (Except.ok.inj h).symm
  · simp only [Monitors.delivered,value,source,beq_self_eq_true,↓reduceIte,RandR.discover,
      valid rfl,bind,Except.bind,pure,Except.pure] at h
    split at h <;> try contradiction
    exact (Except.ok.inj h).symm

/-- QueryVersion commits the returned version after sequence decoding. -/
theorem State.randr_version {s t : State lim} {r next : Reader} {d : Sequence.Delivery}
    {seq : UInt16} {v : RandR.Version}
    (ok : s.receive r = .ok (.ready t (.response d) next))
    (value : d.response = .reply ⟨seq,.randr (.version v)⟩) :
    s.seq.read lim r = .ok (d,next) ∧ t.monitors = {s.monitors with version := some v} := by
  obtain ⟨read,_,_,_,_,h⟩ := received_monitors ok
  simp only [Monitors.delivered,value,bind,Except.bind,pure,Except.pure] at h
  split at h <;> try contradiction
  exact ⟨read,(Except.ok.inj h).symm⟩

/-- A successful RandR reply survives every client wrapper with its serial,
negotiation result and payload intact, even if a settings serial coincides. -/
theorem State.keyed_randr {s t : State lim} {r next : Reader} {d : Sequence.Delivery}
    {kind : RandR.Expected} {x : Reply}
    (ok : s.receive r = .ok (.ready t (.response d) next))
    (entry : d.entry.reply = some (.randr kind)) (reply : d.response = .reply x) :
    ∃ u, s.receiveKeyed r = .ok (.ready u (.response d) next) ∧
      u.closed = false ∧ u.monitors = t.monitors := by
  have live := (received_monitors ok).2.1
  simp only [reply,terminal] at live
  cases watch : t.settings <;>
    simp only [receiveKeyed,receivePeers,receiveShared,receiveSettings,ok,watch,entry,
      Bool.not_true,Bool.and_false,Bool.false_eq_true,↓reduceIte,bind,Except.bind,pure,Except.pure,
      refused,live,stranger?,unkeyed,reply,terminal,Bool.false_and] <;>
    exact ⟨_,rfl,rfl,rfl⟩

/-- Evidence recovered from a routed monitor message. The absolute serial
is in the current acknowledgement interval and covers the subscription.
The packet carries the low 16 bits, without the synthetic event flag. -/
def MonitorEvent (s : State lim) (r next : Reader) (n : Nat) (kind : RandR.Change) : Prop :=
  s.seq.acknowledged ≤ n ∧ n < s.seq.next ∧
  ∃ first ext e, s.monitors.selected = some first ∧ 0 < first ∧ first ≤ n ∧
    s.monitors.version.any RandR.Version.supported = true ∧ s.monitors.extension? = some ext ∧
    ServerEvent.read lim r = .ok (e,next) ∧ e.sequence = some n.toUInt16 ∧
    RandR.Notification ext s.choice.screen.root e kind ∧
    r.Step 32 next ∧ ∃ p a b bytes, Packet.read lim r = .ok (p,next) ∧
      p.kind = .event e.code false ∧ p.sequence = n.toUInt16 ∧ e.data = .unknown p.detail bytes ∧
      p.window.skip 4 = .ok ((),a) ∧ a.bytesN 28 = .ok (bytes,b) ∧ b.pos = b.stop

private theorem State.monitor_event {s : State lim} {e : ServerEvent} {n : Nat}
    {r next : Reader} {k : RandR.Change} (read : ServerEvent.read lim r = .ok (e,next))
    (ok : s.route e = .monitor n k) : MonitorEvent s r next n k := by
  have ok := s.route_core e _ (by simp) ok
  unfold routeCore at ok
  split at ok <;> try contradiction
  rename_i i serial
  split at ok
  · split at ok <;> contradiction
  split at ok
  · rename_i change hit
    cases ok
    simp only [eventSerial] at serial
    split at serial <;> try contradiction
    rename_i w wire
    split at serial <;> try contradiction
    rename_i cond
    cases serial
    simp only [monitorChange,guard,bind,Option.bind,pure,failure] at hit
    split at hit <;> try contradiction
    rename_i first selected
    dsimp only at hit
    split at hit <;> try contradiction
    rename_i guarded
    split at guarded <;> try contradiction
    rename_i valid
    split at hit <;> try contradiction
    rename_i ext found
    have notice := RandR.change_checked hit
    obtain ⟨detail,data,shape,_⟩ := notice.2.2.2.2
    obtain ⟨step,p,a,b,packet,tag,seq,d,skip,chunk,stop⟩ :=
      ServerEvent.read_extension read notice.high shape
    refine ⟨Nat.le_add_right _ _,cond.1,first,ext,e,selected,valid.1,valid.2.1,valid.2.2,found,
      read,by rw [wire,cond.2],notice,step,p,a,b,data,packet,?_,?_,by rw [d,shape],skip,chunk,stop⟩
    · rw [tag,notice.2.2.1]
    · rw [cond.2]
      exact Option.some.inj (seq.symm.trans wire)
  · repeat' split at ok <;> try contradiction

private theorem State.raw_monitor {s t : State lim} {n : Nat} {k : RandR.Change}
    {r next : Reader} (raw : s.receive r = .ok (.ready t (.monitor n k) next)) :
    MonitorEvent s r next n k ∧ t.closed = false := by
  simp only [receive,bind,Except.bind,pure,Except.pure] at raw
  split at raw <;> try contradiction
  split at raw <;> try contradiction
  split at raw
  · cases raw
  split at raw
  · split at raw <;> try contradiction
    split at raw <;> try contradiction
    injection raw with ok
    injection ok with state route cursor
    subst t next
    exact ⟨monitor_event (by assumption) route,by simp [route,lost]⟩
  · repeat' split at raw <;> try contradiction
    all_goals cases raw

/-- Settings watches and recoverable protocol errors cannot manufacture
a RandR event or close the connection on one. -/
theorem State.keyed_monitor {s t : State lim} {n : Nat} {k : RandR.Change}
    {r next : Reader} (ok : s.receiveKeyed r = .ok (.ready t (.monitor n k) next)) :
    MonitorEvent s r next n k ∧ t.closed = false := by
  obtain ⟨_,_,peer,h⟩ := s.receiveKeyed_ok _ _ _ _ ok
  rcases h with ⟨rfl,rfl⟩ | ⟨_,_,_,_,_,_,_,bad,_⟩
  · obtain ⟨_,_,shared,h⟩ := s.receivePeers_ok _ _ _ _ peer
    rcases h with ⟨rfl,rfl,_⟩ | ⟨_,_,_,_,bad,_⟩
    · obtain ⟨u,settings,_,h⟩ := s.receiveShared_ok _ _ _ _ shared
      rcases h with eq | ⟨_,_,_,_,bad,_⟩
      · rw [eq]
        simp only [receiveSettings,bind,Except.bind,pure,Except.pure] at settings
        split at settings <;> try contradiction
        split at settings <;> try contradiction
        case h_2 => cases settings; exact raw_monitor (by assumption)
        rename_i state msg rest raw
        split at settings
        · split at settings
          · repeat' split at settings <;> try contradiction
            all_goals cases settings
          · cases settings
            exact raw_monitor (t := state) raw
        · cases settings
          exact raw_monitor raw
      · contradiction
    · contradiction
  · contradiction

/-! ## Correlation across monitor discovery

A proof trace records only successful negotiation writes and answers.
Barriers, unrelated replies and monitor refreshes do not add discovery
records. Each write names the whole operation because QueryExtension
loses its extension name in the pending FIFO. -/

/-- Discovery evidence in chronological order, using absolute serials. -/
inductive DiscoveryRecord where
  | sent (serial : Nat) (op : Sequence.Operation)
  | answered (serial : Nat) (op : Sequence.Operation) (data : ReplyData)

/-- The concrete submission or matched answer behind a discovery record.
This is local evidence. Ordering and agreement with the current metadata
are separate session obligations. -/
def DiscoveryRecord.Realized (lim : Limits) (root : UInt32) : DiscoveryRecord → Prop
  | .sent n op =>
    ∃ (s : State lim), ∃ w, s.choice.screen.root = root ∧
      s.issue op [] 0 = .ok (some w) ∧ w.retry = false ∧ w.out.op = op ∧
      w.out.sent.serial = n ∧ w.out.sent.entry = op.pending 0
  | .answered n op data =>
    ∃ (s t : State lim), ∃ r next d, s.choice.screen.root = root ∧
      s.receiveKeyed r = .ok (.ready t (.response d) next) ∧
      d.state.acknowledged = n ∧ d.entry = op.pending 0 ∧
      Sequence.Matched s.seq n.toUInt16 d.entry d.state ∧
      d.response = .reply ⟨n.toUInt16,data⟩

/-- A pending entry with its absolute position, including earlier void
requests. The bounds and the index refer to the very same FIFO. -/
def Outstanding (q : Sequence.State) (n : Nat) (p : Sequence.Pending) : Prop :=
  q.acknowledged < n ∧ n < q.next ∧
    q.pending[n - (q.acknowledged + 1)]? = some p

/-- Setup cannot preload a query, subscription, version or request. -/
theorem start_fresh {info : Setup.Info} {screen : Nat} {s : State lim}
    (ok : start lim info screen = .ok s) :
    s.monitors = {} ∧ s.seq = {} ∧ s.closed = false := by
  simp only [start,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  cases ok
  exact ⟨rfl,rfl,rfl⟩

/-- A complete stream setup uses the same successful client initializer. -/
theorem connect_start {screen : Nat} {s : State lim} {r next : Reader}
    (ok : connect lim r screen = .ok (s,next)) :
    ∃ info, Setup.read lim r = .ok (.success info,next) ∧ start lim info screen = .ok s := by
  simp only [connect,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  cases ok
  rename_i v read _ info success _ _
  exact ⟨info,by rw [read,← success],by assumption⟩

/-- An append preserves every earlier absolute position. Its sole new
position holds the entry of this write. -/
theorem outstanding_push {q t : Sequence.State} {entry p : Sequence.Pending}
    {n : Nat} (step : Sequence.Push q t entry) :
    Outstanding t n p ↔ Outstanding q n p ∨ (n = q.next ∧ p = entry) := by
  have len : q.pending.length = q.count := by simp [Sequence.State.pending,q.size]
  have position : q.next - (q.acknowledged + 1) = q.pending.length := by
    unfold Sequence.State.next
    omega
  unfold Outstanding
  rw [step.next,step.acknowledged,step.pending]
  by_cases before : q.acknowledged < n
  case neg =>
    have ne : n ≠ q.next := by unfold Sequence.State.next; omega
    simp [before,ne]
  by_cases old : n < q.next
  · have lt : n - (q.acknowledged + 1) < q.pending.length := by
      unfold Sequence.State.next at old
      omega
    rw [List.getElem?_append_left lt]
    simp [old,Nat.lt_succ_of_lt old,Nat.ne_of_lt old]
  by_cases last : n = q.next
  · subst n
    rw [position,List.getElem?_append_right (by omega)]
    simp [Sequence.State.next,eq_comm]
    omega
  have outside : ¬n < q.next + 1 := by omega
  simp [old,last,outside]

/-- Operations that can alter RandR metadata or expect a monitor reply. -/
def monitorOp : Sequence.Operation → Bool
  | .graphics op => decide (op = RandR.query)
  | .randr .. => true
  | _ => false

private def typed : Option ReplyKind → Bool
  | some (.randr _) => true
  | _ => false

private theorem core_window (op : WindowRequest) : typed op.reply = false := by
  cases op <;> rfl

private theorem core_graphics (op : GraphicsRequest) : typed op.reply = false := by
  cases op <;> rfl

private theorem other_reply {tag : Nat} {op : Sequence.Operation} (off : monitorOp op = false)
    (k : RandR.Expected) : (op.pending tag).reply ≠ some (.randr k) := by
  revert off
  cases op
  case randr => simp [monitorOp]
  all_goals intro off; clear off
  case window x =>
    intro h
    have no := core_window x
    change x.reply = _ at h
    rw [h] at no
    contradiction
  case graphics x =>
    intro h
    have no := core_graphics x
    change x.reply = _ at h
    rw [h] at no
    contradiction
  case xkb _ x =>
    change x.reply ≠ _
    cases x <;> simp [Xkb.Operation.reply]
  case keySymbols => simp [Sequence.Operation.pending]
  all_goals
    simp only [Sequence.Operation.pending]
    split <;> simp

private theorem unrelated_metadata {m u : Monitors} {root : UInt32} {n : Nat}
    {op : Sequence.Operation} (off : monitorOp op = false)
    (ok : m.issued root n op = .ok u) : u = m := by
  unfold Monitors.issued at ok
  split at ok
  · rename_i name
    have ne : name ≠ "RANDR".toUTF8 := by
      intro h
      subst name
      simp [monitorOp,RandR.query] at off
    split at ok
    · exact (Except.ok.inj ok).symm
    · rename_i same
      exact False.elim (same (bne_iff_ne.mpr ne))
  · contradiction
  · exact (Except.ok.inj ok).symm

/-- The submitted packet advances a live connection by one. A barrier
and an unrelated operation both preserve the monitor handshake. -/
structure MonitorWrite (s : State lim) (op : Sequence.Operation) (w : Write lim)
    (tag : Nat := 0) : Prop where
  root : w.state.choice.screen.root = s.choice.screen.root
  live : w.state.closed = false
  serial : w.out.sent.serial = s.seq.next
  push : Sequence.Push s.seq w.state.seq w.out.sent.entry
  barrier : w.retry = true → w.out.sent.entry = Sequence.barrier
  normal : w.retry = false → w.out.sent.entry = w.out.op.pending tag
  unchanged : w.retry = true ∨ monitorOp op = false →
    w.state.monitors = s.monitors ∧ ∀ k, w.out.sent.entry.reply ≠ some (.randr k)

/-- The resource guard cannot turn unrelated requests into a discovery
query or a typed RandR packet by filling in an ID. -/
theorem State.monitor_write_tagged {s : State lim} {op : Sequence.Operation} {auth : List Handle}
    {tag} {w : Write lim} (ok : s.issue op auth tag = .ok (some w)) : MonitorWrite s op w tag := by
  obtain ⟨_,sent,seq,_,_,live⟩ := s.issue_ok _ _ _ _ ok
  obtain ⟨issue,serial,_,check⟩ := Resources.issue_ok _ _ _ _ _ _ _ _ sent
  obtain ⟨push,barrier,normal⟩ := Sequence.State.issue_push issue
  have state : w.state.choice = s.choice ∧
      s.monitors.issued s.choice.screen.root w.out.sent.serial w.out.op = .ok w.state.monitors := by
    simp only [State.issue,bind,Except.bind,pure,Except.pure] at ok
    repeat' split at ok <;> try contradiction
    all_goals cases ok
    exact ⟨rfl,by assumption⟩
  refine ⟨by rw [state.1],live,serial,seq.symm ▸ push,barrier,normal,?_⟩
  intro other
  cases retry : w.out.sent.entry.sync
  · have off : monitorOp op = false := other.resolve_left (by simp [Write.retry,retry])
    have quiet : monitorOp w.out.op = false := by
      unfold monitorOp
      split
      · rename_i x eq
        simp only [decide_eq_false_iff_not]
        rintro rfl
        have same := Resources.issue_negotiates _ _ _ _ _ _ _ _ sent retry
          (.inr (by rw [eq]; rfl))
        rw [← same,eq] at off
        simp [monitorOp] at off
      · rename_i e root v request eq
        rw [Resources.issue_randr_source sent retry eq] at off
        contradiction
      · rfl
    exact ⟨unrelated_metadata quiet state.2,by rw [normal retry]; exact other_reply quiet⟩
  · rw [ite_eq_left retry] at check
    have quiet : monitorOp w.out.op = false := by rw [check.2.2]; rfl
    exact ⟨unrelated_metadata quiet state.2,by rw [barrier retry]; intro k; simp [Sequence.barrier]⟩

/-- The ordinary job queue uses zero as its request tag. -/
theorem State.monitor_write {s : State lim} {op : Sequence.Operation} {auth : List Handle}
    {w : Write lim} (ok : s.issue op auth 0 = .ok (some w)) : MonitorWrite s op w :=
  State.monitor_write_tagged ok

/-- No settings request has been submitted during display discovery. -/
def State.WatchIdle (s : State lim) : Prop :=
  ∀ w, s.settings = some w → w.Unissued

/-- A startup watch cannot intercept an ordinary discovery reply. -/
theorem State.WatchIdle.unmatched {s : State lim} (idle : s.WatchIdle)
    (d : Sequence.Delivery) : s.settings.any (·.matchesDelivery d) = false := by
  cases h : s.settings
  · rfl
  · exact (idle _ h).unmatched d

/-- A fresh client has no settings transaction. -/
theorem start_idle {info : Setup.Info} {screen : Nat} {s : State lim}
    (ok : start lim info screen = .ok s) : s.WatchIdle := by
  simp only [start,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  cases ok
  intro w h
  contradiction

/-- The ordinary client writer cannot submit watch work. Its normal
request retains the requested reply kind even when filling IDs. -/
theorem State.issue_startup {s : State lim} {op : Sequence.Operation} {auth : List Handle}
    {w : Write lim} (ok : s.issue op auth 0 = .ok (some w)) :
    w.state.settings = s.settings ∧
      (w.retry = false → w.out.sent.entry.reply = (op.pending 0).reply) := by
  refine ⟨?_,Resources.issue_reply (s.issue_ok _ _ _ _ ok).2.1⟩
  simp only [issue,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok
  rfl

private theorem State.keyed_delivery {s t : State lim} {r next : Reader} {d : Sequence.Delivery}
    (keyed : s.receiveKeyed r = .ok (.ready t (.response d) next)) :
    s.seq.read lim r = .ok (d,next) ∧ (∀ x, d.response = .reply x → t.closed = false) ∧
    t.settings = s.settings ∧ t.seq = d.state ∧ t.choice = s.choice ∧
    ∃ raw, s.receive r = .ok (.ready raw (.response d) next) ∧
      t.monitors = raw.monitors ∧ t.big = raw.big := by
  obtain ⟨_,_,peer,h⟩ := s.receiveKeyed_ok _ _ _ _ keyed
  rcases h with ⟨rfl,rfl⟩ | ⟨_,_,_,_,_,_,_,bad,_⟩
  case inr => contradiction
  obtain ⟨_,_,shared,h⟩ := s.receivePeers_ok _ _ _ _ peer
  rcases h with ⟨rfl,rfl,_⟩ | ⟨_,_,_,_,bad,_⟩
  case inr => contradiction
  obtain ⟨u,settings,same,h⟩ := s.receiveShared_ok _ _ _ _ shared
  have pass : ∀ x, d.response = .reply x → t.closed = u.closed := by
    intro x reply
    rcases h with live | ⟨_,_,_,_,bad,err,_⟩
    · exact live
    cases bad; rw [reply] at err; contradiction
  rw [same]
  simp only [receiveSettings,bind,Except.bind,pure,Except.pure] at settings
  split at settings <;> try contradiction
  split at settings
  case h_2 =>
    rename_i no
    cases settings
    exact (no _ _ _ rfl).elim
  rename_i state msg rest raw
  repeat' split at settings <;> try contradiction
  all_goals cases settings
  all_goals
    obtain ⟨read,closed,watch,seq,choice,_⟩ := received_monitors raw
    refine ⟨read,?_,watch,seq,choice,_,raw,rfl,rfl⟩
    intro x reply
    exact (pass x reply).trans (by simpa only [reply,terminal] using closed)

/-- A visible response, including a recovered SHM refusal, has exactly the
delivery and reader suffix of the original FIFO read. -/
theorem State.keyed_read {s t : State lim} {r next : Reader} {d : Sequence.Delivery}
    (keyed : s.receiveKeyed r = .ok (.ready t (.response d) next)) :
    s.seq.read lim r = .ok (d,next) :=
  (State.keyed_delivery keyed).1

/-- A normal reply cannot originate in a settings recovery or be altered
by peer, shared-memory or keyboard recovery. Recover the same packet,
negotiation result and connection metadata from the actual client read. -/
theorem State.keyed_reply {s t : State lim} {r next : Reader} {d : Sequence.Delivery}
    {x : Reply} (keyed : s.receiveKeyed r = .ok (.ready t (.response d) next))
    (reply : d.response = .reply x) :
    s.seq.read lim r = .ok (d,next) ∧ t.closed = false ∧ t.settings = s.settings ∧
    t.seq = d.state ∧ t.choice = s.choice ∧
    ∃ raw, s.receive r = .ok (.ready raw (.response d) next) ∧
      t.monitors = raw.monitors ∧ t.big = raw.big := by
  obtain ⟨read,live,rest⟩ := State.keyed_delivery keyed
  exact ⟨read,live x reply,rest⟩

/-- Conversely, an idle watch cannot hide a startup reply. In particular
the watch has no claim on a resource property read. -/
theorem State.WatchIdle.pass {s t : State lim} {r next : Reader} {d : Sequence.Delivery}
    {x : Reply} (idle : s.WatchIdle) (ok : s.receive r = .ok (.ready t (.response d) next))
    (reply : d.response = .reply x) :
    ∃ u, s.receiveKeyed r = .ok (.ready u (.response d) next) ∧ u.WatchIdle := by
  obtain ⟨_,live,same,_⟩ := State.received_monitors ok
  simp only [reply,terminal] at live
  have clear : t.WatchIdle := by unfold State.WatchIdle; rw [same]; exact idle
  cases watch : t.settings with
  | none =>
    simp only [receiveKeyed,receivePeers,receiveShared,receiveSettings,ok,watch,bind,Except.bind,
      pure,Except.pure,refused,live,stranger?,unkeyed,reply,terminal,Bool.false_and,
      Bool.false_eq_true,↓reduceIte]
    unfold State.WatchIdle at clear
    rw [watch] at clear
    exact ⟨_,rfl,clear⟩
  | some w =>
    have off := (clear w watch).unmatched d
    simp only [receiveKeyed,receivePeers,receiveShared,receiveSettings,ok,watch,off,bind,Except.bind,
      pure,Except.pure,refused,live,stranger?,unkeyed,reply,terminal,Bool.false_and,
      Bool.false_eq_true,↓reduceIte]
    unfold State.WatchIdle at clear
    rw [watch] at clear
    exact ⟨_,rfl,clear⟩

/-- All positions after a matched response are unchanged in the old FIFO. -/
theorem Outstanding.before_match {s t : Sequence.State} {seq : UInt16}
    {entry p : Sequence.Pending} {n : Nat}
    (out : Outstanding t n p) (matched : Sequence.Matched s seq entry t) :
    Outstanding s n p := by
  obtain ⟨_,_,_,pre,items,_,position⟩ := matched
  obtain ⟨_,_,hit⟩ := out
  refine ⟨by omega,by omega,?_⟩
  rw [items,List.getElem?_append_right (by omega),
    show n - (s.acknowledged + 1) - pre.length = (n - (t.acknowledged + 1)) + 1 by omega]
  exact hit

/-- A matched response retires the precise FIFO entry at the absolute
ticket serial, regardless of how many earlier void requests were skipped. -/
theorem Outstanding.matched {s : Sequence.State} {d : Sequence.Delivery}
    {entry : Sequence.Pending} {r next : Reader}
    (out : Outstanding s d.state.acknowledged entry) (read : s.read lim r = .ok (d,next)) :
    d.entry = entry := by
  obtain ⟨_,_,_,pre,items,_,position⟩ := (Sequence.State.read_ok read).1
  have hit := out.2.2
  rw [items,show d.state.acknowledged - (s.acknowledged + 1) = pre.length by omega,
    List.getElem?_append_right (by omega)] at hit
  simpa only [Nat.sub_self,List.getElem?_cons_zero,Option.some.injEq] using hit

/-- A complete matched reply cannot become an event or a partial packet
in the client. Local processing may still reject the connection. -/
theorem State.reply_of_sequence {s : State lim} {d : Sequence.Delivery}
    {r next : Reader} {x : Reply} {out : Progress lim} (read : s.seq.read lim r = .ok (d,next))
    (reply : d.response = .reply x) (ok : s.receive r = .ok out) :
    ∃ client, out = .ready client (.response d) next := by
  have valid := (Sequence.State.read_ok read).2
  simp only [Sequence.Delivery.Valid,reply] at valid
  obtain ⟨_,_,body⟩ := valid
  unfold Reply.read at body
  split at body <;> try contradiction
  rename_i packet rest frame
  split at body <;> try contradiction
  rename_i tag
  simp at tag
  simp only [receive,Packet.read_ok frame,tag,PacketKind.eventHeader?,Option.isSome_none,
    Bool.false_eq_true,↓reduceIte,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i decoded
  rw [read] at decoded
  cases decoded
  repeat' split at ok <;> try contradiction
  cases ok
  exact ⟨_,rfl⟩

/-- A matched protocol error remains an error through the ordinary client.
Local checks can instead reject it without returning any successor. -/
theorem State.error_of_sequence {s : State lim} {d : Sequence.Delivery}
    {r next : Reader} {err : ServerError} {out : Progress lim}
    (read : s.seq.read lim r = .ok (d,next)) (failure : d.response = .error err)
    (ok : s.receive r = .ok out) : ∃ client, out = .ready client (.response d) next := by
  have valid := (Sequence.State.read_ok read).2
  simp only [Sequence.Delivery.Valid,failure] at valid
  obtain ⟨_,_,body⟩ := valid
  unfold ServerError.read at body
  split at body <;> try contradiction
  rename_i packet rest frame
  split at body <;> try contradiction
  rename_i tag
  simp only [Bool.and_eq_true,beq_iff_eq] at tag
  simp only [receive,Packet.read_ok frame,tag.1.1,PacketKind.eventHeader?,Option.isSome_none,
    Bool.false_eq_true,↓reduceIte,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i decoded
  rw [read] at decoded
  cases decoded
  repeat' split at ok <;> try contradiction
  cases ok
  exact ⟨_,rfl⟩

/-- Opcode overlap with any extension whose errors can be recovered.
It includes metadata invalid even for core requests, such as opcode 98. -/
def State.recoveryOpcode (s : State lim) (opcode : UInt8) : Bool :=
  s.shm.extension?.any (·.opcode == opcode) ||
  s.xkb.extension?.any (·.opcode == opcode) ||
  s.present.extension?.any (·.opcode == opcode)

/-- An error without a foreign window, watch ticket or recovery opcode
survives all decoder wrappers unchanged and closes the connection. -/
theorem State.WatchIdle.fatal_local {s t : State lim} {r next : Reader} {d : Sequence.Delivery}
    {err : ServerError} (idle : s.WatchIdle) (ok : s.receive r = .ok (.ready t (.response d) next))
    (failure : d.response = .error err) (peer : s.stranger? d = none)
    (distinct : s.recoveryOpcode d.entry.opcode = false) :
    ∃ u, s.receiveKeyed r = .ok (.ready u (.response d) next) ∧ u.closed = true ∧
      s.unpaced d = false := by
  obtain ⟨_,closed,same,_⟩ := State.received_monitors ok
  simp only [failure,terminal] at closed
  simp only [recoveryOpcode,Bool.or_eq_false_iff] at distinct
  obtain ⟨⟨shm,xkb⟩,present⟩ := distinct
  have clear : t.WatchIdle := by unfold State.WatchIdle; rw [same]; exact idle
  cases watch : t.settings with
  | none =>
    simp only [receiveKeyed,receivePeers,receiveShared,receiveSettings,ok,watch,bind,Except.bind,
      pure,Except.pure,refused,closed,peer,unkeyed,failure,terminal,shm,xkb,Bool.and_false,
      Bool.false_eq_true,↓reduceIte,unpaced,present]
    exact ⟨_,rfl,rfl,trivial⟩
  | some w =>
    have off := (clear w watch).unmatched d
    simp only [receiveKeyed,receivePeers,receiveShared,receiveSettings,ok,watch,off,bind,Except.bind,
      pure,Except.pure,refused,closed,peer,unkeyed,failure,terminal,shm,xkb,Bool.and_false,
      Bool.false_and,Bool.false_eq_true,↓reduceIte,unpaced,present]
    exact ⟨_,rfl,rfl,trivial⟩

/-- An error without a foreign window, watch ticket or recovery opcode
survives all decoder wrappers unchanged and closes the connection. -/
theorem State.WatchIdle.fatal {s t : State lim} {r next : Reader} {d : Sequence.Delivery}
    {err : ServerError} (idle : s.WatchIdle) (ok : s.receive r = .ok (.ready t (.response d) next))
    (failure : d.response = .error err) (localOp : d.entry.subject = none)
    (distinct : s.recoveryOpcode d.entry.opcode = false) :
    ∃ u, s.receiveKeyed r = .ok (.ready u (.response d) next) ∧ u.closed = true ∧
      s.unpaced d = false := by
  exact idle.fatal_local ok failure (by simp [stranger?,failure,localOp]) distinct

/-! ## Extension opcode separation -/

/-- The installed codes, including extension event and error bases, are
valid. Each extension uses an opcode distinct from all earlier entries
in this list, regardless of the order in which answers arrive. -/
def State.Opcodes (s : State lim) : Prop :=
  s.big.opcode.all (· ≥ 128) ∧
  (s.monitors.extension?.all RandR.Extension.valid ∧
    s.monitors.extension?.any (fun ext => s.big.opcode == some ext.opcode) = false) ∧
  (s.shm.extension?.all Shm.Extension.valid ∧
    s.shm.extension?.any (fun ext => s.big.opcode == some ext.opcode ||
      s.monitors.extension?.any (·.opcode == ext.opcode)) = false) ∧
  (s.present.extension?.all PresentExt.Extension.valid ∧
    s.present.extension?.any (fun ext => s.big.opcode == some ext.opcode ||
      s.monitors.extension?.any (·.opcode == ext.opcode) ||
      s.shm.extension?.any (·.opcode == ext.opcode)) = false) ∧
  (s.xkb.extension?.all Xkb.Extension.valid ∧
    s.xkb.extension?.any (fun ext => s.big.opcode == some ext.opcode ||
      s.monitors.extension?.any (·.opcode == ext.opcode) ||
      s.shm.extension?.any (·.opcode == ext.opcode) ||
      s.present.extension?.any (·.opcode == ext.opcode)) = false)

private theorem Big.codes_delivered {a b : Big} {d : Sequence.Delivery}
    (old : a.opcode.all (· ≥ 128))
    (ok : a.delivered d = .ok b) : b.opcode.all (· ≥ 128) := by
  unfold delivered at ok
  dsimp only at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok
  all_goals first | exact old | skip
  all_goals first | rfl | skip
  rename_i safe yes
  simpa [yes] using safe

private theorem Monitors.codes_delivered {a b : Monitors} {d : Sequence.Delivery}
    (big : Big)
    (old : a.extension?.all RandR.Extension.valid)
    (ok : a.delivered big d = .ok b) :
    b.extension?.all RandR.Extension.valid ∧
    b.extension?.any (fun ext => big.opcode == some ext.opcode) = false := by
  simp only [delivered,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok
  all_goals refine ⟨?_,Bool.eq_false_iff.mpr (by assumption)⟩
  all_goals first | exact old | rfl | skip
  all_goals
    rename_i ext found _
    simp only [RandR.discover] at found
    repeat' split at found <;> try contradiction
    all_goals cases found
    all_goals first | rfl | assumption

private theorem Sharing.codes_delivered {a b : Sharing} {d : Sequence.Delivery}
    (big : Big) (monitors : Monitors)
    (old : a.extension?.all Shm.Extension.valid)
    (ok : a.delivered big monitors d = .ok b) :
    b.extension?.all Shm.Extension.valid ∧
    b.extension?.any (fun ext => big.opcode == some ext.opcode ||
      monitors.extension?.any (·.opcode == ext.opcode)) = false := by
  simp only [delivered,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok
  all_goals refine ⟨?_,Bool.eq_false_iff.mpr (by assumption)⟩
  all_goals first | exact old | rfl | skip
  all_goals
    rename_i ext found _
    simp only [Shm.discover] at found
    repeat' split at found <;> try contradiction
    all_goals cases found
    all_goals first | rfl | assumption

private theorem Presenting.codes_delivered {a b : Presenting} {d : Sequence.Delivery}
    (big : Big) (monitors : Monitors) (shm : Sharing)
    (old : a.extension?.all PresentExt.Extension.valid)
    (ok : a.delivered big monitors shm d = .ok b) :
    b.extension?.all PresentExt.Extension.valid ∧
    b.extension?.any (fun ext => big.opcode == some ext.opcode ||
      monitors.extension?.any (·.opcode == ext.opcode) ||
      shm.extension?.any (·.opcode == ext.opcode)) = false := by
  simp only [delivered,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok
  all_goals refine ⟨?_,Bool.eq_false_iff.mpr (by assumption)⟩
  all_goals first | exact old | rfl | skip
  all_goals
    rename_i ext found _
    simp only [PresentExt.discover] at found
    repeat' split at found <;> try contradiction
    all_goals cases found
    all_goals first | rfl | assumption

private theorem Keyboard.codes_delivered {a b : Keyboard} {d : Sequence.Delivery}
    (big : Big) (monitors : Monitors) (shm : Sharing) (present : Presenting)
    (old : a.extension?.all Xkb.Extension.valid)
    (ok : a.delivered big monitors shm present d = .ok b) :
    b.extension?.all Xkb.Extension.valid ∧
    b.extension?.any (fun ext => big.opcode == some ext.opcode ||
      monitors.extension?.any (·.opcode == ext.opcode) ||
      shm.extension?.any (·.opcode == ext.opcode) ||
      present.extension?.any (·.opcode == ext.opcode)) = false := by
  simp only [delivered,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok
  all_goals refine ⟨?_,Bool.eq_false_iff.mpr (by assumption)⟩
  all_goals first | exact old | rfl | skip
  all_goals
    rename_i ext found _
    simp only [discoverKeyboard] at found
    repeat' split at found <;> try contradiction
    all_goals cases found
    all_goals first | rfl | assumption

private theorem Big.codes_issued {a b : Big} {n op}
    (ok : a.issued n op = .ok b) : b.opcode = a.opcode := by
  unfold issued at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok; rfl

private theorem Monitors.codes_issued {a b : Monitors} {n op} {root}
    (ok : a.issued root n op = .ok b) : b.extension? = a.extension? := by
  simp only [issued,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok; rfl

private theorem Sharing.codes_issued {a b : Sharing} {n op}
    (ok : a.issued n op = .ok b) : b.extension? = a.extension? := by
  simp only [issued,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok; rfl

private theorem Presenting.codes_issued {a b : Presenting} {n op}
    (ok : a.issued n op = .ok b) : b.extension? = a.extension? := by
  simp only [issued,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok; rfl

private theorem Keyboard.codes_issued {a b : Keyboard} {n op}
    (ok : a.issued n op = .ok b) : b.extension? = a.extension? := by
  simp only [issued,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok; rfl

/-- Setup installs no extension metadata. -/
theorem start_opcodes {info : Setup.Info} {screen : Nat} {s : State lim}
    (ok : start lim info screen = .ok s) : s.Opcodes := by
  simp only [start,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  cases ok
  exact ⟨rfl,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl,rfl⟩

/-- Issuing a request changes no installed code. Includes the forced
synchronization write before a retry, regardless of the requested op. -/
theorem State.Opcodes.issue {s : State lim} {op auth tag} {w : Write lim}
    (valid : s.Opcodes) (ok : s.issue op auth tag = .ok (some w)) : w.state.Opcodes := by
  simp only [State.issue,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok
  rename_i big b _ monitors m _ shm h _ present p _ xkb k _ _ _
  simp only [State.Opcodes,Big.codes_issued b,Monitors.codes_issued m,Sharing.codes_issued h,
    Presenting.codes_issued p,Keyboard.codes_issued k]
  exact valid

/-- Events preserve installed codes. Every successful answer and every
matched server error passes all five conflict checks on the new metadata. -/
theorem State.Opcodes.receive {s t : State lim} {r next msg}
    (valid : s.Opcodes) (ok : s.receive r = .ok (.ready t msg next)) : t.Opcodes := by
  simp only [State.receive,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok
  all_goals first | exact valid | skip
  rename_i big b _ monitors m _ shm h _ present p _ xkb k _
  exact ⟨Big.codes_delivered valid.1 b,
    Monitors.codes_delivered big valid.2.1.1 m,
    Sharing.codes_delivered big monitors valid.2.2.1.1 h,
    Presenting.codes_delivered big monitors shm valid.2.2.2.1.1 p,
    Keyboard.codes_delivered big monitors shm present valid.2.2.2.2.1 k⟩

/-- Settings recovery retains the installed codes, including after a
foreign manager disappears. -/
theorem State.Opcodes.receiveSettings {s t : State lim} {r next msg}
    (valid : s.Opcodes) (ok : s.receiveSettings r = .ok (.ready t msg next)) : t.Opcodes := by
  simp only [State.receiveSettings,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok
  case h_2 =>
    rename_i no
    cases ok
    exact (no _ _ _ rfl).elim
  rename_i state msg rest raw
  repeat' split at ok <;> try contradiction
  all_goals cases ok
  all_goals (have proof := valid.receive raw; exact proof)

/-- MIT-SHM refusal changes only the closed flag after settings handling. -/
theorem State.Opcodes.receiveShared {s t : State lim} {r next msg}
    (valid : s.Opcodes) (ok : s.receiveShared r = .ok (.ready t msg next)) : t.Opcodes := by
  obtain ⟨u,read,same,_⟩ := s.receiveShared_ok _ _ _ _ ok
  rw [same]
  exact (valid.receiveSettings read : u.Opcodes)

/-- Foreign peer recovery cannot reassign an installed extension. -/
theorem State.Opcodes.receivePeers {s t : State lim} {r next msg}
    (valid : s.Opcodes) (ok : s.receivePeers r = .ok (.ready t msg next)) : t.Opcodes := by
  obtain ⟨u,_,read,h⟩ := s.receivePeers_ok _ _ _ _ ok
  have step := valid.receiveShared read
  rcases h with ⟨rfl,_⟩ | ⟨_,_,_,_,_,rfl⟩ <;> exact step

/-- The session's full production client reader preserves the separation
even when a denied keyboard request becomes an ignored message. -/
theorem State.Opcodes.receiveKeyed {s t : State lim} {r next msg}
    (valid : s.Opcodes) (ok : s.receiveKeyed r = .ok (.ready t msg next)) : t.Opcodes := by
  obtain ⟨u,_,read,h⟩ := s.receiveKeyed_ok _ _ _ _ ok
  have step := valid.receivePeers read
  rcases h with ⟨rfl,_⟩ | ⟨_,_,_,_,_,_,_,_,rfl⟩ <;> exact step

/-- No recovery extension uses a core opcode. -/
theorem State.Opcodes.core {s : State lim} {code : UInt8}
    (valid : s.Opcodes) (low : code < 128) : s.recoveryOpcode code = false := by
  simp only [recoveryOpcode,Bool.or_eq_false_iff,Option.any_eq_false,beq_eq_false_iff_ne]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro ext hit
    have check := (Option.all_eq_true _ _).mp valid.2.2.1.1 ext hit
    simp only [Shm.Extension.valid,Bool.and_eq_true,decide_eq_true_eq] at check
    exact Ne.symm (UInt8.ne_of_lt (UInt8.lt_of_lt_of_le low check.1.1.1))
  · intro ext hit
    have check := (Option.all_eq_true _ _).mp valid.2.2.2.2.1 ext hit
    simp only [Xkb.Extension.valid,Bool.and_eq_true,decide_eq_true_eq] at check
    exact Ne.symm (UInt8.ne_of_lt (UInt8.lt_of_lt_of_le low check.1.1))
  · intro ext hit
    have check := (Option.all_eq_true _ _).mp valid.2.2.2.1.1 ext hit
    exact Ne.symm (UInt8.ne_of_lt (UInt8.lt_of_lt_of_le low (of_decide_eq_true check)))

/-- A negotiated RandR opcode is distinct from every recoverable request. -/
theorem State.Opcodes.randr {s : State lim} {e : RandR.Extension}
    (valid : s.Opcodes) (installed : s.monitors.extension? = some e) :
    s.recoveryOpcode e.opcode = false := by
  simp only [recoveryOpcode,Bool.or_eq_false_iff,Option.any_eq_false,beq_eq_false_iff_ne]
  refine ⟨⟨?_,?_⟩,?_⟩ <;> intro ext hit
  · have check := (Option.any_eq_false _ _).mp valid.2.2.1.2 ext hit
    simp [installed] at check
    exact Ne.symm check.2
  · have check := (Option.any_eq_false _ _).mp valid.2.2.2.2.2 ext hit
    simp [installed] at check
    exact Ne.symm check.1.1.2
  · have check := (Option.any_eq_false _ _).mp valid.2.2.2.1.2 ext hit
    simp [installed] at check
    exact Ne.symm check.1.2

/-- Settings batches do not change extension metadata. -/
theorem State.Opcodes.pollSettings {s t : State lim} {bytes}
    (valid : s.Opcodes) (ok : s.pollSettings = .ok (some (t,bytes))) : t.Opcodes := by
  simp only [State.pollSettings,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok <;> exact valid

/-- A selection transfer or forced barrier only changes the FIFO and peer queue. -/
theorem State.Opcodes.issueSelection {s : State lim} {w : SelectionWrite lim} {tag}
    (valid : s.Opcodes) (ok : s.issueSelection tag = .ok (some w)) : w.state.Opcodes := by
  simp only [State.issueSelection,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok <;> exact valid

/-- A drag transfer or forced barrier cannot change extension metadata. -/
theorem State.Opcodes.issueXdnd {s : State lim} {w : XdndWrite lim} {tag}
    (valid : s.Opcodes) (ok : s.issueXdnd tag = .ok (some w)) : w.state.Opcodes := by
  simp only [State.issueXdnd,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok <;> exact valid

/-- The machine's selection answer changes only the peer queue. -/
theorem State.Opcodes.answerSelection {s t : State lim} {owner board}
    (valid : s.Opcodes) (ok : s.answerSelection owner board = .ok t) : t.Opcodes := by
  simp only [State.answerSelection,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok <;> exact valid

/-- The local drag transition cannot alter installed codes. -/
theorem State.Opcodes.driveXdnd {μ : Type} {s t : State lim} {ctx : Xdnd.Context μ lim}
    {toPoint cmd delivery} (valid : s.Opcodes)
    (ok : s.driveXdnd ctx toPoint cmd = some (t,delivery)) : t.Opcodes := by
  simp only [State.driveXdnd,bind,Option.bind,pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok <;> exact valid

/-! ## Monitor packet metadata (review/PLAN.md §8a) -/

theorem State.monitor_metadata {s t : State lim} {r next : Reader} {d : Sequence.Delivery}
    {seq data} (ok : s.receive r = .ok (.ready t (.response d) next))
    (reply : d.response = .reply ⟨seq,.randr (.monitors data)⟩) : t.monitors = s.monitors := by
  obtain ⟨_,_,_,_,_,keep⟩ := received_monitors ok
  simp only [Monitors.delivered,reply,bind,Except.bind,pure,Except.pure] at keep
  split at keep <;> try contradiction
  exact (Except.ok.inj keep).symm

theorem State.monitor_fatal {s t : State lim} {r next : Reader} {d : Sequence.Delivery}
    {err : ServerError} (typed : d.entry.reply = some (.randr .monitors)) (ok : s.receive r = .ok (.ready t (.response d) next))
    (failure : d.response = .error err) (localOp : d.entry.subject = none)
    (distinct : s.recoveryOpcode d.entry.opcode = false) :
    ∃ u, s.receiveKeyed r = .ok (.ready u (.response d) next) ∧ u.closed = true ∧
      s.unpaced d = false := by
  obtain ⟨_,closed,same,_⟩ := State.received_monitors ok
  simp only [failure,terminal] at closed
  simp only [recoveryOpcode,Bool.or_eq_false_iff] at distinct
  obtain ⟨⟨shm,xkb⟩,present⟩ := distinct
  have peer : s.stranger? d = none := by simp [stranger?,failure,localOp]
  cases watch : t.settings <;>
    simp only [receiveKeyed,receivePeers,receiveShared,receiveSettings,ok,watch,typed,bind,Except.bind,
      pure,Except.pure,refused,closed,peer,unkeyed,failure,terminal,shm,xkb,Bool.and_false,Bool.not_true,
      Bool.false_eq_true,↓reduceIte,unpaced,present]
  all_goals exact ⟨_,rfl,rfl,trivial⟩

private theorem State.raw_monitor_fields {s t : State lim} {n : Nat} {k : RandR.Change}
    {r next : Reader} (raw : s.receive r = .ok (.ready t (.monitor n k) next)) :
    t.choice = s.choice ∧ t.monitors = s.monitors ∧ t.seq = s.seq ∧ (s.WatchIdle → t.WatchIdle) := by
  simp only [receive,bind,Except.bind,pure,Except.pure] at raw
  split at raw <;> try contradiction
  split at raw <;> try contradiction
  split at raw
  · cases raw
  split at raw
  · split at raw <;> try contradiction
    split at raw <;> try contradiction
    injection raw with ok
    injection ok with state route cursor
    subst t next
    refine ⟨rfl,rfl,rfl,?_⟩
    intro idle w hw
    obtain ⟨a,present,rfl⟩ := Option.map_eq_some_iff.mp hw
    have clean := idle a present
    suffices ∀ e o, ((Option.map (fun n => a.observe n e) o).getD a).Unissued from this _ _
    intro e o
    cases o with
    | none => exact clean
    | some n => exact clean.observe n e
  · repeat' split at raw <;> try contradiction
    all_goals cases raw

/-- Settings watches and recoverable protocol errors cannot manufacture
a RandR event or close the connection on one. -/
theorem State.keyed_monitor_fields {s t : State lim} {n : Nat} {k : RandR.Change}
    {r next : Reader} (ok : s.receiveKeyed r = .ok (.ready t (.monitor n k) next)) :
    t.choice = s.choice ∧ t.monitors = s.monitors ∧ t.seq = s.seq ∧ (s.WatchIdle → t.WatchIdle) := by
  obtain ⟨_,_,peer,h⟩ := s.receiveKeyed_ok _ _ _ _ ok
  rcases h with ⟨rfl,rfl⟩ | ⟨_,_,_,_,_,_,_,bad,_⟩
  · obtain ⟨_,_,shared,h⟩ := s.receivePeers_ok _ _ _ _ peer
    rcases h with ⟨rfl,rfl,_⟩ | ⟨_,_,_,_,bad,_⟩
    · obtain ⟨u,settings,same,h⟩ := s.receiveShared_ok _ _ _ _ shared
      rcases h with eq | ⟨_,_,_,_,bad,_⟩
      · rw [eq] at same
        change t = u at same
        subst t
        simp only [receiveSettings,bind,Except.bind,pure,Except.pure] at settings
        split at settings <;> try contradiction
        split at settings <;> try contradiction
        case h_2 => cases settings; exact raw_monitor_fields (by assumption)
        rename_i state msg rest raw
        split at settings
        · split at settings
          · repeat' split at settings <;> try contradiction
            all_goals cases settings
          · cases settings
            exact raw_monitor_fields (t := state) raw
        · cases settings
          exact raw_monitor_fields raw
      · contradiction
    · contradiction
  · contradiction


/-! ## Preservation of peer and manager request serials (review/PLAN.md §8a) -/

namespace State
variable {s t : State lim}

def Claims (s : State lim) (n : Nat) : Prop :=
  s.peers.Claims n ∨ s.xdnd.Claims n ∨ ∃ w, s.settings = some w ∧ w.Claims n

theorem claims_start {info screen} (ok : start lim info screen = .ok s) (n : Nat) :
    ¬ s.Claims n := by
  simp only [start,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  cases ok
  rintro (a | a | ⟨_,h,_⟩)
  · exact SelectionPeer.State.empty_no_claim n a
  · exact XdndPeer.State.empty_no_claim n a
  contradiction

theorem claims_issue {op auth tag w} (ok : s.issue op auth tag = .ok (some w)) :
    ∀ n, w.state.Claims n → s.Claims n := by
  simp only [issue,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try solve | cases ok
  all_goals cases ok
  intro n
  exact Or.imp SelectionPeer.State.claims_issued (Or.imp_left XdndPeer.State.claims_issued)

theorem claims_selection {tag w} (ok : s.issueSelection tag = .ok (some w)) :
    ∀ n, w.state.Claims n → s.Claims n ∨ n = s.seq.next := by
  obtain ⟨_,_,_,step,found,_⟩ := s.issueSelection_ok _ _ ok
  simp only [issueSelection,found,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try solve | cases ok
  all_goals cases ok
  all_goals
    rintro n (a | other)
    · first | exact .inl (.inl a) | exact (SelectionPeer.State.claims_step found a).imp_left Or.inl
    exact .inl (.inr other)

theorem claims_xdnd {tag w} (ok : s.issueXdnd tag = .ok (some w)) :
    ∀ n, w.state.Claims n → s.Claims n ∨ n = s.seq.next := by
  obtain ⟨_,_,_,step,found,_⟩ := s.issueXdnd_ok _ _ ok
  simp only [issueXdnd,found,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try solve | cases ok
  all_goals cases ok
  all_goals
    rintro n (a | a | other)
    · exact .inl (.inl a)
    · first | exact .inl (.inr (.inl a)) |
        exact (XdndPeer.State.claims_step found a).imp_left fun p => .inr (.inl p)
    exact .inl (.inr (.inr other))

/-- Local client effects may retire a claim, but cannot create one. -/
def Retains (s t : State lim) : Prop := t.seq = s.seq ∧ ∀ n, t.Claims n → s.Claims n

theorem Retains.refl (s : State lim) : s.Retains s := ⟨rfl,fun _ => id⟩

theorem Retains.trans {u : State lim} (a : s.Retains t) (b : t.Retains u) : s.Retains u :=
  ⟨b.1.trans a.1,fun n h => a.2 n (b.2 n h)⟩

theorem retains_answer {owner board} (ok : s.answerSelection owner board = .ok t) :
    s.Retains t := by
  simp only [answerSelection,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  rename_i _ answer
  cases ok
  exact ⟨rfl,fun _ => Or.imp_left (SelectionPeer.State.claims_answer answer)⟩

theorem retains_drive {μ} {ctx : Xdnd.Context μ lim} {point cmd result}
    (ok : s.driveXdnd ctx point cmd = some (t,result)) : s.Retains t := by
  simp only [driveXdnd,guard,bind,Option.bind,pure] at ok
  repeat' split at ok <;> try contradiction
  rename_i _ applied
  cases ok
  exact ⟨rfl,fun _ => Or.imp_right (Or.imp_left (XdndPeer.State.claims_drive applied))⟩

theorem retains_cancelSelection (s : State lim) : s.Retains s.cancelSelection :=
  ⟨rfl, fun _ => Or.imp_left (fun h => False.elim (SelectionPeer.State.cancel_no_claim h))⟩

theorem retains_cancelXdnd (s : State lim) : s.Retains s.cancelXdnd :=
  ⟨rfl, fun _ => Or.imp_right (Or.imp_left (fun h => False.elim (XdndPeer.State.cancel_no_claim h)))⟩

/-- On input the claim set can only shrink. The FIFO either stays put
or consumes exactly a matched prefix, including for recovered errors. -/
def ReadEffect (s t : State lim) : Prop :=
  (t.seq = s.seq ∨ ∃ seq p, Sequence.Matched s.seq seq p t.seq) ∧ ∀ n, t.Claims n → s.Claims n

private theorem claims_receive {r next msg} (ok : s.receive r = .ok (.ready t msg next)) :
    s.ReadEffect t := by
  simp only [receive,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok

  rotate_left 2
  · rename_i decoded
    refine ⟨.inr ⟨_,_,(Sequence.State.read_ok decoded).1⟩,?_⟩
    intro n
    exact Or.imp (SelectionPeer.State.claims_delivered (decoded := decoded))
      (Or.imp_left (XdndPeer.State.claims_delivered (decoded := decoded)))
  all_goals
    rename_i e _ _ _ decoded observed
    refine ⟨.inl rfl,?_⟩
    rintro n (peer | drag | ⟨w,h,claim⟩)
    · first
        | exact .inl (SelectionPeer.State.claims_observe observed peer)
        | exact False.elim (SelectionPeer.State.empty_no_claim _ peer)
    · first
        | exact .inr (.inl (XdndPeer.State.claims_observe (decoded := decoded) drag))
        | exact False.elim (XdndPeer.State.empty_no_claim _ drag)
    obtain ⟨watch,prev,rfl⟩ := Option.map_eq_some_iff.mp h
    refine .inr (.inr ⟨_,prev,?_⟩)
    cases h : eventSerial s.seq e <;> rw [h] at claim
    · exact claim
    exact SettingsWatch.State.claims_observe claim

private theorem claims_settings {r next msg} (ok : s.receiveSettings r = .ok (.ready t msg next)) :
    s.ReadEffect t := by
  simp only [receiveSettings,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok
  case h_2 =>
    rename_i no
    cases ok
    exact (no _ _ _ rfl).elim
  rename_i state msg rest raw
  have effect := claims_receive raw
  repeat' split at ok <;> try contradiction
  all_goals cases ok
  all_goals first
    | exact effect
    | exact ⟨effect.1,fun n a => effect.2 n (Or.imp_left SelectionPeer.State.claims_share.mp a)⟩
    | (refine ⟨effect.1,?_⟩
       rintro n (peer | drag | ⟨w,h,claim⟩)
       · exact .inl (SelectionPeer.State.claims_share.mp peer)
       · exact .inr (.inl drag)
       cases Option.some.inj h
       exact effect.2 n (.inr (.inr ⟨_,by assumption,
         SettingsWatch.State.claims_delivered ((SettingsWatch.State.claims_coordinate _ _ _).mp claim)⟩)))

theorem claims_keyed {r next msg} (ok : s.receiveKeyed r = .ok (.ready t msg next)) :
    s.ReadEffect t := by
  obtain ⟨u,_,read,h⟩ := s.receiveKeyed_ok _ _ _ _ ok
  suffices s.ReadEffect u by
    rcases h with ⟨rfl,_⟩ | ⟨_,_,_,_,_,_,_,_,rfl⟩ <;> exact this
  obtain ⟨v,_,shared,branch⟩ := s.receivePeers_ok _ _ _ _ read
  have valid : s.ReadEffect v := by
    obtain ⟨a,settings,same,_⟩ := s.receiveShared_ok _ _ _ _ shared
    rw [same]
    exact (claims_settings settings : s.ReadEffect a)
  rcases branch with ⟨rfl,_⟩ | ⟨_,_,_,_,_,rfl⟩
  · exact valid
  refine ⟨valid.1,?_⟩
  rintro n (peer | drag | watch)
  · exact .inl (SelectionPeer.State.claims_leave peer)
  · exact .inr (.inl (XdndPeer.State.claims_leave drag))
  exact valid.2 n (.inr (.inr watch))

end State


/-! ## Interleaved packets during discovery (review/PLAN.md §8a) -/

/-- The real FIFO entry at each matched absolute serial. -/
theorem Outstanding.of_read {q : Sequence.State} {r next : Reader} {d : Sequence.Delivery}
    (read : q.read lim r = .ok (d,next)) : Outstanding q d.state.acknowledged d.entry := by
  obtain ⟨_,lo,hi,pre,items,_,position⟩ := (Sequence.State.read_ok read).1
  refine ⟨lo,by rw [← hi]; unfold Sequence.State.next; omega,?_⟩
  rw [items,show d.state.acknowledged - (q.acknowledged + 1) = pre.length by omega,
    List.getElem?_append_right (by omega)]
  simp

/-- Requests with replies cannot be skipped. The matched serial can
pass earlier void requests, including SelectInput. -/
theorem Outstanding.after_match {q t : Sequence.State} {n seq p entry}
    (out : Outstanding q n p) (matched : Sequence.Matched q seq entry t)
    (later : t.acknowledged < n) : Outstanding t n p := by
  obtain ⟨_,_,hi,pre,items,_,position⟩ := matched
  obtain ⟨_,bound,hit⟩ := out
  refine ⟨later,hi ▸ bound,?_⟩
  rw [items,List.getElem?_append_right (by omega),
    show n - (q.acknowledged + 1) - pre.length = n - (t.acknowledged + 1) + 1 by omega] at hit
  exact hit

theorem Outstanding.still_pending {q t : Sequence.State} {n seq p entry k}
    (out : Outstanding q n p) (matched : Sequence.Matched q seq entry t)
    (kind : p.reply = some k) (other : t.acknowledged ≠ n) : Outstanding t n p := by
  apply out.after_match matched
  obtain ⟨_,_,_,pre,items,void,position⟩ := matched
  obtain ⟨lower,_,hit⟩ := out
  apply Classical.byContradiction
  intro h
  rw [items,List.getElem?_append_left (by omega)] at hit
  have skipped := List.all_eq_true.mp void p (List.mem_of_getElem? hit)
  simp [kind] at skipped

theorem randr_entry {q : Sequence.State} {r next : Reader} {d : Sequence.Delivery} {seq data}
    (read : q.read lim r = .ok (d,next)) (reply : d.response = .reply ⟨seq,.randr data⟩) :
    ∃ k, d.entry.reply = some (.randr k) := by
  have valid := (Sequence.State.read_ok read).2
  simp only [Sequence.Delivery.Valid,reply] at valid
  obtain ⟨k,kind,decode⟩ := valid
  obtain ⟨x,rfl⟩ := Reply.randr_source decode
  exact ⟨x,kind⟩

private theorem Monitors.unchanged {m u : Monitors} {big} {d : Sequence.Delivery}
    {q : Sequence.State} {r next : Reader}
    (read : q.read lim r = .ok (d,next)) (delivered : m.delivered big d = .ok u)
    (other : m.query ≠ some d.state.acknowledged) (no : SettingsWatch.Independent d.entry) :
    u = m := by
  simp only [Monitors.delivered,beq_eq_false_iff_ne.mpr other,Bool.false_eq_true,
    ↓reduceIte,bind,Except.bind,pure,Except.pure] at delivered
  split at delivered
  case h_2 =>
    rename_i reply
    obtain ⟨k,kind⟩ := randr_entry read reply
    exact False.elim (no k kind)
  all_goals
    repeat' split at delivered <;> try contradiction
    all_goals cases delivered; rfl

/-- Even an ignored message can retire a real FIFO entry. Preserve the
actual decoder witness through all recovery wrappers. -/
def State.Interleaved (s t : State lim) (r next : Reader) : Prop :=
  t.choice = s.choice ∧ (s.WatchIdle → t.WatchIdle) ∧
  ((t.seq = s.seq ∧ t.monitors = s.monitors) ∨
    ∃ d, s.seq.read lim r = .ok (d,next) ∧ t.seq = d.state ∧
      (s.monitors.query ≠ some d.state.acknowledged → SettingsWatch.Independent d.entry →
        t.monitors = s.monitors))

private theorem interleaved_raw {s t : State lim} {r next msg}
    (ok : s.receive r = .ok (.ready t msg next)) : s.Interleaved t r next := by
  simp only [State.receive,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok
  rotate_left 2
  · rename_i read
    exact ⟨rfl,id,.inr ⟨_,read,rfl,Monitors.unchanged read (by assumption)⟩⟩
  all_goals
    refine ⟨rfl,?_,.inl ⟨rfl,rfl⟩⟩
    intro idle w hw
    obtain ⟨a,present,rfl⟩ := Option.map_eq_some_iff.mp hw
    have clean := idle a present
    suffices ∀ e o, ((Option.map (fun n => a.observe n e) o).getD a).Unissued from this _ _
    intro e o
    cases o with
    | none => exact clean
    | some n => exact clean.observe n e

private theorem interleaved_settings {s t : State lim} {r next msg}
    (ok : s.receiveSettings r = .ok (.ready t msg next)) : s.Interleaved t r next := by
  simp only [State.receiveSettings,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok
  case h_2 =>
    rename_i no
    cases ok
    exact (no _ _ _ rfl).elim
  rename_i state msg rest raw
  have facts := interleaved_raw raw
  split at ok
  · rename_i w present
    repeat' split at ok <;> try contradiction
    all_goals cases ok
    all_goals first | exact facts | skip
    all_goals
      refine ⟨facts.1,?_,facts.2.2⟩
      intro idle
      have miss := (facts.2.1 idle w present).unmatched
      simp only [miss,Bool.false_and,Bool.false_eq_true] at *
  cases ok; exact facts

theorem State.interleaved {s t : State lim} {r next msg}
    (ok : s.receiveKeyed r = .ok (.ready t msg next)) : s.Interleaved t r next := by
  obtain ⟨u,_,read,h⟩ := s.receiveKeyed_ok _ _ _ _ ok
  suffices s.Interleaved u r next by
    rcases h with ⟨rfl,_⟩ | ⟨_,_,_,_,_,_,_,_,rfl⟩ <;> exact this
  obtain ⟨v,_,shared,branch⟩ := s.receivePeers_ok _ _ _ _ read
  have valid : s.Interleaved v r next := by
    obtain ⟨a,settings,same,_⟩ := s.receiveShared_ok _ _ _ _ shared
    rw [same]
    exact (interleaved_settings settings : s.Interleaved a r next)
  rcases branch with ⟨rfl,_⟩ | ⟨_,_,_,_,_,rfl⟩ <;> exact valid


/-! ## Startup link provenance -/

/-- An installed BIG opcode has no query left to replace it. -/
def Big.Stable (b : Big) : Prop := b.opcode = none ∨ b.query = none

theorem start_stable {info : Setup.Info} {screen} {s : State lim}
    (ok : start lim info screen = .ok s) : s.big.Stable := by
  simp only [start,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  cases ok
  exact .inl rfl

theorem State.issue_basis {s : State lim} {op auth tag} {w : Write lim}
    (ok : s.issue op auth tag = .ok (some w)) :
    w.state.info = s.info ∧ w.state.big.opcode = s.big.opcode ∧
      (s.big.Stable → w.state.big.Stable) ∧
      (w.retry = false → w.out.sent.entry.reply = some .bigRequestsEnable →
        w.state.big.opcode = some w.out.sent.entry.opcode) := by
  simp only [State.issue,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok
  rename_i out issued _ big b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  refine ⟨rfl,Big.codes_issued b,?_,?_⟩
  · unfold Big.issued at b
    repeat' split at b <;> try contradiction
    all_goals cases b
    all_goals first | exact id | skip
    rename_i guard
    simp [Bool.or_eq_true] at guard
    exact fun _ => .inl guard.2
  intro normal typed
  change out.sent.entry.sync = false at normal
  change out.sent.entry.reply = some .bigRequestsEnable at typed
  change big.opcode = some out.sent.entry.opcode
  have exactOp := (Sequence.State.issue_push (Resources.issue_ok _ _ _ _ _ _ _ _ issued).1).2.2 normal
  rw [exactOp] at typed ⊢
  generalize out.op = op' at b typed ⊢
  cases op' <;> simp only [Sequence.Operation.pending] at typed
  case graphics x =>
    cases x <;> try cases typed
    simp only [Big.issued] at b
    split at b <;> try contradiction
    rename_i permitted
    cases b
    simp only [Bool.and_eq_true,beq_iff_eq] at permitted
    exact permitted.1.1
  case window x => cases x <;> cases typed
  case randr _ _ _ x => cases x <;> cases typed
  case xkb _ x => cases x <;> cases typed
  all_goals first | cases typed | split at typed <;> cases typed

theorem State.Opcodes.big_code {s : State lim} {code}
    (valid : s.Opcodes) (installed : s.big.opcode = some code) :
    s.recoveryOpcode code = false := by
  simp only [recoveryOpcode,Bool.or_eq_false_iff,Option.any_eq_false,beq_eq_false_iff_ne]
  refine ⟨⟨?_,?_⟩,?_⟩ <;> intro ext hit
  · have check := (Option.any_eq_false _ _).mp valid.2.2.1.2 ext hit
    simp [installed] at check
    exact Ne.symm check.1
  · have check := (Option.any_eq_false _ _).mp valid.2.2.2.2.2 ext hit
    simp [installed] at check
    exact Ne.symm check.1.1.1
  · have check := (Option.any_eq_false _ _).mp valid.2.2.2.1.2 ext hit
    simp [installed] at check
    exact Ne.symm check.1.1


/-- A read can learn the BIG opcode once, and no later delivery can
replace it. The first setup screen remains the resource query's target. -/
def State.Basis (s t : State lim) : Prop :=
  t.info = s.info ∧ (s.big.Stable → t.big.Stable ∧
    ∀ k, s.big.opcode = some k → t.big.opcode = some k)

private theorem Big.delivered_stable {a b : Big} {d}
    (ok : a.delivered d = .ok b) (old : a.Stable) :
    b.Stable ∧ ∀ k, a.opcode = some k → b.opcode = some k := by
  unfold Big.delivered at ok
  dsimp only at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok
  all_goals first | exact ⟨old,fun _ h => h⟩ | skip
  all_goals refine ⟨.inr rfl,?_⟩
  all_goals intro k same
  all_goals rcases old with no | off
  all_goals try rw [same] at no; contradiction
  all_goals simp [off] at *

private theorem receive_basis {s t : State lim} {r next msg}
    (ok : s.receive r = .ok (.ready t msg next)) : s.Basis t := by
  simp only [State.receive,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok
  all_goals first | exact ⟨rfl,fun old => ⟨old,fun _ h => h⟩⟩ | skip
  exact ⟨rfl,Big.delivered_stable (by assumption)⟩

private theorem settings_basis {s t : State lim} {r next msg}
    (ok : s.receiveSettings r = .ok (.ready t msg next)) : s.Basis t := by
  simp only [State.receiveSettings,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok
  case h_2 =>
    rename_i no
    cases ok
    exact (no _ _ _ rfl).elim
  rename_i state msg rest raw
  have facts := receive_basis raw
  repeat' split at ok <;> try contradiction
  all_goals cases ok; exact facts

theorem State.keyed_basis {s t : State lim} {r next msg}
    (ok : s.receiveKeyed r = .ok (.ready t msg next)) : s.Basis t := by
  obtain ⟨u,_,read,h⟩ := s.receiveKeyed_ok _ _ _ _ ok
  suffices s.Basis u by
    rcases h with ⟨rfl,_⟩ | ⟨_,_,_,_,_,_,_,_,rfl⟩ <;> exact this
  obtain ⟨v,_,shared,branch⟩ := s.receivePeers_ok _ _ _ _ read
  have valid : s.Basis v := by
    obtain ⟨a,settings,same,_⟩ := s.receiveShared_ok _ _ _ _ shared
    rw [same]
    exact (settings_basis settings : s.Basis a)
  rcases branch with ⟨rfl,_⟩ | ⟨_,_,_,_,_,rfl⟩ <;> exact valid

/-- One issued operation is one whole request, and it takes no selection unless it asks for one. -/
theorem State.issue_plain {s : State lim} {op : Sequence.Operation} {auth : List Handle} {tag : Nat}
    {w : Write lim} (ok : s.issue op auth tag = .ok (some w)) (other : op.claims = false) :
    Sequence.Plain w.bytes :=
  Resources.issue_plain (s.issue_ok _ _ _ _ ok).2.1 other

/-- The plain reader leaves the settings watch alone when it reads an answer, and a reply does not close. -/
theorem State.receive_answer {s t : State lim} {r next : Reader} {d : Sequence.Delivery}
    (ok : s.receive r = .ok (.ready t (.response d) next)) :
    t.settings = s.settings ∧ ∀ x, d.response = .reply x → t.closed = false := by
  obtain ⟨_,closed,same,_⟩ := State.received_monitors ok
  exact ⟨same,fun _ h => by rw [closed,h]; rfl⟩

end LeanGtk.X11.Client
