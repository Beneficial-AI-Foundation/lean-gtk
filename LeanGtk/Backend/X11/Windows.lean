import LeanGtk.Backend.X11.Session
import LeanGtk.Backend.X11.InputMethod
import LeanGtk.Backend.X11.Pointer
import LeanGtk.Backend.X11.Scale
import LeanGtk.Backend.X11.XdndWire
import LeanGtk.Backend.X11.WmState
import LeanGtk.Backend.X11.Shm
import LeanGtk.App.WindowRoster

/-!
# Multiple top levels on one X11 connection (Plan.md §3.4, §4.10 B-2 through B-8)

Send Startup.begin once. Feed the setup reply to `connect`, then alternate
`poll` and `receive` on a single ordered stream. Commit a polled state only
when the whole packet is queued. A forced barrier keeps its displaced job.
Wait for input when the sequence queue or retirement fence blocks writing.

When `ready`, start the application with the negotiated scale and pixels.
Open one slot at a time in roster order when `canOpen`. Wait for its MapWindow
write before submitting that slot's frames. Use the entire owner, including
birth, throughout. A failed application submission leaves the caller's state
intact. Drain queued jobs and retry on capacity pressure. A poll or receive
error ends the stream, just as in Session. Finish closing by receiving the
final GetInputFocus reply before dropping the transport.

When using selections, call selectionTick before input and at selectionDeadline.
Interleave pollSelection with the ordinary poll on this same stream, including
after a completion. A requestor may still need retirement or a mask reset.
Keep the queues separate so foreign operations never enter the ordinary guard.

For file handlers call setXdnd after mapping and on registration changes.
Drive negotiation at xdndOwner? using the latest committed file targets.
Advance xdndTick before each packet and include xdndDeadline in host wakes.
Interleave pollXdnd with poll and pollSelection, including cleanup packets.

To draw through shared memory call allowSharing before the first poll, and prepare in place
of present. If prepare returns a frame, copy its fills and then call presentShared. Send the
batch of attach when attachable. Any failure on either side selects PutImage for the rest of
the connection.

To be paced by the display call allowPacing before the first poll and receivePaced in place of
receiveBatches. Call startPacing when pacable. While `ticker` names a window, requestRefresh
asks it for one completion, which receivePaced returns. When the ticker changes, no earlier
request is ever answered. Any refusal ends the pacing for the rest of the connection.

With `Startup.Config.xkb` the discovery also turns XKB on (docs/requests-plan-2.md §4.2):
QueryExtension with the first questions, then UseExtension, then after a positive answer
SelectEvents, and only then the first request for the key tables. No window exists before these
tables are there. So no key event can reach us between the server's switch to the new event state
and a table that reads it, and no change of the layout is missed in between.
-/

namespace LeanGtk.X11.MultiSession
open Wire Bytes
open Ids (Handle)
open WindowRoster (Owner)

variable {lim : Limits}

/-- One mapped generation and its own translation history. The keymap is
shared but held keys, repeat detection, geometry and GC are window local. -/
structure Slot where
  owner : Owner
  translation : Translate.State
  gc : Handle
  policy : WmState.State
  title : String
  logicalSize : Size
  /-- Inner origin in root pixels, once placement is known. -/
  origin : Option IPoint := none
  private reparented : Bool := false
  private locating : Bool := false
  private movedAgain : Bool := false
  private requested : Option Scale := none
  mapped : Bool := true
  closing : Bool := false

/-- The window that is asked for refreshes, with the event context that receives its answers. -/
structure Refresher where
  owner : Owner
  context : Handle
  ticker : PresentExt.Ticker
  deriving DecidableEq

/-- The exact resource generation to use on property and pixel submissions. -/
def Slot.window (w : Slot) : Handle := w.translation.window

private structure Opening where
  owner : Owner
  title : String
  options : WindowOptions
  size : Size

private inductive Ticket where
  | atoms | dpi | big | keys | modifiers | retire (owner : Owner) | finish
  | randr | version | monitors
  | origin (owner : Owner) (window : Handle)
  | shm | shmVersion
  | present | presentVersion
  | xkb
  | symbols

-- A queued request already covers new changes. Only a change after the
-- write can require another read, regardless of the number of such events.
private inductive MonitorRead where
  | idle | queued | awaiting (serial : Nat) | superseded (serial : Nat)

private inductive After where
  | ordinary | colormap | window | gc (window : Handle)
  | mapped (gc : Handle) (policy : WmState.State)
  | shared (owner : Owner) (put : Shm.Put)
  | context (owner : Owner) (ext : PresentExt.Extension) (window : Handle)
  | wait (ticket : Ticket)

private structure Job where
  op : Sequence.Operation
  auth : List Handle := []
  owner : Option Owner := none
  after : After := .ordinary

private structure Refresh where
  revision : Nat
  keys : Option ReplyData := none
  symbols : Option XkbMap.SymMap := none

/-- Connection state. Only the client holds request serials, resource IDs
and the atom cache. The recent keys bound duplicate-open checks to one
generation. Deferred events retain their original XID birth. -/
structure State (lim : Limits) where
  client : Client.State lim
  config : Startup.Config
  /-- Host override or Xft fallback, independent of the latest monitor data. -/
  scale : Scale := .one
  /-- Last complete, unsuperseded RandR snapshot. Absence is normal. -/
  monitors : Option RandR.Snapshot := none
  private monitorRead : MonitorRead := .idle
  private initialScale : Option Scale := none
  slots : List Slot := []
  colormap : Option Handle := none
  closing : Bool := false
  selections : SelectionWire.State lim := {}
  drops : XdndWire.State lim := {}
  private discovered : Bool := false
  private jobs : List Job := []
  private tickets : List (Nat × Ticket) := []
  private keymap : Option Keymap := none
  private revision : Nat := 0
  private refresh : Option Refresh := none
  /-- Answers to `XkbGetMap` that were refused, by the decoder or because keycodes of the setup were
  missing, and errors for the request. Each left the core table in use. -/
  refusedMaps : Nat := 0
  -- One bit per buffered message records an intervening map refresh.
  private deferred : Array (Client.Message × Bool) := #[]
  private opening : Option Opening := none
  private latest : Nat := 0
  private recent : List WindowKey := []
  private retiring : Bool := false
  /-- The host grants shared memory and nothing has refused it yet. -/
  sharing : Bool := false
  /-- Shared memory by window. Only windows that were drawn are listed. -/
  shares : List (Owner × Shm.Share lim) := []
  /-- Segments that the host may close. -/
  released : List UInt32 := []
  /-- The host wants to be paced by the display and nothing has refused it yet. -/
  pacing : Bool := false
  /-- The window that answers, once its events are selected. -/
  ticker : Option Refresher := none

/-- Let this connection ask for the Present extension. Without this call no such request is ever
sent. -/
def State.allowPacing (s : State lim) : State lim := {s with pacing := true}

/-- Let this connection ask for MIT-SHM. Without this call no such request is ever sent. -/
def State.allowSharing (s : State lim) : State lim := {s with sharing := true}

/-- Discovery is complete. Existing windows can still receive input while
a new one is being allocated or a previous window is retiring. -/
def State.ready (s : State lim) : Bool :=
  s.discovered && !s.closing && !s.client.closed

/-- While held, only the watch and the X11 packet decoder may progress. -/
def State.critical (s : State lim) : Bool := s.client.settings.any (·.critical)

/-- Current stand-alone XSETTINGS layer for desktop appearance resolution. -/
def State.preferences (s : State lim) : XSettings.Preferences :=
  (s.client.settings.map (·.preferences)).getD {}

/-- Start after ordinary setup, never during teardown. -/
def State.settingsWritable (s : State lim) : Bool :=
  s.ready && s.client.settings.any (·.writable s.client.seq)

/-- Commit all packets with their sequence numbers in one transport batch. -/
def State.pollSettings (s : State lim) : Result (Option (State lim × ByteArray)) := do
  if !s.settingsWritable then return none
  let some (client,bytes) ← s.client.pollSettings | return none
  return some ({s with client},bytes)

/-- The owner waiting for CreateWindow, GC, properties or MapWindow. -/
def State.opening? (s : State lim) : Option Owner := s.opening.map (·.owner)

/-- Number of typed requests awaiting submission, including a displaced job. -/
def State.pending (s : State lim) : Nat := s.jobs.length

/-- The next write is possible without a read or external application action. -/
def State.writable (s : State lim) : Bool :=
  !s.client.closed && !s.retiring && !s.client.seq.locked && !s.jobs.isEmpty &&
    s.client.seq.count < Sequence.capacity lim

/-- Opening consumes two local IDs. Do it between batches, after outstanding
releases and the initial keyboard snapshot are acknowledged. -/
def State.canOpen (s : State lim) : Bool :=
  s.ready && s.opening.isNone && s.jobs.isEmpty && !s.retiring && s.refresh.isNone &&
    !s.selections.reserving

/-- A mapped, accepting slot. A requested close revokes it immediately. -/
def State.lookup (s : State lim) (o : Owner) : Option Slot :=
  if s.ready then s.slots.find? (fun w => w.owner == o && !w.closing) else none

/-- Current dimensions for a mapped window in the connection's byte order. -/
def State.raster (s : State lim) (o : Owner) : Result Presentation.Target := do
  let some slot := s.lookup o | throw (.notFound "unmapped X11 window")
  Startup.target lim slot.logicalSize slot.translation.scale s.client.choice.pixels

private def State.replace (s : State lim) (slot : Slot) : State lim :=
  {s with slots := s.slots.map fun w => if slot.owner == w.owner then slot else w}

/-- Shared initial layout and creation scale. Later placement changes affect
only the corresponding slot and leave the original Xft fallback intact. -/
def State.openingScale (s : State lim) : Scale := s.initialScale.getD s.scale

private def State.resolve (s : State lim) (bounds : Option IRect) : Scale :=
  MonitorScale.resolve s.config.scale s.scale ((s.monitors.map (·.monitors)).getD #[]) bounds

private def State.reconsider (s : State lim) (w : Slot) : Slot :=
  let current := w.translation.scale
  let bounds := w.origin.map fun p =>
    (⟨p.x,p.y,p.x + current.edge w.logicalSize.w,p.y + current.edge w.logicalSize.h⟩ : IRect)
  let desired := s.resolve bounds
  {w with requested := if w.closing || w.locating || current == desired then none else some desired}

/-- Pending monitor work is coalesced per owner. Drain already translated
inputs first. Input coordinates switch only after a successful publication. -/
def State.scaleChange? (s : State lim) : Option (Owner × Scale) := do
  guard s.ready
  s.slots.findSome? fun w => if w.closing then none else w.requested.map (w.owner,·)

/-- Consume the request once, including when publication reports an error. -/
def State.takeScale (s : State lim) : Option (State lim × Owner × Scale) := do
  let (o,value) ← s.scaleChange?
  let w ← s.lookup o
  return (s.replace {w with requested := none},o,value)

/-- Install the exact scale that produced a committed frame, keeping the
device extents unchanged for hit testing and subsequent monitor selection. -/
def State.installScale (s : State lim) (o : Owner) (scale : Scale) : State lim := Id.run do
  let some w := s.lookup o | return s
  let old := w.translation.scale
  if old == scale then return s
  let convert := fun l => Len.ofRat ((old.edge l : Rat) / scale.factor)
  return s.replace {w with
    translation.scale := scale
    logicalSize := ⟨convert w.logicalSize.w,convert w.logicalSize.h⟩}

/-- Whether these requests may wait too: there is a place for each, and each carries at most `displayReply`
bytes. A larger one could not be sent. -/
private def State.room (s : State lim) (jobs : List Job) : Result Unit := do
  lim.check .eventQueue (s.pending + jobs.length)
  lim.check .displayReply (jobs.foldl (fun n j => max n j.op.payload) 0)

private def State.add (s : State lim) (jobs : List Job) (front := false) : Result (State lim) := do
  s.room jobs
  return {s with jobs := if front then jobs ++ s.jobs else s.jobs ++ jobs}

private def wait (op : Sequence.Operation) (ticket : Ticket) : Job :=
  {op,after := .wait ticket}

private def properties (o : Owner) (h : Handle) (ops : List WindowRequest) : List Job :=
  ops.map fun op => {op := .window op,auth := [h],owner := some o}

/-- Start discovery on a fresh established connection, with no windows. -/
def start (cfg : Startup.Config) (client : Client.State lim) : Result (State lim) := do
  let names := WmState.startupAtoms ++ if cfg.xsettings then SettingsWatch.names cfg.screen else []
  let jobs := names.mapIdx fun i name =>
    let op := Sequence.Operation.window (.internAtom false name)
    if i+1 == names.length then wait op .atoms else {op}
  let s : State lim := {client,config := cfg}
  s.add jobs

/-- A partial setup requires additional bytes, a complete one retains its tail. -/
inductive SetupProgress (lim : Limits) where
  | need (additional : Nat)
  | ready (state : State lim) (next : Reader)

/-- Consume exactly the setup reply for a new multi-window session. -/
def connect (lim : Limits) (cfg : Startup.Config) (r : Reader) : Result (SetupProgress lim) := do
  let need ← Client.setupNeed lim r
  if need > 0 then return .need need
  let (client,next) ← Client.connect lim r cfg.screen
  return .ready (← start cfg client) next

private def State.reload (s : State lim) : Result (State lim) := do
  if s.refresh.isSome || s.closing then return s
  let [keys,mods] := Translate.requests s.client.info
    | throw (.protocol "X11" "missing keyboard requests")
  let t := {s with refresh := some {revision := s.revision}}
  -- On a connection with XKB, `SelectEvents` has been queued or sent before this.
  let symbols := match s.client.xkb.version,s.client.xkb.extension? with
    | some _,some ext =>
      let info := s.client.info
      [wait (.keySymbols ext info.minKeycode info.maxKeycode) .symbols]
    | _,_ => []
  -- The core table is the first request and the modifier table the last. If the layout changes after
  -- the server handled the first, its notice comes before the last answer, which is then not used
  -- (`keyboard`, `install`). So a table is never made from answers for different layouts.
  t.add (wait keys .keys :: symbols ++ [wait mods .modifiers])

-- The keyboard has been settled with the server. The key tables come last.
private def State.allocate (s : State lim) : Result (State lim) := do
  let c := s.client.choice
  if c.defaultColormap?.isSome then return ← s.reload
  s.add [{op := .window (.createColormap 0 0 c.screen.root c.visual.id),after := .colormap}]

private def State.discover (s : State lim) : Result (State lim) := do
  let some ext := s.client.xkb.extension? | s.allocate
  s.add [wait (.xkb ext .useExtension) .xkb]

-- After the answer to UseExtension. Without a positive one nothing else is asked.
private def State.settle (s : State lim) : Result (State lim) := do
  if s.client.xkb.version.isNone then return ← s.allocate
  let some ext := s.client.xkb.extension? | s.allocate
  (← s.add [{op := .xkb ext .selectEvents}]).allocate

/-- Queue a fresh top level. Use monotonically increasing roster generations
and the same default logical size as the application. A key may be reused
only under a newer birth and after retirement. -/
def State.openWindow (s : State lim) (o : Owner) (title : String)
    (options : WindowOptions := {}) : Result (State lim) := do
  if !s.canOpen then throw (.invalidArgument "wait for X11 discovery or pending window operations")
  if o.birth < s.latest || (o.birth == s.latest && s.recent.contains o.key) ||
      s.slots.any (fun w => w.owner.key == o.key) then
    throw (.invalidArgument "stale or duplicate window")
  let recent := if s.latest == o.birth then s.recent else []
  lim.check .eventQueue (recent.length+1)
  if 2*lim.children < s.slots.length+1 then throw (.limitExceeded .children (s.slots.length+1) (2*lim.children))
  if let .named name := o.key then lim.check .paragraphBytes name.utf8ByteSize
  -- Probe the actual (possibly sparse) grant for both IDs before committing
  -- either create. Throw the provisional handles away. Only poll mints them.
  let serial := s.client.seq.next
  let (ids,w) ← s.client.ids.create serial .window s.colormap.toList
  let _ ← ids.create (serial+1) .gc [w]
  let c := s.client.choice
  let some cmap := (s.colormap.map (·.id)) <|> c.defaultColormap?
    | throw (.protocol "X11" "missing colormap")
  let g ← WmState.opening lim s.config s.openingScale options c.pixels
  lim.check .paragraphBytes title.utf8ByteSize
  if title.contains (Char.ofNat 0) then throw (.invalidArgument "NUL in X11 title")
  let job : Job := {
    op := .window (Startup.window c g.target cmap),auth := s.colormap.toList,
    owner := some o,after := .window}
  return { (← s.add [job]) with
    opening := some ⟨o,title,options,g.logical⟩,latest := o.birth,recent := o.key :: recent}

private def State.setShare (s : State lim) (o : Owner) (share : Shm.Share lim) : State lim :=
  {s with shares := (o,share) :: s.shares.filter (·.1 != o)}

private def State.advance (s : State lim) (job : Job) (write : Client.Write lim) :
    Result (State lim) := do
  let s := {s with client := write.state}
  match job.after with
  | .ordinary => return s
  | .wait ticket =>
    lim.check .eventQueue (s.tickets.length+1)
    let fence := match ticket with | .retire _ => true | _ => false
    let monitorRead := match ticket with | .monitors => MonitorRead.awaiting write.out.sent.serial | _ => s.monitorRead
    return {s with tickets := (write.out.sent.serial,ticket) :: s.tickets,retiring := fence,monitorRead}
  | .colormap =>
    let some h := write.created | throw (.protocol "X11" "colormap creation failed")
    State.reload {s with colormap := some h}
  | .window =>
    let some h := write.created | throw (.protocol "X11" "window creation failed")
    s.add [{op := .graphics (Startup.copyGC h),auth := [h],owner := job.owner,after := .gc h}] true
  | .gc h =>
    let some gc := write.created | throw (.protocol "X11" "GC creation failed")
    let some a := s.opening | throw (.protocol "X11" "missing opening")
    let plan ← WmState.initial s.client h {s.config with title := a.title} s.openingScale a.options
    let map : Job := {
      op := .window (.mapWindow h.id),auth := [h],owner := some a.owner,after := .mapped gc plan.state}
    s.add (properties a.owner h plan.requests ++ [map]) true
  | .shared o put =>
    let some share := s.shares.lookup o | throw (.protocol "MIT-SHM" "missing segments")
    return s.setShare o (← share.put put write.out.sent.serial)
  | .context o ext window =>
    let some context := write.created | throw (.protocol "Present" "event context creation failed")
    return {s with ticker := some ⟨o,context,⟨ext,context.id,window.id⟩⟩}
  | .mapped gc policy =>
    let some a := s.opening | throw (.protocol "X11" "missing map owner")
    let tr : Translate.State := {
      window := policy.window,scale := s.openingScale,keymap := s.keymap,revision := s.revision}
    let slot : Slot := {
      owner := a.owner,translation := tr,gc,policy,title := a.title,logicalSize := a.size}
    return {s with slots := s.slots ++ [slot],opening := none}

/-- A complete packet, optionally associated with an application owner.
A synchronization packet never reports a creation or completed map. -/
structure Write (lim : Limits) where
  state : State lim
  bytes : ByteArray
  serial : Nat
  owner : Option Owner
  created : Option Handle
  retry : Bool
  mapped : Bool

/-- Advance a single request. A barrier replaces the original job only on
the wire. Its queue entry and all per-window state remain intact. -/
def State.poll (s : State lim) : Result (Option (Write lim)) := do
  if !s.writable then return none
  let job :: tail := s.jobs | return none
  -- Only the clipboard asks for a selection. Its request is marked, and it never waits here.
  if job.op.claims then .error (.protocol "X11" "selection request in the ordinary queue") else
  let some w ← s.client.issue job.op job.auth | return none
  let next ← if w.retry then pure {s with client := w.state}
    else State.advance {s with jobs := tail} job w
  let mapped := match job.after with | .mapped .. => !w.retry | _ => false
  return some ⟨next,w.bytes,w.out.sent.serial,if w.retry then none else job.owner,w.created,w.retry,mapped⟩

private def State.active (s : State lim) (o : Owner) : Result Slot := do
  if s.opening.isSome then throw (.invalidArgument "wait for pending X11 map")
  let some slot := s.lookup o | throw (.notFound "stale or unmapped X11 window")
  return slot

/-- Queue a checked copy or paste for a mapped roster owner. A second
submission must wait for takeSelection and any outstanding cleanup. -/
def State.submitSelection (s : State lim) (owner : Owner) (tag : Nat)
    (channel : Clipboard.Channel) (command : SelectionWire.Command lim) : Result (State lim) := do
  let slot ← s.active owner
  if s.drops.discovering s.client then XdndWire.State.checkNames s.client true
  let selections ← s.selections.submit s.client owner slot.window tag channel command
  return {s with selections}

/-- Consume one outcome once. Compare the complete roster generation and
task tag before resuming an application continuation. -/
def State.takeSelection (s : State lim) : Option (SelectionWire.Completion lim × State lim) := do
  let completion ← s.selections.completion
  return (completion,{s with selections.completion := none})

/-- First host-clock deadline, independent of X timestamps and X input. -/
def State.selectionDeadline (s : State lim) : Option Nat := s.selections.deadline

/-- Give up a claim whose request was replaced before its first byte. -/
def State.withdrawClaim (s : State lim) (serial : Nat) : State lim :=
  {s with selections := s.selections.withdraw serial}

/-- Expire stalled transactions even when the server sends no more input. -/
def State.selectionTick (s : State lim) (now : Nat) : State lim :=
  let (selections,client) := s.selections.tick s.client now
  {s with selections,client}

/-- A separate readiness bit for the typed clipboard and peer queue. -/
def State.selectionWritable (s : State lim) : Bool :=
  s.ready && !s.retiring && s.selections.writable s.client

/-- An indivisible selection commit. The evidence binds the exact bytes to
the same client that emitted the last ordinary window operation. -/
structure SelectionWrite (s : State lim) where
  state : State lim
  sent : Sequence.Sent
  submitted : SelectionWire.Submitted s.client state.client sent

/-- Queue one selection packet, preserving the original phase on a barrier.
The ordinal and retry flag are sent.serial and sent.entry.sync. -/
def State.pollSelection (s : State lim) : Result (Option (SelectionWrite s)) := do
  if !s.selectionWritable then return none
  let some w ← s.selections.poll s.client | return none
  return some ⟨{s with client := w.client,selections := w.state},w.sent,w.submitted⟩

/-- The classification survives wrapping the exact shared-client packet. -/
theorem SelectionWrite.sets_iff {s : State lim} (w : SelectionWrite s) :
    SelectionWire.setsOwner w.sent = true ↔
      SelectionWire.Ownership s.client w.state.client w.sent :=
  w.submitted.sets_iff

/-- Selections occupy exactly one position in the shared sequence queue. -/
theorem SelectionWrite.checked {s : State lim} (w : SelectionWrite s) :
    w.sent.serial = s.client.seq.next ∧ w.state.client.seq = w.sent.state ∧
    w.state.client.seq.count ≤ lim.eventQueue ∧
    w.state.client.seq.pending = s.client.seq.pending ++ [w.sent.entry] :=
  SelectionWire.Write.checked (c := s.client)
    ⟨w.state.selections,w.state.client,w.sent,w.submitted⟩

/-- Enable the receive-only XDND path for one exact roster lifetime.
Disabling revokes immediately even before the property deletion is sent. -/
def State.setXdnd (s : State lim) (owner : Owner) (enabled : Bool) : Result (State lim) := do
  let some w := s.lookup owner | throw (.notFound "stale XDND target")
  let (drops,client) ← s.drops.configure s.client w.window enabled (!s.selections.available)
  return {s with drops,client}

/-- Current live recipient for the next negotiation or completion. -/
def State.xdndOwner? (s : State lim) : Option Owner := do
  guard s.ready
  let h ← s.client.xdnd.window?
  let w ← s.slots.find? fun w => w.window == h && w.mapped && !w.closing
  guard (s.drops.enabled h)
  return w.owner

/-- Absolute host nanoseconds, independent of server timestamp wrap. -/
def State.xdndDeadline (s : State lim) : Option Nat := s.drops.deadline

/-- Call before consuming a packet and on the earliest deadline. -/
def State.xdndTick (s : State lim) (now : Nat) : State lim :=
  let (drops,client) := s.drops.tick s.client now
  {s with drops,client}

private def localPoint (slot : Slot) (x y : Int16) : Option Point := do
  let logical := fun v : Int16 => Len.ofRat ((v.toInt : Rat) / slot.translation.scale.factor)
  let p : Point := ⟨logical x,logical y⟩
  guard (x ≥ 0 && y ≥ 0 && p.x < slot.logicalSize.w && p.y < slot.logicalSize.h)
  return p

/-- Drive one pending transition at the current presentation. Drain a busy
machine first. Use its fresh fileTargets for this owner and repeat until
none. On delivery, atomically commit this session with Machine.fileDrop
and resume the machine before sending Finished. Set repair only once per
presentation, including before retrying a deferred Status. -/
def State.driveXdnd {μ : Type} (s : State lim) (owner : Owner)
    (targets : Route.FileTargets μ lim) (repair := false) :
    Option (State lim × Option (FileDrop.Drop lim)) := do
  guard (s.xdndOwner? == some owner)
  let slot ← s.lookup owner
  let ctx : Xdnd.Context μ lim :=
    ⟨⟨owner,slot.window⟩,targets.tree,targets.accepts,s.drops.now,lim.activationWindow⟩
  let out ← s.drops.drive s.client ctx (localPoint slot) repair
  return ({s with client := out.client,drops := out.state},out.delivery)

/-- The exact presentation, address and clock used by the session witnessed
completion of a matching ticket originating at an earlier accepted Drop. -/
theorem State.driveXdnd_completed {μ : Type} (s t : State lim) (owner : Owner)
    (targets : Route.FileTargets μ lim) (repair : Bool) (d : FileDrop.Drop lim)
    (ok : s.driveXdnd owner targets repair = some (t,some d)) :
    s.xdndOwner? = some owner ∧ ∃ slot before e r,
      s.lookup owner = some slot ∧ Xdnd.Delivered
        ⟨⟨owner,slot.window⟩,targets.tree,targets.accepts,s.drops.now,lim.activationWindow⟩
          before e d r ∧ XdndPeer.Origin lim r := by
  simp only [driveXdnd,bind,Option.bind,pure,guard] at ok
  split at ok <;> try contradiction
  rename_i ownerEq
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i slot lookup
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i out applied
  simp only [Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨before,e,r,done⟩ := out.completed d ok.2
  split at ownerEq <;> try contradiction
  exact ⟨eq_of_beq (by assumption),slot,before,e,r,lookup,done⟩

/-- Repair may update the session, but cannot complete an application drop. -/
theorem State.driveXdnd_repair {μ : Type} (s t : State lim) (owner : Owner)
    (targets : Route.FileTargets μ lim) (delivery : Option (FileDrop.Drop lim))
    (ok : s.driveXdnd owner targets true = some (t,delivery)) : delivery = none := by
  simp only [driveXdnd,bind,Option.bind,pure] at ok
  split at ok <;> try contradiction
  dsimp only at ok
  split at ok <;> try contradiction
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i out applied
  cases ok
  exact s.drops.repair_empty _ _ _ out applied

private def State.allowRequestor (s : State lim) : Bool :=
  s.opening.isNone && !s.selections.reserving

/-- Independent readiness on the shared serial queue. Never consume an ID
reserved for a clipboard read or top-level creation. -/
def State.xdndWritable (s : State lim) : Bool :=
  s.ready && !s.retiring && s.drops.writable s.client s.allowRequestor

/-- The emitted packet and exact successor on the same connection. -/
structure XdndWrite (s : State lim) where
  state : State lim
  sent : Sequence.Sent
  submitted : XdndWire.Submitted s.client state.client sent

/-- Poll while writable, including after an owner closes to retire any
abandoned requestor. A forced synchronization retains all continuations. -/
def State.pollXdnd (s : State lim) : Result (Option (XdndWrite s)) := do
  if !s.xdndWritable then return none
  let some w ← s.drops.poll s.client s.allowRequestor | return none
  return some ⟨{s with client := w.client,drops := w.state},w.sent,w.submitted⟩

/-- Each simultaneous clipboard, XDND and ordinary request has its own
serial. Even forced barriers consume exactly one bounded queue slot. -/
theorem XdndWrite.checked {s : State lim} (w : XdndWrite s) :
    w.sent.serial = s.client.seq.next ∧ w.state.client.seq = w.sent.state ∧
    w.state.client.seq.count ≤ lim.eventQueue ∧
    w.state.client.seq.pending = s.client.seq.pending ++ [w.sent.entry] :=
  XdndWire.Write.checked (c := s.client) ⟨w.state.drops,w.state.client,w.sent,w.submitted⟩

-- Process map visibility before deferred keymap replay. A hidden window
-- cannot accept a fresh Enter, a late property or an already queued Drop.
private def State.observeXdnd (s : State lim) (msg : Client.Message) : Result (State lim) := do
  let mut s := s
  if let .window h _ e := msg then
    if !e.sent then
      let mapped := match e.data with
        | .unmap .. => some false
        | .map .. => some true
        | _ => none
      if let some value := mapped then
        s := {s with slots := s.slots.map fun w =>
          if w.window == h then {w with mapped := value} else w}
  let client := if s.client.xdnd.window?.isSome && s.xdndOwner?.isNone then
      s.client.cancelXdnd else s.client
  let (drops,client) ← s.drops.receive client msg
  return {s with drops,client}

/-- The live window of an owner, for requests about its cursor. -/
def State.windowOf (s : State lim) (o : Owner) : Option Handle := (s.lookup o).map (·.window)

/-- A request about cursors can be sent now. As for the others beside the ordinary queue, no ID is
taken that a clipboard read or a new window has reserved. At the end nothing is reserved any more. -/
def State.pointable (s : State lim) (ending : Bool) : Bool :=
  s.ready && !s.retiring && !s.client.seq.locked &&
    s.client.seq.count < Sequence.capacity lim && (ending || s.allowRequestor)

/-- After a refused request that nothing here depends on. The client has already matched the error
to its request, and only the connection stays open. -/
def State.spared (s : State lim) (client : Client.State lim) : State lim :=
  {s with client := {client with closed := false}}

/-- Queue changed title encodings, device size hints and a mapped EWMH
request as one operation. The remembered intent includes queued writes. -/
def State.update (s : State lim) (o : Owner) (title : String) (options : WindowOptions) :
    Result (State lim) := do
  let slot ← s.active o
  let names ← if title == slot.title then pure [] else Icon.title s.client.atoms slot.window title
  for req in names do
    let _ ← req.encode lim s.client.caps
  let p ← WmState.mapped s.client slot.policy slot.translation.scale options
  let next ← s.add (properties o slot.window (names ++ p.requests))
  return next.replace {slot with title,policy := p.state}

/-- Upload a single frame to the owner's drawable and matching GC. Reject
the whole submission on incompatible pixels or insufficient job capacity. -/
def State.present (s : State lim) (o : Owner) (ops : Array PresentOp) : Result (State lim) := do
  let slot ← s.active o
  let target := Present.Target.ofChoice s.client.choice s.client.caps slot.window.id slot.gc.id
  let requests ← Session.frameRequests lim target s.pending ops
  s.add (requests.map fun req =>
    {op := .graphics req,auth := [slot.window,slot.gc],owner := some o})

/-- The negotiated extension, while shared memory may be used. -/
def State.shareable? (s : State lim) : Option Shm.Extension :=
  if s.sharing then s.client.shm.ready? else none

/-- Nothing uses the segments from now on. The host may close them, also when requests that
name them are still queued: the server has its own mapping. -/
private def State.unshare (s : State lim) : State lim :=
  {s with
    sharing := false,shares := s.shares.map fun x => (x.1,x.2.refuse)
    released := s.released ++ s.shares.flatMap fun x =>
      if x.2.refused then [] else x.2.handles.map Handle.id}

private def detaching (s : State lim) (o : Owner) (handles : List Handle) : List Job :=
  match s.client.shm.ready? with
  | none => []
  | some ext => handles.map fun h =>
    {op := .shm ext (.detach h.id),auth := [h],owner := some o}

/-- Submit a frame through the window's segments if they are ready, else as `present` does.
A returned frame is not queued yet. Its bytes must reach the segments first. -/
def State.prepare (s : State lim) (o : Owner) (ops : Array PresentOp) :
    Result (State lim × Option (Shm.Frame Owner)) := do
  if s.shareable?.isNone then return (← s.present o ops,none)
  let slot ← s.active o
  let raster ← s.raster o
  let (share,old) := ((s.shares.lookup o).getD Shm.Share.empty).frame raster.w raster.h
  let s := {s with released := s.released ++ old.map Handle.id}
  let target := Present.Target.ofChoice s.client.choice s.client.caps slot.window.id slot.gc.id
  match share.plan target ops.toList with
  | some (share,uploads) => return (s.setShare o share,some ⟨o,ops,uploads⟩)
  | none =>
    let s ← (s.setShare o share).add (detaching s o old)
    return (← s.present o ops,none)

/-- The pixels that a frame for the segments stands for are at most four bytes for each pixel of the largest
surface. -/
theorem State.prepare_pixels {s t : State lim} {o : Owner} {ops : Array PresentOp} {f : Shm.Frame Owner}
    (ok : s.prepare o ops = .ok (t,some f)) :
    (f.uploads.map (·.bytes.size)).sum ≤ 4*(lim.side*lim.side) := by
  simp only [prepare,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · split at ok <;> cases ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok
  · rename_i planned
    cases ok
    exact Shm.Share.plan_few planned
  · split at ok <;> try contradiction
    split at ok <;> cases ok

/-- Without the grant, the extension or after a refusal, a frame is exactly `present`. -/
theorem State.prepare_reference (s : State lim) (o : Owner) (ops : Array PresentOp)
    (h : s.shareable? = none) : s.prepare o ops = (s.present o ops).map (·,none) := by
  simp only [prepare,h,Option.isNone_none,↓reduceIte,bind,Except.bind,pure,Except.pure]
  cases s.present o ops <;> rfl

/-- A frame for the segments was planned as a whole by the window's own share, for the
window's own drawable and context. -/
theorem State.prepare_frame (s t : State lim) (o : Owner) (ops : Array PresentOp)
    (f : Shm.Frame Owner) (ok : s.prepare o ops = .ok (t,some f)) :
    f.owner = o ∧ f.ops = ops ∧ ∃ (slot : Slot) (share next : Shm.Share lim),
      s.lookup o = some slot ∧ t.shares.lookup o = some next ∧
      share.plan (.ofChoice s.client.choice s.client.caps slot.window.id slot.gc.id) ops.toList =
        some (next,f.uploads) := by
  simp only [prepare,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · split at ok <;> cases ok
  split at ok <;> try contradiction
  rename_i slot active
  split at ok <;> try contradiction
  split at ok
  · rename_i share uploads planned
    cases ok
    refine ⟨rfl,rfl,slot,_,share,?_,by simp [setShare],planned⟩
    simp only [State.active,bind,Except.bind,pure,Except.pure] at active
    split at active <;> try contradiction
    split at active <;> cases active
    assumption
  · split at ok <;> try contradiction
    split at ok <;> cases ok

/-- Queue the puts of a prepared frame after its bytes were copied. If the copy failed, use
PutImage for this frame and all later ones. -/
def State.presentShared (s : State lim) (f : Shm.Frame Owner) (copied : Bool) :
    Result (State lim) := do
  let slot ← s.active f.owner
  let share := (s.shares.lookup f.owner).getD .empty
  let some ext := s.shareable?.filter fun _ => copied
    | (s.unshare.setShare f.owner share.abandon).present f.owner f.ops
  s.add (f.uploads.map fun u =>
    {op := .shm ext u.request,owner := some f.owner,after := .shared f.owner u.put
     auth := slot.window :: slot.gc :: share.handles.filter (·.id == u.put.segment)})

/-- A window that should get segments, when all requests for them fit the queue at once. -/
def State.attachable? (s : State lim) : Option Owner := do
  guard (s.canOpen && s.shareable?.isSome && !s.client.seq.locked &&
    s.client.seq.count + Shm.segments + 2 < Sequence.capacity lim)
  (s.shares.find? fun x => x.2.wants && (s.lookup x.1).isSome).map Prod.fst

/-- One output batch that must stay whole and in order, with the segments it hands over. -/
structure Attach (lim : Limits) where
  state : State lim
  bytes : ByteArray
  blocks : List Shm.Block

private def State.attachWith (s : State lim) (ext : Shm.Extension) (o : Owner)
    (share : Shm.Share lim) : Result (Attach lim) := do
  let mut client := s.client
  let mut bytes := ByteArray.empty
  let mut made : Array (Handle × Nat) := #[]
  let mut blocks := #[]
  for _ in [:Shm.segments] do
    let some w ← client.issue (.shm ext (.attachFd 0)) | throw (.protocol "X11" "blocked attach")
    let some h := w.created | throw (.protocol "X11" "interrupted attach")
    client := w.state
    blocks := blocks.push ⟨bytes.size,h.id,4*share.width*share.height⟩
    bytes := bytes ++ w.bytes
    made := made.push (h,w.out.sent.serial)
  -- Attach has no reply. This answer proves that all of them succeeded.
  let some w ← client.issue (.window .getInputFocus) | throw (.protocol "X11" "blocked attach")
  let handles := made.toList.map Prod.fst
  let pool ← Shm.Pool.create lim ext share.width share.height (handles.map (·.id))
  let pool := made.foldl (fun p x => p.attach x.1.id x.2) pool
  return ⟨State.setShare {s with client := w.state} o (share.attach pool handles),
    bytes ++ w.bytes,blocks.toList⟩

/-- Create and attach the segments of one window. If that is impossible, nothing is sent and
the connection keeps to PutImage. -/
def State.attach (s : State lim) (o : Owner) : Attach lim :=
  let result := match s.shareable?,s.shares.lookup o with
    | some ext,some share => s.attachWith ext o share
    | _,_ => .error (.notFound "MIT-SHM window")
  match result with
  | .ok a => a
  | .error _ => ⟨s.unshare,.empty,[]⟩

/-- A mapped window that should be asked for refreshes from now on. There is one at a time,
since all windows share one frame clock. -/
def State.pacable? (s : State lim) : Option Slot := do
  guard (s.pacing && s.ticker.isNone && s.canOpen && s.client.present.ready?.isSome)
  s.slots.find? fun w => w.mapped && !w.closing

/-- Select the completion events of that window. The ticker exists once the request is sent. -/
def State.startPacing (s : State lim) : Result (State lim) := do
  let some w := s.pacable? | return s
  let some ext := s.client.present.ready? | return s
  s.add [{
    op := .present ext (.select 0 w.window.id true),auth := [w.window],owner := some w.owner
    after := .context w.owner ext w.window}]

/-- Ask for the next refresh under a serial of the frame clock. Without a ticker nothing is sent. -/
def State.requestRefresh (s : State lim) (serial : UInt32) : Result (State lim) := do
  let some r := s.ticker | return s
  let some w := s.lookup r.owner | return s
  s.add [{op := .present r.ticker.extension (r.ticker.request serial),auth := [w.window]
          owner := some w.owner}]

/-- Rearming presentation can enqueue work but does not restore a
consumed clipboard completion or otherwise change the selection state. -/
theorem State.requestRefresh_selections {s t : State lim} {serial : UInt32}
    (ok : s.requestRefresh serial = .ok t) : t.selections = s.selections := by
  simp only [requestRefresh,add,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals cases ok <;> rfl

-- The events end before their window. A server that refused them has nothing to end.
private def unpace (s : State lim) (w : Slot) : List Job :=
  match s.ticker.filter (·.owner == w.owner) with
  | none => []
  | some r => [{op := .present r.ticker.extension (r.ticker.select false)
                auth := [r.context,w.window],owner := some w.owner}]

private def State.release (s : State lim) (w : Slot) : Result (State lim) := do
  let handles := match s.shares.lookup w.owner with
    | some share => if share.refused then [] else share.handles
    | none => []
  let ending := unpace s w
  let s := {s with
    shares := s.shares.filter (·.1 != w.owner),released := s.released ++ handles.map (·.id)
    ticker := s.ticker.filter (·.owner != w.owner)}
  let jobs : List Job := detaching s w.owner handles ++ ending ++ [
    {op := .graphics (.freeGC w.gc.id),auth := [w.gc],owner := some w.owner},
    {op := .window (.destroyWindow w.window.id),auth := [w.window],owner := some w.owner},
    wait (.window .getInputFocus) (.retire w.owner)]
  let (selections,client) := s.selections.revoke s.client w.window
  let (drops,client) := s.drops.revoke client w.window
  return (← State.add {s with selections,drops,client} jobs).replace {w with closing := true}

/-- Revoke this owner immediately, with ordered release behind earlier
uploads. The connection and sibling windows stay available. -/
def State.closeWindow (s : State lim) (o : Owner) : Result (State lim) := do
  s.release (← s.active o)

-- Stage at most one additional release at a time during shutdown. This also
-- works at the resource-count limit, where all releases would not fit.
private def State.cleanup (s : State lim) : Result (State lim) := do
  if !s.closing || s.slots.any (·.closing) then return s
  if let w :: _ := s.slots then return ← s.release w
  let free : List Job := s.colormap.toList.map fun h =>
    {op := .window (.freeColormap h.id),auth := [h]}
  s.add (free ++ [wait (.window .getInputFocus) .finish])

/-- Graceful termination. Complete discovery and any pending MapWindow
first. A full job queue can be drained and the close retried. -/
def State.close (s : State lim) : Result (State lim) := do
  if s.closing || s.client.closed then return s
  if !s.ready || s.opening.isSome then throw (.invalidArgument "wait for X11 discovery and map")
  let destroy : List Job := s.drops.outstanding?.toList.map fun h =>
    {op := .window (.destroyWindow h.id),auth := [h]}
  lim.check .eventQueue (s.pending + destroy.length + 3)
  let s ← s.add destroy
  State.cleanup {s with
    closing := true,deferred := #[],selections := s.selections.disconnect,
    drops := {},client := s.client.cancelXdnd}

/-- The core table from a pair of replies, read with XKB exactly if this connection turned it on. -/
def State.coreTable? (s : State lim) (keys mods : ReplyData) : Option Keymap :=
  Keymap.ofReplies s.client.info.minKeycode s.client.info.maxKeycode keys mods
    s.client.xkb.ready?.isSome

/-- The key table. With XKB on and an answer to `XkbGetMap` it has the symbols by layout. Without one
of the two it is the core table. -/
def State.table? (s : State lim) (keys mods : ReplyData)
    (symbols : Option XkbMap.SymMap := none) : Option Keymap :=
  match s.client.xkb.ready?,symbols with
  | some _,some map =>
    Keymap.ofXkb s.client.info.minKeycode s.client.info.maxKeycode map mods <|>
      s.coreTable? keys mods
  | _,_ => s.coreTable? keys mods

private theorem State.table_bytes {s : State lim} {keys mods : ReplyData} {symbols : Option XkbMap.SymMap}
    {m : Keymap} (ok : s.table? keys mods symbols = some m) {n : Nat} (core : (Reply.mk 0 keys).size ≤ n)
    (exact_ : ∀ map, symbols = some map → map.wireSize ≤ n) : m.bytes ≤ n := by
  have plain {m : Keymap} (ok : s.coreTable? keys mods = some m) : m.bytes ≤ n := by
    unfold State.coreTable? at ok
    exact Nat.le_trans (Keymap.ofReplies_bytes ok) core
  unfold State.table? at ok
  split at ok
  · rcases Option.or_eq_some_iff.mp ((Option.orElse_eq_or ..).symm.trans ok) with ok | ⟨_,ok⟩
    · exact Nat.le_trans (Nat.le_of_eq (Keymap.ofXkb_bytes ok)) (exact_ _ rfl)
    · exact plain ok
  · exact plain ok

private def State.install (s : State lim) (r : Refresh) (mods : ReplyData) : Result (State lim) := do
  let some keys := r.keys | throw (.protocol "X11" "missing key mapping")
  let t := {s with refresh := none}
  if s.closing then return t
  if r.revision != s.revision then return ← t.reload
  let some map := t.table? keys mods r.symbols
    | throw (.protocol "X11" "invalid keyboard mapping pair")
  let slots := t.slots.map fun w =>
    {w with translation := {w.translation with
      keymap := some map,revision := r.revision,held := 0,released := none,compose := .idle}}
  return {t with slots,keymap := some map,discovered := true}

private def State.queryRandR (s : State lim) : Result (State lim) :=
  s.add [wait (.graphics RandR.query) .randr]

private def State.randr (s : State lim) (op : RandR.Operation) : Result Sequence.Operation := do
  let some ext := s.client.monitors.extension? | throw (.protocol "RandR" "missing discovery")
  return .randr ext s.client.choice.screen.root s.client.monitors.version op

private def State.invalidate (s : State lim) : Result (State lim) := do
  if s.closing then return s
  match s.monitorRead with
  | .queued | .superseded _ => return s
  | .awaiting n => return {s with monitorRead := .superseded n}
  | .idle =>
    let next ← s.add [wait (← s.randr .getMonitors) .monitors]
    return {next with monitorRead := .queued}

-- A window manager can put the client under a foreign frame. A real
-- ConfigureNotify then carries parent-relative coordinates. A synthetic
-- configure is only an invalidation, never a trusted position or resize.
private def State.locate (s : State lim) (w : Slot) : Result (State lim) := do
  if w.locating then return s.replace {w with movedAgain := true}
  let op := WindowRequest.translateCoordinates w.window.id s.client.choice.screen.root 0 0
  let job := wait (.window op) (.origin w.owner w.window)
  let t ← s.add [{job with auth := [w.window],owner := some w.owner}]
  return t.replace {w with locating := true,requested := none}

private def State.position (s : State lim) (w : Slot) (e : ServerEvent) : Result (State lim) := do
  if s.monitors.isNone || s.config.scale.isSome then return s.replace w
  match e.data with
  | .reparent _ _ parent .. =>
    if e.sent then return s.replace w
    s.locate {w with reparented := parent != s.client.choice.screen.root}
  | .configure _ _ _ g _ =>
    if e.sent || w.reparented || w.locating then return ← s.locate w
    let p : IPoint := ⟨g.x.toInt + g.border.toNat,g.y.toInt + g.border.toNat⟩
    return s.replace (s.reconsider {w with origin := some p})
  | .map .. =>
    if e.sent then return s.replace w
    if w.reparented then return ← s.locate w
    -- Startup.window creates a borderless child at (0,0) until configured.
    return s.replace (s.reconsider {w with origin := some (w.origin.getD ⟨0,0⟩)})
  | _ => return s.replace w

private def State.answer (s : State lim) (ticket : Ticket) (data : ReplyData) :
    Result (State lim) := do
  match ticket with
  | .atoms =>
    let dpi ← Wm.resourceQuery s.client
    let t ← if s.config.xsettings then do
        let w ← SettingsWatch.start s.client.info s.config.screen s.client.atoms
        pure {s with client.settings := some w}
      else pure s
    let t ← t.add ({op := Client.queryBig} ::
      (if t.config.xkb then [{op := Client.queryKeyboard}] else []) ++ [wait (.window dpi) .dpi])
    let t ← if t.sharing then t.add [wait (.graphics Shm.query) .shm] else pure t
    if t.pacing then t.add [wait (.graphics PresentExt.query) .present] else return t
  | .present =>
    let some ext := s.client.present.extension? | return {s with pacing := false}
    if s.closing then return s
    s.add [wait (.present ext .queryVersion) .presentVersion]
  | .presentVersion => return {s with pacing := s.pacing && s.client.present.ready?.isSome}
  | .shm =>
    let some ext := s.client.shm.extension? | return {s with sharing := false}
    if s.closing then return s
    s.add [wait (.shm ext .queryVersion) .shmVersion]
  | .xkb => s.settle
  | .shmVersion => return {s with sharing := s.sharing && s.client.shm.ready?.isSome}
  | .dpi =>
    let next := {s with scale := s.config.scale.getD (Wm.scale lim data)}
    let some opcode := s.client.big.opcode | return ← next.queryRandR
    next.add [wait (.graphics (.bigRequestsEnable opcode)) .big]
  | .big => s.queryRandR
  | .randr =>
    if s.client.monitors.extension?.isNone then return ← s.discover
    s.add [wait (← s.randr .queryVersion) .version]
  | .version =>
    if !s.client.monitors.version.any RandR.Version.supported then return ← s.discover
    let subscribed ← s.add [{op := ← s.randr (.selectInput true)}]
    subscribed.invalidate
  | .monitors => throw (.protocol "RandR" "expected monitor data")
  | .origin o h =>
    let some w := s.lookup o | return s
    if w.window != h then return s
    let slot := {w with locating := false,movedAgain := false}
    if w.movedAgain then return ← s.locate slot
    let .translated true _ x y := data | throw (.protocol "X11" "window outside selected root")
    return s.replace (s.reconsider {slot with origin := some ⟨x.toInt,y.toInt⟩})
  | .keys =>
    let some r := s.refresh | throw (.protocol "X11" "unexpected key mapping")
    return {s with refresh := some {r with keys := some data}}
  | .symbols =>
    let some r := s.refresh | throw (.protocol "X11" "unexpected key symbols")
    let .keySymbols answer := data | throw (.protocol "X11" "expected key symbols")
    let refused := {s with refusedMaps := s.refusedMaps + 1}
    let .ok map := answer | return refused
    if !map.covers s.client.info.minKeycode s.client.info.maxKeycode then return refused
    return {s with refresh := some {r with symbols := some map}}
  | .modifiers =>
    let some r := s.refresh | throw (.protocol "X11" "unexpected modifier mapping")
    s.install r data
  | .retire o =>
    let slots := s.slots.filter (·.owner != o)
    State.cleanup {s with slots,retiring := false}
  | .finish => return {s with client := s.client.close,colormap := none}

/-- A monitor delivery needs the absolute serial recorded both at submission
and on its outstanding session ticket. The bit marks a superseded read. -/
def State.monitorTicket? (s : State lim) (n : Nat) : Option Bool := do
  let some .monitors := s.tickets.lookup n | none
  match s.monitorRead with
  | .awaiting k => if n = k then some false else none
  | .superseded k => if n = k then some true else none
  | .idle | .queued => none

private def State.snapshot (s : State lim) (n : Nat) (data : RandR.Snapshot) : Result (State lim) := do
  let some stale := s.monitorTicket? n | throw (.protocol "RandR" "unexpected monitor serial")
  let next := {s with tickets := s.tickets.filter (·.1 != n),monitorRead := .idle}
  if s.closing then return next
  if stale then return ← next.invalidate
  let installed := {next with monitors := some data}
  if s.monitors.isNone then
    return ← State.discover {installed with initialScale := some (installed.resolve none)}
  return {installed with slots := installed.slots.map installed.reconsider}

private def State.response (s : State lim) (d : Sequence.Delivery) : Result (State lim) := do
  let n := d.state.acknowledged
  if let .reply ⟨_,.randr (.monitors data)⟩ := d.response then return ← s.snapshot n data
  let some ticket := s.tickets.lookup n | return s
  let .reply reply := d.response | throw (.protocol "X11" "window session request failed")
  State.answer {s with tickets := s.tickets.filter (·.1 != n)} ticket reply.data

/-- The key tables are there, or on their way. -/
def State.tabled (s : State lim) : Bool := s.discovered || s.refresh.isSome

/-- New key tables have been asked for and are not there yet. -/
def State.reloading (s : State lim) : Bool := s.refresh.isSome

-- The tables are out of date. If a request is on its way that the server had not yet seen when it
-- changed them, its answer already holds the change (`covered`). Else ask, now or after the answer.
private def State.remap (s : State lim) (covered : Bool) : Result (State lim) := do
  if !s.tabled then return s
  let rev := s.revision + 1
  let slots := s.slots.map fun w =>
    {w with translation := {w.translation with
      revision := rev,keymap := none,held := 0,released := none,compose := .idle}}
  let deferred := s.deferred.modify (s.deferred.size-1) fun x => (x.1,true)
  let refresh := if covered then s.refresh.map ({· with revision := rev}) else s.refresh
  State.reload {s with slots,revision := rev,keymap := none,deferred,refresh}

-- One change of the layout brings several of these events. An event with a serial below that of
-- the outstanding request was sent before the server handled the request. The request for the core
-- table stands for all of a refresh, because it is the first: what it answers, the later ones do too.
private def State.keyboard (s : State lim) (serial : Nat) : Result (State lim) := do
  if s.closing then return s
  let asked := s.tickets.any fun (n,t) => match t with | .keys => n ≤ serial | _ => false
  s.remap (s.refresh.any (·.keys.isNone) && !asked)

-- The client has taken an error for `UseExtension` as a negative answer.
private def State.unkeyed (s : State lim) : Result (State lim) := do
  let lost := fun (x : Nat × Ticket) =>
    match x.2 with | .xkb => x.1 ≤ s.client.seq.acknowledged | _ => false
  if s.tabled || !s.tickets.any lost then return s
  State.settle {s with tickets := s.tickets.filter (!lost ·)}

-- The client has survived an error for `XkbGetMap`. The core table that is on its way stays in use.
private def State.unmapped (s : State lim) : State lim :=
  let lost := fun (x : Nat × Ticket) =>
    match x.2 with | .symbols => x.1 ≤ s.client.seq.acknowledged | _ => false
  if s.tickets.any lost then
    {s with tickets := s.tickets.filter (!lost ·),refusedMaps := s.refusedMaps + 1}
  else s

-- With XKB on, this event still comes when one key is changed, beside those of XKB.
private def State.mapping (s : State lim) (n : Nat) (e : ServerEvent) : Result (State lim) := do
  if s.closing || e.sent || e.code != 34 then return s
  let .mapping request .. := e.data | return s
  if request > 1 then return s
  if s.client.xkb.ready?.isSome then s.keyboard n else s.remap false

/-- An input is always associated with the application generation that owned
the matched X11 handle. Resolve no event by position or numeric XID alone. -/
abbrev Events := List (Owner × RawEvent)

/-- An atomic filter decision covers exactly these local events. A
captured press may have a printable companion. Composition, focus and
other native events always pass through locally, in their original order.
Observe focus and reset events on dispatch, before filtering a later key. -/
structure Batch where
  owner : Owner
  events : List RawEvent
  key : Option InputMethod.Key := none

/-- Original local stream for a caller that bypasses filtering. -/
def flatten (batches : List Batch) : Events :=
  batches.flatMap fun b => b.events.map (b.owner,·)

private def State.cancellations (s : State lim) : List Batch :=
  s.slots.filterMap fun w => do
    let events := w.translation.compose.reset.events
    guard (!w.closing && !events.isEmpty)
    return {owner := w.owner,events}

/-- Charge the original event count when retaining a batch for filtering. -/
def eventCount (batches : List Batch) : Nat :=
  batches.foldl (fun n b => n+b.events.length) 0

private def State.event (s : State lim) (msg : Client.Message) :
    Result (State lim × List Batch) := do
  let .window h _ event := msg | return (s,[])
  let some slot := s.slots.find? (fun w => w.window == h && !w.closing)
    | return (s,[])
  if !s.ready || !s.client.ids.live h then return (s,[])
  match Wm.handle s.client msg with
  | .close .. => return (s,[{owner := slot.owner,events := [.window .closeRequested]}])
  | .pong _ op => return (← s.add (properties slot.owner h [op]),[])
  | .ignore => pure ()
  let (b,key) := InputMethod.translate lim slot.owner slot.translation msg
  let mut w := {slot with translation := b.state}
  for e in b.events do
    if let .window (.resized size) := e then w := {w with logicalSize := size}
  let t ← s.position w event
  -- A move alone must not report a resize or repaint the old scale.
  if let .configure .. := event.data then
    if w.logicalSize == slot.logicalSize then return (t,[])
  if b.events.isEmpty then return (t,[])
  return (t,[{owner := slot.owner,events := b.events,key}])

private def State.resume (s : State lim) : Result (State lim × List Batch) := do
  if s.closing || s.refresh.isSome || s.deferred.isEmpty then return (s,[])
  let mut next := {s with deferred := #[]}
  let mut batches := #[]
  let mut count := 0
  for (msg,barrier) in s.deferred do
    let (t,batch) ← next.event msg
    count := count + eventCount batch
    lim.check .eventQueue count
    next := t
    batches := batches ++ batch.toArray
    if barrier then
      let cancelled := next.cancellations
      count := count + eventCount cancelled
      lim.check .eventQueue count
      batches := batches ++ cancelled.toArray
      let slots := next.slots.map fun w => {w with translation := w.translation.endMapping.state}
      next := {next with slots}
  return (next,batches.toList)

-- Only an error for an own MIT-SHM request leaves the client open. If a put was refused, its
-- pixels are missing. An expose event makes the application present the whole window again.
private def State.refusal (s : State lim) (d : Sequence.Delivery) : State lim × List Batch :=
  let n := d.state.acknowledged
  let next := State.unshare {s with tickets := s.tickets.filter (·.1 != n)}
  let missing := d.entry.minor == (3 : UInt16)
  (next,if missing then (s.slots.filter (!·.closing)).map fun w =>
    {owner := w.owner,events := [.window .expose]} else [])

-- The client reports an extension's event as ignored. Read it again for the pools, which
-- accept only a real completion of their own request.
private def State.completion (s : State lim) (r : Reader) : State lim :=
  if s.shares.isEmpty then s
  else match ServerEvent.read lim r with
    | .error _ => s
    | .ok (event,_) =>
      {s with shares := s.shares.map fun x => (x.1,x.2.observe s.client.seq event)}

/-- One response may release several original event batches when a
keyboard refresh completes. Each batch carries its own owner and key. -/
inductive Batched (lim : Limits) where
  | need (additional : Nat)
  | ready (state : State lim) (message : Client.Message) (batches : List Batch) (next : Reader)

/-- Consume one bounded wire packet. Mapping changes affect every top level.
While reloading, buffer all window events together to preserve global order.
Unexpected resource loss or a matched protocol error closes the connection, except an error about
a window of another program, which ends only the transfer with it, and one about XKB, which
leaves the keyboard as it is without. -/
def State.receiveBatches (s : State lim) (r : Reader) : Result (Batched lim) := do
  match ← s.client.receiveKeyed r with
  | .need n => return .need n
  | .ready client msg next =>
    let s := {s with client}
    if client.closed then
      let events : List Batch := (s.slots.filter (!·.closing)).map fun w =>
        {owner := w.owner,events := [.window .disconnected]}
      let dead := {s with
        jobs := [],tickets := [],refresh := none,deferred := #[],slots := [],opening := none
        monitors := none,monitorRead := .idle
        sharing := false,shares := [],pacing := false,ticker := none
        colormap := none,closing := true,retiring := false,drops := {},selections := s.selections.disconnect}
      return .ready dead msg events next
    if let .response d := msg then
      if let .error _ := d.response then
        let (t,events) := s.refusal d
        return .ready t msg events next
    let (selections,client) ← if s.closing then pure (s.selections,client)
      else s.selections.receive client msg
    let s ← State.observeXdnd {s with selections,client} msg
    match msg with
    | .response d =>
      let shares := s.shares.map fun x => (x.1,x.2.response d.state.acknowledged false)
      let s := {s with shares}
      let (t,events) ← (← s.response d).resume
      return .ready t msg events next
    | .monitor .. => return .ready (← s.invalidate) msg [] next
    | .mapping .. | .keyboard .. =>
      let t ← match msg with
        | .mapping n e => s.mapping n e
        | .keyboard n _ => s.keyboard n
        | _ => pure s
      -- Only an accepted map change ends local preedits. Queue each
      -- cancellation before replaying input under the refreshed map.
      let events := if t.revision == s.revision then [] else s.cancellations
      lim.check .eventQueue (eventCount events)
      return .ready t msg events next
    | .window _ _ e =>
      -- The transfer already saw these packets. Do not retain properties or
      -- notifications behind a keyboard refresh or replay them to another owner.
      match e.data with
      | .selectionRequest .. | .selectionNotify .. | .selectionClear .. | .property .. =>
        return .ready s msg [] next
      | _ => pure ()
      if s.refresh.isSome && !s.closing then
        lim.check .eventQueue (s.deferred.size+1)
        return .ready {s with deferred := s.deferred.push (msg,false)} msg [] next
      let (t,events) ← s.event msg
      return .ready t msg events next
    | .ignored => return .ready (← (s.completion r).unmapped.unkeyed) msg [] next

private theorem add_slots {s t : State lim} {jobs : List Job} {front : Bool}
    (ok : s.add jobs front = .ok t) :
    t.slots = s.slots ∧ t.refresh = s.refresh ∧ t.client = s.client := by
  simp only [State.add,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> cases ok
  exact ⟨rfl,rfl,rfl⟩

private theorem reload_slots {s t : State lim} (ok : s.reload = .ok t) :
    t.slots = s.slots ∧ t.client = s.client ∧ (s.closing = false → t.refresh.isSome = true) := by
  simp only [State.reload,pure,Except.pure] at ok
  split at ok
  · rename_i h
    cases ok
    refine ⟨rfl,rfl,fun c => ?_⟩
    simpa [c] using h
  split at ok <;> try contradiction
  obtain ⟨a,b,c⟩ := add_slots ok
  exact ⟨a,c,fun _ => by rw [b]; rfl⟩

private theorem allocate_slots {s t : State lim} (ok : s.allocate = .ok t) : t.slots = s.slots := by
  simp only [State.allocate] at ok
  split at ok
  · exact (reload_slots ok).1
  · exact (add_slots ok).1

private theorem settle_slots {s t : State lim} (ok : s.settle = .ok t) : t.slots = s.slots := by
  simp only [State.settle,bind,Except.bind] at ok
  split at ok
  · exact allocate_slots ok
  split at ok
  · split at ok <;> try contradiction
    rename_i u added
    exact (allocate_slots ok).trans (add_slots added).1
  · exact allocate_slots ok

private theorem unkeyed_slots {s t : State lim} (ok : s.unkeyed = .ok t) : t.slots = s.slots := by
  simp only [State.unkeyed,pure,Except.pure] at ok
  split at ok
  · cases ok; rfl
  · exact (settle_slots ok).trans rfl

private theorem keyboard_slots {s t : State lim} {n : Nat} (ok : s.keyboard n = .ok t)
    (live : s.closing = false) (tabled : s.tabled = true) :
    t.reloading = true ∧ ∀ w ∈ t.slots, w.translation.keymap = none := by
  simp only [State.keyboard,live,State.remap,tabled,Bool.false_eq_true,↓reduceIte,Bool.not_true]
    at ok
  obtain ⟨slots,_,asked⟩ := reload_slots ok
  refine ⟨asked rfl,?_⟩
  intro w mem
  rw [slots] at mem
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
  rfl

private theorem observe_ignored {s t : State lim} (ok : s.observeXdnd .ignored = .ok t) :
    t.slots = s.slots := by
  simp only [State.observeXdnd,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> cases ok
  rfl

private theorem observe_keyboard {s t : State lim} {n : Nat} {k : Xkb.Notice}
    (ok : s.observeXdnd (.keyboard n k) = .ok t) :
    t.closing = s.closing ∧ t.tabled = s.tabled := by
  simp only [State.observeXdnd,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> cases ok
  exact ⟨rfl,rfl⟩

/-- A notice of XKB takes the key table from every window and asks for new ones. An ignored packet
does not touch the windows. -/
theorem State.receiveBatches_keyboard (s t : State lim) (r next : Reader) (msg : Client.Message)
    (batches : List Batch) (ok : s.receiveBatches r = .ok (.ready t msg batches next))
    (alive : t.client.closed = false) (live : s.closing = false) :
    (∀ n k, msg = .keyboard n k → s.tabled = true →
      t.reloading = true ∧ ∀ w ∈ t.slots, w.translation.keymap = none) ∧
    (msg = .ignored → t.slots = s.slots) := by
  simp only [receiveBatches,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok
  · cases ok
  split at ok
  · rename_i closed
    cases ok
    exact absurd (alive.symm.trans closed) (by simp)
  rename_i m _ _ _
  cases m with
  | keyboard n k =>
    simp only [live,Bool.false_eq_true,↓reduceIte] at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i u seen
    split at ok <;> try contradiction
    rename_i v made
    split at ok <;> try contradiction
    cases ok
    obtain ⟨c,d⟩ := observe_keyboard seen
    exact ⟨fun _ _ _ tabled => keyboard_slots made (c.trans rfl) (d.trans tabled),by simp⟩
  | ignored =>
    simp only [live,Bool.false_eq_true,↓reduceIte] at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i u seen
    split at ok <;> try contradiction
    rename_i v made
    cases ok
    refine ⟨by simp,fun _ => ?_⟩
    have done : (u.completion r).slots = u.slots := by
      unfold State.completion
      repeat' split
      all_goals rfl
    have kept : (u.completion r).unmapped.slots = (u.completion r).slots := by
      unfold State.unmapped
      dsimp only
      split <;> rfl
    exact ((unkeyed_slots made).trans kept).trans (done.trans ((observe_ignored seen).trans rfl))
  | _ =>
    simp only at ok
    repeat' split at ok
    all_goals first | contradiction | (cases ok; exact ⟨by simp,by simp⟩)

/-- After a server error the connection is closed, or shared memory is over. -/
theorem State.receiveBatches_refused (s t : State lim) (r next : Reader) (d : Sequence.Delivery)
    (batches : List Batch) (err : ServerError) (bad : d.response = .error err)
    (ok : s.receiveBatches r = .ok (.ready t (.response d) batches next)) :
    t.client.closed = true ∨ t.sharing = false := by
  simp only [receiveBatches,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok
  · cases ok
  split at ok
  · rename_i closed
    cases ok
    exact .inl closed
  -- Every later way out returns the message that was read.
  rename_i msg _ _ _
  cases msg with
  | response e =>
    cases he : e.response with
    | error x =>
      simp only [he] at ok
      cases ok
      exact .inr rfl
    | reply x =>
      simp only [he] at ok
      repeat' split at ok
      all_goals first
        | contradiction
        | (cases ok; rw [he] at bad; contradiction)
  | _ =>
    simp only at ok
    repeat' split at ok
    all_goals first | contradiction | (cases ok; done)

/-- What is left after a refused Present request: everything but the pacing. -/
def State.unpaced (s : State lim) (client : Client.State lim) (serial : Nat) : State lim :=
  {s with
    client := {client with closed := false},tickets := s.tickets.filter (·.1 != serial)
    pacing := false,ticker := none}

/-- As `receiveBatches`, for a connection with pacing. A completion for the ticker comes back as
an answer for the frame clock. An error for one of our own Present requests ends the pacing and
nothing else. -/
def State.receivePaced (s : State lim) (r : Reader) :
    Result (Batched lim × Option Vsync.Notice) := do
  match ← s.receiveBatches r with
  | .need n => return (.need n,none)
  | .ready t msg batches next =>
    match msg with
    | .response d =>
      if s.client.unpaced d then
        return (.ready (s.unpaced t.client d.state.acknowledged) msg [] next,none)
      return (.ready t msg batches next,none)
    | .ignored =>
      -- The client reports an extension's event as ignored. Read it again for the clock.
      let answer := match s.ticker,ServerEvent.read lim r with
        | some x,.ok (event,_) => x.ticker.notice? event
        | _,_ => none
      return (.ready t msg batches next,answer)
    | _ => return (.ready t msg batches next,none)

/-- The two ways in which `receivePaced` differs from `receiveBatches`. -/
theorem State.receivePaced_ok (s : State lim) (r : Reader) (p : Batched lim)
    (answer : Option Vsync.Notice) (ok : s.receivePaced r = .ok (p,answer)) :
    ((s.receiveBatches r = .ok p) ∨ ∃ u d err ext events next,
      s.receiveBatches r = .ok (.ready u (.response d) events next) ∧
      d.response = .error err ∧ s.client.present.extension? = some ext ∧
      d.entry.opcode = ext.opcode ∧
      p = .ready (s.unpaced u.client d.state.acknowledged) (.response d) [] next) ∧
    ∀ n, answer = some n → ∃ x event next, s.ticker = some x ∧
      ServerEvent.read lim r = .ok (event,next) ∧ x.ticker.notice? event = some n := by
  simp only [receivePaced,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i read
  split at ok
  · cases ok; exact ⟨.inl read,by simp⟩
  split at ok
  · split at ok
    · rename_i own
      obtain ⟨err,ext,bad,ready,eq⟩ := s.client.unpaced_ok _ own
      cases ok
      exact ⟨.inr ⟨_,_,err,ext,_,_,read,bad,ready,eq,rfl⟩,by simp⟩
    · cases ok; exact ⟨.inl read,by simp⟩
  · cases ok
    refine ⟨.inl read,?_⟩
    intro n h
    split at h
    · exact ⟨_,_,_,by assumption,by assumption,h⟩
    · contradiction
  · cases ok; exact ⟨.inl read,by simp⟩

/-- A correlated packet includes its original response or event, all
translated inputs in stream order and the untouched reader tail. -/
inductive Progress (lim : Limits) where
  | need (additional : Nat)
  | ready (state : State lim) (message : Client.Message) (events : Events) (next : Reader)

/-- The ordinary driver consumes the same packets with no IME filtering. -/
def State.receive (s : State lim) (r : Reader) : Result (Progress lim) := do
  match ← s.receiveBatches r with
  | .need n => return .need n
  | .ready state msg batches next => return .ready state msg (flatten batches) next

/-- Every emitted packet is the validated submission on the one shared
connection, including its absolute serial. A forced synchronization keeps
the original queue and its authority list entirely intact. -/
theorem State.poll_checked (s : State lim) (w : Write lim) (h : s.poll = .ok (some w)) :
    ∃ auth submitted, Resources.Submitted.Valid s.client.info s.client.ids
      s.client.seq s.client.caps auth 0 submitted ∧
      submitted.sent.bytes = w.bytes ∧ submitted.sent.serial = w.serial ∧
      submitted.created = w.created ∧ submitted.sent.entry.sync = w.retry ∧
      (w.retry → w.state = {s with client := w.state.client} ∧ w.owner = none ∧ w.mapped = false) := by
  simp only [poll,bind,Except.bind,pure,Except.pure] at h
  split at h
  · cases h
  cases hj : s.jobs with
  | nil => simp [hj] at h
  | cons job tail =>
    simp only [hj] at h
    split at h
    · contradiction
    cases hs : s.client.issue job.op job.auth with
    | error => simp [hs] at h
    | ok result =>
      cases result with
      | none => simp [hs] at h
      | some write =>
        have issue := (Client.State.issue_ok _ _ _ _ _ hs).2.1
        have valid := Resources.issue_ok _ _ _ _ _ _ _ _ issue
        simp only [hs] at h
        split at h
        · rename_i sync
          cases h
          refine ⟨_,_,valid,rfl,rfl,rfl,rfl,?_⟩
          cases job.after <;> simp [sync]
        · rename_i ordinary
          split at h
          · cases h
          cases h
          exact ⟨_,_,valid,rfl,rfl,rfl,rfl,fun bad => (ordinary bad).elim⟩

/-! ## Monitor request and ticket lifetime -/

private def monitorJob (j : Job) : Option Sequence.Operation :=
  match j.after with
  | .wait .monitors => some j.op
  | _ => none

/-- Waiting monitor operations, in submission order, excluding other jobs. -/
def State.monitorWork (s : State lim) : List Sequence.Operation := s.jobs.filterMap monitorJob

/-- Neither a queued nor an outstanding monitor read. -/
def State.monitorIdle (s : State lim) : Bool := s.monitorRead matches .idle

/-- One successful session invalidation. The server event recognition
and subscription requirements are checked before this transition. -/
def State.Invalidates (s t : State lim) : Prop := s.invalidate = .ok t

/-- An open session marks the exact outstanding ticket stale on the first
invalidation and coalesces later ones. No such step adds a second job or
replaces the monitor data. A closing session ignores invalidation. -/
theorem State.invalidate_ticket {s t : State lim} {serial : Nat} {stale : Bool}
    (waiting : s.monitorTicket? serial = some stale) (ok : s.Invalidates t) :
    t.monitors = s.monitors ∧ t.monitorWork = s.monitorWork ∧
    (s.closing = true → t = s) ∧
    (s.closing = false → t.monitorTicket? serial = some true) ∧
    (stale = true → t = s) := by
  simp only [Invalidates,invalidate,pure,Except.pure] at ok
  split at ok
  · rename_i closing
    cases ok
    simp [closing]
  rename_i live
  simp only [monitorTicket?] at waiting
  split at waiting <;> try contradiction
  rename_i ticket
  cases phase : s.monitorRead <;> rw [phase] at waiting ok <;> try contradiction
  all_goals
    simp only at waiting ok
    split at waiting <;> try contradiction
    rename_i same
    cases waiting
    cases ok
    subst serial
    simp [State.monitorTicket?,ticket,phase,live,State.monitorWork]

/-- The next write is an active monitor query paired with its session ticket. -/
def State.monitorHead (s : State lim) : Prop :=
  ∃ ext v tail, s.jobs =
    wait (.randr ext s.client.choice.screen.root v .getMonitors) .monitors :: tail

/-- When the real queue head is a monitor request, the synchronization
barrier leaves the job in place. Only submission creates an active ticket,
at the same serial and expected reply kind as the sequence queue. -/
theorem State.poll_monitor {s : State lim} {w : Write lim}
    (head : s.monitorHead) (ok : s.poll = .ok (some w)) :
    (w.retry = true ∧ w.state.monitorWork = s.monitorWork ∧
      w.state.monitorTicket? = s.monitorTicket?) ∨
    (w.retry = false ∧ w.serial = s.client.seq.next ∧ w.state.monitorTicket? w.serial = some false ∧
      ∃ ext v sent, s.client.issue (.randr ext s.client.choice.screen.root v .getMonitors) [] 0 =
        .ok (some sent) ∧ Client.Negotiated s.client ext s.client.choice.screen.root v .getMonitors sent ∧
        w.state.client = sent.state ∧ w.bytes = sent.bytes ∧ w.serial = sent.out.sent.serial) := by
  obtain ⟨ext,v,tail,jobs⟩ := head
  simp only [poll,jobs,wait,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try cases ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok
  case h_2 => cases ok
  rename_i sent issued
  cases retry : sent.retry
  · simp only [retry,Bool.false_eq_true,↓reduceIte,advance] at ok
    split at ok <;> try contradiction
    rename_i tmp more
    simp only [bind,Except.bind,pure,Except.pure] at more
    split at more <;> try contradiction
    cases more
    cases ok
    have negotiated := s.client.issue_randr _ _ _ _ _ _ _ issued retry
    exact .inr ⟨rfl,negotiated.2.2.2.2.2.2.2.1,by simp [monitorTicket?],
      ext,v,sent,issued,negotiated,rfl,rfl,rfl⟩
  · simp only [retry,↓reduceIte] at ok
    cases ok
    exact .inl ⟨rfl,by simp only [monitorWork,jobs,wait],rfl⟩

private def monitorView (s : State lim) :=
  (s.monitors,s.monitorRead,s.tickets,s.monitorWork,s.closing)

/-- A queued refresh must be a GetMonitors request, and only a fresh ticket
may install its data. Closing discards even a fresh answer. -/
def MonitorOutcome (s t : State lim) (serial : Nat) (data : RandR.Snapshot) : Prop :=
  t.tickets.lookup serial = none ∧
  ∃ stale, s.monitorTicket? serial = some stale ∧
    if s.closing then t.monitors = s.monitors ∧ t.monitorIdle ∧ t.monitorWork = s.monitorWork
    else if stale then t.monitors = s.monitors ∧ t.monitorRead = .queued ∧
      ∃ ext root v, t.monitorWork = s.monitorWork ++ [.randr ext root v .getMonitors]
    else t.monitors = some data ∧ t.monitorIdle ∧ t.monitorWork = s.monitorWork

private theorem discover_view {s t : State lim} (ok : s.discover = .ok t) :
    monitorView t = monitorView s := by
  simp only [State.discover,State.allocate,State.reload,State.add,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok
  all_goals simp [monitorView,State.monitorWork,List.filterMap_append,monitorJob,wait]
  all_goals split <;> rfl

private theorem snapshot_view {s t : State lim} {n : Nat} {data : RandR.Snapshot}
    (ok : s.snapshot n data = .ok t) : MonitorOutcome s t n data := by
  have gone : (s.tickets.filter (·.1 != n)).lookup n = none := by
    rw [List.lookup_eq_none_iff]
    intro p mem
    simpa [ne_comm] using (List.mem_filter.mp mem).2
  simp only [State.snapshot,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i stale active
  split at ok
  · rename_i closing
    cases ok
    exact ⟨gone,stale,active,by rw [ite_eq_left closing]; exact ⟨rfl,rfl,rfl⟩⟩
  rename_i live
  split at ok
  · rename_i superseded
    cases ext : s.client.monitors.extension? with
    | none =>
      simp only [State.invalidate,live,State.randr,ext,bind,Except.bind,pure,Except.pure] at ok
      contradiction
    | some e =>
      simp only [State.invalidate,live,Bool.false_eq_true,↓reduceIte,State.randr,ext,State.add,bind,Except.bind,pure,Except.pure] at ok
      split at ok <;> try contradiction
      rename_i tmp added
      split at added <;> try contradiction
      cases added
      cases ok
      refine ⟨gone,stale,active,?_⟩
      rw [ite_eq_right live,ite_eq_left superseded]
      refine ⟨rfl,rfl,e,s.client.choice.screen.root,s.client.monitors.version,?_⟩
      simp [State.monitorWork,List.filterMap_append,wait,monitorJob]
  rename_i fresh
  split at ok
  · have view := discover_view ok
    simp only [monitorView,Prod.mk.injEq] at view
    refine ⟨by rw [view.2.2.1]; exact gone,stale,active,?_⟩
    rw [ite_eq_right live,ite_eq_right fresh]
    exact ⟨view.1,by unfold State.monitorIdle; rw [view.2.1],view.2.2.2.1⟩
  · cases ok
    refine ⟨gone,stale,active,?_⟩
    rw [ite_eq_right live,ite_eq_right fresh]
    exact ⟨rfl,rfl,rfl⟩

private theorem locate_view {s t : State lim} {w : Slot} (ok : s.locate w = .ok t) :
    monitorView t = monitorView s := by
  simp only [State.locate,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · cases ok; rfl
  split at ok <;> try contradiction
  rename_i u added
  simp only [State.add,bind,Except.bind,pure,Except.pure] at added
  split at added <;> try contradiction
  cases added
  cases ok
  simp [monitorView,State.replace,State.monitorWork,List.filterMap_append,monitorJob,wait]

private theorem position_view {s t : State lim} {w : Slot} {e : ServerEvent}
    (ok : s.position w e = .ok t) : monitorView t = monitorView s := by
  simp only [State.position,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | exact locate_view ok | (cases ok; rfl)

private theorem event_view {s t : State lim} {msg : Client.Message} {events : List Batch}
    (ok : s.event msg = .ok (t,events)) : monitorView t = monitorView s := by
  simp only [State.event,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok
  all_goals try rfl
  all_goals try (apply position_view; assumption)
  rename_i added
  simp only [State.add,bind,Except.bind,pure,Except.pure] at added
  split at added <;> try contradiction
  cases added
  simp [monitorView,State.monitorWork,List.filterMap_append,monitorJob,properties]

private theorem deferred_view {α β : Type} {xs : List α} {init result : State lim × β}
    {f : α → State lim × β → Result (ForInStep (State lim × β))}
    (ok : forIn xs init f = .ok result)
    (step : ∀ item acc out, f item acc = .ok out →
      ∃ next, out = .yield next ∧ monitorView next.1 = monitorView acc.1) :
    monitorView result.1 = monitorView init.1 := by
  induction xs generalizing init with
  | nil => cases ok; rfl
  | cons x xs ih =>
    simp only [List.forIn_cons,bind,Except.bind] at ok
    split at ok <;> try contradiction
    rename_i out pass
    obtain ⟨next,rfl,same⟩ := step x init out pass
    exact (ih ok).trans same

private theorem resume_view {s t : State lim} {events : List Batch}
    (ok : s.resume = .ok (t,events)) : monitorView t = monitorView s := by
  simp only [State.resume,bind,Except.bind,pure,Except.pure,← Array.forIn_toList] at ok
  split at ok
  · cases ok; rfl
  split at ok <;> try contradiction
  rename_i done loop
  cases ok
  refine deferred_view loop ?_
  intro item acc out pass
  split at pass <;> try contradiction
  rename_i pair event
  obtain ⟨u,b⟩ := pair
  have kept := event_view event
  repeat' split at pass <;> try contradiction
  all_goals cases pass; exact ⟨_,rfl,kept⟩

private theorem outcome_view {s t u v : State lim} {serial : Nat} {data : RandR.Snapshot}
    (before : monitorView u = monitorView s) (after : monitorView v = monitorView t)
    (outcome : MonitorOutcome u v serial data) : MonitorOutcome s t serial data := by
  simp only [monitorView,Prod.mk.injEq] at before after
  obtain ⟨a,b,c,d,e⟩ := before
  obtain ⟨f,g,h,i,_⟩ := after
  simpa only [MonitorOutcome,State.monitorTicket?,State.monitorIdle,a,b,c,d,e,f,g,h,i] using outcome

/-- A live monitor reply crosses selection and drag processing and any
deferred event replay without changing the ticket decision. -/
theorem State.receive_monitor {s t : State lim} {r next : Reader} {d : Sequence.Delivery}
    {seq : UInt16} {data : RandR.Snapshot} {client : Client.State lim} {events : List Batch}
    (keyed : s.client.receiveKeyed r = .ok (.ready client (.response d) next))
    (live : client.closed = false)
    (reply : d.response = .reply ⟨seq,.randr (.monitors data)⟩)
    (ok : s.receiveBatches r = .ok (.ready t (.response d) events next)) :
    MonitorOutcome s t d.state.acknowledged data := by
  simp only [receiveBatches,keyed,live,Bool.false_eq_true,↓reduceIte,reply,bind,Except.bind,
    pure,Except.pure] at ok
  split at ok
  case' isFalse => split at ok <;> try contradiction
  all_goals
    split at ok <;> try contradiction
    rename_i u observed
    have before : monitorView u = monitorView s := by
      simp only [observeXdnd,bind,Except.bind,pure,Except.pure] at observed
      split at observed <;> cases observed
      rfl
    split at ok <;> try contradiction
    rename_i v answered
    split at ok <;> try contradiction
    rename_i pair resumed
    cases ok
    simp only [response,reply] at answered
    have raw := snapshot_view answered
    refine outcome_view ?_ (resume_view resumed).symm raw
    exact before

/-- A notification leaves monitor data, scales, windows and tickets
unchanged. The first live idle notification queues one read. Subsequent
ones coalesce and mark an outstanding serial stale. -/
def State.RefreshEffect (s t : State lim) : Prop :=
  t.monitors = s.monitors ∧ t.slots = s.slots ∧ t.scale = s.scale ∧
  t.openingScale = s.openingScale ∧ t.tickets = s.tickets ∧
  if s.closing then t.monitorRead = s.monitorRead ∧ t.monitorWork = s.monitorWork
  else match s.monitorRead with
    | .idle => t.monitorRead = .queued ∧
      ∃ ext root v, t.monitorWork = s.monitorWork ++ [.randr ext root v .getMonitors]
    | .awaiting n => t.monitorRead = .superseded n ∧ t.monitorWork = s.monitorWork
    | _ => t.monitorRead = s.monitorRead ∧ t.monitorWork = s.monitorWork

private theorem State.refresh_effect {s t : State lim} (ok : s.invalidate = .ok t) :
    s.RefreshEffect t := by
  cases live : s.closing
  · cases phase : s.monitorRead
    case idle =>
      cases ext : s.client.monitors.extension? with
      | none =>
        simp only [invalidate,live,phase,randr,ext,bind,Except.bind,pure,Except.pure] at ok
        contradiction
      | some e =>
        simp only [invalidate,live,Bool.false_eq_true,↓reduceIte,phase,randr,ext,add,bind,
          Except.bind,pure,Except.pure] at ok
        split at ok <;> try contradiction
        rename_i tmp added
        split at added <;> try contradiction
        cases added
        cases ok
        refine ⟨rfl,rfl,rfl,rfl,rfl,?_⟩
        simp only [live,Bool.false_eq_true,↓reduceIte,phase]
        refine ⟨trivial,e,s.client.choice.screen.root,s.client.monitors.version,?_⟩
        simp [monitorWork,List.filterMap_append,wait,monitorJob]
    all_goals
      simp only [invalidate,live,phase,Bool.false_eq_true,↓reduceIte,pure,Except.pure] at ok
      cases ok
      simp [RefreshEffect,live,phase,monitorWork,openingScale]
  · simp only [invalidate,live,↓reduceIte,pure,Except.pure] at ok
    cases ok
    simp [RefreshEffect,live]

/-- Monitor notifications in the real batch reader require a subscribed
wire event. They produce no application events or scale installation. -/
theorem State.monitor_invalidation {s t : State lim} {r next : Reader} {n : Nat}
    {kind : RandR.Change} {events : List Batch}
    (ok : s.receiveBatches r = .ok (.ready t (.monitor n kind) events next)) :
    Client.MonitorEvent s.client r next n kind ∧ events = [] ∧ s.RefreshEffect t := by
  simp only [receiveBatches,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok
  · cases ok
  rename_i client msg rest read
  split at ok
  · rename_i closed
    cases ok
    exact absurd (Client.State.keyed_monitor read).2 (by simp [closed])
  cases msg with
  | monitor i k =>
    simp only at ok
    split at ok <;> try contradiction
    case' isFalse => split at ok <;> try contradiction
    all_goals
      split at ok <;> try contradiction
      rename_i u observed
      split at ok <;> try contradiction
      rename_i v done
      cases ok
      refine ⟨(Client.State.keyed_monitor read).1,rfl,?_⟩
      simp only [observeXdnd,bind,Except.bind,pure,Except.pure] at observed
      split at observed <;> cases observed
      have effect := refresh_effect done
      exact effect
  | _ =>
    simp only at ok
    repeat' split at ok
    all_goals first | contradiction | cases ok

/-! ## Discovery and read consistency

Project both the operation and its continuation. This catches a query
without its ticket as well as an unrelated job with a monitor continuation.
The trace records only discovery, so later invalidations need no log growth.
The live invariant ends on disconnect, when the receiver drops all tickets.
-/

private def discoveryTicket : Ticket → Bool
  | .randr | .version | .monitors => true
  | _ => false

private def discoveryJob (j : Job) : Bool :=
  (match j.op with
   | .graphics op => decide (op = RandR.query)
   | .randr .. => true
   | _ => false) ||
  match j.after with
  | .wait ticket => discoveryTicket ticket
  | _ => false

private def State.shape (s : State lim) (m : Client.Monitors)
    (jobs : List Job) (tickets : List (Nat × Ticket)) : Prop :=
  s.client.monitors = m ∧ s.jobs.filter discoveryJob = jobs ∧
    s.tickets.filter (discoveryTicket ·.2) = tickets

private def State.beforeRead (s : State lim) : Prop :=
  s.monitorRead = .idle ∧ s.monitors = none

private def queryOp := Sequence.Operation.graphics RandR.query

private def queried (q : Nat) : List Client.DiscoveryRecord := [.sent q queryOp]

private def found (q : Nat) (e : RandR.Extension) (err : UInt8) : List Client.DiscoveryRecord :=
  queried q ++ [.answered q queryOp (.extension true e.opcode e.firstEvent err)]

private def versionOp (root : UInt32) (e : RandR.Extension) :=
  Sequence.Operation.randr e root none .queryVersion

private def requested (root : UInt32) (q : Nat) (e : RandR.Extension) (err : UInt8) (n : Nat) :
    List Client.DiscoveryRecord := found q e err ++ [.sent n (versionOp root e)]

private def negotiated (root : UInt32) (q : Nat) (e : RandR.Extension) (err : UInt8)
    (n : Nat) (v : RandR.Version) : List Client.DiscoveryRecord :=
  requested root q e err n ++ [.answered n (versionOp root e) (.randr (.version v))]

private def State.subscribed (s : State lim) (root : UInt32) (e : RandR.Extension)
    (v : RandR.Version) (first : Nat) : Prop :=
  let m : Client.Monitors := {extension? := some e,version := some v,selected := some first}
  let op := Sequence.Operation.randr e root (some v) .getMonitors
  match s.monitorRead with
  | .idle => s.shape m [] [] ∧ s.monitors.isSome
  | .queued => s.shape m [wait op .monitors] []
  | .awaiting serial | .superseded serial =>
    s.shape m [] [(serial,.monitors)] ∧ first < serial ∧
    Client.Outstanding s.client.seq serial (op.pending 0)

-- Every open phase determines the exact queue projection and the issued
-- serials still waiting for answers. QueryExtension can also report absence.
private inductive Discovery (s : State lim) (root : UInt32) : List Client.DiscoveryRecord → Prop
  | initial (empty : s.beforeRead) (shape : s.shape {} [] []) : Discovery s root []
  | queued (empty : s.beforeRead) (shape : s.shape {} [wait queryOp .randr] []) :
      Discovery s root []
  | asking (q : Nat) (empty : s.beforeRead)
      (shape : s.shape {query := some q} [] [(q,.randr)])
      (pending : Client.Outstanding s.client.seq q (queryOp.pending 0)) :
      Discovery s root (queried q)
  | absent (q : Nat) (major first err : UInt8) (serial : 0 < q ∧ q ≤ s.client.seq.acknowledged)
      (empty : s.beforeRead) (shape : s.shape {} [] []) :
      Discovery s root (queried q ++ [.answered q queryOp (.extension false major first err)])
  | present (q : Nat) (e : RandR.Extension) (err : UInt8)
      (serial : 0 < q ∧ q ≤ s.client.seq.acknowledged) (valid : e.valid)
      (empty : s.beforeRead)
      (shape : s.shape {extension? := some e} [wait (versionOp root e) .version] []) :
      Discovery s root (found q e err)
  | version (q : Nat) (e : RandR.Extension) (err : UInt8) (n : Nat)
      (serial : 0 < q ∧ q ≤ s.client.seq.acknowledged) (valid : e.valid) (target : root ≠ 0)
      (empty : s.beforeRead) (shape : s.shape {extension? := some e} [] [(n,.version)])
      (pending : Client.Outstanding s.client.seq n ((versionOp root e).pending 0)) :
      Discovery s root (requested root q e err n)
  | fallback (q : Nat) (e : RandR.Extension) (err : UInt8) (n : Nat) (v : RandR.Version)
      (serial : 0 < q ∧ q < n ∧ n ≤ s.client.seq.acknowledged)
      (valid : e.valid) (target : root ≠ 0) (old : v.supported = false)
      (empty : s.beforeRead) (shape : s.shape {extension? := some e,version := some v} [] []) :
      Discovery s root (negotiated root q e err n v)
  | subscribing (q : Nat) (e : RandR.Extension) (err : UInt8) (n : Nat) (v : RandR.Version)
      (serial : 0 < q ∧ q < n ∧ n ≤ s.client.seq.acknowledged)
      (valid : e.valid) (target : root ≠ 0) (supported : v.supported)
      (empty : s.monitors = none) (queued : s.monitorRead = .queued)
      (shape : s.shape {extension? := some e,version := some v}
        [{op := .randr e root (some v) (.selectInput true)},
          wait (.randr e root (some v) .getMonitors) .monitors] []) :
      Discovery s root (negotiated root q e err n v)
  | listening (q : Nat) (e : RandR.Extension) (err : UInt8) (n : Nat) (v : RandR.Version)
      (first : Nat) (serial : 0 < q ∧ q < n ∧ n ≤ s.client.seq.acknowledged ∧
        n < first ∧ first < s.client.seq.next)
      (valid : e.valid) (target : root ≠ 0) (supported : v.supported)
      (selection : s.client.seq.acknowledged < first → Client.Outstanding s.client.seq first
        ((Sequence.Operation.randr e root (some v) (.selectInput true)).pending 0))
      (phase : s.subscribed root e v first) :
      Discovery s root (negotiated root q e err n v ++
        [.sent first (.randr e root (some v) (.selectInput true))])

-- The converse rules out stray typed responses, including a second
-- GetMonitors entry behind a legitimate ticket.
private def State.tracked (s : State lim) : Prop :=
  ∀ n p k, Client.Outstanding s.client.seq n p → p.reply = some (.randr k) →
    s.tickets.lookup n = some (match k with | .version => .version | .monitors => .monitors)

/-- Live monitor invariant indexed by the setup root and chronological
discovery records. Each record has a real send or receipt witness. The
phase fixes queue order, metadata, tickets and absolute FIFO positions.
Preservation must extend the same history at each actual step. -/
def State.MonitorConsistent (s : State lim) (root : UInt32)
    (log : List Client.DiscoveryRecord) : Prop :=
  s.client.choice.screen.root = root ∧ s.client.closed = false ∧
  (∀ record ∈ log, record.Realized lim root) ∧ Discovery s root log ∧
  (s.tickets.map Prod.fst).Nodup ∧ (∀ entry ∈ s.tickets, entry.1 < s.client.seq.next) ∧ s.tracked

/-- Before discovery, the live connection has no issued requests, queued
monitor work, subscriptions, installed data or outstanding session tickets. -/
def State.MonitorInitial (s : State lim) : Prop :=
  s.MonitorConsistent s.client.choice.screen.root [] ∧ s.client.monitors = {} ∧
  s.client.seq = {} ∧ s.tickets = [] ∧ s.jobs.filter discoveryJob = [] ∧
  s.monitors = none ∧ s.monitorIdle ∧ s.monitorWork = [] ∧ ∀ n, s.monitorTicket? n = none

private theorem State.initial_of_fresh {s : State lim} (live : s.client.closed = false)
    (fresh : s.client.monitors = {}) (seq : s.client.seq = {}) (empty : s.tickets = [])
    (jobs : s.jobs.filter discoveryJob = []) (absent : s.monitors = none)
    (idle : s.monitorRead = .idle) : s.MonitorInitial := by
  refine ⟨⟨rfl,live,by simp,.initial ⟨idle,absent⟩ ⟨fresh,jobs,by simp [empty]⟩,
    by simp [empty],by simp [empty],?_⟩,fresh,seq,empty,jobs,absent,by simp [monitorIdle,idle],
    ?_,by simp [monitorTicket?,empty]⟩
  · intro n p k pending
    simp [seq,Client.Outstanding,Sequence.State.pending] at pending
  · apply List.filterMap_eq_nil_iff.mpr
    intro j mem
    have no := List.filter_eq_nil_iff.mp jobs j mem
    unfold discoveryJob at no
    unfold monitorJob
    split
    · rename_i tag; simp [tag,discoveryTicket] at no
    · rfl

/-- Initial atom jobs include the optional settings watch names. Neither
kind can submit RandR or carry a monitor continuation. -/
theorem start_initial {cfg : Startup.Config} {info : Setup.Info} {client : Client.State lim}
    {s : State lim} (fresh : Client.start lim info cfg.screen = .ok client)
    (init : start cfg client = .ok s) : s.MonitorInitial := by
  obtain ⟨m,seq,live⟩ := Client.start_fresh fresh
  simp only [start,State.add,bind,Except.bind,pure,Except.pure] at init
  split at init <;> try contradiction
  cases init
  refine State.initial_of_fresh live m seq rfl ?_ rfl rfl
  apply List.filter_eq_nil_iff.mpr
  intro j mem
  simp only [Bool.false_eq_true,↓reduceIte,List.nil_append] at mem
  obtain ⟨i,h,rfl⟩ := List.mem_mapIdx.mp mem
  repeat' split
  all_goals simp [wait,discoveryJob,discoveryTicket]

/-- A complete setup stream reaches the same initial live invariant. -/
theorem connect_initial {cfg : Startup.Config} {r next : Reader} {s : State lim}
    (ok : connect lim cfg r = .ok (.ready s next)) :
    s.MonitorInitial ∧ ∃ info client, Setup.read lim r = .ok (.success info,next) ∧
      Client.start lim info cfg.screen = .ok client ∧ start cfg client = .ok s := by
  simp only [connect,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok
  all_goals
    rename_i pair read _ init
    obtain ⟨client,next⟩ := pair
    obtain ⟨info,setup,fresh⟩ := Client.connect_start read
    exact ⟨start_initial fresh init,info,client,setup,fresh,init⟩

/-- A read ticket in a consistent session identifies a specific pending
GetMonitors entry and the entire successful negotiation preceding it.
The subscription and the read use the very same endpoint and version. -/
private theorem State.MonitorConsistent.ticket_details {s : State lim} {root : UInt32} {log}
    (valid : s.MonitorConsistent root log) {serial : Nat} {stale : Bool}
    (waiting : s.monitorTicket? serial = some stale) :
    ∃ q e err n v first,
      log = [.sent q (.graphics RandR.query),
        .answered q (.graphics RandR.query) (.extension true e.opcode e.firstEvent err),
        .sent n (.randr e root none .queryVersion),
        .answered n (.randr e root none .queryVersion) (.randr (.version v)),
        .sent first (.randr e root (some v) (.selectInput true))] ∧
      0 < q ∧ q < n ∧ n < first ∧ first < serial ∧ e.valid ∧ root ≠ 0 ∧ v.supported ∧
      s.client.monitors = {extension? := some e,version := some v,selected := some first} ∧
      Client.Outstanding s.client.seq serial
        ((Sequence.Operation.randr e root (some v) .getMonitors).pending 0) ∧
      s.jobs.filter discoveryJob = [] ∧ s.tickets.filter (discoveryTicket ·.2) = [(serial,.monitors)] := by
  simp only [monitorTicket?] at waiting
  split at waiting <;> try contradiction
  have plan := valid.2.2.2.1
  clear valid
  cases plan
  case listening q e err n v first order ext target supported _ phase =>
    unfold subscribed at phase
    cases read : s.monitorRead <;> rw [read] at waiting phase <;> try contradiction
    all_goals
      simp only at waiting phase
      split at waiting <;> try contradiction
      rename_i same
      subst serial
      exact ⟨q,e,err,n,v,first,rfl,order.1,order.2.1,order.2.2.2.1,phase.2.1,
        ext,target,supported,phase.1.1,phase.2.2,phase.1.2⟩
  case subscribing _ _ _ _ _ _ _ _ _ _ queued _ => rw [queued] at waiting; contradiction
  all_goals
    have empty : s.beforeRead := by assumption
    rw [empty.1] at waiting
    contradiction

theorem State.MonitorConsistent.ticket {s : State lim} {root : UInt32} {log}
    (valid : s.MonitorConsistent root log) {serial : Nat} {stale : Bool}
    (waiting : s.monitorTicket? serial = some stale) :
    ∃ q e err n v first,
      log = [.sent q (.graphics RandR.query),
        .answered q (.graphics RandR.query) (.extension true e.opcode e.firstEvent err),
        .sent n (.randr e root none .queryVersion),
        .answered n (.randr e root none .queryVersion) (.randr (.version v)),
        .sent first (.randr e root (some v) (.selectInput true))] ∧
      0 < q ∧ q < n ∧ n < first ∧ first < serial ∧ e.valid ∧ root ≠ 0 ∧ v.supported ∧
      s.client.monitors = {extension? := some e,version := some v,selected := some first} ∧
      Client.Outstanding s.client.seq serial
        ((Sequence.Operation.randr e root (some v) .getMonitors).pending 0) := by
  obtain ⟨_,_,_,_,_,_,a,b,c,d,e,f,g,h,i,j,_⟩ := valid.ticket_details waiting
  exact ⟨_,_,_,_,_,_,a,b,c,d,e,f,g,h,i,j⟩

/-- The driver enables optional transports and advances both transfer
clocks before installing its first session. These steps cannot preload
monitor requests. -/
theorem State.MonitorInitial.install {s : State lim} (init : s.MonitorInitial)
    (shared paced : Bool) (now : Nat) :
    let w := if shared then s.allowSharing else s
    let w := if paced then w.allowPacing else w
    ((w.selectionTick now).xdndTick now).MonitorInitial := by
  obtain ⟨consistent,m,seq,empty,jobs,absent,idle,_⟩ := init
  have phase : s.monitorRead = .idle := by
    cases h : s.monitorRead <;> simp [monitorIdle,h] at idle ⊢
  dsimp only
  generalize hw : (if paced then (if shared then s.allowSharing else s).allowPacing
    else if shared then s.allowSharing else s) = w
  have same : w.client = s.client ∧ w.tickets = s.tickets ∧ w.jobs = s.jobs ∧
      w.monitors = s.monitors ∧ w.monitorRead = s.monitorRead := by
    subst w
    cases shared <;> cases paced <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨a,b,c,d,e⟩ := same
  have tick : ∀ (x : State lim), (x.xdndTick now).client.closed = x.client.closed ∧
      (x.xdndTick now).client.seq = x.client.seq ∧
      (x.xdndTick now).client.monitors = x.client.monitors := by
    intro x
    simp only [xdndTick,XdndWire.State.tick]
    repeat' split
    all_goals exact ⟨rfl,rfl,rfl⟩
  have sel : (w.selectionTick now).client.closed = w.client.closed ∧
      (w.selectionTick now).client.seq = w.client.seq ∧
      (w.selectionTick now).client.monitors = w.client.monitors := by
    simp only [selectionTick,SelectionWire.State.tick]
    split <;> exact ⟨rfl,rfl,rfl⟩
  apply initial_of_fresh
  · rw [(tick _).1,sel.1,a,consistent.2.1]
  · rw [(tick _).2.2,sel.2.2,a,m]
  · rw [(tick _).2.1,sel.2.1,a,seq]
  · exact b.trans empty
  · exact (congrArg (List.filter discoveryJob) c).trans jobs
  · exact d.trans absent
  · exact e.trans phase

/-- Every monitor ticket in a consistent session belongs to a current
or superseded read, even before inspecting the packet it answers. -/
theorem State.MonitorConsistent.pending_ticket {s : State lim} {root log serial}
    (valid : s.MonitorConsistent root log) (ticket : s.tickets.lookup serial = some .monitors) :
    ∃ stale, s.monitorTicket? serial = some stale := by
  have mem : (serial,Ticket.monitors) ∈ s.tickets.filter (discoveryTicket ·.2) := by
    refine List.mem_filter.mpr ⟨?_,rfl⟩
    obtain ⟨pre,post,h,_⟩ := List.lookup_eq_some_iff.mp ticket
    simp [h]
  have plan := valid.2.2.2.1
  clear valid
  cases plan
  case listening q e err n v first order ext target supported _ phase =>
    unfold subscribed at phase
    cases read : s.monitorRead <;> rw [read] at phase
    · simp [phase.1.2.2] at mem
    · simp [phase.2.2] at mem
    all_goals
      simp only [phase.1.2.2,List.mem_singleton,Prod.mk.injEq,and_true] at mem
      subst serial
      simp [monitorTicket?,ticket,read]
  all_goals
    have h : ∃ m j ts, s.shape m j ts ∧ (serial,Ticket.monitors) ∉ ts := by
      exact ⟨_,_,_,by assumption,by simp⟩
    obtain ⟨_,_,_,shape,absent⟩ := h
    exact absurd (shape.2.2 ▸ mem) absent

/-- Conversely, a typed monitor response in the FIFO has a live ticket.
The serial may already be superseded. -/
theorem State.MonitorConsistent.pending {s : State lim} {root : UInt32} {log}
    (valid : s.MonitorConsistent root log) {serial : Nat} {p : Sequence.Pending}
    (out : Client.Outstanding s.client.seq serial p) (kind : p.reply = some (.randr .monitors)) :
    ∃ stale, s.monitorTicket? serial = some stale := by
  exact valid.pending_ticket (valid.2.2.2.2.2.2 _ _ _ out kind)

/-! ## Preservation under poll -/

private def After.ticket : After → Option Ticket
  | .wait t => some t
  | _ => none

private def State.insertTicket (s : State lim) (a : Option Ticket) (n : Nat) :=
  match a with
  | some t => (n,t) :: s.tickets
  | none => s.tickets

private def State.nextRead (s : State lim) (a : Option Ticket) (n : Nat) :=
  match a with
  | some .monitors => MonitorRead.awaiting n
  | _ => s.monitorRead

-- Advance can schedule additional non-monitor work (e.g. creating
-- properties after the GC). None of it may alter this projection.
private structure Advanced (s t : State lim) (sent : Client.Write lim) (a : Option Ticket) :
    Prop where
  client : t.client = sent.state
  data : t.monitors = s.monitors
  phase : t.monitorRead = s.nextRead a sent.out.sent.serial
  tickets : t.tickets = s.insertTicket a sent.out.sent.serial
  jobs : t.jobs.filter discoveryJob = s.jobs.filter discoveryJob

private theorem reload_jobs {s t : State lim} (ok : s.reload = .ok t) :
    t.client = s.client ∧ t.monitors = s.monitors ∧ t.monitorRead = s.monitorRead ∧
    t.tickets = s.tickets ∧ t.jobs.filter discoveryJob = s.jobs.filter discoveryJob := by
  simp only [State.reload,State.add,Translate.requests,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok
  all_goals refine ⟨rfl,rfl,rfl,rfl,?_⟩
  all_goals first | rfl | simp [wait,discoveryJob,discoveryTicket,RandR.query]

private theorem advance_jobs {s t : State lim} {job : Job} {sent : Client.Write lim}
    (ok : s.advance job sent = .ok t) : Advanced s t sent job.after.ticket := by
  simp only [State.advance,State.add,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  case h_2 =>
    rename_i ticket tag
    split at ok <;> try contradiction
    cases ok
    rw [tag]
    cases ticket <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  case h_3 =>
    rename_i tag
    split at ok <;> try contradiction
    obtain ⟨a,b,c,d,e⟩ := reload_jobs ok
    rw [tag]
    exact ⟨a,b,c,d,e⟩
  all_goals
    rename_i tag
    repeat' split at ok <;> try contradiction
    all_goals cases ok
    all_goals rw [tag]; refine ⟨rfl,rfl,rfl,rfl,?_⟩
    all_goals first | rfl | simp [List.filter_append,discoveryJob,properties,
      List.filter_map]

private def covers (p : Sequence.Pending) (a : Option Ticket) : Prop :=
  ∀ k, p.reply = some (.randr k) → a = some (match k with | .version => .version | .monitors => .monitors)

private theorem extend_consistency {s t : State lim} {root : UInt32} {log delta}
    {p : Sequence.Pending} {a : Option Ticket}
    (valid : s.MonitorConsistent root log)
    (same : t.client.choice.screen.root = s.client.choice.screen.root) (live : t.client.closed = false)
    (push : Sequence.Push s.client.seq t.client.seq p)
    (tickets : t.tickets = s.insertTicket a s.client.seq.next)
    (paired : covers p a)
    (records : ∀ record ∈ delta, record.Realized lim root)
    (stage : Discovery t root (log ++ delta)) : t.MonitorConsistent root (log ++ delta) := by
  obtain ⟨target,_,history,_,distinct,bounded,tracked⟩ := valid
  refine ⟨same.trans target,live,?_,stage,?_,?_,?_⟩
  · intro record mem
    exact (List.mem_append.mp mem).elim (history record) (records record)
  · rw [tickets]
    cases a with
    | none => exact distinct
    | some value =>
      refine List.nodup_cons.mpr ⟨?_,distinct⟩
      intro bad
      obtain ⟨entry,mem,eq⟩ := List.mem_map.mp bad
      exact (Nat.ne_of_lt (bounded entry mem)) eq
  · rw [tickets,push.next]
    intro entry mem
    cases a
    · exact Nat.lt_succ_of_lt (bounded entry mem)
    · rcases List.mem_cons.mp mem with rfl | old
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (bounded entry old)
  · intro n x k out kind
    rw [tickets]
    rcases (Client.outstanding_push push).mp out with old | ⟨rfl,rfl⟩
    · have hit := tracked n x k old kind
      cases a
      · exact hit
      · simp [State.insertTicket,List.lookup_cons,beq_eq_false_iff_ne.mpr (Nat.ne_of_lt old.2.1),hit]
    · rw [paired k kind]
      simp [State.insertTicket]

private structure Stable (s t : State lim) : Prop where
  metadata : t.client.monitors = s.client.monitors
  jobs : t.jobs.filter discoveryJob = s.jobs.filter discoveryJob
  tickets : t.tickets.filter (discoveryTicket ·.2) = s.tickets.filter (discoveryTicket ·.2)
  data : t.monitors = s.monitors
  phase : t.monitorRead = s.monitorRead

private theorem Stable.shape {s t : State lim} (h : Stable s t) {m js ts}
    (ok : s.shape m js ts) : t.shape m js ts :=
  ⟨h.metadata.trans ok.1,h.jobs.trans ok.2.1,h.tickets.trans ok.2.2⟩

private theorem Stable.beforeRead {s t : State lim} (h : Stable s t)
    (ok : s.beforeRead) : t.beforeRead := ⟨h.phase.trans ok.1,h.data.trans ok.2⟩

private theorem Stable.subscribed {s t : State lim} {entry}
    (h : Stable s t) (push : Sequence.Push s.client.seq t.client.seq entry)
    {root e v first} (ok : s.subscribed root e v first) : t.subscribed root e v first := by
  unfold State.subscribed at *
  rw [h.phase]
  cases phase : s.monitorRead <;> rw [phase] at ok
  · exact ⟨h.shape ok.1,h.data.symm ▸ ok.2⟩
  · exact h.shape ok
  all_goals exact ⟨h.shape ok.1,ok.2.1,(Client.outstanding_push push).mpr (.inl ok.2.2)⟩

private theorem Discovery.keep {s t : State lim} {entry root log}
    (plan : Discovery s root log) (h : Stable s t)
    (push : Sequence.Push s.client.seq t.client.seq entry) : Discovery t root log := by
  cases plan with
  | initial b a => exact .initial (h.beforeRead b) (h.shape a)
  | queued b a => exact .queued (h.beforeRead b) (h.shape a)
  | asking q b a p =>
    exact .asking q (h.beforeRead b) (h.shape a) ((Client.outstanding_push push).mpr (.inl p))
  | absent q major first err order b a =>
    exact .absent q major first err (by rw [push.acknowledged]; exact order) (h.beforeRead b) (h.shape a)
  | present q e err order valid b a =>
    exact .present q e err (by rw [push.acknowledged]; exact order) valid (h.beforeRead b) (h.shape a)
  | version q e err n order valid target b a p =>
    exact .version q e err n (by rw [push.acknowledged]; exact order) valid target
      (h.beforeRead b) (h.shape a) ((Client.outstanding_push push).mpr (.inl p))
  | fallback q e err n v order valid target old b a =>
    exact .fallback q e err n v (by rw [push.acknowledged]; exact order) valid target old
      (h.beforeRead b) (h.shape a)
  | subscribing q e err n v order valid target supported empty queued a =>
    exact .subscribing q e err n v (by rw [push.acknowledged]; exact order) valid target supported
      (h.data.trans empty) (h.phase.trans queued) (h.shape a)
  | listening q e err n v first order valid target supported selection phase =>
    refine .listening q e err n v first ?_ valid target supported ?_ (h.subscribed push phase)
    · rw [push.acknowledged,push.next]
      exact ⟨order.1,order.2.1,order.2.2.1,order.2.2.2.1,Nat.lt_succ_of_lt order.2.2.2.2⟩
    · rw [push.acknowledged]
      exact fun lt => (Client.outstanding_push push).mpr (.inl (selection lt))

private def recordFor (op : Sequence.Operation) (n : Nat) : List Client.DiscoveryRecord :=
  match op with
  | .graphics g => if g = RandR.query then [.sent n op] else []
  | .randr _ _ _ .queryVersion | .randr _ _ _ (.selectInput true) => [.sent n op]
  | _ => []

/-- The negotiation writes contributed by this poll. A synchronization
leaves the head for retry, so contributes no record. GetMonitors is tracked
by its live session ticket rather than retained in discovery history. -/
def State.discoveryWrites (s : State lim) (w : Write lim) : List Client.DiscoveryRecord :=
  if w.retry then [] else match s.jobs with
    | j :: _ => recordFor j.op w.serial
    | [] => []

private theorem quiet_advance {s t : State lim} {job : Job} {tail} {sent : Client.Write lim}
    {log root} (valid : s.MonitorConsistent root log)
    (jobs : s.jobs = job :: tail) (issued : s.client.issue job.op job.auth 0 = .ok (some sent))
    (ok : Advanced {s with jobs := tail} t sent job.after.ticket)
    (quiet : discoveryJob job = false) :
    t.MonitorConsistent root (log ++ recordFor job.op sent.out.sent.serial) := by
  have facts := Client.State.monitor_write issued
  have op : Client.monitorOp job.op = false := (Bool.or_eq_false_iff.mp quiet).1
  have records : recordFor job.op sent.out.sent.serial = [] := by
    cases eq : job.op <;> rw [eq] at op <;> try rfl
    · simp only [Client.monitorOp,decide_eq_false_iff_not] at op
      simp [recordFor,op]
    · contradiction
  rw [records]
  obtain ⟨metadata,other⟩ := facts.unchanged (.inr op)
  have push : Sequence.Push s.client.seq t.client.seq sent.out.sent.entry :=
    by rw [ok.client]; exact facts.push
  refine extend_consistency valid (by rw [ok.client]; exact facts.root)
    (by rw [ok.client]; exact facts.live) push (a := job.after.ticket)
    (by rw [ok.tickets,facts.serial]; rfl) (fun k h => absurd h (other k)) (by simp) ?_
  rw [List.append_nil]
  apply valid.2.2.2.1.keep _ push
  have safe := (Bool.or_eq_false_iff.mp quiet).2
  refine ⟨by rw [ok.client]; exact metadata,?_,?_,ok.data,?_⟩
  · rw [ok.jobs,jobs,List.filter_cons_of_neg (by simp [quiet])]
  · rw [ok.tickets]
    split at safe
    · rename_i ticket tag
      simp [tag,After.ticket,State.insertTicket,safe]
    · cases h : job.after <;> try rfl
      rename_i notWait ticket
      exact False.elim (notWait ticket h)
  · rw [ok.phase]
    split at safe
    · rename_i ticket tag
      rw [tag]
      cases ticket <;> first | rfl | contradiction
    · cases h : job.after <;> try rfl
      rename_i notWait ticket
      exact False.elim (notWait ticket h)

-- Only the four discovery commands can head the projected queue.
private inductive Head (s : State lim) (root : UInt32) :
    List Client.DiscoveryRecord → Job → List Job → Prop
  | query (empty : s.beforeRead) (shape : s.shape {} [wait queryOp .randr] []) :
      Head s root [] (wait queryOp .randr) []
  | version (q : Nat) (e : RandR.Extension) (err : UInt8)
      (order : 0 < q ∧ q ≤ s.client.seq.acknowledged) (valid : e.valid)
      (empty : s.beforeRead)
      (shape : s.shape {extension? := some e} [wait (versionOp root e) .version] []) :
      Head s root (found q e err) (wait (versionOp root e) .version) []
  | select (q : Nat) (e : RandR.Extension) (err : UInt8) (n : Nat) (v : RandR.Version)
      (order : 0 < q ∧ q < n ∧ n ≤ s.client.seq.acknowledged)
      (valid : e.valid) (target : root ≠ 0) (supported : v.supported)
      (queued : s.monitorRead = .queued) (fresh : s.client.monitors.query = none)
      (tickets : s.tickets.filter (discoveryTicket ·.2) = []) :
      Head s root (negotiated root q e err n v) {op := .randr e root (some v) (.selectInput true)}
        [wait (.randr e root (some v) .getMonitors) .monitors]
  | monitors (q : Nat) (e : RandR.Extension) (err : UInt8) (n : Nat) (v : RandR.Version)
      (first : Nat) (order : 0 < q ∧ q < n ∧ n ≤ s.client.seq.acknowledged ∧
        n < first ∧ first < s.client.seq.next)
      (valid : e.valid) (target : root ≠ 0) (supported : v.supported)
      (selection : s.client.seq.acknowledged < first → Client.Outstanding s.client.seq first
        ((Sequence.Operation.randr e root (some v) (.selectInput true)).pending 0))
      (shape : s.shape {extension? := some e,version := some v,selected := some first}
        [wait (.randr e root (some v) .getMonitors) .monitors] []) :
      Head s root (negotiated root q e err n v ++
        [.sent first (.randr e root (some v) (.selectInput true))])
        (wait (.randr e root (some v) .getMonitors) .monitors) []

private theorem Discovery.head {s : State lim} {root log job tail}
    (plan : Discovery s root log) (jobs : s.jobs.filter discoveryJob = job :: tail) :
    Head s root log job tail := by
  cases plan
  case queued b h =>
    cases jobs.symm.trans h.2.1
    exact .query b h
  case present q e err order valid b h =>
    cases jobs.symm.trans h.2.1
    exact .version q e err order valid b h
  case subscribing q e err n v order valid target supported _ queued h =>
    cases jobs.symm.trans h.2.1
    exact .select q e err n v order valid target supported queued (by rw [h.1]) h.2.2
  case listening q e err n v first order valid target supported selection phase =>
    unfold State.subscribed at phase
    cases read : s.monitorRead <;> rw [read] at phase
    case queued =>
      cases jobs.symm.trans phase.2.1
      exact .monitors q e err n v first order valid target supported selection phase
    all_goals cases jobs.symm.trans phase.1.2.1
  all_goals
    have vacant : ∃ m ts, s.shape m [] ts := ⟨_,_,by assumption⟩
    obtain ⟨_,_,h⟩ := vacant
    cases jobs.symm.trans h.2.1

private theorem Head.same {s : State lim} {root log job tail} {sent : Client.Write lim}
    (head : Head s root log job tail) (issued : s.client.issue job.op job.auth 0 = .ok (some sent))
    (normal : sent.retry = false) :
    sent.out.op = job.op ∧ job.auth = [] ∧ covers (job.op.pending 0) job.after.ticket := by
  have packet := (s.client.issue_ok _ _ _ _ issued).2.1
  cases head
  · exact ⟨Resources.issue_negotiates _ _ _ _ _ _ _ _ packet normal (.inl rfl),rfl,
      fun k h => by cases h⟩
  all_goals
    refine ⟨Resources.issue_randr packet normal,rfl,?_⟩
    intro k h
    cases h <;> rfl

private theorem Head.advance {s t : State lim} {root log job rest} {sent : Client.Write lim}
    (head : Head s root log job rest)
    (issued : s.client.issue job.op job.auth 0 = .ok (some sent)) (normal : sent.retry = false)
    (client : t.client = sent.state) (data : t.monitors = s.monitors)
    (phase : t.monitorRead = s.nextRead job.after.ticket s.client.seq.next)
    (tickets : t.tickets = s.insertTicket job.after.ticket s.client.seq.next)
    (jobs : t.jobs.filter discoveryJob = rest)
    (push : Sequence.Push s.client.seq t.client.seq (job.op.pending 0)) :
    Discovery t root (log ++ recordFor job.op s.client.seq.next) := by
  have last : Client.Outstanding t.client.seq s.client.seq.next (job.op.pending 0) :=
    (Client.outstanding_push push).mpr (.inr ⟨rfl,rfl⟩)
  cases head with
  | query b h =>
    have m := (s.client.issue_randr_discovery _ _ _ issued normal).2.2.1
    refine .asking s.client.seq.next ⟨phase.trans b.1,data.trans b.2⟩
      ⟨by rw [client,m,h.1],jobs,?_⟩ last
    simp only [tickets,wait,After.ticket,State.insertTicket,List.filter_cons,h.2.2]; rfl
  | version q e err order valid b h =>
    obtain ⟨_,_,_,target,_,_,_,_,_,_,_,m⟩ :=
      s.client.issue_randr e root none .queryVersion _ _ _ issued normal
    refine .version q e err s.client.seq.next (by rw [push.acknowledged]; exact order) valid target
      ⟨phase.trans b.1,data.trans b.2⟩ ⟨by rw [client]; exact m.trans h.1,jobs,?_⟩ last
    simp only [tickets,wait,After.ticket,State.insertTicket,List.filter_cons,h.2.2]; rfl
  | select q e err n v order valid target supported queued fresh empty =>
    obtain ⟨ext,_,_,_,version,_,_,_,_,_,_,m⟩ :=
      s.client.issue_randr e root (some v) (.selectInput true) _ _ _ issued normal
    refine .listening q e err n v s.client.seq.next ?_ valid target supported (fun _ => last) ?_
    · rw [push.acknowledged,push.next]
      refine ⟨order.1,order.2.1,order.2.2,?_,Nat.lt_succ_self _⟩
      unfold Sequence.State.next
      omega
    · unfold State.subscribed
      rw [phase.trans queued]
      refine ⟨?_,jobs,by rw [tickets]; exact empty⟩
      rw [client,m]
      simp [ext,version,fresh]
  | monitors q e err n v first order valid target supported selection h =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,m⟩ :=
      s.client.issue_randr e root (some v) .getMonitors _ _ _ issued normal
    rw [show recordFor _ _ = [] from rfl,List.append_nil]
    refine .listening q e err n v first ?_ valid target supported ?_ ?_
    · rw [push.acknowledged,push.next]
      exact ⟨order.1,order.2.1,order.2.2.1,order.2.2.2.1,Nat.lt_succ_of_lt order.2.2.2.2⟩
    · rw [push.acknowledged]
      exact fun lt => (Client.outstanding_push push).mpr (.inl (selection lt))
    · unfold State.subscribed
      change t.monitorRead = .awaiting s.client.seq.next at phase
      rw [phase]
      refine ⟨⟨by rw [client]; exact m.trans h.1,jobs,?_⟩,order.2.2.2.2,last⟩
      simp only [tickets,wait,After.ticket,State.insertTicket,List.filter_cons,h.2.2]; rfl

private theorem active_advance {s t : State lim} {job : Job} {tail} {sent : Client.Write lim}
    {log root} (valid : s.MonitorConsistent root log)
    (jobs : s.jobs = job :: tail) (issued : s.client.issue job.op job.auth 0 = .ok (some sent))
    (ok : Advanced {s with jobs := tail} t sent job.after.ticket)
    (normal : sent.retry = false) (active : discoveryJob job = true) :
    t.MonitorConsistent root (log ++ recordFor job.op sent.out.sent.serial) := by
  have facts := Client.State.monitor_write issued
  have head : Head s root log job (tail.filter discoveryJob) :=
    valid.2.2.2.1.head (by rw [jobs,List.filter_cons_of_pos active])
  obtain ⟨same,auth,paired⟩ := head.same issued normal
  have entry := facts.normal normal
  rw [same] at entry
  have push : Sequence.Push s.client.seq t.client.seq (job.op.pending 0) := by
    rw [ok.client,← entry]
    exact facts.push
  rw [facts.serial]
  refine extend_consistency valid (by rw [ok.client]; exact facts.root)
    (by rw [ok.client]; exact facts.live) push (a := job.after.ticket)
    (by rw [ok.tickets,facts.serial]; rfl) paired ?_ ?_
  · have occurs : (Client.DiscoveryRecord.sent s.client.seq.next job.op).Realized lim root :=
      ⟨s.client,sent,valid.1,by rw [← auth]; exact issued,normal,same,facts.serial,entry⟩
    intro record mem
    unfold recordFor at mem
    repeat' split at mem
    all_goals simp only [List.mem_singleton,List.not_mem_nil] at mem
    all_goals first | contradiction | exact mem.symm ▸ occurs
  · exact head.advance issued normal ok.client ok.data
      (by rw [ok.phase,facts.serial]; rfl) (by rw [ok.tickets,facts.serial]; rfl) ok.jobs push

private theorem barrier_consistent {s : State lim} {job : Job} {sent : Client.Write lim}
    {log root} (valid : s.MonitorConsistent root log)
    (issued : s.client.issue job.op job.auth 0 = .ok (some sent)) (retry : sent.retry = true) :
    State.MonitorConsistent {s with client := sent.state} root log := by
  have facts := Client.State.monitor_write issued
  obtain ⟨metadata,other⟩ := facts.unchanged (.inl retry)
  have stable : Stable s {s with client := sent.state} := ⟨metadata,rfl,rfl,rfl,rfl⟩
  have step := valid.2.2.2.1.keep stable facts.push
  simpa only [List.append_nil] using extend_consistency (t := {s with client := sent.state})
    (delta := []) (a := none) valid facts.root facts.live facts.push rfl
    (fun k h => absurd h (other k)) (by simp) (by simpa only [List.append_nil] using step)

/-- All successful polls preserve the live invariant and append precisely
their negotiation records. Forced synchronization consumes a FIFO slot
without consuming the waiting job, a ticket or a discovery step. -/
theorem State.poll_consistent {s : State lim} {root log} {w : Write lim}
    (valid : s.MonitorConsistent root log) (poll : s.poll = .ok (some w)) :
    w.state.MonitorConsistent root (log ++ s.discoveryWrites w) ∧
    w.serial = s.client.seq.next ∧
    ∃ p, Sequence.Push s.client.seq w.state.client.seq p ∧
      (w.retry = true → p = Sequence.barrier ∧ s.discoveryWrites w = [] ∧
        w.state.jobs = s.jobs ∧ w.state.tickets = s.tickets ∧
        w.state.monitorRead = s.monitorRead ∧ w.state.client.monitors = s.client.monitors) := by
  simp only [State.poll,bind,Except.bind,pure,Except.pure] at poll
  split at poll <;> try cases poll
  split at poll
  case h_2 => cases poll
  rename_i job tail jobs
  split at poll <;> try contradiction
  split at poll <;> try contradiction
  split at poll
  case h_2 => cases poll
  rename_i sent issued
  have facts := Client.State.monitor_write issued
  cases retry : sent.retry
  · simp only [retry,Bool.false_eq_true,↓reduceIte] at poll
    split at poll <;> try contradiction
    rename_i t done
    cases poll
    have ok := advance_jobs done
    refine ⟨?_,facts.serial,sent.out.sent.entry,?_,?_⟩
    · simp only [discoveryWrites,Bool.false_eq_true,↓reduceIte,jobs]
      cases active : discoveryJob job
      · exact quiet_advance valid jobs issued ok active
      · exact active_advance valid jobs issued ok retry active
    · dsimp only
      rw [ok.client]
      exact facts.push
    · simp
  · simp only [retry,↓reduceIte] at poll
    cases poll
    refine ⟨?_,facts.serial,_,facts.push,fun _ =>
      ⟨facts.barrier retry,by simp [discoveryWrites],rfl,rfl,rfl,(facts.unchanged (.inl retry)).1⟩⟩
    simp only [discoveryWrites,↓reduceIte,List.append_nil]
    exact barrier_consistent (job := job) valid issued retry

/-- At the reserved slot poll writes an actual GetInputFocus, locks the
queue and preserves the job and all monitor commitments for retry. -/
def State.BarrierKept (s : State lim) (w : Write lim) : Prop :=
  w.state.jobs = s.jobs ∧ w.state.tickets = s.tickets ∧ w.state.monitorRead = s.monitorRead ∧
  w.state.client.monitors = s.client.monitors ∧ w.state.monitors = s.monitors ∧
  w.state.client.seq.locked = true ∧ w.state.poll = .ok none ∧
  s.discoveryWrites w = [] ∧ WindowRequest.getInputFocus.encode lim s.client.caps = .ok w.bytes

/-- A locked queue or a full queue cannot produce a successor or a packet. -/
theorem State.poll_blocked {s : State lim}
    (blocked : s.client.seq.locked = true ∨ Sequence.capacity lim ≤ s.client.seq.count) :
    s.poll = .ok none := by
  have off : s.writable = false := by
    rcases blocked with locked | full
    · simp [writable,locked]
    · simp [writable,Nat.not_lt.mpr full]
  simp [poll,off,pure,Except.pure]

/-- Poll exposes the client's bytes unchanged. The retry bit coincides
with the reserved slot, and only that slot sends the synchronization. -/
theorem State.poll_pressure {s : State lim} {w : Write lim} (ok : s.poll = .ok (some w)) :
    (w.retry = true ↔ Sequence.needsBarrier s.client.seq lim) ∧
    (w.retry = true → s.BarrierKept w) ∧
    ∃ op auth sent, s.client.issue op auth 0 = .ok (some sent) ∧
      w.state.client = sent.state ∧ w.serial = sent.out.sent.serial ∧
      w.bytes = sent.bytes ∧ w.retry = sent.retry := by
  simp only [poll,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try cases ok
  split at ok
  case h_2 => cases ok
  rename_i job tail jobs
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok
  case h_2 => cases ok
  rename_i sent issued
  have resource := (s.client.issue_ok _ _ _ _ issued).2.1
  have write := (Resources.issue_ok _ _ _ _ _ _ _ _ resource).1
  obtain ⟨_,_,_,_,_,lock,entry,encoded⟩ := Sequence.State.issue_ok write
  have retry : sent.retry = true ↔ Sequence.needsBarrier s.client.seq lim := by
    unfold Client.Write.retry
    rw [entry]
    split
    · exact iff_of_true rfl (by assumption)
    · rename_i normal
      simp only [normal,iff_false]
      cases sent.out.op <;> simp [Sequence.Operation.pending]
  cases h : sent.retry
  · simp only [h,Bool.false_eq_true,↓reduceIte] at ok
    split at ok <;> try contradiction
    rename_i t done
    cases ok
    rw [h] at retry
    exact ⟨retry,by simp,_,_,sent,issued,(advance_jobs done).client,rfl,rfl,h.symm⟩
  · simp only [h,↓reduceIte] at ok
    cases ok
    have locked : sent.state.seq.locked = true := by
      rw [(s.client.issue_ok _ _ _ _ issued).2.2.1,lock]
      exact h
    have metadata := ((Client.State.monitor_write issued).unchanged (.inl h)).1
    have frame := encoded h
    rw [h] at retry
    exact ⟨retry,fun _ => ⟨rfl,rfl,rfl,metadata,rfl,locked,poll_blocked (.inl locked),rfl,frame⟩,
      _,_,sent,issued,rfl,rfl,rfl,h.symm⟩

/-! ## Startup order

The last atom request, RESOURCE_MANAGER and optional BIG-REQUESTS
enablement form a single chain. Only its last answer can enqueue
QueryExtension RANDR. Each link lives either in the job list or at a
specific typed pending serial. The other discovery requests (for example
SHM) can interleave without gaining the right to restart this chain.
-/

private inductive Link where
  | atoms | dpi | big

private def Link.kind : Link → ReplyKind
  | .atoms => .internAtom
  | .dpi => .getProperty
  | .big => .bigRequestsEnable

private def link : Ticket → Option Link
  | .atoms => some .atoms
  | .dpi => some .dpi
  | .big => some .big
  | _ => none

private def linkJob (j : Job) : Option (Link × Sequence.Pending) := do
  let ticket ← j.after.ticket
  return (← link ticket,j.op.pending 0)

private def linkTicket (t : Nat × Ticket) : Option (Nat × Link) :=
  (link t.2).map (t.1,·)

private def State.queuedLinks (s : State lim) := s.jobs.filterMap linkJob
private def State.linkSerials (s : State lim) := s.tickets.filterMap linkTicket

-- The root for RESOURCE_MANAGER is screen zero, independently of the
-- screen selected for the application's windows.
private def Link.entry (a : Link) (info : Setup.Info) (code : UInt8) : Sequence.Pending :=
  match a with
  | .atoms => ⟨16,some .internAtom,0,false,0,none⟩
  | .dpi => ⟨20,some .getProperty,0,false,0,info.screens[0]?.map (·.root)⟩
  | .big => ⟨code,some .bigRequestsEnable,0,false,0,none⟩

private theorem Link.entry_kind (a : Link) (info code) :
    (a.entry info code).reply = some a.kind := by cases a <;> rfl

private def State.upstream (s : State lim) : Prop :=
  ∃ a : Link,
    ((∃ k, s.queuedLinks = [(a,a.entry s.client.info k)]) ∧ s.linkSerials = []) ∨
    (s.queuedLinks = [] ∧ ∃ n entry, s.linkSerials = [(n,a)] ∧
      Client.Outstanding s.client.seq n entry ∧ entry.reply = some a.kind ∧
      (∃ k, entry = a.entry s.client.info k) ∧
      (a = .big → s.client.big.opcode = some entry.opcode) ∧
      (a = .dpi → entry.subject.isSome))

private def State.order (s : State lim) (log : List Client.DiscoveryRecord) : Prop :=
  (log = [] ∧ s.jobs.filter discoveryJob = [] ∧ s.upstream) ∨
  (s.queuedLinks = [] ∧ s.linkSerials = [] ∧
    (log ≠ [] ∨ s.jobs.filter discoveryJob = [wait queryOp .randr]))

private def earlyTicket : Ticket → Bool
  | .atoms | .dpi | .big | .randr | .version | .monitors
  | .shm | .shmVersion | .present | .presentVersion => true
  | _ => false

private def earlyJob (j : Job) : Bool :=
  match j.after with
  | .ordinary => true
  | .wait ticket => earlyTicket ticket
  | _ => false

private def State.discovering (s : State lim) : Prop :=
  s.discovered = false ∧ s.closing = false ∧ s.refresh = none ∧ s.slots = [] ∧
    s.client.WatchIdle ∧ (∀ j ∈ s.jobs, earlyJob j) ∧ (∀ t ∈ s.tickets, earlyTicket t.2)

/-- Before opening windows the session requires a monitor snapshot, an
absent extension or a version answer that selects the fallback. -/
def State.ScaleSettled (s : State lim) (log : List Client.DiscoveryRecord) : Prop :=
  s.monitors.isSome ∨
  (∃ q major first err,
    Client.DiscoveryRecord.answered q queryOp (.extension false major first err) ∈ log) ∨
  ∃ n e root v, v.supported = false ∧
    Client.DiscoveryRecord.answered n (versionOp root e) (.randr (.version v)) ∈ log

/-- Monitor consistency strengthened with the startup ticket chain and
the preconditions for opening the independent peer and settings writers. -/
def State.StartupConsistent (s : State lim) (root : UInt32)
    (log : List Client.DiscoveryRecord) : Prop :=
  s.MonitorConsistent root log ∧ (s.order log ∧ (log = [] → s.client.big.Stable)) ∧ (s.ScaleSettled log ∨ s.discovering)

/-- Every successful setup has exactly the final atom job in the chain,
including when optional settings names lengthen the initial batch. -/
theorem start_order {cfg : Startup.Config} {info : Setup.Info} {client : Client.State lim}
    {s : State lim} (fresh : Client.start lim info cfg.screen = .ok client)
    (init : start cfg client = .ok s) : s.StartupConsistent s.client.choice.screen.root [] := by
  obtain ⟨monitor,_,_,_,before,_⟩ := start_initial fresh init
  refine ⟨monitor,⟨.inl ⟨rfl,before,?_⟩,?_⟩,.inr ?_⟩
  all_goals
    simp only [start,State.add,bind,Except.bind,pure,Except.pure] at init
    split at init <;> try contradiction
    cases init
  · refine ⟨.atoms,.inl ⟨⟨0,?_⟩,rfl⟩⟩
    cases on : cfg.xsettings <;> rfl
  · exact fun _ => Client.start_stable fresh
  · refine ⟨rfl,rfl,rfl,rfl,Client.start_idle fresh,?_,by simp⟩
    intro j mem
    simp only [Bool.false_eq_true,↓reduceIte,List.nil_append] at mem
    obtain ⟨i,h,rfl⟩ := List.mem_mapIdx.mp mem
    repeat' split
    all_goals rfl

/-- A complete setup starts the ordering invariant at the actual chosen root. -/
theorem connect_order {cfg : Startup.Config} {r next : Reader} {s : State lim}
    (ok : connect lim cfg r = .ok (.ready s next)) :
    s.StartupConsistent s.client.choice.screen.root [] := by
  obtain ⟨_,_,_,_,fresh,init⟩ := connect_initial ok
  exact start_order fresh init

/-- Readiness and graceful closing require a completed scale decision. -/
theorem State.StartupConsistent.settled {s : State lim} {root log}
    (valid : s.StartupConsistent root log) (live : s.ready = true ∨ s.closing = true) :
    s.ScaleSettled log := by
  rcases valid.2.2 with h | h
  · exact h
  · simp [ready,h.1,h.2.1] at live

/-- Before the scale decision the private watch has no serial, and no
independent writer can take one from the shared sequence queue. -/
theorem State.StartupConsistent.isolated {s : State lim} {root log}
    (valid : s.StartupConsistent root log) (early : ¬s.ScaleSettled log) :
    s.ready = false ∧ s.closing = false ∧ s.client.WatchIdle ∧
    (∀ d, s.client.settings.any (·.matchesDelivery d) = false) ∧
    s.pollSettings = .ok none ∧ s.pollSelection = .ok none ∧ s.pollXdnd = .ok none := by
  obtain ⟨off,live,_,_,idle,_⟩ := valid.2.2.resolve_left early
  have busy : s.ready = false := by simp [ready,off]
  refine ⟨busy,live,idle,idle.unmatched,?_⟩
  simp [pollSettings,pollSelection,pollXdnd,settingsWritable,selectionWritable,xdndWritable,
    busy,pure,Except.pure]

/-- Once discovery starts, no queued or outstanding atom, DPI or enable
ticket remains that could launch a second RANDR query. -/
theorem State.StartupConsistent.once {s : State lim} {root log}
    (valid : s.StartupConsistent root log)
    (started : log ≠ [] ∨ s.jobs.filter discoveryJob ≠ []) :
    s.queuedLinks = [] ∧ s.linkSerials = [] := by
  rcases valid.2.1.1 with ⟨h,j,_⟩ | ⟨a,b,_⟩
  · simp [h,j] at started
  · exact ⟨a,b⟩

private theorem State.ScaleSettled.extend {s t : State lim} {log}
    (done : s.ScaleSettled log) (data : t.monitors = s.monitors) (delta) :
    t.ScaleSettled (log ++ delta) := by
  rcases done with snapshot | ⟨q,major,first,err,absent⟩ | ⟨n,e,root,v,old,found⟩
  · exact .inl (by rw [data]; exact snapshot)
  · exact .inr (.inl ⟨q,major,first,err,List.mem_append_left _ absent⟩)
  · exact .inr (.inr ⟨n,e,root,v,old,List.mem_append_left _ found⟩)

private theorem reload_links {s t : State lim} (ok : s.reload = .ok t) :
    t.queuedLinks = s.queuedLinks := by
  simp only [State.reload,State.add,Translate.requests,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok
  all_goals first | rfl | simp [State.queuedLinks,wait,linkJob,After.ticket,link]

private theorem advance_links {s t : State lim} {job : Job} {sent : Client.Write lim}
    (ok : s.advance job sent = .ok t) : t.queuedLinks = s.queuedLinks := by
  simp only [State.advance,State.add,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  case h_3 =>
    split at ok <;> try contradiction
    have eq := reload_links ok
    exact eq
  all_goals
    repeat' split at ok <;> try contradiction
    all_goals cases ok
    all_goals first | rfl | simp [State.queuedLinks,properties,List.filterMap_map]
    all_goals
      apply (congrArg (fun xs => xs ++ _) _).trans (List.nil_append _)
      exact List.filterMap_eq_nil_iff.mpr fun _ _ => rfl

private theorem early_advance {s t : State lim} {job : Job} {tail} {sent : Client.Write lim}
    (jobs : s.jobs = job :: tail) (issued : s.client.issue job.op job.auth 0 = .ok (some sent))
    (ok : State.advance {s with jobs := tail} job sent = .ok t)
    (early : s.discovering) : t.discovering := by
  obtain ⟨off,live,refresh,slots,idle,work,old⟩ := early
  rw [jobs,List.forall_mem_cons] at work
  have watch : sent.state.WatchIdle := by
    unfold Client.State.WatchIdle
    rw [(Client.State.issue_startup issued).1]
    exact idle
  have allowed := work.1
  simp only [State.advance,bind,Except.bind,pure,Except.pure] at ok
  unfold earlyJob at allowed
  split at allowed <;> try contradiction
  · rename_i tag
    rw [tag] at ok
    cases ok
    exact ⟨off,live,refresh,slots,watch,work.2,old⟩
  · rename_i ticket tag
    rw [tag] at ok
    simp only at ok
    split at ok <;> try contradiction
    cases ok
    refine ⟨off,live,refresh,slots,watch,work.2,?_⟩
    exact List.forall_mem_cons.mpr ⟨allowed,old⟩

private theorem State.upstream.carry {s t : State lim} {p}
    (old : s.upstream) (push : Sequence.Push s.client.seq t.client.seq p)
    (queued : s.queuedLinks = t.queuedLinks) (tickets : t.linkSerials = s.linkSerials)
    (info : t.client.info = s.client.info) (code : t.client.big.opcode = s.client.big.opcode) :
    t.upstream := by
  obtain ⟨a,front | pending⟩ := old
  · obtain ⟨k,same⟩ := front.1
    exact ⟨a,.inl ⟨⟨k,by rw [info,← queued,same]⟩,tickets.trans front.2⟩⟩
  · obtain ⟨j,n,entry,items,out,kind,request,installed,rooted⟩ := pending
    exact ⟨a,.inr ⟨queued.symm.trans j,n,entry,tickets.trans items,
      (Client.outstanding_push push).mpr (.inl out),kind,by rw [info]; exact request,
      by rw [code]; exact installed,rooted⟩⟩

private theorem order_barrier {s t : State lim} {p log} (order : s.order log)
    (push : Sequence.Push s.client.seq t.client.seq p) (jobs : t.jobs = s.jobs)
    (tickets : t.tickets = s.tickets) (info : t.client.info = s.client.info)
    (code : t.client.big.opcode = s.client.big.opcode) : t.order log := by
  have queued : s.queuedLinks = t.queuedLinks := by simp only [State.queuedLinks,jobs]
  have issued : t.linkSerials = s.linkSerials := by simp only [State.linkSerials,tickets]
  rcases order with ⟨a,b,c⟩ | ⟨a,b,c⟩
  · exact .inl ⟨a,jobs.symm ▸ b,c.carry push queued issued info code⟩
  · exact .inr ⟨queued.symm.trans a,issued.trans b,by rw [jobs]; exact c⟩

private theorem link_advance {s t : State lim} {job : Job} {tail} {sent : Client.Write lim}
    (jobs : s.jobs = job :: tail)
    (ok : State.advance {s with jobs := tail} job sent = .ok t) :
    s.queuedLinks = (linkJob job).toList ++ t.queuedLinks ∧
    t.linkSerials = ((linkJob job).map (sent.out.sent.serial,·.1)).toList ++ s.linkSerials := by
  constructor
  · rw [advance_links ok]
    simp only [State.queuedLinks,jobs,List.filterMap_cons]
    cases linkJob job <;> rfl
  · have tickets := (advance_jobs ok).tickets
    unfold State.linkSerials
    rw [tickets]
    cases tag : job.after.ticket with
    | none => simp [State.insertTicket,linkJob,tag]
    | some ticket =>
      cases lk : link ticket <;>
        simp [linkJob,tag,lk,State.insertTicket,linkTicket]

private theorem property_address {op : Sequence.Operation}
    (kind : (op.pending 0).reply = some .getProperty) : (op.pending 0).subject.isSome := by
  cases op <;> simp only [Sequence.Operation.pending] at kind
  case window x => cases x <;> first | rfl | cases kind
  case graphics x => cases x <;> cases kind
  case randr _ _ _ x => cases x <;> cases kind
  case xkb _ x => cases x <;> cases kind
  all_goals first | cases kind | split at kind <;> cases kind

private theorem upstream_advance {s t : State lim} {job : Job} {tail} {sent : Client.Write lim}
    (jobs : s.jobs = job :: tail) (issued : s.client.issue job.op job.auth 0 = .ok (some sent))
    (normal : sent.retry = false) (ok : State.advance {s with jobs := tail} job sent = .ok t)
    (old : s.upstream) : t.upstream := by
  have facts := Client.State.monitor_write issued
  have push : Sequence.Push s.client.seq t.client.seq sent.out.sent.entry :=
    by rw [(advance_jobs ok).client]; exact facts.push
  obtain ⟨queue,tickets⟩ := link_advance jobs ok
  obtain ⟨info,code,_,big⟩ := Client.State.issue_basis issued
  have client := (advance_jobs ok).client
  cases h : linkJob job with
  | none =>
    rw [h] at queue tickets
    exact old.carry push queue tickets (by rw [client,info]) (by rw [client,code])
  | some pair =>
    obtain ⟨a,kind⟩ := pair
    rw [h] at queue tickets
    obtain ⟨link,⟨⟨k,j⟩,b⟩ | ⟨j,_⟩⟩ := old
    · have eq : (a,kind) :: t.queuedLinks = [(link,link.entry s.client.info k)] := queue.symm.trans j
      injection eq with hd tl
      cases hd
      have pending : job.op.pending 0 = a.entry s.client.info k := by
        simp only [linkJob,bind,Option.bind,pure] at h
        split at h <;> try contradiction
        dsimp only at h
        split at h <;> try contradiction
        exact congrArg Prod.snd (Option.some.inj h)
      have typed : (job.op.pending 0).reply = some a.kind := by rw [pending,Link.entry_kind]
      have actual := Resources.issue_pending
        (s.client.issue_ok _ _ _ _ issued).2.1 normal typed
      refine ⟨a,.inr ⟨by assumption,s.client.seq.next,sent.out.sent.entry,?_,
        (Client.outstanding_push push).mpr (.inr ⟨rfl,rfl⟩),actual ▸ typed,
        ⟨k,by rw [client,info,actual,pending]⟩,?_,?_⟩⟩
      · rw [tickets,b,facts.serial]; rfl
      · intro eq
        subst a
        rw [client]
        exact big normal (by rw [actual,typed]; rfl)
      · intro eq
        subst a
        rw [actual]
        exact property_address typed
    · rw [j] at queue
      contradiction

private theorem quiet_record {job : Job} (quiet : discoveryJob job = false) (n) :
    recordFor job.op n = [] := by
  have op : Client.monitorOp job.op = false := (Bool.or_eq_false_iff.mp quiet).1
  cases eq : job.op <;> rw [eq] at op <;> try rfl
  · simp only [Client.monitorOp,decide_eq_false_iff_not] at op
    simp [recordFor,op]
  · contradiction

private theorem order_advance {s t : State lim} {job : Job} {tail log} {sent : Client.Write lim}
    (jobs : s.jobs = job :: tail) (issued : s.client.issue job.op job.auth 0 = .ok (some sent))
    (normal : sent.retry = false) (ok : State.advance {s with jobs := tail} job sent = .ok t)
    (order : s.order log) : t.order (log ++ recordFor job.op sent.out.sent.serial) := by
  have rest : t.jobs.filter discoveryJob = tail.filter discoveryJob := (advance_jobs ok).jobs
  rcases order with ⟨empty,no,old⟩ | ⟨no,none,started⟩
  · rw [jobs,List.filter_cons] at no
    split at no <;> try contradiction
    rename_i off
    rw [quiet_record (by simpa using off : discoveryJob job = false)]
    exact .inl ⟨by simp [empty],rest.trans no,upstream_advance jobs issued normal ok old⟩
  · obtain ⟨queue,tickets⟩ := link_advance jobs ok
    rw [no] at queue
    cases hit : linkJob job <;> rw [hit] at queue tickets <;> try contradiction
    refine .inr ⟨queue.symm,tickets.trans none,?_⟩
    rcases started with h | query
    · exact .inl (by simp [h])
    rw [jobs,List.filter_cons] at query
    split at query
    · injection query with hd tl
      subst job
      exact .inl (by simp [recordFor,wait,queryOp])
    · exact .inr (rest.trans query)

/-- Preserving the same startup chain through every ordinary writer
continuation includes the retry branch. A synchronization cannot steal
the pending atom, resource property or BIG-REQUESTS serial. -/
theorem State.StartupConsistent.poll {s : State lim} {root log} {w : Write lim}
    (valid : s.StartupConsistent root log) (ok : s.poll = .ok (some w)) :
    w.state.StartupConsistent root (log ++ s.discoveryWrites w) := by
  have monitor := (State.poll_consistent valid.1 ok).1
  refine ⟨monitor,?_⟩
  clear monitor
  simp only [State.poll,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try cases ok
  split at ok
  case h_2 => cases ok
  rename_i job tail jobs
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok
  case h_2 => cases ok
  rename_i sent issued
  cases retry : sent.retry
  · simp only [retry,Bool.false_eq_true,↓reduceIte] at ok
    split at ok <;> try contradiction
    rename_i t done
    cases ok
    simp only [discoveryWrites,Bool.false_eq_true,↓reduceIte,jobs]
    refine ⟨⟨order_advance jobs issued retry done valid.2.1.1,?_⟩,?_⟩
    · intro nil
      rw [(advance_jobs done).client]
      exact (Client.State.issue_basis issued).2.2.1 (valid.2.1.2 (List.append_eq_nil_iff.mp nil).1)
    rcases valid.2.2 with settled | early
    · exact .inl (settled.extend (t := t) (advance_jobs done).data _)
    · exact .inr (early_advance jobs issued done early)
  · simp only [retry,↓reduceIte] at ok
    cases ok
    simp only [discoveryWrites,↓reduceIte,List.append_nil]
    have push := (Client.State.monitor_write issued).push
    obtain ⟨info,code,stable,_⟩ := Client.State.issue_basis issued
    refine ⟨⟨order_barrier (t := {s with client := sent.state}) valid.2.1.1 push rfl rfl info code,
      stable ∘ valid.2.1.2⟩,?_⟩
    rcases valid.2.2 with settled | early
    · exact .inl settled
    · obtain ⟨off,live,refresh,slots,idle,work,old⟩ := early
      refine .inr ⟨off,live,refresh,slots,?_,work,old⟩
      change sent.state.WatchIdle
      unfold Client.State.WatchIdle
      rw [(Client.State.issue_startup issued).1]
      exact idle

private theorem startup_install {s t : State lim} (order : s.StartupConsistent s.client.choice.screen.root [])
    (initial : t.MonitorInitial)
    (settings : t.client.settings = s.client.settings)
    (jobs : t.jobs = s.jobs) (tickets : t.tickets = s.tickets) (seq : t.client.seq = s.client.seq)
    (slots : t.slots = s.slots) (refresh : t.refresh = s.refresh)
    (closing : t.closing = s.closing) (off : t.discovered = s.discovered)
    (data : t.monitors = s.monitors) (info : t.client.info = s.client.info)
    (big : t.client.big = s.client.big) : t.StartupConsistent t.client.choice.screen.root [] := by
  refine ⟨initial.1,?_,?_⟩
  · simpa only [State.order,State.upstream,State.queuedLinks,State.linkSerials,jobs,tickets,seq,info,big]
      using order.2.1
  · simpa only [State.ScaleSettled,State.discovering,Client.State.WatchIdle,
      settings,jobs,tickets,slots,refresh,closing,off,data] using order.2.2

/-- The exact sharing and pacing choices and both clock updates in the
driver's connection branch preserve the initial startup order. -/
theorem connect_installed {cfg : Startup.Config} {r next : Reader} {s : State lim}
    (ok : connect lim cfg r = .ok (.ready s next)) (shared paced : Bool) (now : Nat) :
    let w := if shared then s.allowSharing else s
    let w := if paced then w.allowPacing else w
    let t := (w.selectionTick now).xdndTick now
    t.StartupConsistent t.client.choice.screen.root [] := by
  have init := (connect_initial ok).1.install shared paced now
  have order := connect_order ok
  dsimp only at init ⊢
  generalize hw : (if paced then (if shared then s.allowSharing else s).allowPacing
    else if shared then s.allowSharing else s) = w at init ⊢
  have clocks : ((w.selectionTick now).xdndTick now).client.settings = w.client.settings ∧
      ((w.selectionTick now).xdndTick now).client.seq = w.client.seq ∧
      ((w.selectionTick now).xdndTick now).client.info = w.client.info ∧
      ((w.selectionTick now).xdndTick now).client.big = w.client.big := by
    simp only [State.selectionTick,State.xdndTick,SelectionWire.State.tick,XdndWire.State.tick]
    repeat' split
    all_goals exact ⟨rfl,rfl,rfl,rfl⟩
  apply startup_install order init
  all_goals try first | rw [clocks.1] | rw [clocks.2.1] | rw [clocks.2.2.1] | rw [clocks.2.2.2]
  all_goals subst w; cases shared <;> cases paced <;> rfl

private theorem State.order.claim {s : State lim} {log n ticket a}
    (order : s.order log) (lookup : s.tickets.lookup n = some ticket)
    (stage : link ticket = some a) :
    log = [] ∧ s.jobs.filter discoveryJob = [] ∧ s.queuedLinks = [] ∧
    (s.tickets.filter (·.1 != n)).filterMap linkTicket = [] ∧
    ∃ entry, Client.Outstanding s.client.seq n entry ∧ entry.reply = some a.kind ∧
      (∃ k, entry = a.entry s.client.info k) ∧
      (a = .big → s.client.big.opcode = some entry.opcode) ∧
      (a = .dpi → entry.subject.isSome) := by
  have mem : (n,a) ∈ s.linkSerials := by
    obtain ⟨pre,post,h,_⟩ := List.lookup_eq_some_iff.mp lookup
    exact List.mem_filterMap.mpr ⟨(n,ticket),by simp [h],by simp [linkTicket,stage]⟩
  rcases order with ⟨empty,jobs,b,queued | pending⟩ | ⟨_,off,_⟩
  · simp [queued.2] at mem
  · obtain ⟨no,m,p,items,out,kind,basis⟩ := pending
    rw [items,List.mem_singleton,Prod.mk.injEq] at mem
    obtain ⟨rfl,rfl⟩ := mem
    refine ⟨empty,jobs,no,?_,p,out,kind,basis⟩
    apply List.filterMap_eq_nil_iff.mpr
    intro pair kept
    obtain ⟨old,different⟩ := List.mem_filter.mp kept
    cases eq : linkTicket pair
    · rfl
    · rename_i found
      have present : found ∈ s.linkSerials := List.mem_filterMap.mpr ⟨pair,old,eq⟩
      rw [items,List.mem_singleton] at present
      unfold linkTicket Option.map at eq
      split at eq <;> try contradiction
      cases eq
      simp at present
      exact absurd present.1 (bne_iff_ne.mp different)
  · simp [off] at mem

private theorem State.order.cleared {s t : State lim}
    (before : s.jobs.filter discoveryJob = []) (links : s.queuedLinks = [])
    (none : s.linkSerials = []) (query : s.queryRandR = .ok t) :
    t.order [] ∧ t.jobs.filter discoveryJob = [wait queryOp .randr] := by
  simp only [queryRandR,State.add,bind,Except.bind,pure,Except.pure] at query
  split at query <;> try contradiction
  cases query
  have jobs : (s.jobs ++ [wait queryOp .randr]).filter discoveryJob = [wait queryOp .randr] := by
    rw [List.filter_append,before]
    rfl
  exact ⟨.inr ⟨by simp [State.queuedLinks,List.filterMap_append,
    show s.jobs.filterMap linkJob = [] from links,wait,linkJob,After.ticket,link],none,.inr jobs⟩,jobs⟩

private theorem scale_answer {s t : State lim} {data : ReplyData} {ticket : Ticket}
    (before : s.jobs.filter discoveryJob = []) (links : s.queuedLinks = [])
    (none : s.linkSerials = []) (step : ticket = .dpi ∨ ticket = .big)
    (ok : s.answer ticket data = .ok t) :
    t.order [] ∧
    ((ticket = .dpi ∧ ∃ opcode, s.client.big.opcode = some opcode ∧
      t.jobs = s.jobs ++ [wait (.graphics (.bigRequestsEnable opcode)) .big] ∧
      t.jobs.filter discoveryJob = []) ∨
     ((ticket = .big ∨ s.client.big.opcode = Option.none) ∧
      t.jobs.filter discoveryJob = [wait queryOp .randr])) := by
  rcases step with rfl | rfl
  · simp only [State.answer] at ok
    split at ok
    · rename_i opcode found
      simp only [State.add,bind,Except.bind,pure,Except.pure] at ok
      split at ok <;> try contradiction
      cases ok
      have jobs : (s.jobs ++ [wait (.graphics (.bigRequestsEnable opcode)) .big]).filter
          discoveryJob = [] := by
        rw [List.filter_append,before]
        rfl
      refine ⟨.inl ⟨rfl,jobs,.big,.inl ⟨⟨opcode,?_⟩,none⟩⟩,.inl ⟨rfl,opcode,found,rfl,jobs⟩⟩
      simp only [State.queuedLinks,Bool.false_eq_true,↓reduceIte,List.filterMap_append,show s.jobs.filterMap linkJob = [] from links]
      rfl
    · rename_i missing
      have h := State.order.cleared (s := {s with scale := s.config.scale.getD (Wm.scale lim data)})
        before links none ok
      exact ⟨h.1,.inr ⟨.inr (by cases eq : s.client.big.opcode; rfl; exact False.elim (missing _ eq)),h.2⟩⟩
  · have h := State.order.cleared before links none ok
    exact ⟨h.1,.inr ⟨.inl rfl,h.2⟩⟩

/-- The two scale startup continuations which can enqueue RANDR. -/
def State.scalePending (s : State lim) (serial : Nat) : Prop :=
  s.tickets.lookup serial = some .dpi ∨ s.tickets.lookup serial = some .big

/-- The call to the session response handler after the client and peer
decoders have run. Queue and ticket agreement with the original session
must be shown at the call site. -/
def State.Handles (s u t : State lim) (d : Sequence.Delivery) : Prop :=
  u.jobs = s.jobs ∧ u.tickets = s.tickets ∧ u.response d = .ok t

/-- Either the resource answer queues exactly one BIG-REQUESTS enable,
or the only job on the monitor projection is the discovery query. -/
def State.ScaleHandoff (s u t : State lim) (n : Nat) : Prop :=
  t.order [] ∧
  ((s.tickets.lookup n = some .dpi ∧ ∃ opcode, u.client.big.opcode = some opcode ∧
    t.jobs = s.jobs ++ [wait (.graphics (.bigRequestsEnable opcode)) .big] ∧
    t.jobs.filter discoveryJob = []) ∨
   ((s.tickets.lookup n = some .big ∨ u.client.big.opcode = none) ∧
    t.jobs.filter discoveryJob = [wait queryOp .randr]))

private theorem handled_answer {s u t : State lim} {d : Sequence.Delivery} {ticket : Ticket}
    (stage : ticket ≠ .monitors)
    (lookup : s.tickets.lookup d.state.acknowledged = some ticket) (ok : s.Handles u t d) :
    ∃ data, State.answer {u with tickets := s.tickets.filter (·.1 != d.state.acknowledged)}
      ticket data = .ok t := by
  obtain ⟨_,same,ok⟩ := ok
  simp only [State.response,same,lookup] at ok
  split at ok
  · simp [State.snapshot,State.monitorTicket?,same,lookup,stage] at ok
  · split at ok <;> try contradiction
    exact ⟨_,ok⟩

/-- The actual DPI and BIG-REQUESTS handlers consume the unique startup
ticket before launching the next stage. Even a fabricated later DPI ticket
cannot satisfy this premise after the negotiation has started. -/
theorem State.StartupConsistent.scale_handoff {s u t : State lim} {root log} {d : Sequence.Delivery}
    (valid : s.StartupConsistent root log) (pending : s.scalePending d.state.acknowledged)
    (ok : s.Handles u t d) :
    log = [] ∧ s.jobs.filter discoveryJob = [] ∧
    (∃ p, Client.Outstanding s.client.seq d.state.acknowledged p ∧
      (p.reply = some .getProperty ∨ p.reply = some .bigRequestsEnable)) ∧
    s.ScaleHandoff u t d.state.acknowledged := by
  have info : ∃ ticket a, s.tickets.lookup d.state.acknowledged = some ticket ∧
      link ticket = some a ∧ (ticket = .dpi ∨ ticket = .big) ∧
      (a.kind = .getProperty ∨ a.kind = .bigRequestsEnable) := by
    rcases pending with h | h
    · exact ⟨.dpi,.dpi,h,rfl,.inl rfl,.inl rfl⟩
    · exact ⟨.big,.big,h,rfl,.inr rfl,.inr rfl⟩
  obtain ⟨ticket,a,lookup,stage,step,kind⟩ := info
  obtain ⟨empty,jobs,queued,removed,p,out,reply,_⟩ := valid.2.1.1.claim lookup stage
  obtain ⟨data,done⟩ := handled_answer (by rcases step with rfl | rfl <;> simp) lookup ok
  have before : u.jobs.filter discoveryJob = [] := by rw [ok.1,jobs]
  have links : u.queuedLinks = [] := by simp only [queuedLinks,ok.1]; exact queued
  have h := scale_answer (s := {u with tickets := s.tickets.filter (·.1 != d.state.acknowledged)})
    before links removed step done
  refine ⟨empty,jobs,⟨p,out,by rw [reply]; rcases kind with h | h <;> simp [h]⟩,h.1,?_⟩
  rw [lookup,← ok.1]
  simpa only [Option.some.injEq] using h.2

private def State.awaitingDpi (s : State lim) : Prop :=
  s.jobs.filter discoveryJob = [] ∧ s.queuedLinks = [(.dpi,Link.entry .dpi s.client.info 0)] ∧
    s.linkSerials = [] ∧ s.client.WatchIdle

private theorem resource_kind {c : Client.State lim} {dpi : WindowRequest}
    (ok : Wm.resourceQuery c = .ok dpi) :
    (Sequence.Operation.window dpi).pending 0 = Link.entry .dpi c.info 0 := by
  simp only [Wm.resourceQuery,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok
  rename_i screen found _ _ _
  simp [Link.entry,found]
  rfl

private theorem queue_dpi {s t : State lim} {dpi : WindowRequest}
    (jobs : s.jobs.filter discoveryJob = []) (links : s.queuedLinks = []) (none : s.linkSerials = [])
    (idle : s.client.WatchIdle) (kind : (Sequence.Operation.window dpi).pending 0 = Link.entry .dpi s.client.info 0)
    (ok : s.add ({op := Client.queryBig} ::
        (if s.config.xkb then [{op := Client.queryKeyboard}] else []) ++ [wait (.window dpi) .dpi]) =
      .ok t) : t.awaitingDpi := by
  simp only [State.add,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  cases ok
  refine ⟨?_,?_,none,idle⟩
  · simp only [Bool.false_eq_true,↓reduceIte,List.filter_append,jobs]
    split <;> rfl
  · unfold State.queuedLinks at *
    simp only [Bool.false_eq_true,↓reduceIte,List.filterMap_append,links]
    split <;> simp [linkJob,After.ticket,wait,link,kind]

private theorem State.awaitingDpi.more {s t : State lim} {job : Job}
    (h : s.awaitingDpi) (quiet : discoveryJob job = false) (other : linkJob job = none)
    (ok : s.add [job] = .ok t) : t.awaitingDpi := by
  simp only [State.add,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  cases ok
  obtain ⟨jobs,links,none,idle⟩ := h
  refine ⟨?_,?_,none,idle⟩
  · simp [jobs,quiet]
  · unfold State.queuedLinks at *
    simp [links,other]

private theorem after_dpi {s u t : State lim} (h : s.awaitingDpi)
    (sharing : (if s.sharing then s.add [wait (.graphics Shm.query) .shm] else .ok s) = .ok u)
    (pacing : (if u.pacing then u.add [wait (.graphics PresentExt.query) .present] else .ok u) =
      .ok t) : t.awaitingDpi := by
  have mid : u.awaitingDpi := by
    split at sharing
    · exact h.more (job := wait (.graphics Shm.query) .shm) rfl rfl sharing
    · cases sharing; exact h
  split at pacing
  · exact mid.more (job := wait (.graphics PresentExt.query) .present) rfl rfl pacing
  · cases pacing; exact mid

private theorem atom_answer {s t : State lim} {data : ReplyData}
    (before : s.jobs.filter discoveryJob = []) (links : s.queuedLinks = [])
    (none : s.linkSerials = []) (idle : s.client.WatchIdle)
    (ok : s.answer .atoms data = .ok t) : t.awaitingDpi := by
  simp only [State.answer,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i dpi query
  have kind := resource_kind query
  have deliver (u : State lim) (queued : u.awaitingDpi)
      (step : (if u.sharing then
        match u.add [wait (.graphics Shm.query) .shm] with
        | .error err => .error err
        | .ok v => if v.pacing then v.add [wait (.graphics PresentExt.query) .present] else .ok v
        else if u.pacing then u.add [wait (.graphics PresentExt.query) .present] else .ok u) = .ok t) :
      t.awaitingDpi := by
    split at step
    · rename_i share
      split at step <;> try contradiction
      rename_i v write
      exact after_dpi (u := v) queued (by rw [ite_eq_left share]; exact write) step
    · rename_i share
      exact after_dpi (u := u) queued (by rw [ite_eq_right share]) step
  split at ok
  · split at ok <;> try contradiction
    rename_i watch write
    let u : State lim := {s with client.settings := some watch}
    have clean : u.client.WatchIdle := by
      intro w eq
      cases eq
      exact SettingsWatch.start_unissued write
    cases xkb : s.config.xkb <;> simp only [xkb,Bool.false_eq_true,↓reduceIte] at ok
    all_goals
      split at ok <;> try contradiction
      rename_i v queued
      refine deliver v (queue_dpi (s := u) before links none clean kind ?_) ?_
      simp only [u,xkb,Bool.false_eq_true,↓reduceIte]
      exact queued
      cases step : v.add [wait (.graphics Shm.query) .shm] <;> rw [step] at ok <;> exact ok
  · cases xkb : s.config.xkb <;> simp only [xkb,Bool.false_eq_true,↓reduceIte] at ok
    all_goals
      split at ok <;> try contradiction
      rename_i v queued
      refine deliver v (queue_dpi (s := s) before links none idle kind ?_) ?_
      simp only [xkb,Bool.false_eq_true,↓reduceIte]
      exact queued
      cases step : v.add [wait (.graphics Shm.query) .shm] <;> rw [step] at ok <;> exact ok

/-- Only the final startup atom carries this continuation. -/
def State.atomsPending (s : State lim) (serial : Nat) : Prop :=
  s.tickets.lookup serial = some .atoms

/-- The atom handler installs at most a fresh watch and schedules one
resource property query. BIG-REQUESTS discovery, keyboard, SHM and Present
work interleaving with it cannot add a second scale continuation. -/
theorem State.StartupConsistent.atom_handoff {s u t : State lim} {root log} {d : Sequence.Delivery}
    (valid : s.StartupConsistent root log) (pending : s.atomsPending d.state.acknowledged)
    (idle : u.client.WatchIdle) (ok : s.Handles u t d) :
    log = [] ∧ s.jobs.filter discoveryJob = [] ∧
    (∃ p, Client.Outstanding s.client.seq d.state.acknowledged p ∧ p.reply = some .internAtom) ∧
    t.order [] ∧ t.awaitingDpi := by
  obtain ⟨empty,jobs,queued,removed,p,out,reply,_⟩ :=
    valid.2.1.1.claim (ticket := .atoms) (a := .atoms) pending rfl
  obtain ⟨data,done⟩ := handled_answer (ticket := .atoms) (by simp) pending ok
  have before : u.jobs.filter discoveryJob = [] := by rw [ok.1,jobs]
  have links : u.queuedLinks = [] := by simp only [queuedLinks,ok.1]; exact queued
  have h := atom_answer (s := {u with tickets := s.tickets.filter (·.1 != d.state.acknowledged)})
    before links removed idle done
  exact ⟨empty,jobs,⟨p,out,reply⟩,.inl ⟨rfl,h.1,.dpi,.inl ⟨⟨0,h.2.1⟩,h.2.2.1⟩⟩,h⟩

/-! ## Startup responses through the batch reader -/

/-- Each batched message comes from the actual keyed client at this
cursor, including replies whose continuation later runs deferred events. -/
theorem State.batch_keyed {s t : State lim} {r next : Reader} {msg : Client.Message}
    {events : List Batch} (ok : s.receiveBatches r = .ok (.ready t msg events next)) :
    ∃ client, s.client.receiveKeyed r = .ok (.ready client msg next) := by
  simp only [receiveBatches,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok
  · cases ok
  rename_i client input tail keyed
  split at ok
  · cases ok; exact ⟨_,keyed⟩
  cases input <;> simp only at ok
  all_goals
    repeat' split at ok
    all_goals first | contradiction | (cases ok; exact ⟨_,keyed⟩)

-- Peer processing can update clipboard and XDND bookkeeping, but these
-- fields belong to the original client read.
private def connection (s : Client.State lim) :=
  (s.closed,s.settings,s.seq,s.choice,s.monitors,s.big,s.info)

private theorem selection_connection {a b : SelectionWire.State lim} {c t : Client.State lim}
    {msg : Client.Message} (ok : a.receive c msg = .ok (b,t)) :
    connection t = connection c := by
  simp only [SelectionWire.State.receive,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · split at ok <;> try contradiction
    rename_i u answer
    cases ok
    simp only [Client.State.answerSelection,bind,Except.bind,pure,Except.pure] at answer
    repeat' split at answer <;> try contradiction
    cases answer
    rfl
  · cases ok; rfl

private theorem drop_connection {a b : XdndWire.State lim} {c t : Client.State lim}
    {msg : Client.Message} (ok : a.receive c msg = .ok (b,t)) :
    connection t = connection c := by
  simp only [XdndWire.State.receive,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok
  all_goals first | rfl | (split <;> rfl)

private theorem response_observed {s t : State lim} {d : Sequence.Delivery}
    (ok : s.observeXdnd (.response d) = .ok t) :
    t.jobs = s.jobs ∧ t.tickets = s.tickets ∧ t.slots = s.slots ∧
      t.refresh = s.refresh ∧ t.closing = s.closing ∧ t.monitorRead = s.monitorRead ∧
      t.monitors = s.monitors ∧ t.discovered = s.discovered ∧
      connection t.client = connection s.client := by
  simp only [State.observeXdnd,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i pair delivery
  obtain ⟨drops,c⟩ := pair
  cases ok
  have same := drop_connection delivery
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,same.trans ?_⟩
  split <;> rfl

/-- A successful reply passes unchanged through the keyed wrapper and
the two peer handlers. The actual response runs before deferred replay
with the original jobs, tickets, windows and watch. -/
structure State.ReplyPath (s u v t : State lim) (r next : Reader) (d : Sequence.Delivery)
    (events : List Batch) : Prop where
  decoded : s.client.seq.read lim r = .ok (d,next)
  keyed : ∃ client raw,
    s.client.receiveKeyed r = .ok (.ready client (.response d) next) ∧
    s.client.receive r = .ok (.ready raw (.response d) next) ∧
    u.client.monitors = raw.monitors ∧ u.client.big = raw.big
  info : u.client.info = s.client.info
  watch : u.client.settings = s.client.settings
  live : u.client.closed = false
  choice : u.client.choice = s.client.choice
  seq : u.client.seq = d.state
  slots : u.slots = s.slots
  refresh : u.refresh = s.refresh
  closing : u.closing = s.closing
  phase : u.monitorRead = s.monitorRead
  snapshot : u.monitors = s.monitors
  discovered : u.discovered = s.discovered
  answered : s.Handles u v d
  replayed : v.resume = .ok (t,events)

/-- Recover the concrete intermediate session and answer from the actual
returned batches. The caller need not supply a successful inner read. -/
theorem State.reply_path {s t : State lim} {r next : Reader} {d : Sequence.Delivery}
    {events : List Batch} {x : Reply}
    (ok : s.receiveBatches r = .ok (.ready t (.response d) events next))
    (reply : d.response = .reply x) :
    ∃ u v, s.ReplyPath u v t r next d events := by
  obtain ⟨client,keyed⟩ := batch_keyed ok
  obtain ⟨decoded,live,watch,seq,choice,raw,single,monitors,big⟩ :=
    Client.State.keyed_reply keyed reply
  simp only [receiveBatches,keyed,live,Bool.false_eq_true,↓reduceIte,reply,bind,Except.bind,
    pure,Except.pure] at ok
  split at ok
  case' isFalse =>
    split at ok <;> try contradiction
    rename_i pair received
    obtain ⟨board,c⟩ := pair
    have kept := selection_connection received
  case' isTrue =>
    have kept : connection client = connection client := rfl
  all_goals
    split at ok <;> try contradiction
    rename_i u observed
    obtain ⟨jobs,tickets,slots,refresh,closing,phase,snapshot,discovered,same⟩ := response_observed observed
    have eq := same.trans kept
    simp only [connection,Prod.mk.injEq] at eq
    obtain ⟨closed,settings,queue,screen,monitorInfo,caps,info⟩ := eq
    split at ok <;> try contradiction
    rename_i v answered
    split at ok <;> try contradiction
    rename_i pair resumed
    cases ok
    refine ⟨{u with shares := u.shares.map fun y => (y.1,y.2.response d.state.acknowledged false)},v,
      decoded,⟨client,raw,keyed,single,monitorInfo.trans monitors,caps.trans big⟩,
      info.trans (Client.State.keyed_basis keyed).1,settings.trans watch,
      closed.trans live,screen.trans choice,queue.trans seq,slots,refresh,closing,
      phase,snapshot,discovered,⟨jobs,tickets,answered⟩,resumed⟩

-- A session without any windows has no possible target for deferred
-- messages or cancellations. This also covers an arbitrary stale buffer.
private theorem fixed_loop {α β : Type} {xs : List α} {init result : β}
    {f : α → β → Result (ForInStep β)} (ok : forIn xs init f = .ok result)
    (step : ∀ item out, f item init = .ok out → out = .yield init) : result = init := by
  induction xs with
  | nil => cases ok; rfl
  | cons x xs ih =>
    simp only [List.forIn_cons,bind,Except.bind] at ok
    split at ok <;> try contradiction
    rename_i out pass
    rw [step _ _ pass] at ok
    exact ih ok

private theorem no_target {s : State lim} (slots : s.slots = []) (msg : Client.Message) :
    s.event msg = .ok (s,[]) := by
  cases msg <;> simp [State.event,slots,pure,Except.pure]

private theorem resume_empty {s t : State lim} {events : List Batch}
    (slots : s.slots = []) (ok : s.resume = .ok (t,events)) :
    events = [] ∧ (t = s ∨ t = {s with deferred := #[]}) := by
  simp only [State.resume,bind,Except.bind,pure,Except.pure,← Array.forIn_toList] at ok
  split at ok
  · cases ok; exact ⟨rfl,.inl rfl⟩
  split at ok <;> try contradiction
  rename_i done loop
  have same : done = ({s with deferred := #[]},#[],0) := by
    refine fixed_loop loop ?_
    intro item out pass
    rw [no_target (s := {s with deferred := #[]}) slots] at pass
    dsimp only at pass
    repeat' split at pass <;> try contradiction
    all_goals cases pass
    all_goals simp [State.cancellations,slots,eventCount]
  rw [same] at ok
  cases ok
  exact ⟨rfl,.inr rfl⟩

private theorem link_slots {s t : State lim} {data : ReplyData} {ticket : Ticket}
    (stage : ticket = .atoms ∨ ticket = .dpi ∨ ticket = .big)
    (ok : s.answer ticket data = .ok t) :
    t.slots = s.slots := by
  rcases stage with rfl | rfl | rfl
  · simp only [State.answer,bind,Except.bind,pure,Except.pure] at ok
    repeat' split at ok <;> try contradiction
    all_goals try cases ok
    all_goals
      repeat' refine (add_slots (t := _) (by assumption)).1.trans ?_
      rfl
  · simp only [State.answer,State.queryRandR,State.add,bind,Except.bind,pure,Except.pure] at ok
    repeat' split at ok <;> try contradiction
    all_goals cases ok
    all_goals rfl
  · exact (add_slots (s := s) (jobs := [wait queryOp .randr]) ok).1

private theorem State.StartupConsistent.before_link {s : State lim} {root log serial ticket a}
    (valid : s.StartupConsistent root log) (lookup : s.tickets.lookup serial = some ticket)
    (stage : link ticket = some a) :
    log = [] ∧ s.discovering ∧
    ∃ entry, Client.Outstanding s.client.seq serial entry ∧ entry.reply = some a.kind := by
  obtain ⟨rfl,_,_,_,p,out,kind,_⟩ := valid.2.1.1.claim lookup stage
  have absent : s.monitors = none := by
    have plan := valid.1.2.2.2.1
    cases plan
    all_goals exact (by assumption : s.beforeRead).2
  refine ⟨rfl,valid.2.2.resolve_left ?_,p,out,kind⟩
  simp [State.ScaleSettled,absent]

private theorem scale_settings {s t : State lim} {data : ReplyData} {ticket : Ticket}
    (stage : ticket = .dpi ∨ ticket = .big)
    (ok : s.answer ticket data = .ok t) : t.client.settings = s.client.settings := by
  rcases stage with rfl | rfl
  · simp only [State.answer,State.queryRandR,State.add,bind,Except.bind,pure,Except.pure] at ok
    repeat' split at ok <;> try contradiction
    all_goals cases ok
    all_goals rfl
  · rw [(add_slots (s := s) (jobs := [wait queryOp .randr]) ok).2.2]

/-- Each of the three startup continuations selects its exact expected
decoder. No other response has permission to advance these links. -/
def State.StartupKind (s : State lim) (d : Sequence.Delivery) : Prop :=
  match s.tickets.lookup d.state.acknowledged with
  | some .atoms => d.entry.reply = some .internAtom
  | some .dpi => d.entry.reply = some .getProperty
  | some .big => d.entry.reply = some .bigRequestsEnable
  | _ => False

private theorem startup_ticket {s : State lim} {n : Nat}
    (pending : s.atomsPending n ∨ s.scalePending n) :
    ∃ ticket a, s.tickets.lookup n = some ticket ∧
      link ticket = some a ∧ (ticket = .atoms ∨ ticket = .dpi ∨ ticket = .big) := by
    rcases pending with atom | dpi | big
    · exact ⟨.atoms,.atoms,atom,rfl,.inl rfl⟩
    · exact ⟨.dpi,.dpi,dpi,rfl,.inr (.inl rfl)⟩
    · exact ⟨.big,.big,big,rfl,.inr (.inr rfl)⟩

/-- Receiver-level handoff of the three startup replies. The watch is
idle on entry to the actual handler and on return. The returned state
includes the effects of deferred replay. Without a window there are no
application events, even if a stale buffer had been supplied. -/
theorem State.StartupConsistent.receive_link {s t : State lim} {root log} {d : Sequence.Delivery}
    {r next : Reader} {events : List Batch} {x : Reply}
    (valid : s.StartupConsistent root log)
    (pending : s.atomsPending d.state.acknowledged ∨ s.scalePending d.state.acknowledged)
    (ok : s.receiveBatches r = .ok (.ready t (.response d) events next))
    (reply : d.response = .reply x) :
    log = [] ∧ s.StartupKind d ∧ s.client.WatchIdle ∧
    s.client.seq.read lim r = .ok (d,next) ∧
    (∃ k, d.entry.reply = some k ∧ Reply.read lim k r = .ok (x,next)) ∧
    events = [] ∧ t.slots = [] ∧ t.client.WatchIdle ∧ t.order [] ∧
    ∃ u v, s.ReplyPath u v t r next d events ∧ u.client.WatchIdle ∧
      (t = v ∨ t = {v with deferred := #[]}) ∧
      (s.atomsPending d.state.acknowledged → t.awaitingDpi) ∧
      (s.scalePending d.state.acknowledged → s.ScaleHandoff u t d.state.acknowledged) := by
  obtain ⟨u,v,path⟩ := State.reply_path ok reply
  obtain ⟨ticket,a,lookup,stage,kind⟩ := startup_ticket pending
  obtain ⟨empty,early,p,out,expect⟩ := valid.before_link lookup stage
  have entry := out.matched path.decoded
  have typed : s.StartupKind d := by
    unfold State.StartupKind
    rw [lookup,entry,expect]
    rcases kind with rfl | rfl | rfl <;> cases stage <;> rfl
  have old := early.2.2.2.2.1
  have idle : u.client.WatchIdle := by
    unfold Client.State.WatchIdle
    rw [path.watch]
    exact old
  obtain ⟨data,answer⟩ := handled_answer (by rcases kind with rfl | rfl | rfl <;> simp) lookup path.answered
  have slots : v.slots = [] :=
    (link_slots kind answer).trans (path.slots.trans early.2.2.2.1)
  obtain ⟨none,replayed⟩ := resume_empty slots path.replayed
  have decoder := (Sequence.State.read_ok path.decoded).2
  simp only [Sequence.Delivery.Valid,reply] at decoder
  have atoms : s.atomsPending d.state.acknowledged → v.order [] ∧ v.awaitingDpi := by
    intro hit
    exact (valid.atom_handoff hit idle path.answered).2.2.2
  have scale : s.scalePending d.state.acknowledged → s.ScaleHandoff u v d.state.acknowledged := by
    intro hit
    exact (valid.scale_handoff hit path.answered).2.2.2
  have finalState : v.client.WatchIdle ∧ v.order [] := by
    rcases pending with atom | next
    · exact ⟨(atoms atom).2.2.2.2,(atoms atom).1⟩
    · have step : ticket = .dpi ∨ ticket = .big := by
        simpa only [scalePending,lookup,Option.some.injEq] using next
      unfold Client.State.WatchIdle
      rw [scale_settings step answer]
      exact ⟨idle,(scale next).1⟩
  refine ⟨empty,typed,old,path.decoded,decoder,none,?_⟩
  rcases replayed with rfl | rfl
  · exact ⟨slots,finalState.1,finalState.2,u,t,path,idle,.inl rfl,fun h => (atoms h).2,scale⟩
  · exact ⟨slots,finalState.1,finalState.2,u,v,path,idle,.inr rfl,fun h => (atoms h).2,scale⟩

/-- Starting from a decoded FIFO reply at an active startup serial, both
session readers either reject it without a successor or reach the actual
startup handler with the same cursor. A settings watch cannot swallow it,
and no intermediate peer action can redirect the continuation. -/
theorem State.StartupConsistent.route_link {s : State lim} {root log} {d : Sequence.Delivery}
    {r next : Reader} {x : Reply} (valid : s.StartupConsistent root log)
    (pending : s.atomsPending d.state.acknowledged ∨ s.scalePending d.state.acknowledged)
    (read : s.client.seq.read lim r = .ok (d,next)) (reply : d.response = .reply x) :
    (∃ err, s.receiveBatches r = .error err ∧ s.receivePaced r = .error err) ∨
    ∃ t u v, s.receiveBatches r = .ok (.ready t (.response d) [] next) ∧
      s.receivePaced r = .ok (.ready t (.response d) [] next,none) ∧
      s.StartupKind d ∧ s.ReplyPath u v t r next d [] ∧ u.client.WatchIdle ∧
      t.client.WatchIdle ∧ t.order [] ∧
      (s.atomsPending d.state.acknowledged → t.awaitingDpi) ∧
      (s.scalePending d.state.acknowledged → s.ScaleHandoff u t d.state.acknowledged) := by
  cases batch : s.receiveBatches r with
  | error err =>
    exact .inl ⟨err,rfl,by simp only [receivePaced,batch,bind,Except.bind]⟩
  | ok out =>
    cases raw : s.client.receive r with
    | error err =>
      simp only [receiveBatches,Client.State.receiveKeyed,Client.State.receivePeers,
        Client.State.receiveShared,Client.State.receiveSettings,raw,bind,Except.bind] at batch
      contradiction
    | ok progress =>
      obtain ⟨_,rfl⟩ := Client.State.reply_of_sequence read reply raw
      obtain ⟨_,_,lookup,stage,_⟩ := startup_ticket pending
      obtain ⟨_,early,_⟩ := valid.before_link lookup stage
      obtain ⟨_,keyed,_⟩ := early.2.2.2.2.1.pass raw reply
      have same : ∃ t events, out = .ready t (.response d) events next := by
        simp only [receiveBatches,keyed,reply,bind,Except.bind,pure,Except.pure] at batch
        repeat' split at batch <;> try contradiction
        all_goals cases batch; exact ⟨_,_,rfl⟩
      obtain ⟨t,events,rfl⟩ := same
      obtain ⟨_,kind,_,_,_,rfl,_,watch,order,u,v,path,idle,_,atoms,scale⟩ :=
        valid.receive_link pending batch reply
      refine .inr ⟨t,u,v,rfl,?_,kind,path,idle,watch,order,atoms,scale⟩
      simp only [receivePaced,batch,bind,Except.bind,pure,Except.pure,Client.State.unpaced,reply]
      rfl

/-! ## Consuming discovery replies -/

private structure DiscoveryEffect (s t : State lim) (phase : MonitorRead) (jobs : List Job)
    (continues : Bool) : Prop where
  client : t.client = s.client
  tickets : t.tickets = s.tickets
  data : t.monitors = s.monitors
  slots : t.slots = s.slots
  read : t.monitorRead = phase
  schedule : t.jobs.filter discoveryJob = jobs
  links : t.queuedLinks = s.queuedLinks
  early : continues → s.discovering → t.discovering

private theorem discover_effect {s t : State lim}
    (empty : s.jobs.filter discoveryJob = []) (ok : s.discover = .ok t) :
    DiscoveryEffect s t s.monitorRead [] false := by
  simp only [State.discover,State.allocate,State.reload,State.add,Translate.requests,
    bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok
  all_goals refine ⟨rfl,rfl,rfl,rfl,rfl,?_,?_,by simp⟩
  all_goals first | rfl | simp [State.queuedLinks,wait,linkJob,After.ticket,link,
    discoveryJob,discoveryTicket,RandR.query,empty]

private theorem query_effect {s t : State lim} {e : RandR.Extension} {data : ReplyData}
    (empty : s.jobs.filter discoveryJob = [])
    (source : s.client.monitors = {extension? := some e})
    (ok : s.answer .randr data = .ok t) :
    DiscoveryEffect s t s.monitorRead
      [wait (versionOp s.client.choice.screen.root e) .version] true := by
  simp only [State.answer,State.randr,source,Option.isNone_some,Bool.false_eq_true,↓reduceIte,
    State.add,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  cases ok
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · simp [empty,versionOp,wait,discoveryJob]
  · simp [State.queuedLinks,wait,linkJob,After.ticket,link]
  · intro _ early
    obtain ⟨a,b,c,d,h,jobs,tickets⟩ := early
    refine ⟨a,b,c,d,h,?_,tickets⟩
    intro j hj
    rcases List.mem_append.mp hj with hit | hit
    · exact jobs j hit
    · simp only [List.mem_singleton] at hit; subst j; rfl

private theorem version_effect {s t : State lim} {e : RandR.Extension} {v : RandR.Version}
    {data : ReplyData} (empty : s.jobs.filter discoveryJob = [])
    (source : s.client.monitors = {extension? := some e,version := some v})
    (live : s.closing = false) (phase : s.monitorRead = .idle) (supported : v.supported)
    (ok : s.answer .version data = .ok t) :
    DiscoveryEffect s t .queued
      [{op := .randr e s.client.choice.screen.root (some v) (.selectInput true)},
       wait (.randr e s.client.choice.screen.root (some v) .getMonitors) .monitors] true := by
  simp only [State.answer,State.invalidate,State.randr,source,Option.any,supported,
    Bool.not_true,Bool.false_eq_true,↓reduceIte,State.add,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i tmp added
  split at added <;> try contradiction
  cases added
  simp only [live,phase,source,Bool.false_eq_true,↓reduceIte] at ok
  repeat' split at ok <;> try contradiction
  rename_i tmp second
  split at second <;> try contradiction
  cases second
  cases ok
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · simp [empty,wait,discoveryJob]
  · simp [State.queuedLinks,wait,linkJob,After.ticket,link]
  · intro _ early
    obtain ⟨a,b,c,d,h,jobs,tickets⟩ := early
    refine ⟨a,rfl,c,d,h,?_,tickets⟩
    intro j hj
    rcases List.mem_append.mp hj with hit | hit
    · rcases List.mem_append.mp hit with hit | hit
      · exact jobs j hit
      · simp only [List.mem_singleton] at hit; subst j; rfl
    · simp only [List.mem_singleton] at hit; subst j; rfl

private def retired (s u : State lim) (d : Sequence.Delivery) :=
  {u with tickets := s.tickets.filter (·.1 != d.state.acknowledged)}

private theorem State.ReplyPath.discovering {s u v t : State lim} {r next d events}
    (path : s.ReplyPath u v t r next d events) (early : s.discovering) :
    (retired s u d).discovering := by
  obtain ⟨a,b,c,h,idle,jobs,tickets⟩ := early
  refine ⟨path.discovered.trans a,path.closing.trans b,path.refresh.trans c,path.slots.trans h,
    ?_,?_,fun x hx => tickets x (List.mem_filter.mp hx).1⟩
  · unfold Client.State.WatchIdle
    exact path.watch ▸ idle
  · exact path.answered.1.symm ▸ jobs

private theorem DiscoveryEffect.resume {s v t : State lim} {phase jobs continues events}
    (done : DiscoveryEffect s v phase jobs continues)
    (slots : s.slots = []) (ok : v.resume = .ok (t,events)) :
    events = [] ∧ DiscoveryEffect s t phase jobs continues := by
  obtain ⟨none,rfl|rfl⟩ := resume_empty (done.slots.trans slots) ok
  · exact ⟨none,done⟩
  · exact ⟨none,done.client,done.tickets,done.data,done.slots,done.read,done.schedule,
      done.links,done.early⟩

private theorem keep_lookup {tickets : List (Nat × Ticket)} {serial n ticket}
    (hit : tickets.lookup n = some ticket) (later : serial < n) :
    (tickets.filter (·.1 != serial)).lookup n = some ticket := by
  obtain ⟨pre,post,h,other⟩ := List.lookup_eq_some_iff.mp hit
  apply List.lookup_eq_some_iff.mpr
  rw [h,List.filter_append,List.filter_cons_of_pos (p := fun x : Nat × Ticket => x.1 != serial)
    (a := (n,ticket)) (show ((n,ticket).1 != serial) = true by
    simp [Nat.ne_of_gt later])]
  exact ⟨_,_,rfl,fun x hx => other x (List.mem_filter.mp hx).1⟩

private theorem State.StartupConsistent.receipt {s u v t : State lim}
    {d : Sequence.Delivery} {r next events root log ticket m phase jobs continues}
    {op : Sequence.Operation} {x : Reply}
    (valid : s.StartupConsistent root log)
    (started : log ≠ []) (early : s.discovering) (empty : s.beforeRead)
    (queue : s.tickets.filter (discoveryTicket ·.2) = [(d.state.acknowledged,ticket)])
    (out : Client.Outstanding s.client.seq d.state.acknowledged (op.pending 0))
    (path : s.ReplyPath u v t r next d events) (reply : d.response = .reply x)
    (metadata : u.client.monitors = m)
    (done : DiscoveryEffect (retired s u d) v phase jobs continues)
    (progress : continues = true ∨
      t.ScaleSettled (log ++ [.answered d.state.acknowledged op x.data]))
    (plan : t.client.seq = d.state → t.monitors = none → t.monitorRead = phase →
      t.shape m jobs [] → Discovery t root (log ++ [.answered d.state.acknowledged op x.data])) :
    events = [] ∧ t.StartupConsistent root (log ++ [.answered d.state.acknowledged op x.data]) := by
  have old := path.discovering early
  obtain ⟨silent,step⟩ := done.resume old.2.2.2.1 path.replayed
  have client : t.client = u.client := step.client
  have seq : t.client.seq = d.state := by rw [client,path.seq]
  have data : t.monitors = none := step.data.trans (path.snapshot.trans empty.2)
  have tickets : t.tickets = s.tickets.filter (·.1 != d.state.acknowledged) := step.tickets
  have shape : t.shape m jobs [] := by
    refine ⟨by rw [client,metadata],step.schedule,List.filter_eq_nil_iff.mpr ?_⟩
    rw [tickets]
    intro pair hit tag
    obtain ⟨mem,other⟩ := List.mem_filter.mp hit
    have one : pair ∈ s.tickets.filter (discoveryTicket ·.2) := List.mem_filter.mpr ⟨mem,tag⟩
    rw [queue,List.mem_singleton] at one
    simp [one] at other
  have matched := (Sequence.State.read_ok path.decoded).1
  have realized : (Client.DiscoveryRecord.answered d.state.acknowledged op x.data).Realized lim root := by
    obtain ⟨c,_,keyed,_⟩ := path.keyed
    refine ⟨s.client,c,r,next,d,valid.1.1,keyed,rfl,out.matched path.decoded,?_,?_⟩
    · rw [matched.1]; exact matched
    · rw [matched.1,reply]; rfl
  obtain ⟨links,serials⟩ := valid.once (.inl started)
  obtain ⟨screen,_,records,_,unique,bounds,tracked⟩ := valid.1
  refine ⟨silent,⟨by rw [client,path.choice,screen],by rw [client,path.live],?_,
    plan seq data step.read shape,?_,?_,?_⟩,⟨.inr ⟨?_,?_,.inl (by simp)⟩,by simp⟩,?_⟩
  · simpa only [List.forall_mem_append,List.forall_mem_singleton] using And.intro records realized
  · rw [tickets]
    exact (List.filter_sublist.map Prod.fst).nodup unique
  · rw [tickets,seq,matched.2.2.1]
    exact fun p hp => bounds p (List.mem_filter.mp hp).1
  · intro n p k pending tag
    rw [seq] at pending
    rw [tickets]
    exact keep_lookup (tracked _ _ k (pending.before_match matched) tag) pending.1
  · rw [step.links]
    change u.jobs.filterMap linkJob = []
    rw [path.answered.1]
    exact links
  · unfold State.linkSerials
    rw [tickets]
    exact List.filterMap_eq_nil_iff.mpr fun x hx =>
      List.filterMap_eq_nil_iff.mp serials x (List.mem_filter.mp hx).1
  · exact progress.elim (fun h => .inr (step.early h old)) Or.inl

private theorem State.StartupConsistent.query_reply {s u v t : State lim}
    {r next events root} {d : Sequence.Delivery} {x : Reply}
    (valid : s.StartupConsistent root (queried d.state.acknowledged))
    (hit : s.tickets.lookup d.state.acknowledged = some .randr)
    (empty : s.beforeRead)
    (shape : s.shape {query := some d.state.acknowledged} [] [(d.state.acknowledged,.randr)])
    (out : Client.Outstanding s.client.seq d.state.acknowledged (queryOp.pending 0))
    (path : s.ReplyPath u v t r next d events) (reply : d.response = .reply x) :
    events = [] ∧ t.StartupConsistent root (queried d.state.acknowledged ++
      [.answered d.state.acknowledged queryOp x.data]) := by
  have early := valid.2.2.resolve_left (by simp [ScaleSettled,empty.2,queried])
  have decoded := (Sequence.State.read_ok path.decoded).2
  simp only [Sequence.Delivery.Valid,reply] at decoded
  obtain ⟨kind,tag,decoder⟩ := decoded
  rw [out.matched path.decoded] at tag
  change some ReplyKind.queryExtension = some kind at tag
  cases tag
  obtain ⟨present,major,first,err,extension⟩ := Reply.read_extension decoder
  obtain ⟨_,_,_,raw,same,_⟩ := path.keyed
  obtain ⟨info,checked⟩ := Client.State.discovery_metadata (seq := x.sequence) raw
    (by rw [reply,← extension]) shape.1
  obtain ⟨data,answer⟩ := handled_answer (by simp) hit path.answered
  have noJobs : (retired s u d).jobs.filter discoveryJob = [] := by
    change u.jobs.filter discoveryJob = []
    rw [path.answered.1,shape.2.1]
  have positive := Nat.lt_of_le_of_lt (Nat.zero_le _) out.1
  have target : u.client.choice.screen.root = root := by rw [path.choice,valid.1.1]
  cases present
  · have metadata : u.client.monitors = {} := same.trans info
    have fallback : (retired s u d).discover = .ok v := by
      simpa only [retired,State.answer,metadata,Option.isNone_none,↓reduceIte,bind,Except.bind,
        pure,Except.pure] using answer
    refine valid.receipt (by simp [queried]) early empty shape.2.2 out path reply metadata
      (discover_effect noJobs fallback) (.inr ?_) ?_
    · exact .inr (.inl ⟨d.state.acknowledged,major,first,err,
        List.mem_append_right _ (by simp [extension])⟩)
    · intro seq missing phase done
      rw [extension]
      exact .absent _ _ _ _ ⟨positive,by rw [seq]; exact Nat.le_refl _⟩
        ⟨phase.trans (path.phase.trans empty.1),missing⟩ done
  · have metadata : u.client.monitors = {extension? := some ⟨major,first⟩} := same.trans info
    refine valid.receipt (by simp [queried]) early empty shape.2.2 out path reply metadata
      (query_effect noJobs metadata answer) (.inl rfl) ?_
    intro seq missing phase done
    rw [extension]
    change t.shape _ [wait (versionOp u.client.choice.screen.root _) .version] [] at done
    rw [target] at done
    exact .present _ ⟨major,first⟩ _ ⟨positive,by rw [seq]; exact Nat.le_refl _⟩ (checked rfl)
      ⟨phase.trans (path.phase.trans empty.1),missing⟩ done

private theorem State.StartupConsistent.version_reply {s u v t : State lim}
    {r next events root q e err} {d : Sequence.Delivery} {x : Reply}
    (valid : s.StartupConsistent root (requested root q e err d.state.acknowledged))
    (hit : s.tickets.lookup d.state.acknowledged = some .version)
    (order : 0 < q ∧ q ≤ s.client.seq.acknowledged)
    (checked : e.valid) (target : root ≠ 0) (empty : s.beforeRead)
    (shape : s.shape {extension? := some e} [] [(d.state.acknowledged,.version)])
    (out : Client.Outstanding s.client.seq d.state.acknowledged ((versionOp root e).pending 0))
    (path : s.ReplyPath u v t r next d events) (reply : d.response = .reply x) :
    events = [] ∧ t.StartupConsistent root (requested root q e err d.state.acknowledged ++
      [.answered d.state.acknowledged (versionOp root e) x.data]) := by
  have early := valid.2.2.resolve_left (by
    simp [ScaleSettled,empty.2,requested,found,queried])
  have decoded := (Sequence.State.read_ok path.decoded).2
  simp only [Sequence.Delivery.Valid,reply] at decoded
  obtain ⟨kind,tag,decoder⟩ := decoded
  rw [out.matched path.decoded] at tag
  change some (ReplyKind.randr .version) = some kind at tag
  cases tag
  obtain ⟨version,value⟩ := Reply.read_randr_version decoder
  obtain ⟨_,_,_,raw,same,_⟩ := path.keyed
  have metadata : u.client.monitors = {extension? := some e,version := some version} := by
    rw [same,(Client.State.randr_version (seq := x.sequence) raw (by rw [reply,← value])).2,shape.1]
  obtain ⟨data,answer⟩ := handled_answer (by simp) hit path.answered
  have noJobs : (retired s u d).jobs.filter discoveryJob = [] := by
    change u.jobs.filter discoveryJob = []
    rw [path.answered.1,shape.2.1]
  have serial : t.client.seq = d.state →
      0 < q ∧ q < d.state.acknowledged ∧ d.state.acknowledged ≤ t.client.seq.acknowledged :=
    fun seq => ⟨order.1,Nat.lt_of_le_of_lt order.2 out.1,by rw [seq]; exact Nat.le_refl _⟩
  cases supported : version.supported
  · have fallback : (retired s u d).discover = .ok v := by
      simpa only [retired,State.answer,metadata,Option.any,supported,Bool.not_false,↓reduceIte,
        bind,Except.bind,pure,Except.pure] using answer
    refine valid.receipt (by simp [requested]) early empty shape.2.2 out path reply metadata
      (discover_effect noJobs fallback) (.inr ?_) ?_
    · exact .inr (.inr ⟨d.state.acknowledged,e,root,version,supported,
        List.mem_append_right _ (by simp [value])⟩)
    · intro seq missing phase done
      rw [value]
      exact .fallback q e err _ version (serial seq) checked target supported
        ⟨phase.trans (path.phase.trans empty.1),missing⟩ done
  · have screen : (retired s u d).client.choice.screen.root = root := by
      change u.client.choice.screen.root = root
      rw [path.choice,valid.1.1]
    have done := version_effect noJobs metadata (path.closing.trans early.2.1)
      (path.phase.trans empty.1) supported answer
    rw [screen] at done
    refine valid.receipt (by simp [requested]) early empty shape.2.2 out path reply metadata
      done (.inl rfl) ?_
    intro seq missing phase state
    rw [value]
    exact .subscribing q e err _ version (serial seq) checked target supported missing phase state

/-- An outstanding extension query or version request at this absolute serial. -/
def State.discoveryPending (s : State lim) (n : Nat) : Prop :=
  s.tickets.lookup n = some .randr ∨ s.tickets.lookup n = some .version

private inductive DiscoveryAt (s : State lim) (root : UInt32) (n : Nat) :
    List Client.DiscoveryRecord → Prop
  | query (hit : s.tickets.lookup n = some .randr)
      (empty : s.beforeRead) (shape : s.shape {query := some n} [] [(n,.randr)])
      (out : Client.Outstanding s.client.seq n (queryOp.pending 0)) :
      DiscoveryAt s root n (queried n)
  | version (q : Nat) (e : RandR.Extension) (err : UInt8)
      (hit : s.tickets.lookup n = some .version) (order : 0 < q ∧ q ≤ s.client.seq.acknowledged)
      (checked : e.valid) (target : root ≠ 0) (empty : s.beforeRead)
      (shape : s.shape {extension? := some e} [] [(n,.version)])
      (out : Client.Outstanding s.client.seq n ((versionOp root e).pending 0)) :
      DiscoveryAt s root n (requested root q e err n)

private theorem State.StartupConsistent.discovery_at {s : State lim} {root log serial}
    (valid : s.StartupConsistent root log) (pending : s.discoveryPending serial) :
    DiscoveryAt s root serial log := by
  obtain ⟨ticket,hit,kind⟩ : ∃ ticket, s.tickets.lookup serial = some ticket ∧
      (ticket = .randr ∨ ticket = .version) := by
    rcases pending with query | version
    · exact ⟨_,query,.inl rfl⟩
    · exact ⟨_,version,.inr rfl⟩
  have mem : (serial,ticket) ∈ s.tickets.filter (discoveryTicket ·.2) := by
    obtain ⟨pre,post,h,_⟩ := List.lookup_eq_some_iff.mp hit
    exact List.mem_filter.mpr ⟨by simp [h],by rcases kind with rfl | rfl <;> rfl⟩
  have plan := valid.1.2.2.2.1
  cases plan
  case asking q empty shape out =>
    simp only [shape.2.2,List.mem_singleton,Prod.mk.injEq] at mem
    obtain ⟨rfl,rfl⟩ := mem
    exact .query hit empty shape out
  case version q e err n order checked target empty shape out =>
    simp only [shape.2.2,List.mem_singleton,Prod.mk.injEq] at mem
    obtain ⟨rfl,rfl⟩ := mem
    exact .version _ _ _ hit order checked target empty shape out
  case listening q e err n v first order ext target supported _ phase =>
    unfold subscribed at phase
    cases read : s.monitorRead <;> rw [read] at phase
    · simp [phase.1.2.2] at mem
    · simp [phase.2.2] at mem
    all_goals rcases kind with rfl | rfl <;> simp [phase.1.2.2] at mem
  all_goals
    have h : ∃ m j, s.shape m j [] := ⟨_,_,by assumption⟩
    obtain ⟨_,_,shape⟩ := h
    simp [shape.2.2] at mem

private theorem State.StartupConsistent.discovery_request {s : State lim} {root log}
    {r next : Reader} {d : Sequence.Delivery}
    (valid : s.StartupConsistent root log) (pending : s.discoveryPending d.state.acknowledged)
    (read : s.client.seq.read lim r = .ok (d,next)) :
    s.discovering ∧ d.entry.subject = none ∧
      (d.entry.opcode = 98 ∨ ∃ e, s.client.monitors.extension? = some e ∧ d.entry.opcode = e.opcode) := by
  cases valid.discovery_at pending with
  | query _ empty _ out =>
    rw [out.matched read]
    exact ⟨valid.2.2.resolve_left (by simp [ScaleSettled,empty.2,queried]),rfl,.inl rfl⟩
  | version q e err _ _ _ _ empty shape out =>
    rw [out.matched read]
    exact ⟨valid.2.2.resolve_left (by simp [ScaleSettled,empty.2,requested,found,queried]),
      rfl,.inr ⟨e,by rw [shape.1],rfl⟩⟩

/-- Each actual discovery answer extends the same history by its concrete
operation and payload. Unsupported versions and absent extensions take
the keyboard fallback. A supported version queues selection before the
initial monitor request. No deferred window input escapes this step. -/
theorem State.StartupConsistent.receive_discovery {s t : State lim}
    {r next events root log} {d : Sequence.Delivery} {x : Reply}
    (valid : s.StartupConsistent root log) (pending : s.discoveryPending d.state.acknowledged)
    (ok : s.receiveBatches r = .ok (.ready t (.response d) events next))
    (reply : d.response = .reply x) :
    ∃ op, d.entry = op.pending 0 ∧ events = [] ∧
      t.StartupConsistent root (log ++ [.answered d.state.acknowledged op x.data]) := by
  obtain ⟨u,v,path⟩ := State.reply_path ok reply
  cases valid.discovery_at pending with
  | query hit empty shape out =>
    exact ⟨_,out.matched path.decoded,valid.query_reply hit empty shape out path reply⟩
  | version _ _ _ hit order checked target empty shape out =>
    exact ⟨_,out.matched path.decoded,
      valid.version_reply hit order checked target empty shape out path reply⟩

/-- The two production session readers cannot lose or redirect a
discovery reply decoded from the live FIFO. They reject it together or
both return the same extended history and no window batches. -/
theorem State.StartupConsistent.route_discovery {s : State lim}
    {r next root log} {d : Sequence.Delivery} {x : Reply}
    (valid : s.StartupConsistent root log) (pending : s.discoveryPending d.state.acknowledged)
    (read : s.client.seq.read lim r = .ok (d,next)) (reply : d.response = .reply x) :
    (∃ err, s.receiveBatches r = .error err ∧ s.receivePaced r = .error err) ∨
    ∃ t op, s.receiveBatches r = .ok (.ready t (.response d) [] next) ∧
      s.receivePaced r = .ok (.ready t (.response d) [] next,none) ∧
      d.entry = op.pending 0 ∧
      t.StartupConsistent root (log ++ [.answered d.state.acknowledged op x.data]) := by
  cases batch : s.receiveBatches r with
  | error err =>
    exact .inl ⟨err,rfl,by simp only [receivePaced,batch,bind,Except.bind]⟩
  | ok out =>
    cases raw : s.client.receive r with
    | error err =>
      simp only [receiveBatches,Client.State.receiveKeyed,Client.State.receivePeers,
        Client.State.receiveShared,Client.State.receiveSettings,raw,bind,Except.bind] at batch
      contradiction
    | ok progress =>
      obtain ⟨_,rfl⟩ := Client.State.reply_of_sequence read reply raw
      have early := (valid.discovery_request pending read).1
      obtain ⟨_,keyed,_⟩ := early.2.2.2.2.1.pass raw reply
      have same : ∃ t events, out = .ready t (.response d) events next := by
        simp only [receiveBatches,keyed,reply,bind,Except.bind,pure,Except.pure] at batch
        repeat' split at batch <;> try contradiction
        all_goals cases batch; exact ⟨_,_,rfl⟩
      obtain ⟨t,events,rfl⟩ := same
      obtain ⟨op,entry,rfl,step⟩ := valid.receive_discovery pending batch reply
      refine .inr ⟨t,op,rfl,?_,entry,step⟩
      simp only [receivePaced,batch,bind,Except.bind,pure,Except.pure,Client.State.unpaced,reply]
      rfl

/-- Startup consistency alone does not constrain the other extensions'
opcode ranges. A discovery error either exposes overlapping recovery
metadata, fails without a successor, or closes both readers with empty
jobs, tickets and windows. There is no monitor installation on closure. -/
theorem State.StartupConsistent.discovery_error {s : State lim}
    {r next root log} {d : Sequence.Delivery} {err : ServerError}
    (valid : s.StartupConsistent root log) (pending : s.discoveryPending d.state.acknowledged)
    (read : s.client.seq.read lim r = .ok (d,next)) (failure : d.response = .error err) :
    (s.client.recoveryOpcode d.entry.opcode = true ∧
      (d.entry.opcode = 98 ∨ ∃ e, s.client.monitors.extension? = some e ∧ d.entry.opcode = e.opcode)) ∨
    (∃ e, s.receiveBatches r = .error e ∧ s.receivePaced r = .error e) ∨
    ∃ t, s.receiveBatches r = .ok (.ready t (.response d) [] next) ∧
      s.receivePaced r = .ok (.ready t (.response d) [] next,none) ∧
      t.client.closed = true ∧ t.closing = true ∧ t.jobs = [] ∧ t.tickets = [] ∧
      t.slots = [] ∧ t.monitors = none ∧ t.monitorRead = .idle := by
  obtain ⟨early,subject,opcode⟩ := valid.discovery_request pending read
  cases own : s.client.recoveryOpcode d.entry.opcode
  case true => exact .inl ⟨rfl,opcode⟩
  right
  cases raw : s.client.receive r with
  | error e =>
    have batch : s.receiveBatches r = .error e := by
      simp only [receiveBatches,Client.State.receiveKeyed,Client.State.receivePeers,
        Client.State.receiveShared,Client.State.receiveSettings,raw,bind,Except.bind]
    exact .inl ⟨e,batch,by simp only [receivePaced,batch,bind,Except.bind]⟩
  | ok progress =>
    obtain ⟨_,rfl⟩ := Client.State.error_of_sequence read failure raw
    obtain ⟨client,keyed,closed,paced⟩ := early.2.2.2.2.1.fatal raw failure subject own
    right
    simp only [receivePaced,receiveBatches,keyed,closed,early.2.2.2.1,List.filter_nil,List.map_nil,
      paced,Bool.false_eq_true,↓reduceIte,bind,Except.bind,pure,Except.pure]
    exact ⟨_,rfl,rfl,closed,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-! ## Session preservation of installed opcodes -/

/-- Setup, including the session's atom queue, starts with separated opcodes. -/
theorem start_opcodes {cfg : Startup.Config} {info : Setup.Info} {client : Client.State lim}
    {s : State lim} (fresh : Client.start lim info cfg.screen = .ok client)
    (init : start cfg client = .ok s) : s.client.Opcodes := by
  unfold start at init
  rw [(add_slots init).2.2]
  exact Client.start_opcodes fresh

/-- The streaming setup reader starts with no opcode collision. -/
theorem connect_opcodes {cfg : Startup.Config} {r next : Reader} {s : State lim}
    (ok : connect lim cfg r = .ok (.ready s next)) : s.client.Opcodes := by
  obtain ⟨_,_,_,_,fresh,init⟩ := connect_initial ok
  exact start_opcodes fresh init

/-- Even a barrier caused by queue pressure preserves opcode assignment. -/
theorem State.poll_opcodes {s : State lim} {w : Write lim}
    (valid : s.client.Opcodes) (poll : s.poll = .ok (some w)) : w.state.client.Opcodes := by
  simp only [State.poll,bind,Except.bind,pure,Except.pure] at poll
  split at poll <;> try cases poll
  split at poll
  case h_2 => cases poll
  split at poll <;> try contradiction
  split at poll <;> try contradiction
  split at poll
  case h_2 => cases poll
  rename_i sent issued
  have codes := valid.issue issued
  cases retry : sent.retry
  · simp only [retry,Bool.false_eq_true,↓reduceIte] at poll
    split at poll <;> try contradiction
    rename_i t done
    cases poll
    change t.client.Opcodes
    rw [(advance_jobs done).client]
    exact codes
  · simp only [retry,↓reduceIte] at poll
    cases poll
    exact codes

/-- The settings writer advances the FIFO without assigning codes. -/
theorem State.pollSettings_opcodes {s t : State lim} {bytes}
    (valid : s.client.Opcodes) (poll : s.pollSettings = .ok (some (t,bytes))) : t.client.Opcodes := by
  simp only [State.pollSettings,bind,Except.bind,pure,Except.pure] at poll
  repeat' split at poll <;> try contradiction
  all_goals cases poll
  exact valid.pollSettings (by assumption)

/-- Both clipboard directions preserve separation on the shared connection. -/
theorem State.pollSelection_opcodes {s : State lim} {w : SelectionWrite s}
    (valid : s.client.Opcodes) (_poll : s.pollSelection = .ok (some w)) :
    w.state.client.Opcodes := by
  rcases w.submitted with ⟨_,_,_,issued,eq,_⟩ | ⟨_,issued,eq,_⟩
  · rw [eq]; exact valid.issue issued
  · rw [eq]; exact valid.issueSelection issued

/-- XDND window requests and peer transfers preserve the installed codes. -/
theorem State.pollXdnd_opcodes {s : State lim} {w : XdndWrite s}
    (valid : s.client.Opcodes) (_poll : s.pollXdnd = .ok (some w)) :
    w.state.client.Opcodes := by
  rcases w.submitted with ⟨_,_,_,issued,eq,_⟩ | ⟨_,issued,eq,_⟩
  · rw [eq]; exact valid.issue issued
  · rw [eq]; exact valid.issueXdnd issued

/-- A discovery error on a separated connection cannot be mistaken for a
recoverable SHM, keyboard or pacing error. Both readers reject the packet
or close without any live ticket, window, snapshot or pending refresh. -/
theorem State.StartupConsistent.discovery_failure {s : State lim}
    {r next root log} {d : Sequence.Delivery} {err : ServerError}
    (valid : s.StartupConsistent root log) (codes : s.client.Opcodes)
    (pending : s.discoveryPending d.state.acknowledged)
    (read : s.client.seq.read lim r = .ok (d,next)) (failure : d.response = .error err) :
    (∃ e, s.receiveBatches r = .error e ∧ s.receivePaced r = .error e) ∨
    ∃ t, s.receiveBatches r = .ok (.ready t (.response d) [] next) ∧
      s.receivePaced r = .ok (.ready t (.response d) [] next,none) ∧
      t.client.closed = true ∧ t.closing = true ∧ t.jobs = [] ∧ t.tickets = [] ∧
      t.slots = [] ∧ t.monitors = none ∧ t.monitorRead = .idle := by
  apply (valid.discovery_error pending read failure).resolve_left
  rintro ⟨clash,core | ⟨e,installed,opcode⟩⟩
  · rw [core,codes.core (by decide)] at clash
    contradiction
  · rw [opcode,codes.randr installed] at clash
    contradiction

private theorem release_opcodes {s t : State lim} {slot}
    (codes : s.client.Opcodes) (ok : s.release slot = .ok t) : t.client.Opcodes := by
  simp only [State.release,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i u added
  cases ok
  change u.client.Opcodes
  rw [(add_slots added).2.2]
  have first : (s.selections.revoke s.client slot.window).2.Opcodes := by
    unfold SelectionWire.State.revoke
    dsimp only
    repeat' split
    all_goals exact codes
  let c := (s.selections.revoke s.client slot.window).2
  change (if c.xdnd.window? == some slot.window then c.cancelXdnd else c).Opcodes
  split <;> exact first

private theorem cleanup_opcodes {s t : State lim}
    (codes : s.client.Opcodes) (ok : s.cleanup = .ok t) : t.client.Opcodes := by
  unfold State.cleanup at ok
  split at ok
  · cases ok; exact codes
  split at ok
  · exact release_opcodes codes ok
  · rw [(add_slots ok).2.2]; exact codes

private def State.channels (s : State lim) := (s.client,s.selections,s.drops)

private theorem client_eq {s t : State lim} (h : t.channels = s.channels) :
    t.client = s.client := congrArg Prod.fst h

private theorem add_channels {s t : State lim} {jobs front} (ok : s.add jobs front = .ok t) :
    t.channels = s.channels := by
  simp only [State.add,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> cases ok
  rfl

private theorem reload_channels {s t : State lim} (ok : s.reload = .ok t) :
    t.channels = s.channels := by
  simp only [State.reload,State.add,Translate.requests,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok; rfl

private theorem invalidate_channels {s t : State lim} (ok : s.invalidate = .ok t) :
    t.channels = s.channels := by
  simp only [State.invalidate,State.add,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok
  all_goals first | rfl | skip
  rename_i added
  repeat' split at added <;> try contradiction
  all_goals cases added; rfl

private theorem allocate_channels {s t : State lim} (ok : s.allocate = .ok t) :
    t.channels = s.channels := by
  simp only [State.allocate] at ok
  split at ok
  · exact reload_channels ok
  · exact add_channels ok

private theorem discover_channels {s t : State lim} (ok : s.discover = .ok t) :
    t.channels = s.channels := by
  unfold State.discover at ok
  split at ok
  · exact add_channels ok
  · exact allocate_channels ok

private theorem settle_channels {s t : State lim} (ok : s.settle = .ok t) :
    t.channels = s.channels := by
  simp only [State.settle,bind,Except.bind] at ok
  split at ok
  · exact allocate_channels ok
  split at ok
  · split at ok <;> try contradiction
    rename_i u added
    exact (allocate_channels ok).trans (add_channels added)
  · exact allocate_channels ok

private theorem snapshot_channels {s t : State lim} {n data}
    (ok : s.snapshot n data = .ok t) : t.channels = s.channels := by
  unfold State.snapshot at ok
  split at ok <;> try contradiction
  dsimp only at ok
  split at ok
  · cases ok; rfl
  split at ok
  · rw [invalidate_channels ok]; rfl
  split at ok
  · rw [discover_channels ok]; rfl
  cases ok; rfl

private theorem locate_channels {s t : State lim} {slot}
    (ok : s.locate slot = .ok t) : t.channels = s.channels := by
  simp only [State.locate,State.add,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok
  all_goals first | rfl | skip
  rename_i added
  repeat' split at added <;> try contradiction
  all_goals cases added; rfl

private theorem answer_opcodes {s t : State lim} {ticket data}
    (codes : s.client.Opcodes) (ok : s.answer ticket data = .ok t) : t.client.Opcodes := by
  cases ticket
  case retire =>
    simp only [State.answer] at ok
    apply cleanup_opcodes _ ok
    exact codes
  case xkb =>
    rw [client_eq (settle_channels ok)]; exact codes
  case modifiers =>
    simp only [State.answer,State.install,pure,Except.pure] at ok
    repeat' split at ok <;> try contradiction
    all_goals first | (cases ok; exact codes) | (rw [(reload_slots ok).2.1]; exact codes)
  case version =>
    simp only [State.answer,bind,Except.bind] at ok
    split at ok
    · rw [client_eq (discover_channels ok)]; exact codes
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i u added
    rw [client_eq (invalidate_channels ok)]
    rw [(add_slots added).2.2]; exact codes
  case randr =>
    simp only [State.answer,bind,Except.bind] at ok
    split at ok
    · rw [client_eq (discover_channels ok)]; exact codes
    split at ok <;> try contradiction
    rw [(add_slots ok).2.2]; exact codes
  case origin =>
    simp only [State.answer,pure,Except.pure] at ok
    repeat' split at ok <;> try contradiction
    all_goals first | (cases ok; exact codes) | (rw [client_eq (locate_channels ok)]; exact codes)
  case atoms =>
    simp only [State.answer,bind,Except.bind,pure,Except.pure] at ok
    repeat' split at ok <;> try contradiction
    all_goals try cases ok
    all_goals
      try rw [(add_slots ok).2.2]
      first
      | (rename_i earlier _ _ _ added _; rw [(add_slots added).2.2,(add_slots earlier).2.2]; exact codes)
      | (rename_i earlier _ _ added _; rw [(add_slots added).2.2,(add_slots earlier).2.2]; exact codes)
      | (rename_i added _ _; rw [(add_slots added).2.2]; exact codes)
  all_goals
    simp only [State.answer,State.queryRandR,State.add,bind,Except.bind,pure,Except.pure] at ok
    repeat' split at ok <;> try contradiction
    all_goals cases ok
    all_goals exact codes

private theorem response_opcodes {s t : State lim} {d}
    (codes : s.client.Opcodes) (ok : s.response d = .ok t) : t.client.Opcodes := by
  simp only [State.response] at ok
  split at ok
  · rw [client_eq (snapshot_channels ok)]; exact codes
  split at ok
  · split at ok <;> try contradiction
    apply answer_opcodes _ ok
    exact codes
  · cases ok; exact codes

private theorem position_channels {s t : State lim} {slot e}
    (ok : s.position slot e = .ok t) : t.channels = s.channels := by
  simp only [State.position,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals first | (cases ok; rfl) | exact locate_channels ok

private theorem event_channels {s t : State lim} {msg events}
    (ok : s.event msg = .ok (t,events)) : t.channels = s.channels := by
  simp only [State.event,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok
  all_goals first | rfl | exact position_channels (by assumption) | exact add_channels (by assumption)

private theorem loop_preserves {α β : Type} {xs : List α} {init result : β}
    {f : α → β → Result (ForInStep β)} (P : β → Prop) (base : P init)
    (ok : forIn xs init f = .ok result)
    (step : ∀ item a out, P a → f item a = .ok out →
      match out with | .yield b | .done b => P b) : P result := by
  induction xs generalizing init with
  | nil => cases ok; exact base
  | cons x xs ih =>
    simp only [List.forIn_cons,bind,Except.bind] at ok
    split at ok <;> try contradiction
    rename_i out pass
    have good := step x init out base pass
    cases out with
    | done v => cases ok; exact good
    | yield v => exact ih good ok

private theorem resume_channels {s t : State lim} {events}
    (ok : s.resume = .ok (t,events)) : t.channels = s.channels := by
  simp only [State.resume,bind,Except.bind,pure,Except.pure,← Array.forIn_toList] at ok
  split at ok
  · cases ok; rfl
  split at ok <;> try contradiction
  rename_i done loop
  have same := loop_preserves (fun v : State lim × Array Batch × Nat => v.1.channels = s.channels)
    (by rfl) loop (by
      intro item a out before step
      split at step <;> try contradiction
      rename_i pair hit
      obtain ⟨u,batches⟩ := pair
      have retained := (event_channels hit).trans before
      repeat' split at step <;> try contradiction
      all_goals cases step; exact retained)
  cases ok; exact same

private theorem observe_opcodes {s t : State lim} {msg}
    (codes : s.client.Opcodes) (ok : s.observeXdnd msg = .ok t) : t.client.Opcodes := by
  have receive : ∀ {a b : XdndWire.State lim} {c v : Client.State lim},
      c.Opcodes → a.receive c msg = .ok (b,v) → v.Opcodes := by
    intro a b c v old read
    simp only [XdndWire.State.receive,bind,Except.bind,pure,Except.pure] at read
    repeat' split at read <;> try contradiction
    all_goals cases read
    all_goals first | exact old | (split <;> exact old)
  simp only [State.observeXdnd,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals
    rename_i pair read
    obtain ⟨b,c⟩ := pair
    cases ok
    exact receive (by repeat' split; all_goals exact codes) read

private theorem remap_channels {s t : State lim} {b}
    (ok : s.remap b = .ok t) : t.channels = s.channels := by
  unfold State.remap at ok
  split at ok
  · cases ok; rfl
  · rw [reload_channels ok]; rfl

private theorem keyboard_channels {s t : State lim} {n}
    (ok : s.keyboard n = .ok t) : t.channels = s.channels := by
  unfold State.keyboard at ok
  split at ok
  · cases ok; rfl
  · rw [remap_channels ok]

private theorem mapping_channels {s t : State lim} {n e}
    (ok : s.mapping n e = .ok t) : t.channels = s.channels := by
  unfold State.mapping at ok
  repeat' split at ok
  all_goals first | (cases ok; rfl) | (rw [keyboard_channels ok]) | (rw [remap_channels ok])

private theorem ignored_channels {s t : State lim} {r}
    (ok : (s.completion r).unmapped.unkeyed = .ok t) : t.channels = s.channels := by
  have same : (s.completion r).unmapped.channels = s.channels := by
    unfold State.unmapped State.completion
    dsimp only
    repeat' split
    all_goals rfl
  unfold State.unkeyed at ok
  dsimp only at ok
  split at ok
  · cases ok; exact same
  · rw [settle_channels ok]; exact same

private theorem board_opcodes {a b : SelectionWire.State lim} {c t : Client.State lim}
    {msg : Client.Message} (codes : c.Opcodes) (ok : a.receive c msg = .ok (b,t)) :
    t.Opcodes := by
  simp only [SelectionWire.State.receive,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · split at ok <;> try contradiction
    rename_i u answer
    cases ok
    exact codes.answerSelection answer
  · cases ok; exact codes

/-- Session handlers preserve the installed codes after the keyed read.
Includes peer processing, monitor changes, keyboard reloads, deferred
input, window retirement, terminal errors and connection shutdown. -/
theorem State.receiveBatches_opcodes {s t : State lim} {r next msg events}
    (valid : s.client.Opcodes) (ok : s.receiveBatches r = .ok (.ready t msg events next)) :
    t.client.Opcodes := by
  obtain ⟨client,keyed⟩ := batch_keyed ok
  have codes := valid.receiveKeyed keyed
  simp only [receiveBatches,keyed,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · cases ok; exact codes
  cases msg <;> simp only at ok
  case' response =>
    split at ok
    · cases ok; exact codes
  all_goals
    split at ok
    case' isFalse =>
      split at ok <;> try contradiction
      rename_i pair read
      obtain ⟨a,c⟩ := pair
      have kept := board_opcodes codes read
    case' isTrue =>
      have kept := codes
  all_goals
    split at ok <;> try contradiction
    rename_i u seen
    have good := observe_opcodes (by exact kept) seen
    clear kept codes
    repeat' split at ok <;> try contradiction
    all_goals cases ok
    all_goals first
      | exact good
      | (rw [client_eq (invalidate_channels (by assumption))]; exact good)
      | (rw [client_eq (keyboard_channels (by assumption))]; exact good)
      | (rw [client_eq (mapping_channels (by assumption))]; exact good)
      | (rw [client_eq (ignored_channels (by assumption))]; exact good)
      | (rw [client_eq (event_channels (by assumption))]; exact good)
      | (rw [client_eq (resume_channels (by assumption))]; apply response_opcodes _ (by assumption); exact good)

/-- Pacing can recover a Present refusal, keeping the same client
metadata as the underlying batch read. -/
theorem State.receivePaced_opcodes {s t : State lim} {r next msg events answer}
    (valid : s.client.Opcodes) (ok : s.receivePaced r = .ok (.ready t msg events next,answer)) :
    t.client.Opcodes := by
  rcases (s.receivePaced_ok _ _ _ ok).1 with batch | ⟨_,_,_,_,_,_,batch,_,_,_,same⟩
  · exact receiveBatches_opcodes valid batch
  · have codes := receiveBatches_opcodes valid batch
    cases same
    exact codes

/-- The plain session reader flattens the same batch. -/
theorem State.receive_opcodes {s t : State lim} {r next msg events}
    (valid : s.client.Opcodes) (ok : s.receive r = .ok (.ready t msg events next)) :
    t.client.Opcodes := by
  simp only [State.receive,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok
  exact receiveBatches_opcodes valid (by assumption)

private theorem attach_opcodes {s : State lim} {a : Attach lim} {ext o share}
    (valid : s.client.Opcodes) (ok : s.attachWith ext o share = .ok a) :
    a.state.client.Opcodes := by
  simp only [State.attachWith,bind,Except.bind,pure,Except.pure,
    Std.Legacy.Range.forIn_eq_forIn_range'] at ok
  split at ok <;> try contradiction
  rename_i done loop
  have safe := loop_preserves (fun v : Client.State lim × ByteArray × Array (Handle × Nat) ×
      Array Shm.Block => v.1.Opcodes) valid loop (by
    intro item a out before step
    repeat' split at step <;> try contradiction
    all_goals cases step
    exact before.issue (by assumption))
  repeat' split at ok <;> try contradiction
  all_goals cases ok
  exact safe.issue (by assumption)

/-- A shared memory batch either preserves separation through all
AttachFd writes and the final fence, or falls back without a write. -/
theorem State.attach_opcodes {s : State lim} {o} (valid : s.client.Opcodes) :
    (s.attach o).state.client.Opcodes := by
  unfold State.attach
  dsimp only
  split
  · rename_i a ok
    split at ok <;> try contradiction
    exact MultiSession.attach_opcodes valid ok
  · exact valid

/-- Revoking an owner can cancel a transfer, without introducing codes. -/
theorem State.closeWindow_opcodes {s t : State lim} {o}
    (valid : s.client.Opcodes) (ok : s.closeWindow o = .ok t) : t.client.Opcodes := by
  simp only [State.closeWindow,bind,Except.bind] at ok
  split at ok <;> try contradiction
  exact release_opcodes valid ok

/-- Graceful shutdown can queue destroy requests but cannot reassign an opcode. -/
theorem State.close_opcodes {s t : State lim}
    (valid : s.client.Opcodes) (ok : s.close = .ok t) : t.client.Opcodes := by
  simp only [State.close,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  · cases ok; exact valid
  · rename_i u added
    apply cleanup_opcodes _ ok
    change u.client.Opcodes
    rw [(add_slots added).2.2]; exact valid

private theorem cursor_opcodes {s : State lim} {pointer : Pointer.State} {ending}
    {w : Pointer.Write lim} (valid : s.client.Opcodes)
    (ok : pointer.poll s.client ending s.windowOf = .ok (some w)) : w.client.Opcodes := by
  unfold Pointer.State.poll at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok
  all_goals first | exact valid | exact valid.issue (by assumption)

private theorem enable_opcodes {s t : State lim} {owner enabled}
    (valid : s.client.Opcodes) (ok : s.setXdnd owner enabled = .ok t) : t.client.Opcodes := by
  simp only [State.setXdnd,XdndWire.State.configure,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok
  all_goals first | exact valid | skip
  rename_i w _ _ _ configured
  repeat' split at configured <;> try contradiction
  all_goals cases configured
  all_goals first | exact valid | skip
  change (if s.client.xdnd.window? == some w.window then s.client.cancelXdnd else s.client).Opcodes
  split <;> exact valid

private theorem drive_opcodes {μ : Type} {s t : State lim} {owner repair delivery}
    {targets : Route.FileTargets μ lim} (valid : s.client.Opcodes)
    (ok : s.driveXdnd owner targets repair = some (t,delivery)) : t.client.Opcodes := by
  simp only [State.driveXdnd,bind,Option.bind,pure] at ok
  repeat' split at ok <;> try contradiction
  dsimp only at ok
  split at ok <;> try contradiction
  all_goals cases ok
  rename_i out _
  obtain ⟨_,_,step⟩ := out.applied
  exact valid.driveXdnd step

/-- Local session calls in between packets that may change the window
roster or enqueue work but leave the entire client unchanged. -/
inductive LocalStep (s : State lim) : State lim → Prop
  | size (size) : LocalStep s {s with config.size := size}
  | openWindow {o title options t} (ok : s.openWindow o title options = .ok t) : LocalStep s t
  | update {o title options t} (ok : s.update o title options = .ok t) : LocalStep s t
  | takeScale {o scale t} (ok : s.takeScale = some (t,o,scale)) : LocalStep s t
  | installScale (o scale) : LocalStep s (s.installScale o scale)
  | submitSelection {owner tag channel cmd t}
      (ok : s.submitSelection owner tag channel cmd = .ok t) : LocalStep s t
  | takeSelection {completion t} (ok : s.takeSelection = some (completion,t)) : LocalStep s t
  | prepare {o ops t frame} (ok : s.prepare o ops = .ok (t,frame)) : LocalStep s t
  | presentShared {frame copied t} (ok : s.presentShared frame copied = .ok t) : LocalStep s t
  | startPacing {t} (ok : s.startPacing = .ok t) : LocalStep s t
  | requestRefresh {serial t} (ok : s.requestRefresh serial = .ok t) : LocalStep s t
  | withdrawClaim (serial) : LocalStep s (s.withdrawClaim serial)

private theorem present_client {s t : State lim} {o ops}
    (ok : s.present o ops = .ok t) : t.client = s.client := by
  simp only [State.present,bind,Except.bind] at ok
  repeat' split at ok <;> try contradiction
  exact (add_slots ok).2.2

/-- Local session calls cannot replace the connection or update its FIFO. -/
theorem LocalStep.client {s t : State lim} (step : LocalStep s t) : t.client = s.client := by
  cases step with
  | size => rfl
  | openWindow ok =>
    simp only [State.openWindow,bind,Except.bind,pure,Except.pure] at ok
    repeat' split at ok <;> try contradiction
    all_goals rename_i u added _; cases ok; exact (add_slots added).2.2
  | update ok =>
    simp only [State.update,bind,Except.bind,pure,Except.pure] at ok
    repeat' split at ok <;> try contradiction
    all_goals rename_i u added; cases ok; exact (add_slots added).2.2
  | takeScale ok =>
    simp only [State.takeScale,bind,Option.bind,pure] at ok
    repeat' split at ok <;> try contradiction
    dsimp only at ok
    split at ok <;> try contradiction
    all_goals cases ok; rfl
  | installScale =>
    simp only [State.installScale,Id.run]
    repeat' split
    all_goals rfl
  | withdrawClaim => rfl
  | submitSelection ok =>
    simp only [State.submitSelection,bind,Except.bind,pure,Except.pure] at ok
    repeat' split at ok <;> try contradiction
    all_goals cases ok; rfl
  | takeSelection ok =>
    simp only [State.takeSelection,bind,Option.bind,pure] at ok
    repeat' split at ok <;> try contradiction
    all_goals cases ok; rfl
  | prepare ok =>
    simp only [State.prepare,bind,Except.bind,pure,Except.pure] at ok
    split at ok
    · split at ok <;> try contradiction
      rename_i _ frame
      cases ok; exact present_client frame
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    split at ok
    · cases ok; rfl
    split at ok <;> try contradiction
    rename_i u added
    split at ok <;> try contradiction
    rename_i _ frame
    cases ok
    rw [present_client frame,(add_slots added).2.2]; rfl
  | presentShared ok =>
    simp only [State.presentShared,bind,Except.bind] at ok
    split at ok <;> try contradiction
    split at ok
    · exact (add_slots ok).2.2
    · rw [present_client ok]; rfl
  | startPacing ok =>
    unfold State.startPacing at ok
    repeat' split at ok
    all_goals first | (cases ok; rfl) | exact (add_slots ok).2.2
  | requestRefresh ok =>
    unfold State.requestRefresh at ok
    repeat' split at ok
    all_goals first | (cases ok; rfl) | exact (add_slots ok).2.2

/-- Packet-level transitions of the shared connection. Include successful
reads, the cursor adapter's guarded recovery, all five packet queues and
the entire SHM attach batch, as well as local session calls and timer
updates. This is not a driver scheduler. -/
inductive PacketStep (s : State lim) : State lim → Prop
  | localCall {t} (call : LocalStep s t) : PacketStep s t
  /-- The host was told which segments to close. -/
  | release : PacketStep s {s with released := []}
  | batch {r t msg events next}
      (read : s.receiveBatches r = .ok (.ready t msg events next)) : PacketStep s t
  | paced {r t msg events next answer}
      (read : s.receivePaced r = .ok (.ready t msg events next,answer)) : PacketStep s t
  | spared {r t msg events next}
      (read : s.receiveBatches r = .ok (.ready t msg events next))
      (own : (Pointer.refusal? msg).isSome) : PacketStep s (s.spared t.client)
  | sparedPaced {r t msg events next answer}
      (read : s.receivePaced r = .ok (.ready t msg events next,answer))
      (own : (Pointer.refusal? msg).isSome) : PacketStep s (s.spared t.client)
  | write {w} (poll : s.poll = .ok (some w)) : PacketStep s w.state
  | settings {t bytes} (poll : s.pollSettings = .ok (some (t,bytes))) : PacketStep s t
  | selection {w} (poll : s.pollSelection = .ok (some w)) : PacketStep s w.state
  | xdnd {w} (poll : s.pollXdnd = .ok (some w)) : PacketStep s w.state
  | cursor {pointer : Pointer.State} {ending w}
      (poll : pointer.poll s.client ending s.windowOf = .ok (some w)) :
      PacketStep s {s with client := w.client}
  | attach (owner) : PacketStep s (s.attach owner).state
  | allowPacing : PacketStep s s.allowPacing
  | allowSharing : PacketStep s s.allowSharing
  | selectionTick (now) : PacketStep s (s.selectionTick now)
  | xdndTick (now) : PacketStep s (s.xdndTick now)
  | configure {owner enabled t} (ok : s.setXdnd owner enabled = .ok t) : PacketStep s t
  | drive {μ : Type} {owner t repair delivery} {targets : Route.FileTargets μ lim}
      (ok : s.driveXdnd owner targets repair = some (t,delivery)) : PacketStep s t
  | closeWindow {owner t} (ok : s.closeWindow owner = .ok t) : PacketStep s t
  | close {t} (ok : s.close = .ok t) : PacketStep s t

/-- Each concrete packet transition preserves the extension assignments'
validity and pairwise separation. -/
theorem PacketStep.opcodes {s t : State lim} (step : PacketStep s t)
    (valid : s.client.Opcodes) : t.client.Opcodes := by
  cases step with
  | localCall call => rw [call.client]; exact valid
  | release => exact valid
  | batch read => exact State.receiveBatches_opcodes valid read
  | paced read => exact State.receivePaced_opcodes valid read
  | spared read _ =>
    have safe := State.receiveBatches_opcodes valid read
    exact safe
  | sparedPaced read _ =>
    have safe := State.receivePaced_opcodes valid read
    exact safe
  | write ok => exact State.poll_opcodes valid ok
  | settings ok => exact State.pollSettings_opcodes valid ok
  | selection ok => exact State.pollSelection_opcodes valid ok
  | xdnd ok => exact State.pollXdnd_opcodes valid ok
  | cursor ok => exact cursor_opcodes valid ok
  | attach _ => exact State.attach_opcodes valid
  | allowPacing | allowSharing => exact valid
  | selectionTick _ =>
    simp only [State.selectionTick,SelectionWire.State.tick]
    repeat' split
    all_goals exact valid
  | xdndTick _ =>
    simp only [State.xdndTick,XdndWire.State.tick]
    repeat' split
    all_goals exact valid
  | configure ok => exact enable_opcodes valid ok
  | drive ok => exact drive_opcodes valid ok
  | closeWindow ok => exact State.closeWindow_opcodes valid ok
  | close ok => exact State.close_opcodes valid ok

/-- A finite sequence of packet transitions from an actual setup reply. -/
inductive PacketReachable : State lim → Prop
  | setup {cfg r next s} (ok : connect lim cfg r = .ok (.ready s next)) : PacketReachable s
  | step {s t} (before : PacketReachable s) (advance : PacketStep s t) : PacketReachable t

/-- The initialized stream cannot install an extension with a core
opcode, or two extensions with the same opcode. -/
theorem PacketReachable.opcodes {s : State lim} (path : PacketReachable s) :
    s.client.Opcodes := by
  induction path with
  | setup ok => exact connect_opcodes ok
  | step _ advance ih => exact advance.opcodes ih

/-- On any such stream the discovery error theorem has no overlap
exception. The separate startup invariant identifies the exact ticket. -/
theorem PacketReachable.discovery_failure {s : State lim}
    {r next root log} {d : Sequence.Delivery} {err : ServerError}
    (path : PacketReachable s) (valid : s.StartupConsistent root log)
    (pending : s.discoveryPending d.state.acknowledged)
    (read : s.client.seq.read lim r = .ok (d,next)) (failure : d.response = .error err) :
    (∃ e, s.receiveBatches r = .error e ∧ s.receivePaced r = .error e) ∨
    ∃ t, s.receiveBatches r = .ok (.ready t (.response d) [] next) ∧
      s.receivePaced r = .ok (.ready t (.response d) [] next,none) ∧
      t.client.closed = true ∧ t.closing = true ∧ t.jobs = [] ∧ t.tickets = [] ∧
      t.slots = [] ∧ t.monitors = none ∧ t.monitorRead = .idle :=
  valid.discovery_failure path.opcodes pending read failure

/-- A discovery request uses the ordinary zero tag. A server error for
that request cannot be handled as a cursor refusal by the driver. -/
theorem State.StartupConsistent.discovery_tag {s : State lim} {root log}
    {r next : Reader} {d : Sequence.Delivery}
    (valid : s.StartupConsistent root log) (pending : s.discoveryPending d.state.acknowledged)
    (read : s.client.seq.read lim r = .ok (d,next)) : d.entry.tag = 0 := by
  cases valid.discovery_at pending with
  | query _ _ _ out | version _ _ _ _ _ _ _ _ _ out =>
    rw [out.matched read]
    rfl

/-! ## Monitor replies and refresh (review/PLAN.md §8a) -/

-- Deferred input may enqueue property and coordinate reads, never a
-- startup link or another discovery operation.
private def startupQueues (s : State lim) := (s.jobs.filter discoveryJob,s.queuedLinks)

private theorem locate_queues {s t : State lim} {w : Slot} (ok : s.locate w = .ok t) :
    startupQueues t = startupQueues s := by
  simp only [State.locate,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · cases ok; rfl
  split at ok <;> try contradiction
  rename_i u added
  simp only [State.add,bind,Except.bind,pure,Except.pure] at added
  split at added <;> try contradiction
  cases added
  cases ok
  simp [startupQueues,State.replace,State.queuedLinks,List.filterMap_append,List.filter_append,linkJob,link,After.ticket,discoveryJob,discoveryTicket,wait]

private theorem position_queues {s t : State lim} {w : Slot} {e : ServerEvent}
    (ok : s.position w e = .ok t) : startupQueues t = startupQueues s := by
  simp only [State.position,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | exact locate_queues ok | (cases ok; rfl)

private theorem event_queues {s t : State lim} {msg : Client.Message} {events : List Batch}
    (ok : s.event msg = .ok (t,events)) : startupQueues t = startupQueues s := by
  simp only [State.event,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok
  all_goals try rfl
  all_goals try (apply position_queues; assumption)
  rename_i added
  simp only [State.add,bind,Except.bind,pure,Except.pure] at added
  split at added <;> try contradiction
  cases added
  simp [startupQueues,State.queuedLinks,List.filterMap_append,List.filter_append,linkJob,link,After.ticket,discoveryJob,properties]

private theorem deferred_queues {α β : Type} {xs : List α} {init result : State lim × β}
    {f : α → State lim × β → Result (ForInStep (State lim × β))}
    (ok : forIn xs init f = .ok result)
    (step : ∀ item acc out, f item acc = .ok out →
      ∃ next, out = .yield next ∧ startupQueues next.1 = startupQueues acc.1) :
    startupQueues result.1 = startupQueues init.1 := by
  induction xs generalizing init with
  | nil => cases ok; rfl
  | cons x xs ih =>
    simp only [List.forIn_cons,bind,Except.bind] at ok
    split at ok <;> try contradiction
    rename_i out pass
    obtain ⟨next,rfl,same⟩ := step x init out pass
    exact (ih ok).trans same

private theorem resume_queues {s t : State lim} {events : List Batch}
    (ok : s.resume = .ok (t,events)) : startupQueues t = startupQueues s := by
  simp only [State.resume,bind,Except.bind,pure,Except.pure,← Array.forIn_toList] at ok
  split at ok
  · cases ok; rfl
  split at ok <;> try contradiction
  rename_i done loop
  cases ok
  refine deferred_queues loop ?_
  intro item acc out pass
  split at pass <;> try contradiction
  rename_i pair event
  obtain ⟨u,b⟩ := pair
  have kept := event_queues event
  repeat' split at pass <;> try contradiction
  all_goals cases pass; exact ⟨_,rfl,kept⟩


private def monitorRequest (root : UInt32) (e : RandR.Extension) (v : RandR.Version) :=
  wait (.randr e root (some v) .getMonitors) .monitors

private def refreshQueue (s : State lim) (root : UInt32) (e : RandR.Extension) (v : RandR.Version) :=
  {s with jobs := s.jobs ++ [monitorRequest root e v],monitorRead := MonitorRead.queued}

private theorem invalidate_idle {s t : State lim} {root : UInt32} {e : RandR.Extension} {v : RandR.Version}
    (screen : s.client.choice.screen.root = root) (ext : s.client.monitors.extension? = some e)
    (version : s.client.monitors.version = some v) (phase : s.monitorRead = .idle)
    (live : s.closing = false) (ok : s.invalidate = .ok t) : t = refreshQueue s root e v := by
  simp only [State.invalidate,phase,ite_eq_right (Bool.eq_false_iff.mp live),Bool.false_eq_true,↓reduceIte,State.add,State.randr,ext,
    version,screen,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  rename_i added
  split at added <;> try contradiction
  cases added
  cases ok
  rfl

private theorem refresh_early {s : State lim} {root e v} (early : s.discovering) :
    (refreshQueue s root e v).discovering := by
  obtain ⟨a,b,c,d,f,jobs,tickets⟩ := early
  refine ⟨a,b,c,d,f,?_,tickets⟩
  intro j mem
  rcases List.mem_append.mp mem with prior | last
  · exact jobs j prior
  rw [List.mem_singleton.mp last]
  rfl

private theorem refresh_jobs (s : State lim) (root e v) :
    (refreshQueue s root e v).jobs.filter discoveryJob =
      s.jobs.filter discoveryJob ++ [monitorRequest root e v] ∧
    (refreshQueue s root e v).queuedLinks = s.queuedLinks := by
  simp [refreshQueue,State.queuedLinks,List.filterMap_append,monitorRequest,wait,discoveryJob,
    linkJob,link,After.ticket]

-- The old ticket has been consumed. Only a stale answer can leave the
-- new read queued, with exactly the negotiated version and root.
private structure FinishedMonitor (s t : State lim) (n : Nat) (root : UInt32)
    (e : RandR.Extension) (v : RandR.Version) : Prop where
  client : t.client = s.client
  tickets : t.tickets = s.tickets.filter (·.1 != n)
  links : t.queuedLinks = s.queuedLinks
  phase : (t.monitorRead = .idle ∧ t.monitors.isSome ∧ t.jobs.filter discoveryJob = []) ∨
    (t.monitorRead = .queued ∧ t.jobs.filter discoveryJob = [monitorRequest root e v])
  progress : t.monitors.isSome ∨ t.discovering

private theorem finish_monitor {s t : State lim} {n data root e v}
    (screen : s.client.choice.screen.root = root) (ext : s.client.monitors.extension? = some e)
    (version : s.client.monitors.version = some v) (jobs : s.jobs.filter discoveryJob = [])
    (started : s.monitors.isSome ∨ s.discovering) (ok : s.snapshot n data = .ok t) :
    FinishedMonitor s t n root e v := by
  simp only [State.snapshot,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok
  · rename_i closing
    have present := started.resolve_right (fun early => by rw [early.2.1] at closing; contradiction)
    cases ok
    exact ⟨rfl,rfl,rfl,.inl ⟨rfl,present,jobs⟩,.inl present⟩
  rename_i live
  split at ok
  · let base := {s with tickets := s.tickets.filter (·.1 != n),monitorRead := MonitorRead.idle}
    have eq := invalidate_idle (s := base) screen ext version rfl (Bool.eq_false_iff.mpr live) ok
    subst t
    have queued := refresh_jobs base root e v
    refine ⟨rfl,rfl,queued.2,.inr ⟨rfl,?_⟩,?_⟩
    · rw [queued.1,show base.jobs.filter discoveryJob = [] from jobs]; rfl
    rcases started with present | ⟨a,b,c,d,h,early,tickets⟩
    · exact .inl present
    · exact .inr (refresh_early ⟨a,b,c,d,h,early,fun x hx => tickets x (List.mem_filter.mp hx).1⟩)
  split at ok
  · have done := discover_effect (by exact jobs) ok
    have present : t.monitors.isSome := by rw [done.data]; rfl
    exact ⟨done.client,done.tickets,done.links,.inl ⟨done.read,present,done.schedule⟩,.inl present⟩
  cases ok
  exact ⟨rfl,rfl,rfl,.inl ⟨rfl,rfl,jobs⟩,.inl rfl⟩

private theorem FinishedMonitor.resume {s u t : State lim} {n root e v events}
    (done : FinishedMonitor s u n root e v) (ok : u.resume = .ok (t,events)) :
    FinishedMonitor s t n root e v := by
  have view := resume_view ok
  have queues := resume_queues ok
  simp only [monitorView,startupQueues,Prod.mk.injEq] at view queues
  refine ⟨(client_eq (resume_channels ok)).trans done.client,view.2.2.1.trans done.tickets,
    queues.2.trans done.links,?_,?_⟩
  · rw [view.2.1,view.1,queues.1]
    exact done.phase
  rcases done.progress with present | early
  · exact .inl (view.1.symm ▸ present)
  obtain ⟨_,rfl|rfl⟩ := resume_empty early.2.2.2.1 ok <;> exact .inr early


private def listeningLog (root : UInt32) (q : Nat) (e : RandR.Extension) (err : UInt8)
    (n : Nat) (v : RandR.Version) (first : Nat) :=
  negotiated root q e err n v ++ [.sent first (.randr e root (some v) (.selectInput true))]

private theorem listening_progress {s : State lim} {root q e err n v first}
    (valid : s.StartupConsistent root (listeningLog root q e err n v first)) (supported : v.supported) :
    s.monitors.isSome ∨ s.discovering := by
  rcases valid.2.2 with settled | early
  · left
    simp [State.ScaleSettled,listeningLog,negotiated,requested,found,queried,versionOp,queryOp] at settled
    rcases settled with done | ⟨_,_,_,_,off,_,_,rfl⟩
    · exact done
    · rw [supported] at off; contradiction
  · exact .inr early

/-- The live batch receiver retains the negotiated endpoint and unique
ticket discipline after a monitor answer. The outcome distinguishes a
fresh installation, a stale requeue and a discard during close. -/
theorem State.StartupConsistent.monitor_reply {s t : State lim} {root log r next events}
    {d : Sequence.Delivery} {seq : UInt16} {data : RandR.Snapshot}
    (valid : s.StartupConsistent root log)
    (ok : s.receiveBatches r = .ok (.ready t (.response d) events next))
    (reply : d.response = .reply ⟨seq,.randr (.monitors data)⟩) :
    MonitorOutcome s t d.state.acknowledged data ∧ t.StartupConsistent root log := by
  obtain ⟨u,v,path⟩ := State.reply_path ok reply
  obtain ⟨client,raw,keyed,single,monitors,_⟩ := path.keyed
  have outcome := State.receive_monitor keyed (Client.State.keyed_reply keyed reply).2.1 reply ok
  obtain ⟨stale,waiting,_⟩ := outcome.2
  obtain ⟨q,e,err,n,version,first,history,a,b,c,f,ext,target,supported,metadata,_,jobs,queue⟩ :=
    valid.1.ticket_details waiting
  change log = listeningLog root q e err n version first at history
  subst log
  have info := monitors.trans ((Client.State.monitor_metadata single reply).trans metadata)
  have progress : u.monitors.isSome ∨ u.discovering := by
    rcases listening_progress valid supported with present | early
    · exact .inl (by rw [path.snapshot]; exact present)
    obtain ⟨a,b,c,d,idle,all,first⟩ := early
    exact .inr ⟨path.discovered.trans a,path.closing.trans b,path.refresh.trans c,path.slots.trans d,
      by unfold Client.State.WatchIdle; rw [path.watch]; exact idle,
      by rw [path.answered.1]; exact all,by rw [path.answered.2.1]; exact first⟩
  have answered := path.answered.2.2
  simp only [State.response,reply] at answered
  have screen : u.client.choice.screen.root = root := by rw [path.choice,valid.1.1]
  have finished := finish_monitor (e := e) (v := version) screen
    (by rw [info]) (by rw [info]) (by rw [path.answered.1]; exact jobs) progress answered
  have done := finished.resume path.replayed
  have seqEq : t.client.seq = d.state := by rw [done.client,path.seq]
  have tickets : t.tickets = s.tickets.filter (·.1 != d.state.acknowledged) := by
    rw [done.tickets,path.answered.2.1]
  have cleared : t.tickets.filter (discoveryTicket ·.2) = [] := by
    rw [tickets]
    apply List.filter_eq_nil_iff.mpr
    intro pair hit tag
    obtain ⟨mem,other⟩ := List.mem_filter.mp hit
    have one : pair ∈ s.tickets.filter (discoveryTicket ·.2) := List.mem_filter.mpr ⟨mem,tag⟩
    rw [queue,List.mem_singleton] at one
    simp [one] at other
  have started : listeningLog root q e err n version first ≠ [] := by simp [listeningLog]
  obtain ⟨links,serials⟩ := valid.once (.inl started)
  obtain ⟨_,_,records,_,unique,bounds,tracked⟩ := valid.1
  have matched := (Sequence.State.read_ok path.decoded).1
  refine ⟨outcome,⟨by rw [done.client,screen],by rw [done.client,path.live],records,
    .listening q e err n version first ?_ ext target supported ?_ ?_,?_,?_,?_⟩,
    ⟨.inr ⟨?_,?_,.inl started⟩,fun h => False.elim (started h)⟩,done.progress.imp_left Or.inl⟩
  · rw [seqEq]
    refine ⟨a,b,by omega,c,?_⟩
    unfold Sequence.State.next
    omega
  · rw [seqEq]
    intro before
    omega
  · unfold State.subscribed
    rcases done.phase with ⟨phase,present,none_⟩ | ⟨phase,queued⟩
    · rw [phase]
      exact ⟨⟨done.client ▸ info,none_,cleared⟩,present⟩
    · rw [phase]
      exact ⟨done.client ▸ info,queued,cleared⟩
  · rw [tickets]
    exact (List.filter_sublist.map Prod.fst).nodup unique
  · rw [tickets,seqEq,matched.2.2.1]
    exact fun p hp => bounds p (List.mem_filter.mp hp).1
  · intro serial p k pending tag
    rw [seqEq] at pending
    rw [tickets]
    exact keep_lookup (tracked _ _ k (pending.before_match matched) tag) pending.1
  · rw [done.links]
    unfold State.queuedLinks
    rw [path.answered.1]
    exact links
  · unfold State.linkSerials
    rw [tickets]
    exact List.filterMap_eq_nil_iff.mpr fun x hx =>
      List.filterMap_eq_nil_iff.mp serials x (List.mem_filter.mp hx).1


private structure BeforeRefresh (s u : State lim) : Prop where
  choice : u.client.choice = s.client.choice
  live : u.client.closed = false
  seq : u.client.seq = s.client.seq
  metadata : u.client.monitors = s.client.monitors
  jobs : u.jobs = s.jobs
  tickets : u.tickets = s.tickets
  phase : u.monitorRead = s.monitorRead
  data : u.monitors = s.monitors
  early : s.discovering → u.discovering

private theorem refresh_path {s t : State lim} {r next n k events}
    (ok : s.receiveBatches r = .ok (.ready t (.monitor n k) events next)) :
    ∃ u, BeforeRefresh s u ∧ u.invalidate = .ok t := by
  obtain ⟨client,keyed⟩ := State.batch_keyed ok
  have live := (Client.State.keyed_monitor keyed).2
  obtain ⟨screen,metadata,serial,watch⟩ := Client.State.keyed_monitor_fields keyed
  simp only [State.receiveBatches,keyed,live,Bool.false_eq_true,↓reduceIte,bind,Except.bind,
    pure,Except.pure] at ok
  split at ok
  case' isFalse =>
    split at ok <;> try contradiction
    rename_i pair received
    obtain ⟨board,c⟩ := pair
    have kept := selection_connection received
  case' isTrue =>
    have kept : connection client = connection client := rfl
  all_goals
    split at ok <;> try contradiction
    rename_i u observed
    split at ok <;> try contradiction
    rename_i v done
    cases ok
    refine ⟨u,?_,done⟩
    simp only [State.observeXdnd,bind,Except.bind,pure,Except.pure] at observed
    split at observed <;> try contradiction
    rename_i pair moved
    obtain ⟨drops,c'⟩ := pair
    cases observed
    have same : connection c' = connection client := by
      simp only [XdndWire.State.receive,pure,Except.pure] at moved
      repeat' split at moved <;> try contradiction
      all_goals cases moved
      all_goals refine Eq.trans ?_ kept
      all_goals first | rfl | (split <;> rfl)
    simp only [connection,Prod.mk.injEq] at same
    obtain ⟨closed,settings,seq,choice,monitors,_⟩ := same
    refine ⟨choice.trans screen,closed.trans live,seq.trans serial,monitors.trans metadata,
      rfl,rfl,rfl,rfl,?_⟩
    intro early
    obtain ⟨a,b,c,d,idle,all,first⟩ := early
    refine ⟨a,b,c,d,?_,all,first⟩
    intro w hw
    exact watch idle w (settings.symm.trans hw)

private theorem BeforeRefresh.subscribed {s u : State lim} {root e v first}
    (before : BeforeRefresh s u) (sub : s.subscribed root e v first) :
    u.subscribed root e v first := by
  simpa only [State.subscribed,State.shape,before.phase,before.seq,before.metadata,
    before.jobs,before.data,before.tickets] using sub

private theorem refresh_subscribed {s t : State lim} {root e v first}
    (screen : s.client.choice.screen.root = root) (sub : s.subscribed root e v first)
    (ok : s.invalidate = .ok t) :
    t.client = s.client ∧ t.tickets = s.tickets ∧ t.queuedLinks = s.queuedLinks ∧
    t.subscribed root e v first ∧ t.monitors = s.monitors ∧ (s.discovering → t.discovering) := by
  cases live : s.closing
  case true =>
    rw [show s.invalidate = .ok s by simp [State.invalidate,live,pure,Except.pure]] at ok
    cases ok
    exact ⟨rfl,rfl,rfl,sub,rfl,id⟩
  have raw := sub
  unfold State.subscribed at raw
  cases phase : s.monitorRead <;> rw [phase] at raw
  case idle =>
    obtain ⟨⟨info,no,tickets⟩,_⟩ := raw
    have eq := invalidate_idle (e := e) (v := v) screen (by rw [info]) (by rw [info]) phase live ok
    subst t
    obtain ⟨jobs,links⟩ := refresh_jobs s root e v
    rw [no] at jobs
    exact ⟨rfl,rfl,links,⟨info,jobs,tickets⟩,rfl,refresh_early⟩
  all_goals
    simp only [State.invalidate,phase,ite_eq_right (Bool.eq_false_iff.mp live),pure,Except.pure] at ok
    cases ok
    first | exact ⟨rfl,rfl,rfl,sub,rfl,id⟩ | exact ⟨rfl,rfl,rfl,raw,rfl,fun h => h⟩


/-- A live notification leaves the log unchanged. This includes an
already queued refresh, supersession of a request in flight, repeated
invalidations and every branch of the closing policy. -/
theorem State.StartupConsistent.monitor_notification {s t : State lim} {root log r next n k events}
    (valid : s.StartupConsistent root log)
    (ok : s.receiveBatches r = .ok (.ready t (.monitor n k) events next)) :
    s.RefreshEffect t ∧ t.StartupConsistent root log := by
  obtain ⟨event,_,effect⟩ := State.monitor_invalidation ok
  obtain ⟨_,_,first,_,_,selected,_⟩ := event
  obtain ⟨u,before,changed⟩ := refresh_path ok
  obtain ⟨screen,_,records,stage,unique,bounds,tracked⟩ := valid.1
  refine ⟨effect,?_⟩
  cases stage
  case listening q e err index version start order ext target supported selection sub =>
    have rootEq : u.client.choice.screen.root = root := by rw [before.choice,screen]
    obtain ⟨client,tk,links,phase,data,early⟩ :=
      refresh_subscribed rootEq (before.subscribed sub) changed
    have tickets := tk.trans before.tickets
    have seq : t.client.seq = s.client.seq := by rw [client,before.seq]
    have started : listeningLog root q e err index version start ≠ [] := by simp [listeningLog]
    obtain ⟨empty,no⟩ := valid.once (.inl started)
    refine ⟨⟨by rw [client,rootEq],by rw [client,before.live],records,
      .listening q e err index version start (by rw [seq]; exact order) ext target supported
        (by rw [seq]; exact selection) phase,by rw [tickets]; exact unique,
      by rw [seq,tickets]; exact bounds,?_⟩,⟨.inr ⟨?_,?_,.inl started⟩,fun h => False.elim (started h)⟩,?_⟩
    · unfold State.tracked
      rw [seq,tickets]
      exact tracked
    · rw [links]
      unfold State.queuedLinks
      rw [before.jobs]
      exact empty
    · unfold State.linkSerials
      rw [tickets]
      exact no
    rcases valid.2.2 with settled | prior
    · left
      unfold State.ScaleSettled
      rw [data,before.data]
      exact settled
    · exact .inr (early (before.early prior))
  all_goals
    rename_i h
    first
      | (rw [h.1] at selected; contradiction)
      | (rename_i shape; rw [shape.1] at selected; contradiction)


/-- A failed monitor read cannot take any of the extension recovery
paths. The session may have live windows, so the close batches remain
visible. Neither reader installs a snapshot after this error. -/
theorem PacketReachable.monitor_failure {s : State lim}
    {r next root log} {d : Sequence.Delivery} {err : ServerError} {stale}
    (path : PacketReachable s) (valid : s.StartupConsistent root log)
    (waiting : s.monitorTicket? d.state.acknowledged = some stale)
    (read : s.client.seq.read lim r = .ok (d,next)) (failure : d.response = .error err) :
    (∃ e, s.receiveBatches r = .error e ∧ s.receivePaced r = .error e) ∨
    ∃ t events, s.receiveBatches r = .ok (.ready t (.response d) events next) ∧
      s.receivePaced r = .ok (.ready t (.response d) events next,none) ∧
      t.client.closed = true ∧ t.closing = true ∧ t.jobs = [] ∧ t.tickets = [] ∧
      t.slots = [] ∧ t.monitors = none ∧ t.monitorIdle ∧ d.entry.tag = 0 := by
  obtain ⟨_,e,_,_,_,_,_,_,_,_,_,_,_,_,metadata,out⟩ := valid.1.ticket waiting
  have matched := out.matched read
  have distinct : s.client.recoveryOpcode d.entry.opcode = false := by
    rw [matched]
    exact path.opcodes.randr (e := e) (by rw [metadata])
  cases raw : s.client.receive r with
  | error e =>
    have batch : s.receiveBatches r = .error e := by
      simp only [State.receiveBatches,Client.State.receiveKeyed,Client.State.receivePeers,
        Client.State.receiveShared,Client.State.receiveSettings,raw,bind,Except.bind]
    exact .inl ⟨e,batch,by simp only [State.receivePaced,batch,bind,Except.bind]⟩
  | ok progress =>
    obtain ⟨_,rfl⟩ := Client.State.error_of_sequence read failure raw
    obtain ⟨client,keyed,closed,paced⟩ := Client.State.monitor_fatal
      (by rw [matched]; rfl) raw failure (by rw [matched]; rfl) distinct
    right
    simp only [State.receivePaced,State.receiveBatches,keyed,closed,paced,Bool.false_eq_true,
      ↓reduceIte,bind,Except.bind,pure,Except.pure]
    exact ⟨_,_,rfl,rfl,closed,rfl,rfl,rfl,rfl,rfl,rfl,by rw [matched]; rfl⟩


/-! ## Serial separation for auxiliary writers (review/PLAN.md §8a) -/

/-- An absolute serial already allocated by this connection which does
not identify a pending RandR version or snapshot. This remains useful
after retirement, since typed response matching uses absolute serials. -/
def SerialSafe (q : Sequence.State) (n : Nat) : Prop :=
  0 < n ∧ n < q.next ∧ ∀ p, Client.Outstanding q n p → SettingsWatch.Independent p

/-- Even appending a monitor read cannot give an earlier auxiliary serial
a new meaning. -/
theorem SerialSafe.push {q t n entry} (safe : SerialSafe q n)
    (step : Sequence.Push q t entry) : SerialSafe t n := by
  obtain ⟨pos,bound,old⟩ := safe
  refine ⟨pos,by rw [step.next]; omega,?_⟩
  intro p pending
  rcases (Client.outstanding_push step).mp pending with kept | fresh
  · exact old p kept
  exact False.elim ((Nat.ne_of_lt bound) fresh.1)

/-- A reply or error may retire the position, but cannot reuse it. -/
theorem SerialSafe.matched {q t n seq entry} (safe : SerialSafe q n)
    (step : Sequence.Matched q seq entry t) : SerialSafe t n :=
  ⟨safe.1,by rw [step.2.2.1]; exact safe.2.1,
   fun p pending => safe.2.2 p (pending.before_match step)⟩

theorem SerialSafe.appends {q t n} (safe : SerialSafe q n)
    (steps : SettingsWatch.Appends q t) : SerialSafe t n := by
  induction steps with
  | refl => exact safe
  | cons push _ _ ih => exact ih (safe.push push)

/-- Each position in the entire batch, including void mask writes and
server grabs, is disjoint from monitor requests. -/
theorem SerialSafe.fresh {q t n} (steps : SettingsWatch.Appends q t)
    (lo : q.next ≤ n) (hi : n < t.next) : SerialSafe t n := by
  induction steps with
  | refl => omega
  | @cons q u t p push clean tail ih =>
    by_cases first : n = q.next
    · subst n
      apply SerialSafe.appends _ tail
      refine ⟨by unfold Sequence.State.next; omega,by rw [push.next]; omega,?_⟩
      intro entry hit
      rcases (Client.outstanding_push push).mp hit with old | ⟨_,rfl⟩
      · exact False.elim ((Nat.lt_irrefl _) old.2.1)
      exact clean
    exact ih (by rw [push.next]; omega) hi

/-- No live or stale monitor ticket names this absolute serial. -/
theorem SerialSafe.no_ticket {s : State lim} {n root log}
    (safe : SerialSafe s.client.seq n) (valid : s.MonitorConsistent root log) :
    s.monitorTicket? n = none := by
  cases ticket : s.monitorTicket? n with
  | none => rfl
  | some stale =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hit⟩ := valid.ticket ticket
    exact False.elim (safe.2.2 _ hit .monitors rfl)

/-- One clipboard or drag-and-drop submission, including a pressure
barrier. Captures both the precise position and the actual queue entry. -/
structure AuxiliaryWrite (q t : Sequence.State) (sent : Sequence.Sent) : Prop where
  serial : sent.serial = q.next
  push : Sequence.Push q t sent.entry
  clean : SettingsWatch.Independent sent.entry

theorem AuxiliaryWrite.safe {q t sent} (h : AuxiliaryWrite q t sent) :
    SerialSafe t sent.serial := by
  rw [h.serial]
  exact SerialSafe.fresh (.cons h.push h.clean (.refl _)) (Nat.le_refl _)
    (by rw [h.push.next]; omega)

private theorem auxiliary_window {c : Client.State lim} {w : Client.Write lim} {op auth}
    (issue : c.issue (.window op) auth 0 = .ok (some w)) :
    AuxiliaryWrite c.seq w.state.seq w.out.sent := by
  obtain ⟨_,ok,seq,_⟩ := c.issue_ok _ _ _ _ issue
  obtain ⟨enqueue,serial,_⟩ := Resources.issue_ok _ _ _ _ _ _ _ _ ok
  obtain ⟨push,barrier,_⟩ := Sequence.State.issue_push enqueue
  refine ⟨serial,seq.symm ▸ push,?_⟩
  cases sync : w.out.sent.entry.sync
  · intro k
    rw [Resources.issue_reply ok sync]
    exact SettingsWatch.independent_window op 0 k
  rw [barrier sync]
  simp [SettingsWatch.Independent,Sequence.barrier]

theorem SelectionWrite.auxiliary {s : State lim} (w : SelectionWrite s) :
    AuxiliaryWrite s.client.seq w.state.client.seq w.sent := by
  rcases w.submitted with ⟨_,_,_,issued,client,sent⟩ | ⟨_,issued,client,sent⟩
  · rw [client,sent]
    exact auxiliary_window issued
  obtain ⟨_,_,seq,step,_,_,_,ok,_⟩ := s.client.issueSelection_ok _ _ issued
  rw [client,seq,sent]
  refine ⟨(Sequence.State.issue_ok ok).1,(Sequence.State.issue_push ok).1,
    SettingsWatch.independent_issue ok ?_⟩
  cases step.action <;> intro k eq <;> cases eq

theorem XdndWrite.auxiliary {s : State lim} (w : XdndWrite s) :
    AuxiliaryWrite s.client.seq w.state.client.seq w.sent := by
  rcases w.submitted with ⟨_,_,_,issued,client,sent⟩ | ⟨_,issued,client,sent⟩
  · rw [client,sent]
    exact auxiliary_window issued
  obtain ⟨_,_,seq,step,_,_,_,ok,_⟩ := s.client.issueXdnd_ok _ _ issued
  rw [client,seq,sent]
  refine ⟨(Sequence.State.issue_ok ok).1,(Sequence.State.issue_push ok).1,
    SettingsWatch.independent_issue ok ?_⟩
  cases step.action <;> intro k eq <;> cases eq


/-- Claims cover both interception paths of the manager watch.
Coordinates shared with an INCR sender do not affect these serials. -/
def State.WatchSafe (s : State lim) : Prop :=
  ∀ w, s.client.settings = some w → ∀ n, w.Claims n → SerialSafe s.client.seq n

theorem State.WatchSafe.unmatched {s : State lim} {root log stale}
    (watch : s.WatchSafe) (valid : s.MonitorConsistent root log)
    {d : Sequence.Delivery} (ticket : s.monitorTicket? d.state.acknowledged = some stale) :
    s.client.settings.any (·.matchesDelivery d) = false := by
  cases eq : s.client.settings with
  | none => rfl
  | some w =>
    change w.matchesDelivery d = false
    cases hit : w.matchesDelivery d
    · rfl
    have impossible := (watch w eq _ (SettingsWatch.State.claimed_of_match hit)).no_ticket valid
    rw [ticket] at impossible
    contradiction

/-- The manager poll issues at least one packet. Both the previous and
newly claimed absolute serials remain outside the monitor protocol. -/
theorem State.pollSettings_serials {s t : State lim} {bytes}
    (ok : s.pollSettings = .ok (some (t,bytes))) :
    SettingsWatch.Appends s.client.seq t.client.seq ∧ s.client.seq.next < t.client.seq.next ∧
    (s.WatchSafe → t.WatchSafe) := by
  simp only [State.pollSettings,Client.State.pollSettings,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok
  rename_i inner
  repeat' split at inner <;> try contradiction
  all_goals cases inner
  rename_i watch present result issued
  obtain ⟨steps,lt,claims⟩ := SettingsWatch.State.poll_appends issued
  refine ⟨steps,lt,?_⟩
  intro valid w hw n claimed
  cases Option.some.inj hw
  rcases claims n claimed with old | fresh
  · exact (valid _ (by assumption) n ((SettingsWatch.State.claims_coordinate _ _ n).mp old)).appends steps
  exact SerialSafe.fresh steps fresh.1 fresh.2


theorem State.WatchSafe.of_idle {s : State lim} (idle : s.client.WatchIdle) : s.WatchSafe :=
  fun w hw n claim => False.elim ((idle w hw).no_claim n claim)

/-- Disjointness with the *previous* ticket set follows before proving
any invariant for the successor. This includes superseded tickets. -/
theorem State.MonitorConsistent.future {s : State lim} {root log n}
    (valid : s.MonitorConsistent root log) (future : s.client.seq.next ≤ n) :
    s.monitorTicket? n = none := by
  cases ticket : s.monitorTicket? n with
  | none => rfl
  | some stale =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hit⟩ := valid.ticket ticket
    exact False.elim (Nat.not_lt_of_ge future hit.2.1)


/-! ## Stored serials on the real packet paths (review/PLAN.md §8a) -/

/-- The peer machines, settings watch, and two wire-side continuations
all share the same absolute serial space. -/
def SerialInvariant (c : Client.State lim) (wire : Nat → Prop) : Prop :=
  ∀ n, c.Claims n ∨ wire n → SerialSafe c.seq n

def State.WireClaims (s : State lim) (n : Nat) : Prop :=
  s.selections.Claims n ∨ s.drops.Claims n

def State.AuxSafe (s : State lim) : Prop := SerialInvariant s.client s.WireClaims

theorem State.AuxSafe.watch {s : State lim} (valid : s.AuxSafe) : s.WatchSafe :=
  fun w hw n claim => valid n (.inl (.inr (.inr ⟨w,hw,claim⟩)))

theorem State.AuxSafe.separate {s : State lim} {root log n stale}
    (valid : s.AuxSafe) (monitor : s.MonitorConsistent root log)
    (ticket : s.monitorTicket? n = some stale) :
    ¬ (s.client.Claims n ∨ s.WireClaims n) := by
  intro hit
  have eq := (valid n hit).no_ticket monitor
  rw [ticket] at eq
  contradiction

theorem SerialInvariant.retains {c t : Client.State lim} {wire wire' : Nat → Prop}
    (valid : SerialInvariant c wire) (client : c.Retains t) (keep : ∀ n, wire' n → wire n) :
    SerialInvariant t wire' := by
  intro n hit
  rw [client.1]
  exact valid n (hit.imp (client.2 n) (keep n))

theorem SerialInvariant.keyed {c t : Client.State lim} {wire r msg next}
    (valid : SerialInvariant c wire) (ok : c.receiveKeyed r = .ok (.ready t msg next)) :
    SerialInvariant t wire := by
  obtain ⟨step,keep⟩ := Client.State.claims_keyed ok
  intro n hit
  have before := valid n (hit.imp_left (keep n))
  rcases step with same | ⟨_,_,matched⟩
  · rw [same]; exact before
  exact before.matched matched

theorem SerialInvariant.issue {c : Client.State lim} {wire op auth tag w}
    (valid : SerialInvariant c wire) (ok : c.issue op auth tag = .ok (some w)) :
    SerialInvariant w.state wire := by
  obtain ⟨_,issue,seq,_⟩ := c.issue_ok _ _ _ _ ok
  obtain ⟨enqueued,_⟩ := Resources.issue_ok _ _ _ _ _ _ _ _ issue
  intro n hit
  rw [seq]
  exact (valid n (hit.imp_left (Client.State.claims_issue ok n))).push
    (Sequence.State.issue_push enqueued).1

private theorem SerialInvariant.auxiliary {c t : Client.State lim} {wire wire' : Nat → Prop} {sent}
    (valid : SerialInvariant c wire) (write : AuxiliaryWrite c.seq t.seq sent)
    (client : ∀ n, t.Claims n → c.Claims n ∨ n = c.seq.next)
    (keep : ∀ n, wire' n → wire n ∨ n = sent.serial) : SerialInvariant t wire' := by
  intro n hit
  by_cases eq : n = sent.serial
  · rw [eq]; exact write.safe
  apply SerialSafe.push _ write.push
  apply valid
  exact hit.imp (fun h => (client n h).resolve_right (by rw [← write.serial]; exact eq))
    fun h => (keep n h).resolve_right eq

private theorem add_aux {s t : State lim} {jobs front} (ok : s.add jobs front = .ok t) :
    t.AuxSafe ↔ s.AuxSafe := by
  simp only [State.add,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> cases ok
  exact Iff.rfl

theorem connect_aux {cfg : Startup.Config} {r next : Reader} {s : State lim}
    (ok : connect lim cfg r = .ok (.ready s next)) : s.AuxSafe := by
  obtain ⟨_,_,_,_,fresh,init⟩ := connect_initial ok
  unfold start at init
  apply (add_aux init).mpr
  rintro n (peer | board | drag)
  · exact False.elim (Client.State.claims_start fresh n peer)
  · exact False.elim (SelectionWire.State.claims_empty n board)
  exact False.elim (XdndWire.State.claims_empty n drag)

theorem State.AuxSafe.pollSettings {s t : State lim} {bytes} (valid : s.AuxSafe)
    (ok : s.pollSettings = .ok (some (t,bytes))) : t.AuxSafe := by
  obtain ⟨steps,_,watch⟩ := State.pollSettings_serials ok
  have safe := watch valid.watch
  simp only [State.pollSettings,Client.State.pollSettings,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok
  rename_i inner
  repeat' split at inner <;> try contradiction
  all_goals cases inner
  rintro n ((peer | drag | ⟨w,hw,claim⟩) | wire)
  · exact (valid n (.inl (.inl (SelectionPeer.State.claims_share.mp peer)))).appends steps
  · exact (valid n (.inl (.inr (.inl drag)))).appends steps
  · exact safe w hw n claim
  exact (valid n (.inr wire)).appends steps

theorem State.AuxSafe.pollSelection {s : State lim} {w : SelectionWrite s} (valid : s.AuxSafe)
    (ok : s.pollSelection = .ok (some w)) : w.state.AuxSafe := by
  apply SerialInvariant.auxiliary valid w.auxiliary
  · rcases w.submitted with ⟨_,_,_,issued,client,_⟩ | ⟨_,issued,client,_⟩
    · rw [client]; exact fun n h => .inl (Client.State.claims_issue issued n h)
    rw [client]; exact Client.State.claims_selection issued
  simp only [State.pollSelection,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try solve | cases ok
  all_goals cases ok
  rename_i _ actual
  rintro n (hit | drag)
  · exact (SelectionWire.State.claims_poll actual hit).imp Or.inl And.left
  exact .inl (.inr drag)

theorem State.AuxSafe.pollXdnd {s : State lim} {w : XdndWrite s} (valid : s.AuxSafe)
    (ok : s.pollXdnd = .ok (some w)) : w.state.AuxSafe := by
  apply SerialInvariant.auxiliary valid w.auxiliary
  · rcases w.submitted with ⟨_,_,_,issued,client,_⟩ | ⟨_,issued,client,_⟩
    · rw [client]; exact fun n h => .inl (Client.State.claims_issue issued n h)
    rw [client]; exact Client.State.claims_xdnd issued
  simp only [State.pollXdnd,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try solve | cases ok
  all_goals cases ok
  rename_i _ actual
  rintro n (board | hit)
  · exact .inl (.inl board)
  exact (XdndWire.State.claims_poll actual hit).imp Or.inr And.left


private theorem present_aux {s t : State lim} {o ops}
    (ok : s.present o ops = .ok t) : t.AuxSafe ↔ s.AuxSafe := by
  simp only [State.present,bind,Except.bind] at ok
  repeat' split at ok <;> try contradiction
  exact add_aux ok

/-- Local callbacks can discharge the clipboard slot or submit a new
task without a serial. All other local calls preserve the three machines. -/
theorem LocalStep.aux {s t : State lim} (step : LocalStep s t) (valid : s.AuxSafe) :
    t.AuxSafe := by
  cases step with
  | size => exact valid
  | withdrawClaim serial =>
    exact SerialInvariant.retains valid (.refl _)
      (fun _ => Or.imp_left (SelectionWire.State.claims_withdraw serial))
  | openWindow ok =>
    simp only [State.openWindow,bind,Except.bind,pure,Except.pure] at ok
    repeat' split at ok <;> try contradiction
    all_goals rename_i u added _; cases ok; exact (add_aux added).mpr valid
  | update ok =>
    simp only [State.update,bind,Except.bind,pure,Except.pure] at ok
    repeat' split at ok <;> try contradiction
    all_goals rename_i u added; cases ok; exact (add_aux added).mpr valid
  | takeScale ok =>
    simp only [State.takeScale,bind,Option.bind,pure] at ok
    repeat' split at ok <;> try contradiction
    dsimp only at ok
    split at ok <;> try contradiction
    all_goals cases ok; exact valid
  | installScale =>
    simp only [State.installScale,Id.run]
    repeat' split
    all_goals exact valid
  | submitSelection ok =>
    simp only [State.submitSelection,bind,Except.bind,pure,Except.pure] at ok
    repeat' split at ok <;> try contradiction
    all_goals cases ok
    all_goals
      rename_i _ submitted
      rintro n (peer | task | drop)
      · exact valid n (.inl peer)
      · exact False.elim (SelectionWire.State.claims_submit submitted task)
      exact valid n (.inr (.inr drop))
  | takeSelection ok =>
    simp only [State.takeSelection,bind,Option.bind,pure] at ok
    repeat' split at ok <;> try contradiction
    all_goals cases ok; exact valid
  | prepare ok =>
    simp only [State.prepare,bind,Except.bind,pure,Except.pure] at ok
    split at ok
    · split at ok <;> try contradiction
      rename_i _ frame
      cases ok; exact (present_aux frame).mpr valid
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    split at ok
    · cases ok; exact valid
    split at ok <;> try contradiction
    rename_i u added
    split at ok <;> try contradiction
    rename_i _ frame
    cases ok
    exact (present_aux frame).mpr ((add_aux added).mpr valid)
  | presentShared ok =>
    simp only [State.presentShared,bind,Except.bind] at ok
    split at ok <;> try contradiction
    split at ok
    · exact (add_aux ok).mpr valid
    · exact (present_aux ok).mpr valid
  | startPacing ok =>
    unfold State.startPacing at ok
    repeat' split at ok
    all_goals first | (cases ok; exact valid) | exact (add_aux ok).mpr valid
  | requestRefresh ok =>
    unfold State.requestRefresh at ok
    repeat' split at ok
    all_goals first | (cases ok; exact valid) | exact (add_aux ok).mpr valid

private theorem reload_aux {s t : State lim} (ok : s.reload = .ok t) :
    t.AuxSafe ↔ s.AuxSafe := by
  simp only [State.reload,State.add,Translate.requests,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok; exact Iff.rfl

private theorem advance_aux {s t : State lim} {job sent}
    (valid : SerialInvariant sent.state s.WireClaims)
    (ok : s.advance job sent = .ok t) : t.AuxSafe := by
  simp only [State.advance,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals first
    | (cases ok; exact valid)
    | exact (add_aux ok).mpr valid
    | exact (reload_aux ok).mpr valid

theorem State.AuxSafe.poll {s : State lim} {w : Write lim} (valid : s.AuxSafe)
    (ok : s.poll = .ok (some w)) : w.state.AuxSafe := by
  simp only [State.poll,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try cases ok
  split at ok
  case h_2 => cases ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok
  case h_2 => cases ok
  rename_i sent issued
  have updated := SerialInvariant.issue valid issued
  cases retry : sent.retry
  · simp only [retry,Bool.false_eq_true,↓reduceIte] at ok
    split at ok <;> try contradiction
    rename_i t done
    cases ok
    apply advance_aux _ done
    exact updated
  · simp only [retry,↓reduceIte] at ok
    cases ok
    exact updated

theorem State.AuxSafe.cursor {s : State lim} {pointer : Pointer.State} {ending}
    {w : Pointer.Write lim} (valid : s.AuxSafe)
    (ok : pointer.poll s.client ending s.windowOf = .ok (some w)) :
    SerialInvariant w.client s.WireClaims := by
  unfold Pointer.State.poll at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok
  all_goals first | exact valid | exact SerialInvariant.issue valid (by assumption)

private theorem attach_aux {s : State lim} {a : Attach lim} {ext o share}
    (valid : s.AuxSafe) (ok : s.attachWith ext o share = .ok a) : a.state.AuxSafe := by
  simp only [State.attachWith,bind,Except.bind,pure,Except.pure,
    Std.Legacy.Range.forIn_eq_forIn_range'] at ok
  split at ok <;> try contradiction
  rename_i done loop
  have safe := loop_preserves (fun v : Client.State lim × ByteArray × Array (Handle × Nat) ×
      Array Shm.Block => SerialInvariant v.1 s.WireClaims) (by exact valid) loop (by
    intro item a out before step
    repeat' split at step <;> try contradiction
    all_goals cases step
    exact before.issue (by assumption))
  repeat' split at ok <;> try contradiction
  all_goals cases ok
  exact safe.issue (by assumption)

theorem State.AuxSafe.attach {s : State lim} {o} (valid : s.AuxSafe) :
    (s.attach o).state.AuxSafe := by
  unfold State.attach
  dsimp only
  split
  · rename_i a ok
    split at ok <;> try contradiction
    exact attach_aux valid ok
  · exact valid


theorem State.AuxSafe.selectionTick {s : State lim} (valid : s.AuxSafe) (now) :
    (s.selectionTick now).AuxSafe := by
  refine SerialInvariant.retains valid ?_ (fun _ => Or.imp_left (SelectionWire.State.claims_tick now))
  simp only [State.selectionTick,SelectionWire.State.tick]
  repeat' split
  all_goals first | exact .refl _ | exact s.client.retains_cancelSelection

theorem State.AuxSafe.xdndTick {s : State lim} (valid : s.AuxSafe) (now) :
    (s.xdndTick now).AuxSafe := by
  refine SerialInvariant.retains valid ?_ (fun _ => Or.imp_right (XdndWire.State.claims_tick now))
  simp only [State.xdndTick,XdndWire.State.tick]
  repeat' split
  all_goals first | exact .refl _ | exact s.client.retains_cancelXdnd

theorem State.AuxSafe.configure {s t : State lim} {owner enabled} (valid : s.AuxSafe)
    (ok : s.setXdnd owner enabled = .ok t) : t.AuxSafe := by
  simp only [State.setXdnd,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok
  rename_i slot _ a b configured
  refine SerialInvariant.retains valid ?_ (fun _ => Or.imp_right
    (XdndWire.State.claims_configure configured))
  simp only [XdndWire.State.configure,bind,Except.bind,pure,Except.pure] at configured
  repeat' split at configured <;> try contradiction
  all_goals cases configured
  all_goals first | exact .refl _ | skip
  change s.client.Retains
    (if s.client.xdnd.window? == some slot.window then s.client.cancelXdnd else s.client)
  split
  · exact s.client.retains_cancelXdnd
  exact .refl _

theorem State.AuxSafe.drive {μ : Type} {s t : State lim} {owner repair delivery}
    {targets : Route.FileTargets μ lim} (valid : s.AuxSafe)
    (ok : s.driveXdnd owner targets repair = some (t,delivery)) : t.AuxSafe := by
  simp only [State.driveXdnd,bind,Option.bind,pure] at ok
  repeat' split at ok <;> try contradiction
  dsimp only at ok
  split at ok <;> try contradiction
  all_goals cases ok
  rename_i out driven
  obtain ⟨_,_,step⟩ := out.applied
  exact SerialInvariant.retains valid (Client.State.retains_drive step)
    (fun _ => Or.imp_right (XdndWire.State.claims_drive driven))

private def State.Retains (s t : State lim) : Prop :=
  s.client.Retains t.client ∧ (∀ n, t.WireClaims n → s.WireClaims n) ∧
    s.selections.Follows t.selections

private theorem State.Retains.refl (s : State lim) : s.Retains s :=
  ⟨.refl _,fun _ => id,.refl _⟩

private theorem State.Retains.trans {s u t : State lim} (a : s.Retains u)
    (b : u.Retains t) : s.Retains t :=
  ⟨a.1.trans b.1,fun n hit => a.2.1 n (b.2.1 n hit),a.2.2.trans b.2.2⟩

private theorem retained {s t : State lim} (eq : t.channels = s.channels) : s.Retains t := by
  simp only [State.channels,Prod.mk.injEq] at eq
  unfold State.Retains State.WireClaims
  rw [eq.1,eq.2.1,eq.2.2]
  exact ⟨.refl _,fun _ => id,.refl _⟩

private theorem State.Retains.safe {s t : State lim} (kept : s.Retains t) (valid : s.AuxSafe) :
    t.AuxSafe := SerialInvariant.retains valid kept.1 kept.2.1

private theorem release_aux {s t : State lim} {slot}
    (ok : s.release slot = .ok t) : s.Retains t := by
  simp only [State.release,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i u added
  cases ok
  change s.Retains u
  apply State.Retains.trans _ (retained (add_channels added))
  refine ⟨?_, fun _ => Or.imp
    (SelectionWire.State.claims_revoke _) (XdndWire.State.claims_revoke _),
    SelectionWire.State.follows_revoke _⟩
  let c := (s.selections.revoke s.client slot.window).2
  have first : s.client.Retains c := by
    simp only [c,SelectionWire.State.revoke]
    repeat' split
    all_goals first | exact .refl _ | exact s.client.retains_cancelSelection
  change s.client.Retains
    (if c.xdnd.window? == some slot.window then c.cancelXdnd else c)
  split
  · exact first.trans c.retains_cancelXdnd
  exact first

private theorem cleanup_aux {s t : State lim}
    (ok : s.cleanup = .ok t) : s.Retains t := by
  unfold State.cleanup at ok
  split at ok
  · cases ok; exact .refl _
  split at ok
  · exact release_aux ok
  exact retained (add_channels ok)

theorem State.AuxSafe.closeWindow {s t : State lim} {o} (valid : s.AuxSafe)
    (ok : s.closeWindow o = .ok t) : t.AuxSafe := by
  simp only [State.closeWindow,bind,Except.bind] at ok
  split at ok <;> try contradiction
  exact (release_aux ok).safe valid

theorem State.AuxSafe.close {s t : State lim} (valid : s.AuxSafe)
    (ok : s.close = .ok t) : t.AuxSafe := by
  simp only [State.close,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  · cases ok; exact valid
  · rename_i u added
    apply (cleanup_aux ok).safe
    apply SerialInvariant.retains ((add_aux added).mpr valid) u.client.retains_cancelXdnd
    rintro n (hit | hit)
    · exact False.elim (SelectionWire.State.claims_disconnect _ n hit)
    exact False.elim (XdndWire.State.claims_empty n hit)


private theorem answer_aux {s t : State lim} {ticket data}
    (ok : s.answer ticket data = .ok t) : s.Retains t := by
  cases ticket
  case retire =>
    simp only [State.answer] at ok
    have cleanup := cleanup_aux ok
    exact cleanup
  case xkb => exact retained (settle_channels ok)
  case modifiers =>
    simp only [State.answer,State.install,pure,Except.pure] at ok
    repeat' split at ok <;> try contradiction
    all_goals first | (cases ok; exact ⟨.refl _,fun _ => id,.refl _⟩)
                    | (have h := retained (reload_channels ok); exact h)
  case version =>
    simp only [State.answer,bind,Except.bind] at ok
    split at ok
    · exact retained (discover_channels ok)
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i u added
    exact retained ((invalidate_channels ok).trans (add_channels added))
  case randr =>
    simp only [State.answer,bind,Except.bind] at ok
    split at ok
    · exact retained (discover_channels ok)
    split at ok <;> try contradiction
    exact retained (add_channels ok)
  case origin =>
    simp only [State.answer,pure,Except.pure] at ok
    repeat' split at ok <;> try contradiction
    all_goals first | (cases ok; exact ⟨.refl _,fun _ => id,.refl _⟩) | exact retained (locate_channels ok)
  case atoms =>
    simp only [State.answer,bind,Except.bind,pure,Except.pure] at ok
    repeat' split at ok <;> try contradiction
    all_goals try cases ok
    all_goals
      try apply State.Retains.trans _ (retained (add_channels ok))
      first
      | (rename_i earlier _ _ _ added _; apply State.Retains.trans _ (retained ((add_channels added).trans (add_channels earlier))))
      | (rename_i earlier _ _ added _; apply State.Retains.trans _ (retained ((add_channels added).trans (add_channels earlier))))
      | (rename_i added _ _; apply State.Retains.trans _ (retained (add_channels added)))
    all_goals first
        | exact .refl _
        | (refine ⟨⟨rfl,?_⟩,fun _ => id,.refl _⟩
           rintro n (peer | drag | ⟨w,hw,claim⟩)
           · exact .inl peer
           · exact .inr (.inl drag)
           cases Option.some.inj hw
           exact False.elim ((SettingsWatch.start_unissued (by assumption)).no_claim n claim))
  case finish =>
    cases ok
    refine ⟨⟨rfl,?_⟩,fun _ => id,.refl _⟩
    rintro n (peer | drag | ⟨w,hw,claim⟩)
    · exact False.elim (SelectionPeer.State.empty_no_claim _ peer)
    · exact False.elim (XdndPeer.State.empty_no_claim _ drag)
    contradiction
  all_goals
    simp only [State.answer,State.queryRandR,State.add,bind,Except.bind,pure,Except.pure] at ok
    repeat' split at ok <;> try contradiction
    all_goals cases ok
    all_goals exact ⟨.refl _,fun _ => id,.refl _⟩

private theorem response_aux {s t : State lim} {d}
    (ok : s.response d = .ok t) : s.Retains t := by
  simp only [State.response] at ok
  split at ok
  · exact retained (snapshot_channels ok)
  split at ok
  · split at ok <;> try contradiction
    have answer := answer_aux ok
    exact answer
  · cases ok; exact .refl _

private theorem board_aux {s : State lim} {board client msg}
    (ok : s.selections.receive s.client msg = .ok (board,client)) :
    s.Retains {s with selections := board,client} := by
  refine ⟨?_,fun _ => Or.imp_left (SelectionWire.State.claims_receive ok),
    SelectionWire.State.follows_receive ok⟩
  simp only [SelectionWire.State.receive,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · split at ok <;> try contradiction
    rename_i u answer
    cases ok
    exact Client.State.retains_answer answer
  · cases ok; exact .refl _

private theorem observe_aux {s t : State lim} {msg}
    (ok : s.observeXdnd msg = .ok t) : s.Retains t := by
  have receive : ∀ {a b : XdndWire.State lim} {c v : Client.State lim},
      a.receive c msg = .ok (b,v) → c.Retains v := by
    intro a b c v read
    simp only [XdndWire.State.receive,bind,Except.bind,pure,Except.pure] at read
    repeat' split at read <;> try contradiction
    all_goals cases read
    all_goals first | exact .refl _ | exact c.retains_cancelXdnd
  simp only [State.observeXdnd,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals
    rename_i pair read
    obtain ⟨b,c⟩ := pair
    cases ok
    refine ⟨Client.State.Retains.trans ?_ (receive read),
      fun _ => Or.imp_right (XdndWire.State.claims_receive read),.refl _⟩
    repeat' split
    all_goals first | exact .refl _ | exact s.client.retains_cancelXdnd


private theorem batch_aux {s t : State lim} {r next msg events}
    (ok : s.receiveBatches r = .ok (.ready t msg events next)) :
    ∃ c, s.client.receiveKeyed r = .ok (.ready c msg next) ∧
      State.Retains {s with client := c} t := by
  obtain ⟨client,keyed⟩ := State.batch_keyed ok
  refine ⟨client,keyed,?_⟩
  simp only [State.receiveBatches,keyed,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · cases ok
    refine ⟨.refl _,?_,SelectionWire.State.follows_disconnect⟩
    rintro n (hit | hit)
    · exact False.elim (SelectionWire.State.claims_disconnect _ n hit)
    exact False.elim (XdndWire.State.claims_empty n hit)
  cases msg <;> simp only at ok
  case' response =>
    split at ok
    · cases ok; exact ⟨.refl _,fun _ => id,.refl _⟩
  all_goals
    split at ok
    case' isFalse =>
      split at ok <;> try contradiction
      rename_i pair read
      obtain ⟨a,c⟩ := pair
      have kept := board_aux (s := {s with client}) read
    case' isTrue =>
      have kept := State.Retains.refl {s with client}
  all_goals
    split at ok <;> try contradiction
    rename_i u seen
    have good := kept.trans (observe_aux seen)
    repeat' split at ok <;> try contradiction
    all_goals cases ok
    all_goals first
      | exact good
      | exact good.trans (retained (invalidate_channels (by assumption)))
      | exact good.trans (retained (keyboard_channels (by assumption)))
      | exact good.trans (retained (mapping_channels (by assumption)))
      | exact good.trans (retained (ignored_channels (by assumption)))
      | exact good.trans (retained (event_channels (by assumption)))
      | (rename_i answered _ _ replayed
         have handled := response_aux answered
         exact (good.trans handled).trans (retained (resume_channels replayed)))


/-- A successful packet is safe with the returned wire state and also
with the previous continuations reused by cursor or pacing recovery. -/
theorem State.AuxSafe.batch {s t : State lim} {r next msg events} (valid : s.AuxSafe)
    (ok : s.receiveBatches r = .ok (.ready t msg events next)) :
    t.AuxSafe ∧ SerialInvariant t.client s.WireClaims := by
  obtain ⟨c,keyed,kept⟩ := batch_aux ok
  have read := SerialInvariant.keyed valid keyed
  exact ⟨kept.safe read,read.retains kept.1 fun _ => id⟩

theorem State.AuxSafe.paced {s t : State lim} {r next msg events answer} (valid : s.AuxSafe)
    (ok : s.receivePaced r = .ok (.ready t msg events next,answer)) :
    t.AuxSafe ∧ SerialInvariant t.client s.WireClaims := by
  rcases (s.receivePaced_ok _ _ _ ok).1 with read | ⟨_,_,_,_,_,_,read,_,_,_,same⟩
  · exact valid.batch read
  have safe := (valid.batch read).2
  cases same
  exact ⟨safe,safe⟩

/-- Preservation over the actual session operations. In particular no
premise restricts the order of successful submissions and callbacks. -/
theorem PacketStep.aux {s t : State lim} (step : PacketStep s t)
    (valid : s.AuxSafe) : t.AuxSafe := by
  cases step with
  | localCall call => exact call.aux valid
  | release => exact valid
  | batch read => exact (valid.batch read).1
  | paced read => exact (valid.paced read).1
  | spared read _ =>
    have safe := (valid.batch read).2
    exact safe
  | sparedPaced read _ =>
    have safe := (valid.paced read).2
    exact safe
  | write ok => exact valid.poll ok
  | settings ok => exact valid.pollSettings ok
  | selection ok => exact valid.pollSelection ok
  | xdnd ok => exact valid.pollXdnd ok
  | cursor ok => exact valid.cursor ok
  | attach _ => exact valid.attach
  | allowPacing | allowSharing => exact valid
  | selectionTick now => exact valid.selectionTick now
  | xdndTick now => exact valid.xdndTick now
  | configure ok => exact valid.configure ok
  | drive ok => exact valid.drive ok
  | closeWindow ok => exact valid.closeWindow ok
  | close ok => exact valid.close ok

/-! ## The selection command in progress (Plan.md §4.11 C-0) -/

private theorem follows_of_channels {s t : State lim} (eq : t.channels = s.channels) :
    s.selections.Follows t.selections := (retained eq).2.2

private theorem follows_of_add {s t : State lim} {jobs front} (ok : s.add jobs front = .ok t) :
    s.selections.Follows t.selections := follows_of_channels (add_channels ok)

private theorem present_follows {s t : State lim} {o ops}
    (ok : s.present o ops = .ok t) : s.selections.Follows t.selections := by
  simp only [State.present,bind,Except.bind] at ok
  repeat' split at ok <;> try contradiction
  exact follows_of_add ok

/-! Nothing but a submission puts another command in the place of the one in progress: no packet
in either direction, no window work, no clock and no loss of the connection. One theorem for each
step of the shared connection follows. -/

namespace Follows

theorem openWindow {s t : State lim} {o title options}
    (ok : s.openWindow o title options = .ok t) : s.selections.Follows t.selections := by
  simp only [State.openWindow,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals rename_i u added _; (have h := follows_of_add added); cases ok; exact h

theorem update {s t : State lim} {o title options}
    (ok : s.update o title options = .ok t) : s.selections.Follows t.selections := by
  simp only [State.update,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals rename_i u added; (have h := follows_of_add added); cases ok; exact h

theorem takeScale {s t : State lim} {o scale}
    (ok : s.takeScale = some (t,o,scale)) : s.selections.Follows t.selections := by
  simp only [State.takeScale,bind,Option.bind,pure] at ok
  repeat' split at ok <;> try contradiction
  dsimp only at ok
  split at ok <;> try contradiction
  all_goals cases ok; exact (.refl _)

theorem takeSelection {s t : State lim} {completion}
    (ok : s.takeSelection = some (completion,t)) : s.selections.Follows t.selections := by
  simp only [State.takeSelection,bind,Option.bind,pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok; exact SelectionWire.State.follows_completion

theorem prepare {s t : State lim} {o ops frame}
    (ok : s.prepare o ops = .ok (t,frame)) : s.selections.Follows t.selections := by
  simp only [State.prepare,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · split at ok <;> try contradiction
    rename_i _ frame
    cases ok; exact (present_follows frame)
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok
  · cases ok; exact (.refl _)
  split at ok <;> try contradiction
  rename_i u added
  split at ok <;> try contradiction
  rename_i _ frame
  cases ok
  exact ((follows_of_add added).trans (present_follows frame))

theorem presentShared {s t : State lim} {frame copied}
    (ok : s.presentShared frame copied = .ok t) : s.selections.Follows t.selections := by
  simp only [State.presentShared,bind,Except.bind] at ok
  split at ok <;> try contradiction
  split at ok
  · exact (follows_of_add ok)
  · have h := present_follows ok
    exact h

theorem startPacing {s t : State lim}
    (ok : s.startPacing = .ok t) : s.selections.Follows t.selections := by
  unfold State.startPacing at ok
  repeat' split at ok
  all_goals first | (cases ok; exact (.refl _)) | exact (follows_of_add ok)

theorem requestRefresh {s t : State lim} {serial}
    (ok : s.requestRefresh serial = .ok t) : s.selections.Follows t.selections := by
  unfold State.requestRefresh at ok
  repeat' split at ok
  all_goals first | (cases ok; exact (.refl _)) | exact (follows_of_add ok)

theorem batch {s t : State lim} {r msg events next}
    (read : s.receiveBatches r = .ok (.ready t msg events next)) : s.selections.Follows t.selections := by
  obtain ⟨_,_,kept⟩ := batch_aux read
  exact kept.2.2

theorem paced {s t : State lim} {r msg events next answer}
    (read : s.receivePaced r = .ok (.ready t msg events next,answer)) : s.selections.Follows t.selections := by
  rcases (s.receivePaced_ok _ _ _ read).1 with read | ⟨_,_,_,_,_,_,read,_,_,_,same⟩
  · obtain ⟨_,_,kept⟩ := batch_aux read
    exact kept.2.2
  · cases same; exact (.refl _)

private theorem advance_follows {s t : State lim} {job sent}
    (ok : s.advance job sent = .ok t) : s.selections.Follows t.selections := by
  simp only [State.advance,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals first
    | (cases ok; exact .refl _)
    | exact follows_of_add (s := {s with client := sent.state}) ok
    | (have h := follows_of_channels (reload_channels ok); exact h)
    | (have h := follows_of_add ok; exact h)

theorem write {s : State lim} {w : Write lim}
    (ok : s.poll = .ok (some w)) : s.selections.Follows w.state.selections := by
  simp only [State.poll,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try cases ok
  split at ok
  case h_2 => cases ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok
  case h_2 => cases ok
  rename_i sent issued
  cases retry : sent.retry
  · simp only [retry,Bool.false_eq_true,↓reduceIte] at ok
    split at ok <;> try contradiction
    rename_i t done
    cases ok
    have h := advance_follows done
    exact h
  · simp only [retry,↓reduceIte] at ok
    cases ok
    exact (.refl _)

theorem settings {s t : State lim} {bytes}
    (ok : s.pollSettings = .ok (some (t,bytes))) : s.selections.Follows t.selections := by
  simp only [State.pollSettings,Client.State.pollSettings,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok
  exact (.refl _)

theorem selection {s : State lim} {w : SelectionWrite s}
    (ok : s.pollSelection = .ok (some w)) : s.selections.Follows w.state.selections := by
  simp only [State.pollSelection,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try solve | cases ok
  all_goals cases ok
  rename_i _ actual
  exact (SelectionWire.State.follows_poll actual)

theorem xdnd {s : State lim} {w : XdndWrite s}
    (ok : s.pollXdnd = .ok (some w)) : s.selections.Follows w.state.selections := by
  simp only [State.pollXdnd,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try solve | cases ok
  all_goals cases ok
  exact (.refl _)

theorem configure {s t : State lim} {owner enabled}
    (ok : s.setXdnd owner enabled = .ok t) : s.selections.Follows t.selections := by
  simp only [State.setXdnd,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok
  exact (.refl _)

theorem drive {μ : Type} {s t : State lim} {owner repair delivery}
    {targets : Route.FileTargets μ lim}
    (ok : s.driveXdnd owner targets repair = some (t,delivery)) : s.selections.Follows t.selections := by
  simp only [State.driveXdnd,bind,Option.bind,pure] at ok
  repeat' split at ok <;> try contradiction
  dsimp only at ok
  split at ok <;> try contradiction
  all_goals cases ok
  exact (.refl _)

theorem closeWindow {s t : State lim} {owner}
    (ok : s.closeWindow owner = .ok t) : s.selections.Follows t.selections := by
  simp only [State.closeWindow,bind,Except.bind] at ok
  split at ok <;> try contradiction
  exact (release_aux ok).2.2

theorem close {s t : State lim}
    (ok : s.close = .ok t) : s.selections.Follows t.selections := by
  simp only [State.close,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  · cases ok; exact (.refl _)
  · have h := (cleanup_aux ok).2.2
    exact (SelectionWire.State.follows_disconnect.trans h)

theorem installScale (s : State lim) (o scale) :
    s.selections.Follows (s.installScale o scale).selections := by
  simp only [State.installScale,Id.run]
  repeat' split
  all_goals exact (.refl _)

theorem attach (s : State lim) (owner) :
    s.selections.Follows (s.attach owner).state.selections := by
  unfold State.attach
  dsimp only
  split
  · rename_i a ok
    split at ok <;> try contradiction
    simp only [State.attachWith,bind,Except.bind,pure,Except.pure] at ok
    repeat' split at ok <;> try contradiction
    all_goals cases ok
    exact (.refl _)
  · exact (.refl _)

theorem tick (s : State lim) (now) :
    s.selections.Follows ((s.selectionTick now).xdndTick now).selections :=
  SelectionWire.State.follows_tick now

end Follows

/-- A new connection has no command in progress. -/
theorem connect_free {cfg : Startup.Config} {r next : Reader} {s : State lim}
    (ok : connect lim cfg r = .ok (.ready s next)) : s.selections = {} := by
  obtain ⟨_,_,_,_,_,init⟩ := connect_initial ok
  unfold start at init
  exact congrArg (·.2.1) (add_channels init)

/-- A submission takes a free slot, and only its own command can be in progress after it. -/
theorem State.submit_occupant {s t : State lim} {owner tag ch cmd}
    (ok : s.submitSelection owner tag ch cmd = .ok t) :
    t.selections.Phased ∧
      ∀ x, t.selections.occupant? = some x → x = (owner,tag,ch,cmd.text?) := by
  simp only [State.submitSelection,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok
  all_goals
    rename_i _ submitted
    exact SelectionWire.State.occupant_submit submitted

/-- The write that sets an owner leaves the claim under its own serial. -/
theorem SelectionWrite.claim {s : State lim} {w : SelectionWrite s}
    (ok : s.pollSelection = .ok (some w)) (sets : SelectionWire.setsOwner w.sent = true)
    (phased : s.selections.Phased) :
    ∃ o tag ch p, s.selections.occupant? = some (o,tag,ch,some p) ∧
      (ch = .clipboard → w.state.selections.claim? w.sent.serial = some (o,tag,p)) := by
  simp only [State.pollSelection,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try solve | cases ok
  all_goals cases ok
  rename_i _ actual
  exact SelectionWire.State.claim_poll actual sets phased

theorem PacketReachable.aux {s : State lim} (path : PacketReachable s) : s.AuxSafe := by
  induction path with
  | setup ok => exact connect_aux ok
  | step _ step ih => exact step.aux ih

/-- A live or superseded monitor ticket is disjoint from both peer
protocols, both conversion wires, and both watch interception slots.
The ticket-to-FIFO direction comes from the separate monitor invariant. -/
theorem PacketReachable.monitor_separate {s : State lim} {root log n stale}
    (path : PacketReachable s) (valid : s.MonitorConsistent root log)
    (ticket : s.monitorTicket? n = some stale) :
    ¬ s.client.peers.Claims n ∧ ¬ s.client.xdnd.Claims n ∧
    (∀ watch, s.client.settings = some watch → ¬ watch.Claims n) ∧
    ¬ s.selections.Claims n ∧ ¬ s.drops.Claims n := by
  have apart := path.aux.separate valid ticket
  exact ⟨fun h => apart (.inl (.inl h)),fun h => apart (.inl (.inr (.inl h))),
    fun w hw h => apart (.inl (.inr (.inr ⟨w,hw,h⟩))),
    fun h => apart (.inr (.inl h)),fun h => apart (.inr (.inr h))⟩


/-! ## Interleaved input during and after discovery (review/PLAN.md §8a) -/

/-- All positions that carry a startup continuation or a monitor read. -/
def State.scaleRequest (s : State lim) (n : Nat) : Prop :=
  s.atomsPending n ∨ s.scalePending n ∨ s.discoveryPending n ∨
    ∃ stale, s.monitorTicket? n = some stale

private theorem ticket_lookup {tickets : List (Nat × Ticket)} {n k}
    (unique : (tickets.map Prod.fst).Nodup) (hit : (n,k) ∈ tickets) :
    tickets.lookup n = some k := by
  induction tickets with
  | nil => contradiction
  | cons p ps ih =>
    obtain ⟨m,t⟩ := p
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp hit with eq | mem
    · cases eq; simp
    have ne : m ≠ n := by
      intro same
      subst m
      exact fresh (List.mem_map.mpr ⟨_,mem,rfl⟩)
    simp [List.lookup_cons,beq_eq_false_iff_ne.mpr (Ne.symm ne),ih rest mem]

private theorem query_request {s : State lim} {root log q}
    (valid : s.MonitorConsistent root log) (query : s.client.monitors.query = some q) :
    s.scaleRequest q := by
  cases valid.2.2.2.1
  case asking serial _ shape _ =>
    rw [shape.1] at query
    cases query
    exact .inr (.inr (.inl (.inl (ticket_lookup valid.2.2.2.2.1
      (List.mem_filter.mp (by rw [shape.2.2]; simp)).1))))
  case listening _ _ _ _ _ _ _ _ _ _ _ phase =>
    unfold State.subscribed at phase
    cases h : s.monitorRead <;> rw [h] at phase
    all_goals first | (rw [phase.1.1] at query; contradiction) | (rw [phase.1] at query; contradiction)
  case version _ _ _ _ _ _ _ _ shape _ => rw [shape.1] at query; contradiction
  all_goals rename_i shape; rw [shape.1] at query; contradiction

private theorem randr_request {s : State lim} {root log n p k}
    (valid : s.MonitorConsistent root log) (out : Client.Outstanding s.client.seq n p)
    (typed : p.reply = some (.randr k)) : s.scaleRequest n := by
  cases k
  · exact .inr (.inr (.inl (.inr (valid.2.2.2.2.2.2 n p _ out typed))))
  exact .inr (.inr (.inr (valid.pending out typed)))

private theorem link_request {s : State lim} {root log n a}
    (valid : s.MonitorConsistent root log) (linkAt : s.linkSerials = [(n,a)]) :
    s.scaleRequest n := by
  obtain ⟨⟨m,t⟩,mem,eq⟩ := List.mem_filterMap.mp
    (show (n,a) ∈ s.linkSerials by rw [linkAt]; simp)
  have hit := ticket_lookup valid.2.2.2.2.1 mem
  cases t <;> simp [linkTicket,link] at eq
  all_goals
    obtain ⟨rfl,rfl⟩ := eq
    first | exact .inl hit | exact .inr (.inl (.inl hit)) | exact .inr (.inl (.inr hit))

/-- Effect on the queue when a matched packet does not belong to the
startup chain, negotiation, or a live or superseded monitor ticket. -/
private structure Bypasses (s : State lim) (c : Client.State lim) : Prop where
  choice : c.choice = s.client.choice
  live : c.closed = false
  metadata : c.monitors = s.client.monitors
  idle : s.client.WatchIdle → c.WatchIdle
  basis : s.client.Basis c
  number : c.seq.next = s.client.seq.next
  ack : s.client.seq.acknowledged ≤ c.seq.acknowledged
  before : ∀ {n p}, Client.Outstanding c.seq n p → Client.Outstanding s.client.seq n p
  later : ∀ {n p}, Client.Outstanding s.client.seq n p → c.seq.acknowledged < n →
    Client.Outstanding c.seq n p
  stays : ∀ {n p k}, Client.Outstanding s.client.seq n p → p.reply = some k →
    s.scaleRequest n → Client.Outstanding c.seq n p

private theorem bypass_transport {s : State lim} {c : Client.State lim} {root log r next}
    (valid : s.MonitorConsistent root log)
    (transport : s.client.Interleaved c r next) (basis : s.client.Basis c)
    (live : c.closed = false) :
    Bypasses s c ∨ ∃ d, s.client.seq.read lim r = .ok (d,next) ∧
      s.scaleRequest d.state.acknowledged := by
  obtain ⟨choice,idle,⟨same,metadata⟩ | ⟨d,read,seq,keep⟩⟩ := transport
  · left
    refine ⟨choice,live,metadata,idle,basis,?_,?_,?_,?_,?_⟩
    all_goals rw [same] <;> intros <;> first | exact Nat.le_refl _ | assumption
  by_cases hit : s.scaleRequest d.state.acknowledged
  · exact .inr ⟨d,read,hit⟩
  have matched := (Sequence.State.read_ok read).1
  have metadata := keep (fun eq => hit (query_request valid eq))
    fun _ typed => hit (randr_request valid (Client.Outstanding.of_read read) typed)
  left
  refine ⟨choice,live,metadata,idle,basis,?_,?_,?_,?_,?_⟩
  all_goals rw [seq]
  · exact matched.2.2.1
  · exact Nat.le_of_lt matched.2.1
  · exact fun out => out.before_match matched
  · exact fun out h => out.after_match matched h
  intro n p k out kind req
  exact out.still_pending matched kind fun eq => hit (eq.symm ▸ req)


private theorem Bypasses.subscribed {s t : State lim} {root log e v first}
    (pass : Bypasses s t.client) (valid : s.MonitorConsistent root log)
    (h : Stable s t) (phase : s.subscribed root e v first) : t.subscribed root e v first := by
  unfold State.subscribed at *
  rw [h.phase]
  cases read : s.monitorRead <;> rw [read] at phase
  · exact ⟨h.shape phase.1,h.data.symm ▸ phase.2⟩
  · exact h.shape phase
  all_goals exact ⟨h.shape phase.1,phase.2.1,
    pass.stays phase.2.2 rfl (randr_request valid phase.2.2 (k := .monitors) rfl)⟩

private theorem Bypasses.discovery {s t : State lim} {root log}
    (pass : Bypasses s t.client) (valid : s.MonitorConsistent root log)
    (h : Stable s t) : Discovery t root log := by
  have ack := pass.ack
  cases valid.2.2.2.1 with
  | initial b a => exact .initial (h.beforeRead b) (h.shape a)
  | queued b a => exact .queued (h.beforeRead b) (h.shape a)
  | asking q b a p =>
    exact .asking q (h.beforeRead b) (h.shape a)
      (pass.stays p rfl (query_request valid (by rw [a.1])))
  | absent q major first err order b a =>
    exact .absent q major first err ⟨order.1,Nat.le_trans order.2 ack⟩ (h.beforeRead b) (h.shape a)
  | present q e err order ext b a =>
    exact .present q e err ⟨order.1,Nat.le_trans order.2 ack⟩ ext (h.beforeRead b) (h.shape a)
  | version q e err n order ext target b a p =>
    exact .version q e err n ⟨order.1,Nat.le_trans order.2 ack⟩ ext target
      (h.beforeRead b) (h.shape a) (pass.stays p rfl (randr_request valid p (k := .version) rfl))
  | fallback q e err n v order ext target old b a =>
    exact .fallback q e err n v ⟨order.1,order.2.1,Nat.le_trans order.2.2 ack⟩ ext target old
      (h.beforeRead b) (h.shape a)
  | subscribing q e err n v order ext target supported empty queued a =>
    exact .subscribing q e err n v ⟨order.1,order.2.1,Nat.le_trans order.2.2 ack⟩ ext target supported
      (h.data.trans empty) (h.phase.trans queued) (h.shape a)
  | listening q e err n v first order ext target supported selection phase =>
    refine .listening q e err n v first ?_ ext target supported ?_ (pass.subscribed valid h phase)
    · exact ⟨order.1,order.2.1,Nat.le_trans order.2.2.1 ack,order.2.2.2.1,
        by rw [pass.number]; exact order.2.2.2.2⟩
    exact fun lt => pass.later (selection (Nat.lt_of_le_of_lt ack lt)) lt

/-- Fields unrelated handlers must preserve. Ordinary ticket removal and
additional local work are allowed when discovery projections agree. -/
private structure Unchanged (s t : State lim) extends Stable s t where
  queued : t.queuedLinks = s.queuedLinks
  links : t.linkSerials = s.linkSerials
  subset : t.tickets.Sublist s.tickets
  early : s.discovering → t.discovering

private theorem Bypasses.consistent {s t : State lim} {root log}
    (pass : Bypasses s t.client) (valid : s.StartupConsistent root log)
    (h : Unchanged s t) : t.StartupConsistent root log := by
  have unique := (h.subset.map Prod.fst).nodup valid.1.2.2.2.2.1
  refine ⟨⟨by rw [pass.choice,valid.1.1],pass.live,valid.1.2.2.1,
    pass.discovery valid.1 h.toStable,unique,?_,?_⟩,?_,?_⟩
  · intro entry mem
    rw [pass.number]
    exact valid.1.2.2.2.2.2.1 entry (h.subset.subset mem)
  · intro n p k out typed
    have hit := valid.1.2.2.2.2.2.2 n p k (pass.before out) typed
    obtain ⟨pre,post,items,_⟩ := List.lookup_eq_some_iff.mp hit
    apply ticket_lookup unique
    refine ((List.mem_filter (p := fun z : Nat × Ticket => discoveryTicket z.2)).mp ?_).1
    rw [h.tickets]
    exact List.mem_filter.mpr ⟨by simp [items],by cases k <;> rfl⟩
  · refine ⟨?_,fun empty => (pass.basis.2 (valid.2.1.2 empty)).1⟩
    unfold State.order
    rw [h.queued,h.links,h.jobs]
    rcases valid.2.1.1 with ⟨empty,off,a,front | pending⟩ | done
    · exact .inl ⟨empty,off,a,.inl ⟨by rw [pass.basis.1,h.queued]; exact front.1,
        h.links.trans front.2⟩⟩
    · obtain ⟨j,n,entry,items,out,kind,request,installed,rooted⟩ := pending
      exact .inl ⟨empty,off,a,.inr ⟨h.queued.trans j,n,entry,h.links.trans items,
        pass.stays out kind (link_request valid.1 items),kind,by rw [pass.basis.1]; exact request,
        fun eq => (pass.basis.2 (valid.2.1.2 empty)).2 _ (installed eq),rooted⟩⟩
    exact .inr done
  exact valid.2.2.imp (fun done => by
    unfold State.ScaleSettled
    rw [h.data]
    exact done) h.early

/-- A keyed read either retired one of the named startup or monitor
requests, or left all of them outstanding. This includes ignored replies,
settings-watch progress, peer refusals, and events without a reply. -/
theorem State.StartupConsistent.interleaved {s : State lim} {c : Client.State lim}
    {root log r msg next} (valid : s.StartupConsistent root log)
    (keyed : s.client.receiveKeyed r = .ok (.ready c msg next)) (live : c.closed = false) :
    ({s with client := c} : State lim).StartupConsistent root log ∨
    ∃ d, s.client.seq.read lim r = .ok (d,next) ∧ s.scaleRequest d.state.acknowledged := by
  rcases bypass_transport valid.1 (Client.State.interleaved keyed) (Client.State.keyed_basis keyed) live with pass | hit
  · left
    refine pass.consistent valid ⟨⟨pass.metadata,rfl,rfl,rfl,rfl⟩,rfl,rfl,.refl _,?_⟩
    rintro ⟨a,b,d,e,idle,f,g⟩
    exact ⟨a,b,d,e,pass.idle idle,f,g⟩
  exact .inr hit


/-! ## Dispatch of interleaved packets (review/PLAN.md §8a) -/

/-- After the client's FIFO transition, a session handler can retire
unrelated tickets, deliver events or queue work without issuing requests. -/
private structure Handled (s t : State lim) extends Unchanged s t where
  choice : t.client.choice = s.client.choice
  seq : t.client.seq = s.client.seq
  watch : s.client.WatchIdle → t.client.WatchIdle
  info : t.client.info = s.client.info
  big : t.client.big = s.client.big

private theorem Handled.refl (s : State lim) : Handled s s :=
  ⟨⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,.refl _,id⟩,rfl,rfl,id,rfl,rfl⟩

private theorem Handled.trans {s u t : State lim} (a : Handled s u) (b : Handled u t) :
    Handled s t :=
  ⟨⟨⟨b.metadata.trans a.metadata,b.jobs.trans a.jobs,b.tickets.trans a.tickets,
      b.data.trans a.data,b.phase.trans a.phase⟩,b.queued.trans a.queued,b.links.trans a.links,
      b.subset.trans a.subset,b.early ∘ a.early⟩,
    b.choice.trans a.choice,b.seq.trans a.seq,b.watch ∘ a.watch,
    b.info.trans a.info,b.big.trans a.big⟩

private theorem Handled.consistent {s t : State lim} {root log}
    (h : Handled s t) (valid : s.StartupConsistent root log) (live : t.client.closed = false) :
    t.StartupConsistent root log := by
  refine Bypasses.consistent ?_ valid h.toUnchanged
  refine ⟨h.choice,live,h.metadata,h.watch,⟨h.info,by rw [h.big]; exact fun old => ⟨old,fun _ eq => eq⟩⟩,
    ?_,?_,?_,?_,?_⟩
  all_goals rw [h.seq] <;> intros <;> first | exact Nat.le_refl _ | assumption

private theorem Handled.fixed {s t : State lim} (client : t.client = s.client)
    (data : t.monitors = s.monitors) (phase : t.monitorRead = s.monitorRead)
    (tickets : t.tickets = s.tickets) (jobs : startupQueues t = startupQueues s)
    (early : s.discovering → t.discovering) : Handled s t := by
  simp only [startupQueues,Prod.mk.injEq] at jobs
  exact ⟨⟨⟨by rw [client],jobs.1,by rw [tickets],data,phase⟩,jobs.2,
    by unfold State.linkSerials; rw [tickets],by rw [tickets]; exact .refl _,early⟩,
    by rw [client],by rw [client],by rw [client]; exact id,by rw [client],by rw [client]⟩

private theorem event_handled {s t : State lim} {msg events}
    (ok : s.event msg = .ok (t,events)) : Handled s t := by
  have same := event_view ok
  simp only [monitorView,Prod.mk.injEq] at same
  refine Handled.fixed (client_eq (event_channels ok)) same.1 same.2.1 same.2.2.1
    (event_queues ok) ?_
  intro early
  rw [no_target early.2.2.2.1] at ok
  cases ok; exact early

private theorem resume_handled {s t : State lim} {events}
    (ok : s.resume = .ok (t,events)) : Handled s t := by
  have same := resume_view ok
  simp only [monitorView,Prod.mk.injEq] at same
  refine Handled.fixed (client_eq (resume_channels ok)) same.1 same.2.1 same.2.2.1
    (resume_queues ok) ?_
  intro early
  rcases (resume_empty early.2.2.2.1 ok).2 with rfl | rfl <;> exact early

private theorem reload_handled {s t : State lim} (ok : s.reload = .ok t)
    (late : ¬ s.discovering) : Handled s t := by
  obtain ⟨client,data,phase,tickets,jobs⟩ := reload_jobs ok
  exact Handled.fixed client data phase tickets (Prod.ext jobs (reload_links ok))
    (fun h => False.elim (late h))

private theorem remap_handled {s t : State lim} {covered} (ok : s.remap covered = .ok t) :
    Handled s t := by
  unfold State.remap at ok
  split at ok
  · cases ok; exact .refl _
  rename_i ready
  have late : ¬ s.discovering := by
    intro h
    simp [State.tabled,h.1,h.2.2.1] at ready
  obtain ⟨client,data,phase,tickets,jobs⟩ := reload_jobs ok
  have links := reload_links ok
  exact Handled.fixed client data phase tickets (Prod.ext jobs links)
    (fun h => False.elim (late h))

private theorem keyboard_handled {s t : State lim} {n} (ok : s.keyboard n = .ok t) :
    Handled s t := by
  unfold State.keyboard at ok
  split at ok
  · cases ok; exact .refl _
  exact remap_handled ok

private theorem mapping_handled {s t : State lim} {n e} (ok : s.mapping n e = .ok t) :
    Handled s t := by
  unfold State.mapping at ok
  repeat' split at ok
  all_goals first | (cases ok; exact .refl _) | exact keyboard_handled ok | exact remap_handled ok

private theorem filtered_tickets (tickets : List (Nat × Ticket)) (f : Nat × Ticket → Bool)
    (keep : ∀ x ∈ tickets, f x = false → discoveryTicket x.2 = false ∧ link x.2 = none) :
    (tickets.filter f).filter (discoveryTicket ·.2) = tickets.filter (discoveryTicket ·.2) ∧
    (tickets.filter f).filterMap linkTicket = tickets.filterMap linkTicket := by
  induction tickets with
  | nil => exact ⟨rfl,rfl⟩
  | cons a rest ih =>
    obtain ⟨tag,links⟩ := ih (fun x mem => keep x (List.mem_cons_of_mem _ mem))
    cases test : f a
    · obtain ⟨off,none⟩ := keep a (by simp) test
      have absent : linkTicket a = Option.none := by simp [linkTicket,none]
      simp only [List.filter_cons,test,off,Bool.false_eq_true,↓reduceIte,tag,links,
        List.filterMap_cons,absent,and_self]
    simp only [List.filter_cons,test,↓reduceIte,List.filterMap_cons,tag,links,and_self]

private theorem handled_filter (s : State lim) (f : Nat × Ticket → Bool)
    (keep : ∀ x ∈ s.tickets, f x = false → discoveryTicket x.2 = false ∧ link x.2 = none) :
    Handled s {s with tickets := s.tickets.filter f} := by
  obtain ⟨tags,links⟩ := filtered_tickets s.tickets f keep
  refine ⟨⟨⟨rfl,rfl,tags,rfl,rfl⟩,rfl,links,List.filter_sublist,?_⟩,rfl,rfl,id,rfl,rfl⟩
  rintro ⟨a,b,c,d,e,jobs,ts⟩
  exact ⟨a,b,c,d,e,jobs,fun x mem => ts x (List.mem_filter.mp mem).1⟩


-- The recovered XKB requests are issued only after the initial scale
-- decision. A reset can therefore start a keyboard reload without adding
-- an early job to a connection still waiting for its scale.
private def dispatchView (s : State lim) :=
  (s.client.closed,s.client.choice,s.client.seq,s.client.settings,s.client.monitors,s.client.info,s.client.big,
    s.monitorRead,s.monitors,s.tickets,startupQueues s)

private theorem Handled.then_late {s u t : State lim} (prior : Handled s u)
    (late : ¬ s.discovering) (eq : dispatchView t = dispatchView u) : Handled s t := by
  simp only [dispatchView,startupQueues,Prod.mk.injEq] at eq
  obtain ⟨_,choice,seq,watch,metadata,info,big,phase,data,tickets,jobs,links⟩ := eq
  refine ⟨⟨⟨metadata.trans prior.metadata,jobs.trans prior.jobs,?_,data.trans prior.data,
    phase.trans prior.phase⟩,links.trans prior.queued,?_,?_,fun h => False.elim (late h)⟩,
    choice.trans prior.choice,seq.trans prior.seq,?_,info.trans prior.info,big.trans prior.big⟩
  · rw [tickets]; exact prior.tickets
  · unfold State.linkSerials; rw [tickets]; exact prior.links
  · rw [tickets]; exact prior.subset
  · unfold Client.State.WatchIdle; rw [watch]; exact prior.watch

private theorem allocate_dispatch {s t : State lim} (ok : s.allocate = .ok t) :
    dispatchView t = dispatchView s := by
  simp only [State.allocate] at ok
  split at ok
  · obtain ⟨client,data,phase,tickets,jobs⟩ := reload_jobs ok
    simp only [dispatchView,startupQueues,client,data,phase,tickets,jobs,reload_links ok]
  simp only [State.add,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  cases ok
  simp [dispatchView,startupQueues,State.queuedLinks,List.filterMap_append,List.filter_append,
    linkJob,After.ticket,discoveryJob]

private theorem settle_dispatch {s t : State lim} (ok : s.settle = .ok t) :
    dispatchView t = dispatchView s := by
  simp only [State.settle,bind,Except.bind] at ok
  split at ok
  · exact allocate_dispatch ok
  split at ok
  · split at ok <;> try contradiction
    rename_i u added
    rw [allocate_dispatch ok]
    simp only [State.add,bind,Except.bind,pure,Except.pure] at added
    split at added <;> try contradiction
    cases added
    simp [dispatchView,startupQueues,State.queuedLinks,List.filterMap_append,List.filter_append,
      linkJob,After.ticket,discoveryJob]
  exact allocate_dispatch ok

private theorem unmapped_handled (s : State lim) : Handled s s.unmapped := by
  have keep : ∀ x ∈ s.tickets,
      (!(match x.2 with | .symbols => decide (x.1 ≤ s.client.seq.acknowledged) | _ => false)) = false →
        discoveryTicket x.2 = false ∧ link x.2 = none := by
    rintro ⟨n,k⟩ _
    cases k <;> simp [discoveryTicket,link]
  simp only [State.unmapped]
  split
  · have step := handled_filter s _ keep
    exact ⟨⟨⟨rfl,rfl,step.tickets,rfl,rfl⟩,step.queued,step.links,step.subset,step.early⟩,
      step.choice,step.seq,step.watch,step.info,step.big⟩
  exact .refl _

private theorem unkeyed_handled {s t : State lim} (ok : s.unkeyed = .ok t) : Handled s t := by
  let lost := fun x : Nat × Ticket =>
    match x.2 with | .xkb => decide (x.1 ≤ s.client.seq.acknowledged) | _ => false
  change (if s.tabled || !s.tickets.any lost then pure s
    else State.settle {s with tickets := s.tickets.filter (!lost ·)}) = .ok t at ok
  split at ok
  · cases ok; exact .refl _
  rename_i h
  have removed : s.tickets.any lost := by
    cases f : s.tickets.any lost <;> simp [f] at h ⊢
  have late : ¬ s.discovering := by
    intro early
    obtain ⟨⟨n,k⟩,mem,refused⟩ := List.any_eq_true.mp removed
    have allowed := early.2.2.2.2.2.2 _ mem
    cases k <;> simp [lost,earlyTicket] at refused allowed
  apply Handled.then_late _ late (settle_dispatch ok)
  apply handled_filter
  rintro ⟨n,k⟩ _
  cases k <;> simp [lost,discoveryTicket,link]

private theorem ignored_handled {s t : State lim} {r}
    (ok : (s.completion r).unmapped.unkeyed = .ok t) : Handled s t := by
  have step := (unmapped_handled _).trans (unkeyed_handled ok)
  have complete : Handled s (s.completion r) := by
    unfold State.completion
    repeat' split
    all_goals exact ⟨⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,.refl _,id⟩,rfl,rfl,id,rfl,rfl⟩
  exact complete.trans step


private theorem peer_handled {s t : State lim}
    (same : connection t.client = connection s.client)
    (jobs : t.jobs = s.jobs) (tickets : t.tickets = s.tickets)
    (phase : t.monitorRead = s.monitorRead) (data : t.monitors = s.monitors)
    (discovered : t.discovered = s.discovered) (closing : t.closing = s.closing)
    (refresh : t.refresh = s.refresh) (slots : s.slots = [] → t.slots = []) :
    Handled s t := by
  simp only [connection,Prod.mk.injEq] at same
  obtain ⟨_,settings,seq,choice,metadata,big,info⟩ := same
  have idle : s.client.WatchIdle → t.client.WatchIdle := by
    unfold Client.State.WatchIdle
    rw [settings]; exact id
  refine ⟨⟨⟨metadata,by rw [jobs],by rw [tickets],data,phase⟩,
    by unfold State.queuedLinks; rw [jobs],by unfold State.linkSerials; rw [tickets],
    by rw [tickets]; exact .refl _,?_⟩,choice,seq,idle,info,big⟩
  rintro ⟨a,b,c,d,e,f,g⟩
  exact ⟨discovered.trans a,closing.trans b,refresh.trans c,slots d,idle e,
    jobs.symm ▸ f,tickets.symm ▸ g⟩

private theorem observe_handled {s t : State lim} {msg}
    (ok : s.observeXdnd msg = .ok t) : Handled s t := by
  simp only [State.observeXdnd,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals
    rename_i pair read
    obtain ⟨drops,c⟩ := pair
    cases ok
    refine peer_handled ((drop_connection read).trans ?_) rfl rfl rfl rfl rfl rfl rfl ?_
    · first | rfl | (split <;> rfl)
    intro slots
    first | exact slots | simp [slots]

private theorem board_handled {s : State lim} {selections c msg}
    (ok : s.selections.receive s.client msg = .ok (selections,c)) :
    Handled s {s with selections,client := c} :=
  peer_handled (selection_connection ok) rfl rfl rfl rfl rfl rfl rfl id

/-- Input routed away from the session response and monitor handlers.
A consumed settings reply or a recovered peer error may be ignored here
even though the FIFO advanced at the client layer. -/
def eventDispatch : Client.Message → Bool
  | .window .. | .mapping .. | .keyboard .. | .ignored => true
  | .response .. | .monitor .. => false

private theorem handle_event {s t : State lim} {c : Client.State lim} {r msg events next}
    (keyed : s.client.receiveKeyed r = .ok (.ready c msg next))
    (event : eventDispatch msg)
    (ok : s.receiveBatches r = .ok (.ready t msg events next))
    (live : t.client.closed = false) :
    c.closed = false ∧ Handled {s with client := c} t := by
  simp only [State.receiveBatches,keyed,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · rename_i closed
    cases ok
    exact False.elim (Bool.noConfusion (closed.symm.trans live))
  rename_i open_
  refine ⟨by simpa using open_,?_⟩
  cases msg <;> try contradiction
  all_goals
    simp only at ok
    split at ok
    case' isFalse =>
      split at ok <;> try contradiction
      rename_i pair read
      obtain ⟨board,client⟩ := pair
      have kept := board_handled (s := {s with client := c}) read
    case' isTrue =>
      have kept := Handled.refl {s with client := c}
  all_goals
    split at ok <;> try contradiction
    rename_i u seen
    have good := kept.trans (observe_handled seen)
    repeat' split at ok <;> try contradiction
    all_goals cases ok
    all_goals first
      | exact good
      | exact good.trans (keyboard_handled (by assumption))
      | exact good.trans (mapping_handled (by assumption))
      | exact good.trans (ignored_handled (by assumption))
      | exact good.trans (event_handled (by assumption))
      | exact good.trans ⟨⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,.refl _,id⟩,rfl,rfl,id,rfl,rfl⟩

/-- Dispatch preserves every startup and monitor obligation established
at the keyed client boundary. This covers both deferral and immediate
event handling, including keyboard refresh triggered by a refusal. -/
theorem State.event_dispatch {s t : State lim} {c : Client.State lim} {r msg events next root log}
    (keyed : s.client.receiveKeyed r = .ok (.ready c msg next))
    (event : eventDispatch msg)
    (ok : s.receiveBatches r = .ok (.ready t msg events next))
    (live : t.client.closed = false)
    (valid : ({s with client := c} : State lim).StartupConsistent root log) :
    t.StartupConsistent root log :=
  (handle_event keyed event ok live).2.consistent valid live

/-- Any exception to the unchanged history must identify a real FIFO
delivery on one of the six startup or monitor request kinds. -/
theorem State.StartupConsistent.other_event {s t : State lim} {root log r msg events next}
    (valid : s.StartupConsistent root log) (event : eventDispatch msg)
    (ok : s.receiveBatches r = .ok (.ready t msg events next)) (live : t.client.closed = false) :
    t.StartupConsistent root log ∨
    ∃ d, s.client.seq.read lim r = .ok (d,next) ∧ s.scaleRequest d.state.acknowledged := by
  obtain ⟨c,keyed⟩ := State.batch_keyed ok
  obtain ⟨started,step⟩ := handle_event keyed event ok live
  exact (valid.interleaved keyed started).imp_left fun h => step.consistent h live


/-! ## Unrelated answers (review/PLAN.md §8a) -/

private theorem append_dispatch {s t : State lim} {jobs}
    (ok : s.add jobs = .ok t)
    (neutral : ∀ j ∈ jobs, discoveryJob j = false ∧ linkJob j = none) :
    dispatchView t = dispatchView s := by
  have off : jobs.filter discoveryJob = [] := List.filter_eq_nil_iff.mpr
    fun j mem => by simp [(neutral j mem).1]
  have none : jobs.filterMap linkJob = [] := List.filterMap_eq_nil_iff.mpr
    fun j mem => (neutral j mem).2
  simp only [State.add,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  cases ok
  simp [dispatchView,startupQueues,State.queuedLinks,List.filterMap_append,List.filter_append,
    off,none]

private theorem release_dispatch {s t : State lim} {w} (ok : s.release w = .ok t) :
    dispatchView t = dispatchView s := by
  simp only [State.release,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i u added
  cases ok
  change dispatchView u = _
  refine (append_dispatch added ?_).trans ?_
  · intro j mem
    rcases List.mem_append.mp mem with left | right
    · rcases List.mem_append.mp left with detach | pace
      · unfold detaching at detach
        split at detach
        · contradiction
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp detach
        exact ⟨rfl,rfl⟩
      unfold unpace at pace
      split at pace
      · contradiction
      cases List.mem_singleton.mp pace
      exact ⟨rfl,rfl⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at right
    rcases right with rfl | rfl | rfl <;> exact ⟨rfl,rfl⟩
  · let c := (s.selections.revoke s.client w.window).2
    have first : dispatchView {s with client := c} = dispatchView s := by
      simp only [c,SelectionWire.State.revoke]
      repeat' split
      all_goals rfl
    change dispatchView {s with client :=
      (if c.xdnd.window? == some w.window then c.cancelXdnd else c)} = _
    split <;> exact first

private theorem cleanup_dispatch {s t : State lim} (ok : s.cleanup = .ok t) :
    dispatchView t = dispatchView s := by
  unfold State.cleanup at ok
  split at ok
  · cases ok; rfl
  split at ok
  · exact release_dispatch ok
  apply append_dispatch ok
  intro j mem
  rcases List.mem_append.mp mem with free | last
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp free
    exact ⟨rfl,rfl⟩
  cases List.mem_singleton.mp last
  exact ⟨rfl,rfl⟩


private theorem add_version {s t : State lim} {job}
    (ok : s.add [job] = .ok t) (early : earlyJob job)
    (skip : discoveryJob job = false) (none : linkJob job = Option.none) : Handled s t := by
  simp only [State.add,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  cases ok
  refine Handled.fixed rfl rfl rfl rfl ?_ ?_
  · simp [startupQueues,State.queuedLinks,List.filterMap_append,List.filter_append,skip,none]
  rintro ⟨a,b,c,d,e,jobs,ts⟩
  refine ⟨a,b,c,d,e,?_,ts⟩
  intro j mem
  rcases List.mem_append.mp mem with old | new
  · exact jobs j old
  rwa [List.mem_singleton.mp new]

private theorem answer_handled {s u t : State lim} {ticket data}
    (prior : Handled s u) (ok : u.answer ticket data = .ok t)
    (off : discoveryTicket ticket = false) (none : link ticket = Option.none)
    (early : s.discovering → earlyTicket ticket) : Handled s t := by
  cases ticket <;> try contradiction
  case xkb => exact prior.then_late (fun h => Bool.noConfusion (early h)) (settle_dispatch ok)
  case retire =>
    simp only [State.answer] at ok
    have same := cleanup_dispatch ok
    exact prior.then_late (fun h => Bool.noConfusion (early h)) same
  case origin =>
    apply prior.then_late (fun h => Bool.noConfusion (early h))
    simp only [State.answer,pure,Except.pure] at ok
    repeat' split at ok <;> try contradiction
    all_goals try cases ok; rfl
    have same := locate_view ok
    simp only [monitorView,Prod.mk.injEq] at same
    rw [dispatchView,client_eq (locate_channels ok),same.1,same.2.1,same.2.2.1,locate_queues ok]
    rfl
  case modifiers =>
    apply prior.then_late (fun h => Bool.noConfusion (early h))
    simp only [State.answer,State.install,pure,Except.pure] at ok
    repeat' split at ok <;> try contradiction
    all_goals try cases ok; rfl
    obtain ⟨client,data,phase,tickets,jobs⟩ := reload_jobs ok
    simp only [dispatchView,startupQueues,client,data,phase,tickets,jobs,reload_links ok]
    rfl
  case finish =>
    simp only [State.answer,pure,Except.pure] at ok
    cases ok
    exact ⟨⟨⟨prior.metadata,prior.jobs,prior.tickets,prior.data,prior.phase⟩,prior.queued,
      prior.links,prior.subset,fun h => False.elim (Bool.noConfusion (early h))⟩,
      prior.choice,prior.seq,by simp [Client.State.WatchIdle,Client.State.close],
      prior.info,prior.big⟩
  all_goals
    simp only [State.answer,pure,Except.pure] at ok
    repeat' split at ok <;> try contradiction
    all_goals first
      | exact prior.trans (add_version ok rfl rfl rfl)
      | cases ok; exact prior.trans ⟨⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,.refl _,id⟩,rfl,rfl,id,rfl,rfl⟩
      | cases ok; exact prior.then_late (fun h => Bool.noConfusion (early h)) rfl


private theorem response_handled {s t : State lim} {d : Sequence.Delivery}
    (unique : (s.tickets.map Prod.fst).Nodup)
    (skip : ¬ s.scaleRequest d.state.acknowledged)
    (ok : s.response d = .ok t) : Handled s t := by
  simp only [State.response] at ok
  split at ok
  · have absent : s.monitorTicket? d.state.acknowledged = none := by
      cases h : s.monitorTicket? d.state.acknowledged with
      | none => rfl
      | some stale => exact False.elim (skip (.inr (.inr (.inr ⟨stale,h⟩))))
    simp [State.snapshot,absent] at ok
  split at ok
  case h_2 => cases ok; exact .refl _
  rename_i ticket hit
  split at ok <;> try contradiction
  have neutral : discoveryTicket ticket = false ∧ link ticket = none := by
    cases ticket <;> try exact ⟨rfl,rfl⟩
    case monitors => contradiction
    all_goals
      apply False.elim
      apply skip
      simp [State.scaleRequest,State.atomsPending,State.scalePending,State.discoveryPending,hit]
  have prior := handled_filter s (fun x => x.1 != d.state.acknowledged) (by
    rintro ⟨n,k⟩ mem removed
    simp only [bne_eq_false_iff_eq] at removed
    subst n
    have eq := ticket_lookup unique mem
    rw [hit] at eq
    cases eq
    exact neutral)
  apply answer_handled prior ok neutral.1 neutral.2
  intro early
  obtain ⟨pre,post,items,_⟩ := List.lookup_eq_some_iff.mp hit
  exact early.2.2.2.2.2.2 (d.state.acknowledged,ticket) (by simp [items])


private theorem answer_replay {s u v t : State lim} {r next d events}
    (path : s.ReplyPath u v t r next d events)
    (unique : (s.tickets.map Prod.fst).Nodup)
    (skip : ¬ s.scaleRequest d.state.acknowledged) : Handled u t := by
  have no : ¬ u.scaleRequest d.state.acknowledged := by
    simpa only [State.scaleRequest,State.atomsPending,State.scalePending,State.discoveryPending,
      State.monitorTicket?,path.answered.2.1,path.phase] using skip
  exact (response_handled (by rw [path.answered.2.1]; exact unique) no path.answered.2.2).trans
    (resume_handled path.replayed)

/-- An unrelated answer may even finish shutdown and clear the watch.
The answer and deferred replay still preserve the client's new sequence
state, the selected screen, and every monitor field. -/
theorem State.ReplyPath.other_answer {s u v t : State lim} {r next d events root log}
    (path : s.ReplyPath u v t r next d events) (valid : s.StartupConsistent root log)
    (skip : ¬ s.scaleRequest d.state.acknowledged) :
    t.client.seq = d.state ∧ t.client.choice = s.client.choice ∧
    t.client.monitors = u.client.monitors ∧ t.monitorRead = s.monitorRead ∧
    t.monitors = s.monitors ∧ (s.client.WatchIdle → t.client.WatchIdle) := by
  have h := answer_replay path valid.1.2.2.2.2.1 skip
  refine ⟨h.seq.trans path.seq,h.choice.trans path.choice,h.metadata,h.phase.trans path.phase,
    h.data.trans path.snapshot,?_⟩
  apply Function.comp h.watch
  unfold Client.State.WatchIdle
  rw [path.watch]; exact id

/-- An ordinary reply on the live session can only change discovery
history at a startup or monitor ticket. The delivery and the intermediate
states are recovered from the actual batch result. -/
theorem State.StartupConsistent.other_answer {s t : State lim} {r next events root log}
    {d : Sequence.Delivery} {x : Reply}
    (valid : s.StartupConsistent root log)
    (ok : s.receiveBatches r = .ok (.ready t (.response d) events next))
    (reply : d.response = .reply x) (live : t.client.closed = false)
    (skip : ¬ s.scaleRequest d.state.acknowledged) : t.StartupConsistent root log := by
  obtain ⟨u,v,path⟩ := State.reply_path ok reply
  obtain ⟨c,raw,keyed,single,metadata,big⟩ := path.keyed
  obtain ⟨read,open_,settings,seq,choice,actual,decoded,monitors,cap⟩ :=
    Client.State.keyed_reply keyed reply
  rw [single] at decoded
  cases decoded
  rcases valid.interleaved keyed open_ with ready | ⟨other,same,hit⟩
  · have first : Handled {s with client := c} u := by
      refine peer_handled ?_ path.answered.1 path.answered.2.1 path.phase path.snapshot
        path.discovered path.closing path.refresh (path.slots.trans ·)
      simp only [connection,path.live,open_,path.watch,settings,path.seq,seq,path.choice,
        choice,metadata,monitors,big,cap,path.info,(Client.State.keyed_basis keyed).1]
    exact (first.trans (answer_replay path valid.1.2.2.2.2.1 skip)).consistent ready live
  rw [read] at same
  cases same
  exact False.elim (skip hit)


/-! ## Interleaved reads (review/PLAN.md §8a) -/

private theorem filter_other {s : State lim} {root log n}
    (valid : s.MonitorConsistent root log) (skip : ¬ s.scaleRequest n) :
    Handled s {s with tickets := s.tickets.filter (·.1 != n)} := by
  apply handled_filter
  · rintro ⟨i,k⟩ mem removed
    simp only [bne_eq_false_iff_eq] at removed
    subst i
    have hit := ticket_lookup valid.2.2.2.2.1 mem
    cases k <;> try exact ⟨rfl,rfl⟩
    case monitors => exact False.elim (skip (.inr (.inr (.inr (valid.pending_ticket hit)))))
    all_goals
      apply False.elim
      apply skip
      simp [State.scaleRequest,State.atomsPending,State.scalePending,State.discoveryPending,hit]

private theorem refusal_handled {s : State lim} {root log} {d : Sequence.Delivery}
    (valid : s.MonitorConsistent root log) (skip : ¬ s.scaleRequest d.state.acknowledged) :
    Handled s (s.refusal d).1 := by
  have prior := filter_other valid skip
  exact prior.trans ⟨⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,.refl _,id⟩,rfl,rfl,id,rfl,rfl⟩

/-- A live, unrelated error disables sharing. Its serial filter neither
removes a startup ticket nor changes the monitor or its outstanding read. -/
theorem State.StartupConsistent.other_refusal {s t : State lim} {root log r next events}
    {d : Sequence.Delivery} {err : ServerError}
    (valid : s.StartupConsistent root log)
    (ok : s.receiveBatches r = .ok (.ready t (.response d) events next))
    (error : d.response = .error err) (live : t.client.closed = false)
    (skip : ¬ s.scaleRequest d.state.acknowledged) :
    t.sharing = false ∧ t.StartupConsistent root log := by
  obtain ⟨c,keyed⟩ := State.batch_keyed ok
  simp only [State.receiveBatches,keyed,error,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · rename_i closed
    cases ok
    exact False.elim (Bool.noConfusion (closed.symm.trans live))
  cases ok
  rcases valid.interleaved keyed live with ready | ⟨other,same,hit⟩
  · exact ⟨rfl,(refusal_handled (d := d) ready.1 skip).consistent ready live⟩
  rw [Client.State.keyed_read keyed] at same
  cases same
  exact False.elim (skip hit)

/-- Every live batch preserves the discovery history or actually retires
a startup or monitor request. This includes watch and peer recoveries,
SHM refusals, monitor notifications, and readiness changes at keymap
installation. An event watermark alone is never a delivery witness. -/
theorem State.StartupConsistent.read_other {s t : State lim} {root log r msg next events}
    (valid : s.StartupConsistent root log)
    (ok : s.receiveBatches r = .ok (.ready t msg events next))
    (live : t.client.closed = false) :
    t.StartupConsistent root log ∨
    ∃ d, s.client.seq.read lim r = .ok (d,next) ∧ s.scaleRequest d.state.acknowledged := by
  cases msg
  case monitor => exact .inl (valid.monitor_notification ok).2
  case response d =>
    by_cases hit : s.scaleRequest d.state.acknowledged
    · obtain ⟨c,keyed⟩ := State.batch_keyed ok
      exact .inr ⟨d,Client.State.keyed_read keyed,hit⟩
    left
    cases h : d.response with
    | error _ => exact (valid.other_refusal ok h live hit).2
    | reply _ => exact valid.other_answer ok h live hit
  all_goals exact valid.other_event rfl ok live

/-- In particular a batch that opens the readiness gate, even by
installing a keymap, has a settled scale unless the read itself matched
a scale request. Readiness supplies the live-client check. -/
theorem State.StartupConsistent.read_ready {s t : State lim} {root log r msg next events}
    (valid : s.StartupConsistent root log)
    (ok : s.receiveBatches r = .ok (.ready t msg events next))
    (ready : t.ready = true) :
    (t.StartupConsistent root log ∧ t.ScaleSettled log) ∨
    ∃ d, s.client.seq.read lim r = .ok (d,next) ∧ s.scaleRequest d.state.acknowledged := by
  have live : t.client.closed = false := by
    simp only [State.ready,Bool.and_eq_true,Bool.not_eq_true'] at ready
    exact ready.2
  exact (valid.read_other ok live).imp_left fun h => ⟨h,h.settled (.inl ready)⟩


/-! ## Failure of pre-discovery links (review/PLAN.md §8a) -/

/-- Each startup continuation supplies its own error target and major
opcode. The resource property uses the root of screen zero. -/
theorem State.StartupConsistent.link_entry {s : State lim} {root log}
    {r next} {d : Sequence.Delivery}
    (valid : s.StartupConsistent root log)
    (pending : s.atomsPending d.state.acknowledged ∨ s.scalePending d.state.acknowledged)
    (read : s.client.seq.read lim r = .ok (d,next)) :
    (d.entry.reply = some .internAtom ∧ d.entry.opcode = 16 ∧ d.entry.subject = none) ∨
    (d.entry.reply = some .getProperty ∧ d.entry.opcode = 20 ∧
      ∃ screen, s.client.info.screens[0]? = some screen ∧ d.entry.subject = some screen.root) ∨
    (d.entry.reply = some .bigRequestsEnable ∧ s.client.big.opcode = some d.entry.opcode ∧
      d.entry.subject = none) := by
  obtain ⟨_,a,lookup,stage,_⟩ := startup_ticket pending
  obtain ⟨_,_,_,_,p,out,_,⟨k,request⟩,big,dpi⟩ := valid.2.1.1.claim lookup stage
  rw [out.matched read]
  cases a
  · rw [request]; exact .inl ⟨rfl,rfl,rfl⟩
  · have present := dpi rfl
    rw [request] at present ⊢
    cases screen : s.client.info.screens[0]? with
    | none => simp [Link.entry,screen] at present
    | some w => exact .inr (.inl ⟨rfl,rfl,w,rfl,by simp [Link.entry,screen]⟩)
  · specialize big rfl
    rw [request] at big ⊢
    exact .inr (.inr ⟨rfl,big,rfl⟩)

private theorem root_local {c : Client.State lim} {d : Sequence.Delivery} {screen}
    (root : c.info.screens[0]? = some screen) (subject : d.entry.subject = some screen.root) :
    c.stranger? d = none := by
  cases hit : c.stranger? d with
  | none => rfl
  | some peer =>
    obtain ⟨_,target,foreign,_⟩ := (c.stranger_iff d peer).mp hit
    rw [subject] at target
    cases target
    obtain ⟨lt,eq⟩ := getElem?_eq_some_iff.mp root
    simp only [SelectionPeer.foreign,Bool.and_eq_true,Bool.not_eq_true'] at foreign
    have excluded := foreign.2
    have present : (c.info.screens.any fun s => s.root == screen.root ||
        s.defaultColormap == screen.root ||
        s.depths.any fun a => a.visuals.any fun v => v.id == screen.root) = true :=
      Array.any_eq_true.mpr ⟨0,lt,by simp [eq]⟩
    rw [present] at excluded
    contradiction

/-- A matched startup error cannot be hidden by the watch, deferred
as a peer failure, or mistaken for a recoverable extension refusal. -/
theorem PacketReachable.link_failure {s : State lim}
    {r next root log} {d : Sequence.Delivery} {err : ServerError}
    (path : PacketReachable s) (valid : s.StartupConsistent root log)
    (pending : s.atomsPending d.state.acknowledged ∨ s.scalePending d.state.acknowledged)
    (read : s.client.seq.read lim r = .ok (d,next)) (failure : d.response = .error err) :
    (∃ e, s.receiveBatches r = .error e ∧ s.receivePaced r = .error e) ∨
    ∃ t, s.receiveBatches r = .ok (.ready t (.response d) [] next) ∧
      s.receivePaced r = .ok (.ready t (.response d) [] next,none) ∧
      t.client.closed = true ∧ t.closing = true ∧ t.jobs = [] ∧ t.tickets = [] ∧
      t.slots = [] ∧ t.monitors = none ∧ t.monitorRead = .idle := by
  obtain ⟨_,_,lookup,stage,_⟩ := startup_ticket pending
  obtain ⟨_,early,_⟩ := valid.before_link lookup stage
  have codes := path.opcodes
  have safe : s.client.stranger? d = none ∧ s.client.recoveryOpcode d.entry.opcode = false := by
    rcases valid.link_entry pending read with ⟨_,op,off⟩ | ⟨_,op,_,root,target⟩ | ⟨_,installed,off⟩
    · exact ⟨by simp [Client.State.stranger?,off,failure],codes.core (by rw [op]; decide)⟩
    · exact ⟨root_local root target,codes.core (by rw [op]; decide)⟩
    exact ⟨by simp [Client.State.stranger?,off,failure],codes.big_code installed⟩
  obtain ⟨peer,own⟩ := safe
  cases raw : s.client.receive r with
  | error e =>
    have batch : s.receiveBatches r = .error e := by
      simp only [State.receiveBatches,Client.State.receiveKeyed,Client.State.receivePeers,
        Client.State.receiveShared,Client.State.receiveSettings,raw,bind,Except.bind]
    exact .inl ⟨e,batch,by simp only [State.receivePaced,batch,bind,Except.bind]⟩
  | ok progress =>
    obtain ⟨_,rfl⟩ := Client.State.error_of_sequence read failure raw
    obtain ⟨client,keyed,closed,paced⟩ := early.2.2.2.2.1.fatal_local raw failure peer own
    right
    simp only [State.receivePaced,State.receiveBatches,keyed,closed,early.2.2.2.1,List.filter_nil,List.map_nil,
      paced,Bool.false_eq_true,↓reduceIte,bind,Except.bind,pure,Except.pure]
    exact ⟨_,rfl,rfl,closed,rfl,rfl,rfl,rfl,rfl,rfl⟩


private def linkView (s : State lim) :=
  (s.client.choice,s.client.closed,s.client.big,s.client.seq,s.client.monitors,
    s.monitorRead,s.monitors,s.tickets,s.discovered,s.closing,s.refresh)

private structure LinkEffect (s t : State lim) : Prop where
  same : linkView t = linkView s
  early : (∀ j ∈ s.jobs, earlyJob j) → ∀ j ∈ t.jobs, earlyJob j

private theorem LinkEffect.add {s u t : State lim} {jobs}
    (ok : u.add jobs = .ok t) (fresh : jobs.all earlyJob) (prior : LinkEffect s u) :
    LinkEffect s t := by
  simp only [State.add,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  cases ok
  refine ⟨prior.same,?_⟩
  intro old j mem
  rcases List.mem_append.mp mem with kept | added
  · exact prior.early old j kept
  exact List.all_eq_true.mp fresh j added

private theorem link_effect {s t : State lim} {data : ReplyData} {ticket : Ticket}
    (stage : ticket = .atoms ∨ ticket = .dpi ∨ ticket = .big)
    (ok : s.answer ticket data = .ok t) : LinkEffect s t := by
  rcases stage with rfl | rfl | rfl
  · simp only [State.answer,bind,Except.bind,pure,Except.pure] at ok
    repeat' split at ok <;> try contradiction
    all_goals try cases ok
    all_goals
      repeat' refine LinkEffect.add (by assumption) ?_ ?_
      all_goals first | rfl | exact ⟨rfl,id⟩ | split <;> rfl
  · simp only [State.answer,State.queryRandR] at ok
    split at ok <;> exact LinkEffect.add ok rfl ⟨rfl,id⟩
  · exact LinkEffect.add (s := s) (u := s) (jobs := [wait queryOp .randr]) ok rfl ⟨rfl,id⟩


/-- On an atom, DPI or BIG reply, the actual continuation either keeps
the initial phase or queues the first RandR query. It does not append a
discovery record before that request has really been issued. -/
theorem State.StartupConsistent.link_reply {s t : State lim} {root log}
    {d : Sequence.Delivery} {r next events} {x : Reply}
    (valid : s.StartupConsistent root log)
    (pending : s.atomsPending d.state.acknowledged ∨ s.scalePending d.state.acknowledged)
    (ok : s.receiveBatches r = .ok (.ready t (.response d) events next))
    (reply : d.response = .reply x) :
    events = [] ∧ t.StartupConsistent root log := by
  obtain ⟨rfl,_,_,read,_,empty,slots,idle,order,u,v,path,_,same,atom,scale⟩ :=
    valid.receive_link pending ok reply
  obtain ⟨ticket,a,lookup,stage,kind⟩ := startup_ticket pending
  obtain ⟨_,early,p,out,expect⟩ := valid.before_link lookup stage
  obtain ⟨data,answer⟩ := handled_answer (by rcases kind with rfl | rfl | rfl <;> simp)
    lookup path.answered
  have effect : LinkEffect (retired s u d) t := by
    rcases same with rfl | rfl
    · exact link_effect kind answer
    have h := link_effect kind answer
    exact ⟨h.same,h.early⟩
  have fields := effect.same
  simp only [linkView,retired,Prod.mk.injEq] at fields
  obtain ⟨choice,closed,big,seq,monitors,phase,snapshot,tickets,off,closing,refresh⟩ := fields
  have matched := (Sequence.State.read_ok read).1
  have serial := seq.trans path.seq
  have before := path.discovering early
  obtain ⟨screen,_,records,plan,unique,bounds,tracked⟩ := valid.1
  have initial : s.beforeRead ∧ s.client.monitors = {} ∧
      s.tickets.filter (discoveryTicket ·.2) = [] := by
    cases plan <;> rename_i initial shape <;> exact ⟨initial,shape.1,shape.2.2⟩
  obtain ⟨c,raw,keyed,single,metadata,caps⟩ := path.keyed
  obtain ⟨_,_,_,_,_,actual,decoded,clientInfo,cap⟩ := Client.State.keyed_reply keyed reply
  rw [single] at decoded
  cases decoded
  have codes : t.client.monitors = {} := by
    rw [monitors,metadata,← clientInfo,← initial.2.1]
    rcases (Client.State.interleaved keyed).2.2 with same | ⟨d',eq,_,keep⟩
    · exact same.2
    rw [read] at eq
    cases eq
    apply keep
    · rw [initial.2.1]; intro h; cases h
    intro k tag
    rw [out.matched read,expect] at tag
    cases a <;> cases tag
  have blank : t.beforeRead :=
    ⟨phase.trans (path.phase.trans initial.1.1),snapshot.trans (path.snapshot.trans initial.1.2)⟩
  have tags : t.tickets.filter (discoveryTicket ·.2) = [] := by
    rw [tickets]
    exact List.filter_eq_nil_iff.mpr fun pair h =>
      List.filter_eq_nil_iff.mp initial.2.2 pair (List.mem_filter.mp h).1
  refine ⟨empty,⟨by rw [choice,path.choice,screen],closed.trans path.live,records,?_,?_,?_,?_⟩,
    ⟨order,?_⟩,.inr ?_⟩
  · rcases pending with hit | hit
    · exact .initial blank ⟨codes,(atom hit).1,tags⟩
    rcases (scale hit).2 with ⟨_,_,_,_,jobs⟩ | ⟨_,jobs⟩
    · exact .initial blank ⟨codes,jobs,tags⟩
    exact .queued blank ⟨codes,jobs,tags⟩
  · rw [tickets]
    exact (List.filter_sublist.map Prod.fst).nodup unique
  · rw [tickets,serial,matched.2.2.1]
    exact fun pair mem => bounds pair (List.mem_filter.mp mem).1
  · intro n entry k active typed
    rw [serial] at active
    rw [tickets]
    exact keep_lookup (tracked n entry k (active.before_match matched) typed) active.1
  · intro _
    rw [big,caps,← cap]
    exact ((Client.State.keyed_basis keyed).2 (valid.2.1.2 rfl)).1
  refine ⟨off.trans before.1,closing.trans before.2.1,refresh.trans before.2.2.1,slots,idle,
    effect.early before.2.2.2.2.2.1,?_⟩
  rw [tickets]
  exact before.2.2.2.2.2.2


/-! ## Complete batch and paced reads (review/PLAN.md §8a) -/

/-- A live read can extend the discovery log only by the actual answer
to an outstanding discovery request. No record is appended on a monitor
snapshot, invalidation, startup continuation or recovered error. -/
def State.ReadHistory (s t : State lim) (root : UInt32) (log : List Client.DiscoveryRecord)
    (r : Reader) (msg : Client.Message) (next : Reader) : Prop :=
  t.StartupConsistent root log ∨
  ∃ d : Sequence.Delivery, ∃ op : Sequence.Operation, ∃ x : Reply,
    s.discoveryPending d.state.acknowledged ∧ s.client.seq.read lim r = .ok (d,next) ∧
    msg = .response d ∧ d.response = .reply x ∧ d.entry = op.pending 0 ∧
    t.StartupConsistent root (log ++ [.answered d.state.acknowledged op x.data])

private theorem monitor_data {lim : Limits} {r next : Reader} {x : Reply}
    (ok : Reply.read lim (.randr .monitors) r = .ok (x,next)) :
    ∃ seq data, x = ⟨seq,.randr (.monitors data)⟩ := by
  cases frame : Packet.read lim r with
  | error e => simp [Reply.read,frame] at ok
  | ok pair =>
    obtain ⟨p,t⟩ := pair
    by_cases kind : p.kind = .reply
    · obtain ⟨_,data,_,_,bodyOk,_,rfl,_⟩ := (Reply.read_randr_iff frame kind .monitors x next).mp ok
      have fields := (RandR.replyBody_fields bodyOk).1
      cases data
      · exact False.elim fields
      exact ⟨_,_,rfl⟩
    · simp [Reply.read,frame,kind] at ok

private theorem monitor_delivered {s t : State lim} {root log r msg next events}
    {d : Sequence.Delivery} {stale} {x : Reply}
    (valid : s.StartupConsistent root log)
    (ok : s.receiveBatches r = .ok (.ready t msg events next))
    (read : s.client.seq.read lim r = .ok (d,next))
    (hit : s.monitorTicket? d.state.acknowledged = some stale) (reply : d.response = .reply x) :
    t.StartupConsistent root log := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,out⟩ := valid.1.ticket hit
  have typed : d.entry.reply = some (.randr .monitors) := by rw [out.matched read]; rfl
  have decoded := (Sequence.State.read_ok read).2
  simp only [Sequence.Delivery.Valid,reply,typed] at decoded
  obtain ⟨k,kind,parsed⟩ := decoded
  cases kind
  obtain ⟨_,_,rfl⟩ := monitor_data parsed
  obtain ⟨c,keyed⟩ := State.batch_keyed ok
  cases single : s.client.receive r with
  | error =>
    simp only [Client.State.receiveKeyed,Client.State.receivePeers,Client.State.receiveShared,
      Client.State.receiveSettings,single,bind,Except.bind] at keyed
    contradiction
  | ok progress =>
    obtain ⟨_,rfl⟩ := Client.State.reply_of_sequence read reply single
    obtain ⟨_,same,_⟩ := Client.State.keyed_randr single typed reply
    rw [keyed] at same
    cases same
    exact (valid.monitor_reply ok reply).2

theorem PacketReachable.batch_consistent {s t : State lim} {root log r msg next events}
    (path : PacketReachable s) (valid : s.StartupConsistent root log)
    (ok : s.receiveBatches r = .ok (.ready t msg events next))
    (live : t.client.closed = false) : s.ReadHistory t root log r msg next := by
  rcases valid.read_other ok live with same | ⟨d,read,hit⟩
  · exact .inl same
  have cases_ : (s.atomsPending d.state.acknowledged ∨ s.scalePending d.state.acknowledged) ∨
      s.discoveryPending d.state.acknowledged ∨ ∃ stale, s.monitorTicket? d.state.acknowledged = some stale :=
    or_assoc.mpr hit
  cases response : d.response with
  | error err =>
    rcases cases_ with link | discovery | ⟨_,monitor⟩
    · rcases path.link_failure valid link read response with ⟨_,bad,_⟩ | ⟨_,batch,_,closed,_⟩
      · rw [ok] at bad; contradiction
      rw [ok] at batch; cases batch; exact False.elim (Bool.noConfusion (closed.symm.trans live))
    · rcases path.discovery_failure valid discovery read response with ⟨_,bad,_⟩ | ⟨_,batch,_,closed,_⟩
      · rw [ok] at bad; contradiction
      rw [ok] at batch; cases batch; exact False.elim (Bool.noConfusion (closed.symm.trans live))
    rcases path.monitor_failure valid monitor read response with ⟨_,bad,_⟩ | ⟨_,_,batch,_,closed,_⟩
    · rw [ok] at bad; contradiction
    rw [ok] at batch; cases batch; exact False.elim (Bool.noConfusion (closed.symm.trans live))
  | reply x =>
    rcases cases_ with link | discovery | ⟨_,monitor⟩
    · rcases valid.route_link link read response with ⟨_,bad,_⟩ | ⟨_,_,_,batch,_⟩
      · rw [ok] at bad; contradiction
      rw [ok] at batch; cases batch
      exact .inl (valid.link_reply link ok response).2
    · rcases valid.route_discovery discovery read response with ⟨_,bad,_⟩ | ⟨_,op,batch,_,entry,after⟩
      · rw [ok] at bad; contradiction
      rw [ok] at batch; cases batch
      exact .inr ⟨d,op,x,discovery,read,rfl,response,entry,after⟩
    exact .inl (monitor_delivered valid ok read monitor response)


/-- A scale request cannot have the tag of a cursor operation or the
opcode of a recoverable extension, even while a snapshot is stale. -/
theorem PacketReachable.scale_identity {s : State lim} {root log r next} {d : Sequence.Delivery}
    (path : PacketReachable s) (valid : s.StartupConsistent root log)
    (read : s.client.seq.read lim r = .ok (d,next)) (hit : s.scaleRequest d.state.acknowledged) :
    d.entry.tag = 0 ∧ s.client.recoveryOpcode d.entry.opcode = false := by
  rcases or_assoc.mpr hit with link | discovery | ⟨_,monitor⟩
  · constructor
    · obtain ⟨_,a,lookup,stage,_⟩ := startup_ticket link
      obtain ⟨_,_,_,_,_,out,_,⟨_,request⟩,_⟩ := valid.2.1.1.claim lookup stage
      rw [out.matched read,request]
      cases a <;> rfl
    rcases valid.link_entry link read with ⟨_,code,_⟩ | ⟨_,code,_⟩ | ⟨_,code,_⟩
    · exact path.opcodes.core (by rw [code]; decide)
    · exact path.opcodes.core (by rw [code]; decide)
    exact path.opcodes.big_code code
  · refine ⟨valid.discovery_tag discovery read,?_⟩
    rcases (valid.discovery_request discovery read).2.2 with code | ⟨_,installed,code⟩
    · exact path.opcodes.core (by rw [code]; decide)
    rw [code]
    exact path.opcodes.randr installed
  obtain ⟨_,e,_,_,_,_,_,_,_,_,_,_,_,_,metadata,out⟩ := valid.1.ticket monitor
  rw [out.matched read]
  exact ⟨rfl,path.opcodes.randr (e := e) (by rw [metadata])⟩

private theorem spared_error {s t : State lim} {root log r next events err} {d : Sequence.Delivery}
    (valid : s.StartupConsistent root log)
    (batch : s.receiveBatches r = .ok (.ready t (.response d) events next))
    (bad : d.response = .error err) (skip : ¬ s.scaleRequest d.state.acknowledged) :
    (s.spared t.client).StartupConsistent root log := by
  obtain ⟨c,keyed⟩ := State.batch_keyed batch
  have same : t.client = c := by
    simp only [State.receiveBatches,keyed,bad,bind,Except.bind,pure,Except.pure] at batch
    split at batch <;> cases batch <;> rfl
  rw [same]
  let live := {c with closed := false}
  have transport : s.client.Interleaved live r next := Client.State.interleaved (t := c) keyed
  have basis : s.client.Basis live := Client.State.keyed_basis (t := c) keyed
  rcases bypass_transport valid.1 transport basis rfl with pass | ⟨_,read,hit⟩
  · refine pass.consistent valid ⟨⟨pass.metadata,rfl,rfl,rfl,rfl⟩,rfl,rfl,.refl _,?_⟩
    rintro ⟨a,b,d,e,idle,f,g⟩
    exact ⟨a,b,d,e,pass.idle idle,f,g⟩
  rw [Client.State.keyed_read keyed] at read
  cases read
  exact False.elim (skip hit)

private theorem cursor_error {s t : State lim} {root log r msg next events}
    (path : PacketReachable s) (valid : s.StartupConsistent root log)
    (batch : s.receiveBatches r = .ok (.ready t msg events next))
    (own : (Pointer.refusal? msg).isSome) :
    (s.spared t.client).StartupConsistent root log := by
  cases msg <;> try contradiction
  rename_i d
  cases bad : d.response with
  | reply => simp [Pointer.refusal?,bad] at own
  | error err =>
    apply spared_error valid batch bad
    intro hit
    obtain ⟨_,keyed⟩ := State.batch_keyed batch
    have zero := (path.scale_identity valid (Client.State.keyed_read keyed) hit).1
    simp [Pointer.refusal?,bad,zero,Pointer.Subject.ofTag_zero] at own

/-- Includes the Present refusal path which reopens the connection,
retains the prior session and removes precisely the refused serial. -/
theorem PacketReachable.paced_consistent {s t : State lim} {root log r msg next events answer}
    (path : PacketReachable s) (valid : s.StartupConsistent root log)
    (ok : s.receivePaced r = .ok (.ready t msg events next,answer))
    (live : t.client.closed = false) : s.ReadHistory t root log r msg next := by
  rcases (s.receivePaced_ok _ _ _ ok).1 with batch | ⟨u,d,_,ext,_,_,batch,bad,installed,code,same⟩
  · exact path.batch_consistent valid batch live
  cases same
  have skip : ¬ s.scaleRequest d.state.acknowledged := by
    intro hit
    obtain ⟨_,keyed⟩ := State.batch_keyed batch
    have off := (path.scale_identity valid (Client.State.keyed_read keyed) hit).2
    simp [Client.State.recoveryOpcode,installed,code] at off
  have reopened := spared_error valid batch bad skip
  have h := filter_other (n := d.state.acknowledged) reopened.1 skip
  left
  apply Handled.consistent _ reopened live
  exact h.trans ⟨⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,.refl _,id⟩,rfl,rfl,id,rfl,rfl⟩

/-- Cursor recovery retains the actual client FIFO after the packet,
including when called through the pacing wrapper. -/
theorem PacketReachable.spared_consistent {s t : State lim} {root log r msg next events}
    (path : PacketReachable s) (valid : s.StartupConsistent root log)
    (ok : s.receiveBatches r = .ok (.ready t msg events next) ∨
      ∃ answer, s.receivePaced r = .ok (.ready t msg events next,answer))
    (own : (Pointer.refusal? msg).isSome) : (s.spared t.client).StartupConsistent root log := by
  rcases ok with batch | ⟨_,paced⟩
  · exact cursor_error path valid batch own
  rcases (s.receivePaced_ok _ _ _ paced).1 with batch | ⟨_,_,_,_,_,_,batch,_,_,_,same⟩
  · exact cursor_error path valid batch own
  cases same
  have h := cursor_error path valid batch own
  exact h


/-! ## Independent writers on the shared FIFO (review/PLAN.md §8a) -/

/-- A single independent push leaves the handshake untouched. It must
neither submit a RandR request nor alter the installed monitor metadata. -/
private theorem State.StartupConsistent.independent {s : State lim} {c : Client.State lim}
    {root log p} (valid : s.StartupConsistent root log)
    (push : Sequence.Push s.client.seq c.seq p) (clean : SettingsWatch.Independent p)
    (screen : c.choice.screen.root = s.client.choice.screen.root) (live : c.closed = false)
    (metadata : c.monitors = s.client.monitors) (info : c.info = s.client.info)
    (code : c.big.opcode = s.client.big.opcode) (stable : s.client.big.Stable → c.big.Stable)
    (idle : s.discovering → c.WatchIdle) :
    ({s with client := c} : State lim).StartupConsistent root log := by
  let t := {s with client := c}
  have keep : Stable s t := ⟨metadata,rfl,rfl,rfl,rfl⟩
  have phase := valid.1.2.2.2.1.keep keep push
  have monitor : t.MonitorConsistent root log := by
    simpa only [List.append_nil] using extend_consistency (t := t) (a := none) (delta := [])
      valid.1 screen live push rfl (fun k bad => False.elim (clean k bad))
      (by simp) (by simpa using phase)
  refine ⟨monitor,⟨order_barrier (t := t) valid.2.1.1 push rfl rfl info code,
    stable ∘ valid.2.1.2⟩,valid.2.2.imp (fun h => h) ?_⟩
  intro early
  exact ⟨early.1,early.2.1,early.2.2.1,early.2.2.2.1,idle early,early.2.2.2.2.2⟩

private theorem State.StartupConsistent.issue_other {s : State lim} {root log op auth tag}
    {w : Client.Write lim} (valid : s.StartupConsistent root log)
    (ok : s.client.issue op auth tag = .ok (some w)) (other : Client.monitorOp op = false) :
    ({s with client := w.state} : State lim).StartupConsistent root log := by
  have write := Client.State.monitor_write_tagged ok
  obtain ⟨metadata,clean⟩ := write.unchanged (.inr other)
  obtain ⟨info,code,stable,_⟩ := Client.State.issue_basis ok
  have same : w.state.settings = s.client.settings := by
    simp only [Client.State.issue,bind,Except.bind,pure,Except.pure] at ok
    repeat' split at ok <;> try contradiction
    all_goals cases ok
    rfl
  refine valid.independent write.push clean write.root write.live metadata info code stable ?_
  intro early
  unfold Client.State.WatchIdle
  rw [same]
  exact early.2.2.2.2.1

private theorem State.StartupConsistent.appends {s : State lim} {root log q}
    (valid : s.StartupConsistent root log) (batch : SettingsWatch.Appends s.client.seq q) :
    ({s with client.seq := q} : State lim).StartupConsistent root log := by
  generalize eq : s.client.seq = start at batch
  induction batch generalizing s with
  | refl => rw [← eq]; exact valid
  | @cons start u t p push clean rest ih =>
    subst start
    have step := valid.independent (c := {s.client with seq := u}) push clean rfl valid.1.2.1
      rfl rfl rfl id (fun early => early.2.2.2.2.1)
    exact ih (s := {s with client.seq := u}) step rfl

/-- Selection and drag traffic can update wire continuations as well as
the client. This final step transports the unchanged session fields. -/
private theorem writer_done {s t : State lim} {root log}
    (valid : s.StartupConsistent root log) (same : connection t.client = connection s.client)
    (jobs : t.jobs = s.jobs) (tickets : t.tickets = s.tickets)
    (data : t.monitors = s.monitors) (phase : t.monitorRead = s.monitorRead)
    (off : t.discovered = s.discovered) (closing : t.closing = s.closing)
    (refresh : t.refresh = s.refresh) (slots : s.slots = [] → t.slots = []) :
    t.StartupConsistent root log := by
  have step := peer_handled same jobs tickets phase data off closing refresh slots
  simp only [connection,Prod.mk.injEq] at same
  exact step.consistent valid (same.1.trans valid.1.2.1)

/-- Selection writes, including pressure barriers, never create
a discovery record or displace an outstanding monitor request. -/
theorem State.StartupConsistent.pollSelection {s : State lim} {w : SelectionWrite s}
    {root log} (valid : s.StartupConsistent root log)
    (ok : s.pollSelection = .ok (some w)) : w.state.StartupConsistent root log := by
  have after : ({s with client := w.state.client} : State lim).StartupConsistent root log := by
    have steps := valid.appends (.cons w.auxiliary.push w.auxiliary.clean (.refl _))
    rcases w.submitted with ⟨_,_,_,issued,client,_⟩ | ⟨_,issued,client,_⟩
    · rw [client]; exact valid.issue_other issued rfl
    rw [client] at steps ⊢
    simp only [Client.State.issueSelection,bind,Except.bind,pure,Except.pure] at issued
    repeat' split at issued <;> try contradiction
    all_goals cases issued
    all_goals exact writer_done steps rfl rfl rfl rfl rfl rfl rfl rfl id
  simp only [State.pollSelection,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok
  exact writer_done after rfl rfl rfl rfl rfl rfl rfl rfl id

/-- Drag-and-drop writes, including pressure barriers, never create
a discovery record or displace an outstanding monitor request. -/
theorem State.StartupConsistent.pollXdnd {s : State lim} {w : XdndWrite s}
    {root log} (valid : s.StartupConsistent root log)
    (ok : s.pollXdnd = .ok (some w)) : w.state.StartupConsistent root log := by
  have after : ({s with client := w.state.client} : State lim).StartupConsistent root log := by
    have steps := valid.appends (.cons w.auxiliary.push w.auxiliary.clean (.refl _))
    rcases w.submitted with ⟨_,_,_,issued,client,_⟩ | ⟨_,issued,client,_⟩
    · rw [client]; exact valid.issue_other issued rfl
    rw [client] at steps ⊢
    simp only [Client.State.issueXdnd,bind,Except.bind,pure,Except.pure] at issued
    repeat' split at issued <;> try contradiction
    all_goals cases issued
    all_goals exact writer_done steps rfl rfl rfl rfl rfl rfl rfl rfl id
  simp only [State.pollXdnd,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok
  exact writer_done after rfl rfl rfl rfl rfl rfl rfl rfl id


/-- A batch of manager-watch packets has at least one real request. Its
first push can install the new settings state because the connection was
already ready. Track every remaining serial with the same discovery log. -/
private theorem settings_batch {s : State lim} {root log q}
    (valid : s.StartupConsistent root log) (ready : s.ready)
    (steps : SettingsWatch.Appends s.client.seq q) (lt : s.client.seq.next < q.next)
    (next : Option (SettingsWatch.State lim)) (peers : SelectionPeer.State lim) :
    ({s with client := {s.client with seq := q,settings := next,peers}} : State lim).StartupConsistent
      root log := by
  generalize eq : s.client.seq = start at steps lt
  cases steps with
  | refl => exact False.elim ((Nat.lt_irrefl _) lt)
  | @cons start u _ p push clean tail =>
    subst start
    let c := {s.client with seq := u,settings := next,peers}
    have first := valid.independent (c := c) push clean rfl valid.1.2.1 rfl rfl rfl id
      (by intro early; simp [State.ready,early.1] at ready)
    have h := first.appends tail
    exact h

theorem State.StartupConsistent.pollSettings {s t : State lim} {bytes root log}
    (valid : s.StartupConsistent root log)
    (ok : s.pollSettings = .ok (some (t,bytes))) : t.StartupConsistent root log := by
  obtain ⟨steps,lt,_⟩ := State.pollSettings_serials ok
  simp only [State.pollSettings,Client.State.pollSettings,bind,Except.bind,pure,Except.pure] at ok
  have active : s.ready := by
    cases h : s.ready <;> simp [State.settingsWritable,h] at ok ⊢
  repeat' split at ok <;> try contradiction
  all_goals cases ok
  rename_i inner
  repeat' split at inner <;> try contradiction
  all_goals cases inner
  exact settings_batch valid active steps lt _ _

theorem State.StartupConsistent.cursor {s : State lim} {root log} {pointer : Pointer.State}
    {ending w} (valid : s.StartupConsistent root log)
    (ok : pointer.poll s.client ending s.windowOf = .ok (some w)) :
    ({s with client := w.client} : State lim).StartupConsistent root log := by
  unfold Pointer.State.poll at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok
  all_goals first | exact valid | skip
  all_goals apply valid.issue_other (by assumption)
  all_goals exact (show ∀ x : Pointer.Request, Client.monitorOp x.operation = false from
    by intro x; cases x <;> rfl) _


private theorem attach_history {s : State lim} {a : Attach lim} {ext o share root log}
    (valid : s.StartupConsistent root log) (ok : s.attachWith ext o share = .ok a) :
    a.state.StartupConsistent root log := by
  simp only [State.attachWith,bind,Except.bind,pure,Except.pure,
    Std.Legacy.Range.forIn_eq_forIn_range'] at ok
  split at ok <;> try contradiction
  rename_i done loop
  have safe := loop_preserves (fun v : Client.State lim × ByteArray × Array (Handle × Nat) ×
      Array Shm.Block => ({s with client := v.1} : State lim).StartupConsistent root log)
      (by exact valid) loop (by
    intro item a out before step
    repeat' split at step <;> try contradiction
    all_goals cases step
    rename_i w issued _ _ _
    have after := before.issue_other (op := .shm ext (.attachFd 0)) (auth := []) (tag := 0)
      (w := w) issued rfl
    exact after)
  repeat' split at ok <;> try contradiction
  all_goals cases ok
  rename_i w issued _ _ _
  have fenced := safe.issue_other (op := .window .getInputFocus) (auth := []) (tag := 0)
    (w := w) issued rfl
  exact writer_done fenced rfl rfl rfl rfl rfl rfl rfl rfl id

/-- An attach batch includes every segment and the final focus fence.
A failed batch discards its partial queue and returns to normal uploads. -/
theorem State.StartupConsistent.attach {s : State lim} {root log}
    (valid : s.StartupConsistent root log) (o : Owner) :
    (s.attach o).state.StartupConsistent root log := by
  unfold State.attach
  dsimp only
  split
  · rename_i a ok
    split at ok <;> try contradiction
    exact attach_history valid ok
  exact writer_done valid rfl rfl rfl rfl rfl rfl rfl rfl id

private theorem frame_quiet {target pending ops requests}
    (ok : Session.frameRequests lim target pending ops = .ok requests) :
    ∀ req ∈ requests, req ≠ RandR.query := by
  simp only [Session.frameRequests,bind,Except.bind,pure,Except.pure,← Array.forIn_toList] at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok
  · simp
  rename_i result loop
  have quiet := loop_preserves (fun xs : List GraphicsRequest => ∀ req ∈ xs, req ≠ RandR.query)
    (by simp) loop (by
      intro op acc out before step
      repeat' split at step <;> try contradiction
      all_goals cases step
      rename_i inner result
      exact loop_preserves (fun xs : List GraphicsRequest => ∀ req ∈ xs, req ≠ RandR.query)
        before result (by
          intro chunk prev out prior step
          cases step
          exact List.forall_mem_cons.mpr ⟨by simp [Present.Chunk.request,RandR.query],prior⟩))
  simpa using quiet


private theorem append_handled {s t : State lim} {jobs} (ok : s.add jobs = .ok t)
    (neutral : ∀ j ∈ jobs, discoveryJob j = false ∧ linkJob j = none ∧ earlyJob j) :
    Handled s t := by
  have view := append_dispatch ok (fun j mem => ⟨(neutral j mem).1,(neutral j mem).2.1⟩)
  simp only [dispatchView,Prod.mk.injEq] at view
  simp only [State.add,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  cases ok
  refine Handled.fixed rfl rfl rfl rfl view.2.2.2.2.2.2.2.2.2.2 ?_
  rintro ⟨a,b,c,d,e,old,ts⟩
  refine ⟨a,b,c,d,e,?_,ts⟩
  intro j mem
  rcases List.mem_append.mp mem with prior | fresh
  · exact old j prior
  exact (neutral j fresh).2.2

private theorem present_handled {s t : State lim} {o ops}
    (ok : s.present o ops = .ok t) : Handled s t := by
  simp only [State.present,bind,Except.bind] at ok
  repeat' split at ok <;> try contradiction
  rename_i requests frame
  apply append_handled ok
  intro j mem
  obtain ⟨req,hit,rfl⟩ := List.mem_map.mp mem
  exact ⟨by simp [discoveryJob,frame_quiet frame req hit],rfl,rfl⟩

private theorem prepare_handled {s t : State lim} {o ops frame}
    (ok : s.prepare o ops = .ok (t,frame)) : Handled s t := by
  simp only [State.prepare,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · split at ok <;> try contradiction
    rename_i _ sent
    cases ok; exact present_handled sent
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok
  · cases ok; exact peer_handled rfl rfl rfl rfl rfl rfl rfl rfl id
  split at ok <;> try contradiction
  rename_i u added
  split at ok <;> try contradiction
  rename_i _ sent
  cases ok
  refine Handled.trans ?_ (present_handled sent)
  refine Handled.trans ?_ (append_handled added ?_)
  · exact peer_handled rfl rfl rfl rfl rfl rfl rfl rfl id
  intro j mem
  unfold detaching at mem
  split at mem
  · contradiction
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
  exact ⟨rfl,rfl,rfl⟩

private theorem shared_handled {s t : State lim} {frame copied}
    (ok : s.presentShared frame copied = .ok t) : Handled s t := by
  simp only [State.presentShared,bind,Except.bind] at ok
  split at ok <;> try contradiction
  rename_i slot active
  split at ok
  · have late : ¬ s.discovering := by
      intro early
      simp [State.active,State.lookup,State.ready,early.1,bind,Except.bind] at active
      split at active <;> contradiction
    apply (Handled.refl s).then_late late (append_dispatch ok ?_)
    intro j mem
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
    exact ⟨rfl,rfl⟩
  refine Handled.trans ?_ (present_handled ok)
  exact peer_handled rfl rfl rfl rfl rfl rfl rfl rfl id

private theorem open_handled {s t : State lim} {o title options}
    (ok : s.openWindow o title options = .ok t) : Handled s t := by
  simp only [State.openWindow,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i ready
  have late : ¬ s.discovering := by
    intro early
    simp [State.canOpen,State.ready,early.1] at ready
  repeat' split at ok <;> try contradiction
  all_goals
    rename_i u added _
    cases ok
    have same := append_dispatch added (by
      intro j mem
      cases List.mem_singleton.mp mem
      exact ⟨rfl,rfl⟩)
    exact (Handled.refl s).then_late late same

private theorem update_handled {s t : State lim} {o title options}
    (ok : s.update o title options = .ok t) : Handled s t := by
  simp only [State.update,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals
    rename_i u added
    cases ok
    refine Handled.trans (append_handled added ?_) ?_
    · intro j mem
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
      exact ⟨rfl,rfl,rfl⟩
    exact peer_handled rfl rfl rfl rfl rfl rfl rfl rfl (fun h => by simp [State.replace,h])


private theorem pacing_handled {s t : State lim} (ok : s.startPacing = .ok t) : Handled s t := by
  unfold State.startPacing at ok
  split at ok
  case h_2 => cases ok; exact .refl _
  rename_i slot selected
  have late : ¬ s.discovering := by
    intro early
    simp [State.pacable?,State.canOpen,State.ready,early.1,guard] at selected
    contradiction
  split at ok
  case h_2 => cases ok; exact .refl _
  apply (Handled.refl s).then_late late (append_dispatch ok ?_)
  intro j mem
  cases List.mem_singleton.mp mem
  exact ⟨rfl,rfl⟩

private theorem LocalStep.handled {s t : State lim} (step : LocalStep s t) : Handled s t := by
  cases step with
  | size | withdrawClaim => exact peer_handled rfl rfl rfl rfl rfl rfl rfl rfl id
  | openWindow ok => exact open_handled ok
  | update ok => exact update_handled ok
  | prepare ok => exact prepare_handled ok
  | presentShared ok => exact shared_handled ok
  | startPacing ok => exact pacing_handled ok
  | requestRefresh ok =>
    unfold State.requestRefresh at ok
    repeat' split at ok
    all_goals try cases ok; exact .refl _
    apply append_handled ok
    intro j mem
    cases List.mem_singleton.mp mem
    exact ⟨rfl,rfl,rfl⟩
  | takeScale ok =>
    simp only [State.takeScale,bind,Option.bind,pure] at ok
    repeat' split at ok <;> try contradiction
    dsimp only at ok
    split at ok <;> try contradiction
    all_goals cases ok
    exact peer_handled rfl rfl rfl rfl rfl rfl rfl rfl (fun h => by simp [State.replace,h])
  | installScale =>
    simp only [State.installScale,Id.run,pure]
    repeat' split
    all_goals first
      | exact .refl _
      | exact peer_handled rfl rfl rfl rfl rfl rfl rfl rfl (fun h => by simp [State.replace,h])
  | submitSelection ok =>
    simp only [State.submitSelection,bind,Except.bind,pure,Except.pure] at ok
    repeat' split at ok <;> try contradiction
    all_goals cases ok; exact peer_handled rfl rfl rfl rfl rfl rfl rfl rfl id
  | takeSelection ok =>
    simp only [State.takeSelection,bind,Option.bind,pure] at ok
    repeat' split at ok <;> try contradiction
    all_goals cases ok; exact peer_handled rfl rfl rfl rfl rfl rfl rfl rfl id

/-- Window updates, presentation, pacing, clipboard and scale callbacks
can add ordinary work. They preserve the monitor queue and the original
startup log, including during discovery when no windows exist. -/
theorem LocalStep.consistent {s t : State lim} {root log} (step : LocalStep s t)
    (valid : s.StartupConsistent root log) : t.StartupConsistent root log :=
  step.handled.consistent valid (by rw [step.client]; exact valid.1.2.1)


private theorem configure_handled {s t : State lim} {owner enabled}
    (ok : s.setXdnd owner enabled = .ok t) : Handled s t ∧ t.client.closed = s.client.closed := by
  simp only [State.setXdnd,XdndWire.State.configure,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok
  all_goals first | exact ⟨.refl _,rfl⟩ | skip
  rename_i w _ _ _ configured
  repeat' split at configured <;> try contradiction
  all_goals cases configured
  all_goals first | exact ⟨peer_handled rfl rfl rfl rfl rfl rfl rfl rfl id,rfl⟩ | skip
  have eq : connection (if s.client.xdnd.window? == some w.window then s.client.cancelXdnd
      else s.client) = connection s.client := by split <;> rfl
  exact ⟨peer_handled eq rfl rfl rfl rfl rfl rfl rfl id,congrArg Prod.fst eq⟩

private theorem drive_handled {μ : Type} {s t : State lim} {owner repair delivery}
    {targets : Route.FileTargets μ lim}
    (ok : s.driveXdnd owner targets repair = some (t,delivery)) :
    Handled s t ∧ t.client.closed = s.client.closed := by
  simp only [State.driveXdnd,bind,Option.bind,pure] at ok
  repeat' split at ok <;> try contradiction
  dsimp only at ok
  split at ok <;> try contradiction
  all_goals cases ok
  rename_i out _
  obtain ⟨_,_,step⟩ := out.applied
  have eq : connection out.client = connection s.client := by
    simp only [Client.State.driveXdnd,bind,Option.bind,pure] at step
    repeat' split at step <;> try contradiction
    all_goals simp only [Option.some.injEq,Prod.mk.injEq] at step; rw [← step.1]; rfl
  exact ⟨peer_handled eq rfl rfl rfl rfl rfl rfl rfl id,congrArg Prod.fst eq⟩

private theorem closeWindow_handled {s t : State lim} {owner}
    (ok : s.closeWindow owner = .ok t) : Handled s t ∧ t.client.closed = s.client.closed := by
  simp only [State.closeWindow,bind,Except.bind] at ok
  split at ok <;> try contradiction
  rename_i w active
  have late : ¬ s.discovering := by
    intro early
    simp [State.active,State.lookup,State.ready,early.1,bind,Except.bind] at active
    split at active <;> contradiction
  exact ⟨(Handled.refl s).then_late late (release_dispatch ok),
    congrArg Prod.fst (release_dispatch ok)⟩

private theorem close_handled {s t : State lim}
    (ok : s.close = .ok t) : Handled s t ∧ t.client.closed = s.client.closed := by
  simp only [State.close,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  · cases ok; exact ⟨.refl _,rfl⟩
  rename_i u added
  have late : ¬ s.discovering := by
    intro early
    simp [State.ready,early.1] at *
  have jobs := append_dispatch added (by
    intro j mem
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
    exact ⟨rfl,rfl⟩)
  have eq := (cleanup_dispatch ok).trans jobs
  exact ⟨(Handled.refl s).then_late late eq,congrArg Prod.fst eq⟩


private theorem State.ReadHistory.extend {s t : State lim} {root log r msg next}
    (good : s.ReadHistory t root log r msg next) :
    ∃ delta, t.StartupConsistent root (log ++ delta) := by
  rcases good with same | ⟨_,_,_,_,_,_,_,_,after⟩
  · exact ⟨[],by simpa using same⟩
  exact ⟨_,after⟩

/-- Each live transition extends the previous discovery log. Only the
ordinary writer and the matched response reader can add records. -/
theorem PacketStep.consistent {s t : State lim} {root log} (step : PacketStep s t)
    (path : PacketReachable s) (valid : s.StartupConsistent root log)
    (live : t.client.closed = false) : ∃ delta, t.StartupConsistent root (log ++ delta) := by
  have same {u : State lim} (good : u.StartupConsistent root log) :
      ∃ delta, u.StartupConsistent root (log ++ delta) := ⟨[],by simpa using good⟩
  cases step with
  | localCall call => exact same (call.consistent valid)
  | release => exact same (writer_done valid rfl rfl rfl rfl rfl rfl rfl rfl id)
  | batch read => exact (path.batch_consistent valid read live).extend
  | paced read => exact (path.paced_consistent valid read live).extend
  | spared read own => exact same (path.spared_consistent valid (.inl read) own)
  | sparedPaced read own => exact same (path.spared_consistent valid (.inr ⟨_,read⟩) own)
  | write ok => exact ⟨_,valid.poll ok⟩
  | settings ok => exact same (valid.pollSettings ok)
  | selection ok => exact same (valid.pollSelection ok)
  | xdnd ok => exact same (valid.pollXdnd ok)
  | cursor ok => exact same (valid.cursor ok)
  | attach o => exact same (valid.attach o)
  | allowPacing | allowSharing =>
    exact same (writer_done valid rfl rfl rfl rfl rfl rfl rfl rfl id)
  | selectionTick _ =>
    simp only [State.selectionTick,SelectionWire.State.tick]
    repeat' split
    all_goals exact same (writer_done valid rfl rfl rfl rfl rfl rfl rfl rfl id)
  | xdndTick _ =>
    simp only [State.xdndTick,XdndWire.State.tick]
    repeat' split
    all_goals exact same (writer_done valid rfl rfl rfl rfl rfl rfl rfl rfl id)
  | configure ok => exact same ((configure_handled ok).1.consistent valid live)
  | drive ok => exact same ((drive_handled ok).1.consistent valid live)
  | closeWindow ok => exact same ((closeWindow_handled ok).1.consistent valid live)
  | close ok => exact same ((close_handled ok).1.consistent valid live)

private theorem batch_source {s t : State lim} {r msg events next}
    (ok : s.receiveBatches r = .ok (.ready t msg events next)) : s.client.closed = false := by
  obtain ⟨_,keyed⟩ := State.batch_keyed ok
  cases single : s.client.receive r with
  | error =>
    simp only [Client.State.receiveKeyed,Client.State.receivePeers,Client.State.receiveShared,
      Client.State.receiveSettings,single,bind,Except.bind] at keyed
    contradiction
  | ok progress => exact (s.client.receive_ok _ _ single).1

private theorem paced_source {s t : State lim} {r msg events next answer}
    (ok : s.receivePaced r = .ok (.ready t msg events next,answer)) : s.client.closed = false := by
  rcases (s.receivePaced_ok _ _ _ ok).1 with batch | ⟨_,_,_,_,_,_,batch,_⟩ <;>
    exact batch_source batch


private theorem attach_source {s : State lim} {a : Attach lim} {ext o share}
    (ok : s.attachWith ext o share = .ok a) : s.client.closed = false := by
  simp only [State.attachWith,bind,Except.bind,pure,Except.pure,
    Std.Legacy.Range.forIn_eq_forIn_range'] at ok
  split at ok <;> try contradiction
  rename_i done loop
  have safe := loop_preserves (fun v : Client.State lim × ByteArray × Array (Handle × Nat) ×
      Array Shm.Block => v.1.closed = false → s.client.closed = false) id loop (by
    intro item a out before step
    repeat' split at step <;> try contradiction
    all_goals cases step
    rename_i w issued _ _ _
    exact fun _ => before (a.1.issue_ok _ _ _ _ issued).1)
  repeat' split at ok <;> try contradiction
  all_goals cases ok
  rename_i w issued _ _ _
  exact safe (done.1.issue_ok _ _ _ _ issued).1

/-- No writer, callback or receive path can reopen a closed connection. -/
theorem PacketStep.live_source {s t : State lim} (step : PacketStep s t)
    (live : t.client.closed = false) : s.client.closed = false := by
  cases step with
  | localCall call => rw [call.client] at live; exact live
  | release => exact live
  | batch read | spared read _ => exact batch_source read
  | paced read | sparedPaced read _ => exact paced_source read
  | write ok =>
    obtain ⟨_,_,_,_,_,issued,_⟩ := State.poll_pressure ok
    exact (s.client.issue_ok _ _ _ _ issued).1
  | settings ok =>
    cases closed : s.client.closed
    · rfl
    simp [State.pollSettings,State.settingsWritable,State.ready,closed,pure,Except.pure] at ok
  | selection ok =>
    cases closed : s.client.closed
    · rfl
    simp [State.pollSelection,State.selectionWritable,State.ready,closed,pure,Except.pure] at ok
  | xdnd ok =>
    cases closed : s.client.closed
    · rfl
    simp [State.pollXdnd,State.xdndWritable,State.ready,closed,pure,Except.pure] at ok
  | cursor ok =>
    unfold Pointer.State.poll at ok
    repeat' split at ok <;> try contradiction
    all_goals cases ok
    all_goals first | exact live | exact (s.client.issue_ok _ _ _ _ (by assumption)).1
  | attach o =>
    unfold State.attach at live
    dsimp only at live
    split at live
    · rename_i a ok
      split at ok <;> try contradiction
      exact attach_source ok
    exact live
  | allowPacing | allowSharing => exact live
  | selectionTick now =>
    have eq : (s.selectionTick now).client.closed = s.client.closed := by
      simp only [State.selectionTick,SelectionWire.State.tick]
      repeat' split
      all_goals rfl
    exact eq.symm.trans live
  | xdndTick _ =>
    simp only [State.xdndTick,XdndWire.State.tick] at live
    repeat' split at live
    all_goals exact live
  | configure ok => exact (configure_handled ok).2.symm.trans live
  | drive ok => exact (drive_handled ok).2.symm.trans live
  | closeWindow ok => exact (closeWindow_handled ok).2.symm.trans live
  | close ok => exact (close_handled ok).2.symm.trans live

/-- For every live prefix from setup, the real discovery and monitor
queues agree with a realized startup log. Closed clients are terminal
for this property, even if their local callbacks keep running. -/
theorem PacketReachable.consistent {s : State lim} (path : PacketReachable s)
    (live : s.client.closed = false) :
    ∃ log, s.StartupConsistent s.client.choice.screen.root log := by
  induction path with
  | setup ok => exact ⟨_,connect_order ok⟩
  | step before advance ih =>
    obtain ⟨_,good⟩ := ih (advance.live_source live)
    obtain ⟨_,next⟩ := advance.consistent before good live
    rw [next.1.1]
    exact ⟨_,next⟩


/-- A session the running driver may continue to use. -/
def State.LivePacket (s : State lim) : Prop := PacketReachable s ∧ s.client.closed = false

namespace State.LivePacket

variable {s t : State lim} (h : s.LivePacket)

include h

theorem localCall (ok : LocalStep s t) : t.LivePacket :=
  ⟨.step h.1 (.localCall ok),ok.client ▸ h.2⟩

theorem release : State.LivePacket {s with released := []} := ⟨.step h.1 .release,h.2⟩

theorem close {o} (ok : s.closeWindow o = .ok t) : t.LivePacket :=
  ⟨.step h.1 (.closeWindow ok),(closeWindow_handled ok).2.trans h.2⟩

theorem finish (ok : s.close = .ok t) : t.LivePacket :=
  ⟨.step h.1 (.close ok),(close_handled ok).2.trans h.2⟩

theorem configure {o on} (ok : s.setXdnd o on = .ok t) : t.LivePacket :=
  ⟨.step h.1 (.configure ok),(configure_handled ok).2.trans h.2⟩

theorem drive {μ : Type} {owner repair delivery} {targets : Route.FileTargets μ lim}
    (ok : s.driveXdnd owner targets repair = some (t,delivery)) : t.LivePacket :=
  ⟨.step h.1 (.drive ok),(drive_handled ok).2.trans h.2⟩

theorem tick (now) : ((s.selectionTick now).xdndTick now).LivePacket := by
  refine ⟨.step (.step h.1 (.selectionTick now)) (.xdndTick now),?_⟩
  have prior : (s.selectionTick now).client.closed = false := by
    simp only [State.selectionTick,SelectionWire.State.tick]
    repeat' split
    all_goals exact h.2
  simp only [State.xdndTick,XdndWire.State.tick]
  repeat' split
  all_goals exact prior

theorem poll {w} (ok : s.poll = .ok (some w)) : w.state.LivePacket := by
  obtain ⟨_,valid⟩ := h.1.consistent h.2
  exact ⟨.step h.1 (.write ok),(valid.poll ok).1.2.1⟩

theorem selection {w} (ok : s.pollSelection = .ok (some w)) : w.state.LivePacket := by
  obtain ⟨_,valid⟩ := h.1.consistent h.2
  exact ⟨.step h.1 (.selection ok),(valid.pollSelection ok).1.2.1⟩

theorem xdnd {w} (ok : s.pollXdnd = .ok (some w)) : w.state.LivePacket := by
  obtain ⟨_,valid⟩ := h.1.consistent h.2
  exact ⟨.step h.1 (.xdnd ok),(valid.pollXdnd ok).1.2.1⟩

theorem settings {bytes} (ok : s.pollSettings = .ok (some (t,bytes))) : t.LivePacket := by
  obtain ⟨_,valid⟩ := h.1.consistent h.2
  exact ⟨.step h.1 (.settings ok),(valid.pollSettings ok).1.2.1⟩

theorem cursor {pointer : Pointer.State} {ending w}
    (ok : pointer.poll s.client ending s.windowOf = .ok (some w)) :
    State.LivePacket {s with client := w.client} := by
  obtain ⟨_,valid⟩ := h.1.consistent h.2
  exact ⟨.step h.1 (.cursor ok),(valid.cursor ok).1.2.1⟩

theorem attach (o) : (s.attach o).state.LivePacket := by
  obtain ⟨_,valid⟩ := h.1.consistent h.2
  exact ⟨.step h.1 (.attach o),(valid.attach o).1.2.1⟩

end State.LivePacket

/-! ## Only the clipboard asks for a selection (review/PLAN.md §3c) -/

/-- An ordinary write is one whole request, and it is not SetSelectionOwner. -/
theorem State.poll_plain {s : State lim} {w : Write lim} (ok : s.poll = .ok (some w)) :
    Sequence.Plain w.bytes := by
  simp only [State.poll,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; done)
    | (cases ok
       exact Client.State.issue_plain (by assumption) (by simp_all))

/-- A batch of the settings watch asks for no selection. -/
theorem State.pollSettings_unclaiming {s t : State lim} {bytes : ByteArray}
    (ok : s.pollSettings = .ok (some (t,bytes))) : Sequence.Unclaiming bytes := by
  simp only [State.pollSettings,Client.State.pollSettings,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try solve | cases ok
  split at ok <;> try solve | cases ok
  rename_i found
  split at ok <;> try solve | cases ok
  cases ok
  split at found <;> try solve | cases found
  split at found <;> try solve | cases found
  split at found <;> try solve | cases found
  rename_i batch
  split at found <;> cases found
  exact SettingsWatch.State.poll_unclaiming batch

/-- A drag request asks for no selection. -/
theorem State.pollXdnd_plain {s : State lim} {w : XdndWrite s} (ok : s.pollXdnd = .ok (some w)) :
    Sequence.Plain w.sent.bytes := by
  simp only [State.pollXdnd,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; done)
    | (cases ok; exact XdndWire.State.poll_plain (by assumption))

/-- A step of the clipboard is one whole request. It is SetSelectionOwner only if it is classified
so, and then the loop marks it. -/
theorem SelectionWrite.plain {s : State lim} (w : SelectionWrite s) (other : SelectionWire.setsOwner w.sent = false) :
    Sequence.Plain w.sent.bytes := by
  have other : w.sent.entry.opcode ≠ 22 := fun same => by
    simp [SelectionWire.setsOwner,same,Wire.WindowRequest.opcode] at other
  rcases w.submitted with ⟨_,_,a,issued,_,sent⟩ | ⟨a,issued,_,sent⟩
  · rw [sent] at other ⊢
    exact Sequence.State.issue_other
      (Resources.issue_ok _ _ _ _ _ _ _ _ (Client.State.issue_ok _ _ _ _ _ issued).2.1).1 other
  · rw [sent] at other ⊢
    obtain ⟨_,_,_,_,_,_,_,call,_⟩ := Client.State.issueSelection_ok _ _ _ issued
    exact Sequence.State.issue_other call other

/-- The segments of a window are handed over without a request for a selection. -/
theorem State.attach_unclaiming (s : State lim) (o : Owner) : Sequence.Unclaiming (s.attach o).bytes := by
  have made {ext share a} (ok : s.attachWith ext o share = .ok a) : Sequence.Unclaiming a.bytes := by
    simp only [attachWith,bind,Except.bind,pure,Except.pure,Std.Legacy.Range.forIn_eq_forIn_range'] at ok
    split at ok <;> try contradiction
    rename_i last loop
    have front : Sequence.Unclaiming last.2.1 := loop_preserves
      (fun v : Client.State lim × ByteArray × Array (Handle × Nat) × Array Shm.Block =>
        Sequence.Unclaiming v.2.1) .none loop (by
      intro item a out before step
      repeat' split at step <;> try contradiction
      all_goals cases step
      exact before.more (Client.State.issue_plain (by assumption) rfl))
    repeat' split at ok <;> try contradiction
    all_goals
      cases ok
      exact front.more (Client.State.issue_plain (by assumption) rfl)
  unfold attach
  dsimp only
  split
  · rename_i result
    split at result
    · exact made result
    · contradiction
  · exact .none

/-! ## The settings watch on a whole connection (Plan.md §4.10 B-1, B-3, review/PLAN.md §8a)

Every state of the watch that a session can hold is a state from its start, by the steps of
`SettingsWatch.Step`. So what is proved there about the published preferences holds on the connection. -/

/-- The watch of this connection, if there is one, has come from its start by the steps of a watch. -/
def Watched (c : Client.State lim) : Prop := ∀ w, c.settings = some w → SettingsWatch.Reach w

namespace Watched
variable {c d : Client.State lim}

private theorem same (h : Watched c) (eq : d.settings = c.settings) : Watched d :=
  fun w x => h w (eq ▸ x)

private theorem sameState {s t : State lim} (h : Watched s.client) (eq : t.channels = s.channels) :
    Watched t.client := by
  rw [client_eq eq]; exact h

private theorem receive {r msg next} (h : Watched c) (ok : c.receive r = .ok (.ready d msg next)) :
    Watched d := by
  simp only [Client.State.receive,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok
  all_goals first
    | exact h
    | (intro w is
       obtain ⟨old,was,rfl⟩ := Option.map_eq_some_iff.mp is
       have before := h old was
       cases Client.eventSerial c.seq _ with
       | none => exact before
       | some n => exact before.step (.observe ..))

private theorem receiveSettings {r msg next} (h : Watched c)
    (ok : c.receiveSettings r = .ok (.ready d msg next)) : Watched d := by
  simp only [Client.State.receiveSettings,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok
  case h_2 =>
    rename_i no
    cases ok
    exact (no _ _ _ rfl).elim
  rename_i raw
  have read := receive h raw
  repeat' split at ok <;> try contradiction
  all_goals cases ok
  all_goals first
    | exact read
    | (intro w is
       cases is
       exact ((read _ (by assumption)).step (.delivered ..)).step (.coordinate ..))

private theorem receiveKeyed {r msg next} (h : Watched c)
    (ok : c.receiveKeyed r = .ok (.ready d msg next)) : Watched d := by
  obtain ⟨u,_,read,k⟩ := c.receiveKeyed_ok _ _ _ _ ok
  suffices Watched u by
    rcases k with ⟨rfl,_⟩ | ⟨_,_,_,_,_,_,_,_,rfl⟩ <;> exact this
  obtain ⟨v,_,shared,branch⟩ := c.receivePeers_ok _ _ _ _ read
  have valid : Watched v := by
    obtain ⟨a,settings,eq,_⟩ := c.receiveShared_ok _ _ _ _ shared
    rw [eq]
    exact (receiveSettings h settings).same rfl
  rcases branch with ⟨rfl,_⟩ | ⟨_,_,_,_,_,rfl⟩ <;> exact valid

private theorem issue {op auth tag w} (h : Watched c) (ok : c.issue op auth tag = .ok (some w)) :
    Watched w.state := by
  simp only [Client.State.issue,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try solve | cases ok
  all_goals cases ok
  exact h

private theorem issueSelection {tag w} (h : Watched c) (ok : c.issueSelection tag = .ok (some w)) :
    Watched w.state := by
  simp only [Client.State.issueSelection,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try solve | cases ok
  all_goals cases ok
  all_goals exact h

private theorem issueXdnd {tag w} (h : Watched c) (ok : c.issueXdnd tag = .ok (some w)) :
    Watched w.state := by
  simp only [Client.State.issueXdnd,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try solve | cases ok
  all_goals cases ok
  all_goals exact h

private theorem revoke {b : SelectionWire.State lim} {n} (h : Watched c) : Watched (b.revoke c n).2 := by
  unfold SelectionWire.State.revoke
  dsimp only
  repeat' split
  all_goals exact h

variable {s t : State lim}

private theorem release {slot} (h : Watched s.client) (ok : s.release slot = .ok t) : Watched t.client := by
  simp only [State.release,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i u added
  cases ok
  change Watched u.client
  rw [(add_slots added).2.2]
  have first : Watched (s.selections.revoke s.client slot.window).2 := h.revoke
  let c := (s.selections.revoke s.client slot.window).2
  change Watched (if c.xdnd.window? == some slot.window then c.cancelXdnd else c)
  split <;> exact first

private theorem cleanup (h : Watched s.client) (ok : s.cleanup = .ok t) : Watched t.client := by
  unfold State.cleanup at ok
  split at ok
  · cases ok; exact h
  split at ok
  · exact release h ok
  · exact h.sameState (add_channels ok)

private theorem answer {ticket data} (h : Watched s.client) (ok : s.answer ticket data = .ok t) :
    Watched t.client := by
  cases ticket
  case retire =>
    simp only [State.answer] at ok
    apply cleanup _ ok
    exact h
  case xkb => rw [client_eq (settle_channels ok)]; exact h
  case modifiers =>
    simp only [State.answer,State.install,pure,Except.pure] at ok
    repeat' split at ok <;> try contradiction
    all_goals first | (cases ok; exact h) | (rw [(reload_slots ok).2.1]; exact h)
  case version =>
    simp only [State.answer,bind,Except.bind] at ok
    split at ok
    · rw [client_eq (discover_channels ok)]; exact h
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i u added
    rw [client_eq (invalidate_channels ok)]
    rw [(add_slots added).2.2]; exact h
  case randr =>
    simp only [State.answer,bind,Except.bind] at ok
    split at ok
    · rw [client_eq (discover_channels ok)]; exact h
    split at ok <;> try contradiction
    rw [(add_slots ok).2.2]; exact h
  case origin =>
    simp only [State.answer,pure,Except.pure] at ok
    repeat' split at ok <;> try contradiction
    all_goals first | (cases ok; exact h) | (rw [client_eq (locate_channels ok)]; exact h)
  case atoms =>
    simp only [State.answer,bind,Except.bind,pure,Except.pure] at ok
    repeat' split at ok <;> try contradiction
    all_goals try cases ok
    all_goals
      try rw [(add_slots ok).2.2]
      first
      | (rename_i earlier _ _ _ added _; rw [(add_slots added).2.2,(add_slots earlier).2.2])
      | (rename_i earlier _ _ added _; rw [(add_slots added).2.2,(add_slots earlier).2.2])
      | (rename_i added _ _; rw [(add_slots added).2.2])
      | skip
      first
      | exact h
      | (intro w is; cases is; exact .start (by assumption))
  case finish => cases ok; exact fun _ is => nomatch is
  all_goals
    simp only [State.answer,State.queryRandR,State.add,bind,Except.bind,pure,Except.pure] at ok
    repeat' split at ok <;> try contradiction
    all_goals cases ok
    all_goals exact h

private theorem response {d} (h : Watched s.client) (ok : s.response d = .ok t) : Watched t.client := by
  simp only [State.response] at ok
  split at ok
  · rw [client_eq (snapshot_channels ok)]; exact h
  split at ok
  · split at ok <;> try contradiction
    apply answer _ ok
    exact h
  · cases ok; exact h

private theorem observeXdnd {msg} (h : Watched s.client) (ok : s.observeXdnd msg = .ok t) :
    Watched t.client := by
  have receive : ∀ {a b : XdndWire.State lim} {c v : Client.State lim},
      Watched c → a.receive c msg = .ok (b,v) → Watched v := by
    intro a b c v old read
    simp only [XdndWire.State.receive,bind,Except.bind,pure,Except.pure] at read
    repeat' split at read <;> try contradiction
    all_goals cases read
    all_goals first | exact old | (split <;> exact old)
  simp only [State.observeXdnd,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals
    rename_i pair read
    obtain ⟨b,c⟩ := pair
    cases ok
    exact receive (by repeat' split; all_goals exact h) read

private theorem board {a b : SelectionWire.State lim} {c d : Client.State lim} {msg : Client.Message}
    (h : Watched c) (ok : a.receive c msg = .ok (b,d)) : Watched d := by
  simp only [SelectionWire.State.receive,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · split at ok <;> try contradiction
    rename_i u answer
    cases ok
    simp only [Client.State.answerSelection,bind,Except.bind,pure,Except.pure] at answer
    repeat' split at answer <;> try contradiction
    cases answer
    exact h
  · cases ok; exact h

private theorem batch {r msg events next} (h : Watched s.client)
    (ok : s.receiveBatches r = .ok (.ready t msg events next)) : Watched t.client := by
  obtain ⟨client,keyed⟩ := State.batch_keyed ok
  have read := receiveKeyed h keyed
  simp only [State.receiveBatches,keyed,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · cases ok; exact read
  cases msg <;> simp only at ok
  case' response =>
    split at ok
    · cases ok; exact read
  all_goals
    split at ok
    case' isFalse =>
      split at ok <;> try contradiction
      rename_i pair answered
      obtain ⟨a,c⟩ := pair
      have kept := board read answered
    case' isTrue =>
      have kept := read
  all_goals
    split at ok <;> try contradiction
    rename_i u seen
    have good := observeXdnd (by exact kept) seen
    clear kept read
    repeat' split at ok <;> try contradiction
    all_goals cases ok
    all_goals first
      | exact good
      | (rw [client_eq (invalidate_channels (by assumption))]; exact good)
      | (rw [client_eq (keyboard_channels (by assumption))]; exact good)
      | (rw [client_eq (mapping_channels (by assumption))]; exact good)
      | (rw [client_eq (ignored_channels (by assumption))]; exact good)
      | (rw [client_eq (event_channels (by assumption))]; exact good)
      | (rw [client_eq (resume_channels (by assumption))]; apply response _ (by assumption); exact good)

private theorem paced {r msg events next answer} (h : Watched s.client)
    (ok : s.receivePaced r = .ok (.ready t msg events next,answer)) : Watched t.client := by
  rcases (s.receivePaced_ok _ _ _ ok).1 with read | ⟨_,_,_,_,_,_,read,_,_,_,same⟩
  · exact batch h read
  · have good := batch h read
    cases same
    exact good

private theorem write {w : Write lim} (h : Watched s.client) (poll : s.poll = .ok (some w)) :
    Watched w.state.client := by
  simp only [State.poll,bind,Except.bind,pure,Except.pure] at poll
  split at poll <;> try cases poll
  split at poll
  case h_2 => cases poll
  split at poll <;> try contradiction
  split at poll <;> try contradiction
  split at poll
  case h_2 => cases poll
  rename_i sent issued
  have good := h.issue issued
  cases retry : sent.retry
  · simp only [retry,Bool.false_eq_true,↓reduceIte] at poll
    split at poll <;> try contradiction
    rename_i t done
    cases poll
    change Watched t.client
    rw [(advance_jobs done).client]
    exact good
  · simp only [retry,↓reduceIte] at poll
    cases poll
    exact good

private theorem settings {bytes} (h : Watched s.client)
    (ok : s.pollSettings = .ok (some (t,bytes))) : Watched t.client := by
  simp only [State.pollSettings,Client.State.pollSettings,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok
  rename_i inner
  repeat' split at inner <;> try contradiction
  all_goals cases inner
  intro w is
  cases is
  exact ((h _ (by assumption)).step (.coordinate ..)).step (.poll (by assumption))

private theorem attached {a : Attach lim} {ext o share} (h : Watched s.client)
    (ok : s.attachWith ext o share = .ok a) : Watched a.state.client := by
  simp only [State.attachWith,bind,Except.bind,pure,Except.pure,
    Std.Legacy.Range.forIn_eq_forIn_range'] at ok
  split at ok <;> try contradiction
  rename_i done loop
  have safe := loop_preserves (fun v : Client.State lim × ByteArray × Array (Handle × Nat) ×
      Array Shm.Block => Watched v.1) h loop (by
    intro item a out before step
    repeat' split at step <;> try contradiction
    all_goals cases step
    exact before.issue (by assumption))
  repeat' split at ok <;> try contradiction
  all_goals cases ok
  exact safe.issue (by assumption)

private theorem cursor {pointer : Pointer.State} {ending} {w : Pointer.Write lim} (h : Watched s.client)
    (ok : pointer.poll s.client ending s.windowOf = .ok (some w)) : Watched w.client := by
  unfold Pointer.State.poll at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok
  all_goals first | exact h | exact h.issue (by assumption)

private theorem configure {owner enabled} (h : Watched s.client)
    (ok : s.setXdnd owner enabled = .ok t) : Watched t.client := by
  simp only [State.setXdnd,XdndWire.State.configure,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok
  all_goals first | exact h | skip
  rename_i w _ _ _ configured
  repeat' split at configured <;> try contradiction
  all_goals cases configured
  all_goals first | exact h | skip
  change Watched (if s.client.xdnd.window? == some w.window then s.client.cancelXdnd else s.client)
  split <;> exact h

private theorem drive {μ : Type} {owner repair delivery} {targets : Route.FileTargets μ lim}
    (h : Watched s.client) (ok : s.driveXdnd owner targets repair = some (t,delivery)) :
    Watched t.client := by
  simp only [State.driveXdnd,bind,Option.bind,pure] at ok
  repeat' split at ok <;> try contradiction
  dsimp only at ok
  split at ok <;> try contradiction
  all_goals cases ok
  rename_i out _
  obtain ⟨_,_,step⟩ := out.applied
  simp only [Client.State.driveXdnd,guard,bind,Option.bind,pure] at step
  repeat' split at step <;> try contradiction
  injection step with step
  injection step with same
  have eq : out.client.settings = s.client.settings := by rw [← same]
  exact h.same eq

end Watched

/-- Every packet, write, clock and call of the session keeps it. -/
theorem PacketStep.watched {s t : State lim} (step : PacketStep s t) (h : Watched s.client) :
    Watched t.client := by
  cases step with
  | localCall call => rw [call.client]; exact h
  | release => exact h
  | batch read => exact h.batch read
  | paced read => exact h.paced read
  | spared read _ => have good := h.batch read; exact good
  | sparedPaced read _ => have good := h.paced read; exact good
  | write ok => exact h.write ok
  | settings ok => exact h.settings ok
  | selection _ =>
    rename_i w _
    rcases w.submitted with ⟨_,_,_,issued,eq,_⟩ | ⟨_,issued,eq,_⟩
    · rw [eq]; exact h.issue issued
    · rw [eq]; exact h.issueSelection issued
  | xdnd _ =>
    rename_i w _
    rcases w.submitted with ⟨_,_,_,issued,eq,_⟩ | ⟨_,issued,eq,_⟩
    · rw [eq]; exact h.issue issued
    · rw [eq]; exact h.issueXdnd issued
  | cursor ok => exact h.cursor ok
  | attach _ =>
    unfold State.attach
    dsimp only
    split
    · rename_i a ok
      split at ok <;> try contradiction
      exact h.attached ok
    · exact h
  | allowPacing | allowSharing => exact h
  | selectionTick _ =>
    simp only [State.selectionTick,SelectionWire.State.tick]
    repeat' split
    all_goals exact h
  | xdndTick _ =>
    simp only [State.xdndTick,XdndWire.State.tick]
    repeat' split
    all_goals exact h
  | configure ok => exact h.configure ok
  | drive ok => exact h.drive ok
  | closeWindow ok =>
    simp only [State.closeWindow,bind,Except.bind] at ok
    split at ok <;> try contradiction
    exact h.release ok
  | close ok =>
    simp only [State.close,bind,Except.bind,pure,Except.pure] at ok
    repeat' split at ok <;> try contradiction
    · cases ok; exact h
    · rename_i u added
      apply Watched.cleanup _ ok
      change Watched u.client
      rw [(add_slots added).2.2]; exact h

/-- On every connection that began with a setup reply, the watch has only made its own steps. -/
theorem PacketReachable.watched {s : State lim} (path : PacketReachable s) : Watched s.client := by
  induction path with
  | setup ok =>
    obtain ⟨_,_,_,_,fresh,init⟩ := connect_initial ok
    unfold start at init
    rw [(add_slots init).2.2]
    simp only [Client.start,bind,Except.bind,pure,Except.pure] at fresh
    repeat' split at fresh <;> try contradiction
    cases fresh
    exact fun _ is => nomatch is
  | step _ advance ih => exact advance.watched ih

/-- The session shows the default preferences, or ones that the watch published with their serial. -/
def State.SettingsShown (s : State lim) : Prop :=
  s.preferences = {} ∨ ∃ w serial, s.client.settings = some w ∧ w.serial = some serial ∧
    SettingsWatch.Published (lim := lim) serial s.preferences

/-- What a session shows are the preferences of a publication, or the defaults. -/
theorem PacketReachable.preferences {s : State lim} (path : PacketReachable s) : s.SettingsShown := by
  unfold State.SettingsShown State.preferences
  cases is : s.client.settings with
  | none => exact .inl rfl
  | some w =>
    have reach := path.watched w is
    cases shown : w.serial with
    | none => exact .inl (reach.unpublished shown)
    | some serial => exact .inr ⟨w,serial,rfl,shown,reach.published shown⟩

/-- The answer to a request of the watch is only for the watch: a reply, or an error because the settings window is
gone. The packet is consumed, the application gets no event from it, and the watch makes exactly its own step. -/
theorem State.settings_answer {s t : State lim} {r next rest : Reader} {d : Sequence.Delivery}
    {w : SettingsWatch.State lim} {msg events} (watch : s.client.settings = some w)
    (read : s.client.seq.read lim r = .ok (d,rest)) (hit : w.matchesDelivery d = true)
    (other : ∀ k, d.entry.reply ≠ some (.randr k))
    (calm : w.recoverable d = true ∨ ∃ x, d.response = .reply x)
    (ok : s.receiveBatches r = .ok (.ready t msg events next)) :
    msg = .ignored ∧ events = [] ∧ next = rest ∧ ∃ peer,
      t.client.settings = some ((w.delivered d).coordinate peer) := by
  obtain ⟨client,keyed⟩ := State.batch_keyed ok
  have key : msg = .ignored ∧ next = rest ∧ client.closed = false ∧ ∃ peer,
      client.settings = some ((w.delivered d).coordinate peer) := by
    cases raw : s.client.receive r with
    | error e =>
      simp only [Client.State.receiveKeyed,Client.State.receivePeers,Client.State.receiveShared,
        Client.State.receiveSettings,raw,bind,Except.bind] at keyed
      cases keyed
    | ok out =>
      have form : ∃ c, out = .ready c (.response d) rest := by
        cases answer : d.response with
        | reply x => exact Client.State.reply_of_sequence read answer raw
        | error e => exact Client.State.error_of_sequence read answer raw
      obtain ⟨c,rfl⟩ := form
      obtain ⟨same,closed⟩ := Client.State.receive_answer raw
      have go : (c.closed && !w.recoverable d) = false := by
        rcases calm with h | ⟨x,h⟩
        · simp [h]
        · rw [closed x h]; rfl
      simp only [Client.State.receiveKeyed,Client.State.receivePeers,Client.State.receiveShared,
        Client.State.receiveSettings,raw,same,watch,hit,go,bind,Except.bind,pure,Except.pure,Bool.not_false,
        Bool.and_self,Bool.false_eq_true,↓reduceIte] at keyed
      cases keyed
      exact ⟨rfl,rfl,rfl,_,rfl⟩
  obtain ⟨rfl,rfl,live,peer,kept⟩ := key
  simp only [State.receiveBatches,keyed,live,bind,Except.bind,pure,Except.pure,Bool.false_eq_true,↓reduceIte] at ok
  have quiet {a b : State lim} (seen : a.observeXdnd .ignored = .ok b) : b.client.settings = a.client.settings := by
    simp only [State.observeXdnd,XdndWire.State.receive,bind,Except.bind,pure,Except.pure] at seen
    repeat' split at seen <;> try contradiction
    all_goals cases seen
    all_goals first | rfl | (split <;> rfl)
  have board {a b : SelectionWire.State lim} {c d : Client.State lim} {msg : Client.Message}
      (ok : a.receive c msg = .ok (b,d)) : d.settings = c.settings := by
    simp only [SelectionWire.State.receive,bind,Except.bind,pure,Except.pure] at ok
    split at ok
    · split at ok <;> try contradiction
      rename_i u answer
      cases ok
      simp only [Client.State.answerSelection,bind,Except.bind,pure,Except.pure] at answer
      repeat' split at answer <;> try contradiction
      cases answer
      rfl
    · cases ok; rfl
  have finish {a u : State lim} (seen : a.observeXdnd .ignored = .ok u) (old : a.client.settings = client.settings)
      {v : State lim} (done : (u.completion r).unmapped.unkeyed = .ok v) : v.client.settings = client.settings := by
    rw [client_eq (ignored_channels done),quiet seen,old]
  have goal : ∃ v, Batched.ready t .ignored events next = Batched.ready v .ignored [] next ∧
      v.client.settings = client.settings := by
    split at ok
    · split at ok <;> try contradiction
      rename_i seen
      split at ok <;> try contradiction
      rename_i done
      cases ok
      exact ⟨_,rfl,finish seen rfl done⟩
    · split at ok <;> try contradiction
      rename_i pair answered
      split at ok <;> try contradiction
      rename_i seen
      split at ok <;> try contradiction
      rename_i done
      cases ok
      exact ⟨_,rfl,finish seen (board answered) done⟩
  obtain ⟨v,eq,same⟩ := goal
  cases eq
  exact ⟨rfl,rfl,rfl,peer,same.trans kept⟩

/-! ## What a connection keeps for the server (Plan.md §4.1 S-7, review/PLAN.md §7b) -/

/-- Requests that wait for their answer and are remembered by name. -/
def State.awaited (s : State lim) : Nat := s.tickets.length

/-- Events that wait for new key tables. -/
def State.postponed (s : State lim) : Nat := s.deferred.size

/-- The segments that the windows hold and that the host has not been told to close. -/
def State.segments (s : State lim) : List UInt32 :=
  s.shares.flatMap fun x => if x.2.refused then [] else x.2.handles.map Handle.id

/-- A segment that the host must keep or has yet to be told to close. -/
def State.Owes (s : State lim) (id : UInt32) : Prop := id ∈ s.segments ∨ id ∈ s.released

namespace Keeping

variable {s t u : State lim}

private def face (w : Slot) : Owner × Bool := (w.owner,w.closing)

private def grip (x : Owner × Shm.Share lim) : Owner × List Handle × Bool × Bool × Bool :=
  (x.1,x.2.handles,x.2.refused,x.2.pool.isNone,x.2.pending.isEmpty)

private def ending? : Ticket → Option Owner
  | .retire o => some o
  | _ => none

private def lastJob? (j : Job) : Option Owner := match j.after with
  | .wait t => ending? t
  | _ => none

-- The windows whose end was asked for and not yet confirmed.
private def Ending (s : State lim) (o : Owner) : Prop :=
  o ∈ s.jobs.filterMap lastJob? ∨ o ∈ s.tickets.filterMap (ending? ·.2)

-- The key table, the answers for the next one, and the monitors come from replies within the limit.
private structure Tables (lim : Limits) (map : Option Keymap) (refresh : Option Refresh)
    (outputs : Option RandR.Snapshot) : Prop where
  keymap : ∀ k, map = some k → k.bytes ≤ lim.displayReply
  keys : ∀ r data, refresh = some r → r.keys = some data → (Reply.mk 0 data).size ≤ lim.displayReply
  symbols : ∀ r m, refresh = some r → r.symbols = some m → m.wireSize ≤ lim.displayReply
  monitors : ∀ m, outputs = some m → (Reply.mk 0 (.randr (.monitors m))).size ≤ lim.displayReply

private theorem Tables.outputs {k : Option Keymap} {r : Option Refresh} {old} (h : Tables lim k r old)
    {m : RandR.Snapshot} (small : (Reply.mk 0 (.randr (.monitors m))).size ≤ lim.displayReply) :
    Tables lim k r (some m) :=
  ⟨h.keymap,h.keys,h.symbols,fun _ has => Option.some.inj has ▸ small⟩

private theorem Tables.cleared {k : Option Keymap} (h : ∀ m, k = some m → m.bytes ≤ lim.displayReply) :
    Tables lim k none none :=
  ⟨h,fun _ _ e => (Option.some_ne_none _ e.symm).elim,fun _ _ e => (Option.some_ne_none _ e.symm).elim,
    fun _ e => (Option.some_ne_none _ e.symm).elim⟩

-- The answers are gone, or a new pair of them is awaited.
private theorem Tables.renew {k n : Option Keymap} {r : Option Refresh} {m} (h : Tables lim k r m)
    (few : ∀ x, n = some x → x.bytes ≤ lim.displayReply) : Tables lim n none m :=
  let c := Tables.cleared few
  ⟨few,c.keys,c.symbols,h.monitors⟩

private theorem Tables.await {k : Option Keymap} {r : Option Refresh} {m} (h : Tables lim k r m) (n : Nat) :
    Tables lim k (some {revision := n}) m :=
  ⟨h.keymap,fun _ _ a b => (Option.some_ne_none _ ((Option.some.inj a ▸ b).symm)).elim,
    fun _ _ a b => (Option.some_ne_none _ ((Option.some.inj a ▸ b).symm)).elim,h.monitors⟩

-- A window has the table of the connection or none.
private def Shared (slots : List Slot) (map : Option Keymap) : Prop :=
  ∀ w ∈ slots, w.translation.keymap = none ∨ w.translation.keymap = map

private theorem Shared.nil {map : Option Keymap} : Shared [] map := fun _ h => (List.not_mem_nil h).elim

-- A slot of the same generation with the same table, or without one.
private def Kin (next w : Slot) : Prop :=
  face next = face w ∧ (next.translation.keymap = none ∨ next.translation.keymap = w.translation.keymap)

private theorem Kin.rfl {w : Slot} : Kin w w := ⟨Eq.refl _,.inr (Eq.refl _)⟩

private theorem Kin.trans {a b c : Slot} (x : Kin a b) (y : Kin b c) : Kin a c :=
  ⟨x.1.trans y.1,x.2.elim .inl fun e => y.2.imp e.trans e.trans⟩

private theorem Shared.mapped {slots : List Slot} {k : Option Keymap} (f : Slot → Slot)
    (h : ∀ w ∈ slots, w.translation.keymap = none ∨ w.translation.keymap = k)
    (keep : ∀ w ∈ slots, (f w).translation.keymap = none ∨ (f w).translation.keymap = w.translation.keymap) :
    ∀ w ∈ slots.map f, w.translation.keymap = none ∨ w.translation.keymap = k := by
  intro x mem
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp mem
  exact (keep w hw).elim .inl fun e => (h w hw).imp e.trans e.trans

private theorem Shared.replaced (h : Shared s.slots s.keymap) {w next : Slot} (mem : w ∈ s.slots)
    (same : next.translation.keymap = none ∨ next.translation.keymap = w.translation.keymap) :
    Shared (s.replace next).slots s.keymap :=
  fun x mem' => by
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp mem'
    split
    · exact same.elim .inl fun e => (h w mem).imp e.trans e.trans
    · exact h v hv

private structure Counted (s : State lim) : Prop where
  jobs : s.jobs.length ≤ lim.eventQueue ∧ ∀ j ∈ s.jobs, j.op.payload ≤ lim.displayReply
  tickets : s.tickets.length ≤ lim.eventQueue
  deferred : s.deferred.size ≤ lim.eventQueue
  tables : Tables lim s.keymap s.refresh s.monitors
  shared : Shared s.slots s.keymap
  recent : s.recent.length ≤ lim.eventQueue

-- A step that concerns neither the set of windows nor their segments.
private structure Quiet (s t : State lim) : Prop where
  slots : t.slots.map face = s.slots.map face
  opening : t.opening.map (·.owner) = s.opening.map (·.owner)
  latest : t.latest = s.latest
  recent : t.recent = s.recent
  shares : t.shares.map grip = s.shares.map grip
  released : t.released = s.released
  ending : ∀ o, Ending t o → Ending s o
  counted : Counted s → Counted t

private theorem Quiet.refl (s : State lim) : Quiet s s := ⟨rfl,rfl,rfl,rfl,rfl,rfl,fun _ => id,id⟩

private theorem Quiet.trans (a : Quiet s u) (b : Quiet u t) : Quiet s t :=
  ⟨b.slots.trans a.slots,b.opening.trans a.opening,b.latest.trans a.latest,b.recent.trans a.recent,
    b.shares.trans a.shares,b.released.trans a.released,fun o h => a.ending o (b.ending o h),
    b.counted ∘ a.counted⟩

private theorem largest (l : List Job) (n : Nat) :
    n ≤ l.foldl (fun n j => max n j.op.payload) n ∧
      ∀ j ∈ l, j.op.payload ≤ l.foldl (fun n j => max n j.op.payload) n := by
  induction l generalizing n with
  | nil => exact ⟨Nat.le_refl _,fun _ no => nomatch no⟩
  | cons x l ih =>
    have k := ih (max n x.op.payload)
    refine ⟨Nat.le_trans (Nat.le_max_left ..) k.1,fun j mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · exact Nat.le_trans (Nat.le_max_right ..) k.1
    · exact k.2 j mem

private theorem room_ok {jobs : List Job} (ok : s.room jobs = .ok ()) :
    s.jobs.length + jobs.length ≤ lim.eventQueue ∧ ∀ j ∈ jobs, j.op.payload ≤ lim.displayReply := by
  simp only [State.room,bind,Except.bind] at ok
  split at ok
  · contradiction
  rename_i fits
  exact ⟨by simpa [Limits.get,State.pending] using (Limits.check_eq_ok_iff ..).mp fits,
    fun j mem => Nat.le_trans ((largest jobs 0).2 j mem) ((Limits.check_eq_ok_iff ..).mp ok)⟩

private theorem add_ok {jobs : List Job} {front} (ok : s.add jobs front = .ok t) :
    t = {s with jobs := if front then jobs ++ s.jobs else s.jobs ++ jobs} ∧
      s.jobs.length + jobs.length ≤ lim.eventQueue := by
  simp only [State.add,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · contradiction
  rename_i fits
  cases ok
  exact ⟨rfl,(room_ok fits).1⟩

private theorem add_small {jobs : List Job} {front} (ok : s.add jobs front = .ok t) :
    ∀ j ∈ jobs, j.op.payload ≤ lim.displayReply := by
  simp only [State.add,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · contradiction
  rename_i fits
  exact (room_ok fits).2

private theorem Counted.add {jobs : List Job} {front} (h : Counted s) (ok : s.add jobs front = .ok t) :
    Counted t := by
  have small := add_small ok
  obtain ⟨rfl,fits⟩ := add_ok ok
  have few := h.jobs
  refine ⟨⟨?_,?_⟩,h.tickets,h.deferred,h.tables,h.shared,h.recent⟩
  · dsimp only
    split <;> rw [List.length_append] <;> omega
  · dsimp only
    split <;> exact fun j mem => (List.mem_append.mp mem).elim (by first | exact small j | exact few.2 j)
      (by first | exact few.2 j | exact small j)

private theorem ending_add {jobs : List Job} {front} (ok : s.add jobs front = .ok t) (o : Owner)
    (h : Ending t o) : Ending s o ∨ o ∈ jobs.filterMap lastJob? := by
  obtain ⟨rfl,_⟩ := add_ok ok
  rcases h with h | h
  · dsimp only at h
    split at h <;> rw [List.filterMap_append,List.mem_append] at h <;> rcases h with h | h <;>
      first | exact .inr h | exact .inl (.inl h)
  · exact .inl (.inr h)

private theorem quiet_add {jobs : List Job} {front} (ok : s.add jobs front = .ok t)
    (plain : jobs.filterMap lastJob? = []) : Quiet s t := by
  have more := fun o h => (ending_add ok o h).resolve_right (by rw [plain]; exact List.not_mem_nil)
  have count := fun h : Counted s => h.add ok
  obtain ⟨rfl,_⟩ := add_ok ok
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,more,count⟩

private theorem properties_plain (o : Owner) (h : Handle) (ops) :
    (properties o h ops).filterMap lastJob? = [] := by
  simp [properties,List.filterMap_map,Function.comp_def,lastJob?]

private theorem detaching_plain (s : State lim) (o hs) :
    (detaching s o hs).filterMap lastJob? = [] := by
  unfold detaching
  split
  · rfl
  · simp [List.filterMap_map,Function.comp_def,lastJob?]

private theorem reload_quiet (ok : s.reload = .ok t) : Quiet s t := by
  simp only [State.reload,pure,Except.pure] at ok
  split at ok
  · cases ok; exact .refl _
  split at ok <;> try contradiction
  have k := quiet_add ok (by split <;> rfl)
  exact ⟨k.slots,k.opening,k.latest,k.recent,k.shares,k.released,k.ending,
    fun h => k.counted ⟨h.jobs,h.tickets,h.deferred,
      h.tables.await _,h.shared,h.recent⟩⟩

private theorem allocate_quiet (ok : s.allocate = .ok t) : Quiet s t := by
  simp only [State.allocate] at ok
  split at ok
  · exact reload_quiet ok
  · exact quiet_add ok rfl

private theorem settle_quiet (ok : s.settle = .ok t) : Quiet s t := by
  simp only [State.settle,bind,Except.bind] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | exact allocate_quiet ok
    | (rename_i added; exact (quiet_add added rfl).trans (allocate_quiet ok))

private theorem discover_quiet (ok : s.discover = .ok t) : Quiet s t := by
  unfold State.discover at ok
  split at ok
  · exact quiet_add ok rfl
  · exact allocate_quiet ok

private theorem invalidate_quiet (ok : s.invalidate = .ok t) : Quiet s t := by
  simp only [State.invalidate,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,fun _ => id,fun h => ⟨h.jobs,h.tickets,h.deferred,h.tables,h.shared,h.recent⟩⟩)
    | (rename_i added
       have k := quiet_add added rfl
       cases ok
       exact ⟨k.slots,k.opening,k.latest,k.recent,k.shares,k.released,k.ending,
         fun h => let c := k.counted h; ⟨c.jobs,c.tickets,c.deferred,c.tables,c.shared,c.recent⟩⟩)

-- A window is replaced by one of the same generation. There is only one of them.
private theorem replace_face (unique : (s.slots.map (·.owner)).Nodup) {w next : Slot}
    (mem : w ∈ s.slots) (same : face next = face w) :
    (s.replace next).slots.map face = s.slots.map face := by
  simp only [State.replace,List.map_map]
  apply List.map_congr_left
  intro v hv
  simp only [Function.comp_apply]
  split
  · rename_i eq
    have eq := eq_of_beq eq
    have owner : v.owner = w.owner := eq.symm.trans (congrArg Prod.fst same)
    have key : ∀ l : List Slot, (l.map (·.owner)).Nodup → v ∈ l → w ∈ l → v = w := by
      intro l nd a b
      induction l with
      | nil => contradiction
      | cons x l ih =>
        rw [List.map_cons,List.nodup_cons] at nd
        rcases List.mem_cons.mp a with a₁ | a₁ <;> rcases List.mem_cons.mp b with b₁ | b₁
        · exact a₁.trans b₁.symm
        · exact absurd (List.mem_map.mpr ⟨w,b₁,owner.symm.trans (congrArg _ a₁)⟩) nd.1
        · exact absurd (List.mem_map.mpr ⟨v,a₁,owner.trans (congrArg _ b₁)⟩) nd.1
        · exact ih nd.2 a₁ b₁
    rw [key _ unique hv mem,same]
  · rfl

private theorem quiet_replace (unique : (s.slots.map (·.owner)).Nodup) {w next : Slot}
    (mem : w ∈ s.slots) (same : Kin next w) : Quiet s (s.replace next) :=
  ⟨replace_face unique mem same.1,rfl,rfl,rfl,rfl,rfl,fun _ => id,
    fun h => ⟨h.jobs,h.tickets,h.deferred,h.tables,h.shared.replaced mem same.2,h.recent⟩⟩

private theorem Quiet.unique (h : Quiet s t) (unique : (s.slots.map (·.owner)).Nodup) :
    (t.slots.map (·.owner)).Nodup := by
  have eq := congrArg (List.map Prod.fst) h.slots
  simp only [List.map_map] at eq
  exact (show t.slots.map (·.owner) = s.slots.map (·.owner) from eq) ▸ unique

-- The windows may change in anything but their generation and whether they are closing.
private theorem quiet_slots (f : Slot → Slot) (same : ∀ w, Kin (f w) w) :
    Quiet s {s with slots := s.slots.map f} :=
  ⟨by simp [List.map_map,Function.comp_def,fun w => (same w).1],rfl,rfl,rfl,rfl,rfl,fun _ => id,
    fun h => ⟨h.jobs,h.tickets,h.deferred,h.tables,Shared.mapped f h.shared (fun w _ => (same w).2),h.recent⟩⟩

private theorem lookup_mem {o w} (h : s.lookup o = some w) :
    w ∈ s.slots ∧ w.owner = o ∧ w.closing = false := by
  unfold State.lookup at h
  split at h <;> try contradiction
  have p := List.find?_some h
  simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at p
  exact ⟨List.mem_of_find?_eq_some h,p⟩

private theorem locate_quiet (unique : (s.slots.map (·.owner)).Nodup) {w v : Slot}
    (mem : w ∈ s.slots) (same : Kin v w) (ok : s.locate v = .ok t) : Quiet s t := by
  simp only [State.locate,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · cases ok; exact quiet_replace unique mem same
  split at ok <;> try contradiction
  rename_i u added
  have k := quiet_add added rfl
  cases ok
  have eq := (add_ok added).1
  exact k.trans (quiet_replace (k.unique unique) (w := w) (by rw [eq]; exact mem) same)

private theorem reconsider_face (s : State lim) (w : Slot) : face (s.reconsider w) = face w := rfl

private theorem position_quiet (unique : (s.slots.map (·.owner)).Nodup) {w v : Slot} {e}
    (mem : w ∈ s.slots) (same : Kin v w) (ok : s.position v e = .ok t) : Quiet s t := by
  simp only [State.position,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; exact quiet_replace unique mem same)
    | exact locate_quiet unique mem same ok
    | (refine locate_quiet unique mem ?_ ok; exact same)

private theorem event_quiet (unique : (s.slots.map (·.owner)).Nodup) {msg events}
    (ok : s.event msg = .ok (t,events)) : Quiet s t := by
  simp only [State.event,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  case h_2 => cases ok; exact .refl _
  split at ok
  case h_2 => cases ok; exact .refl _
  rename_i slot found
  have mem := List.mem_of_find?_eq_some found
  split at ok
  · cases ok; exact .refl _
  split at ok
  · cases ok; exact .refl _
  · split at ok <;> try contradiction
    rename_i added
    cases ok
    exact quiet_add added (properties_plain ..)
  split at ok <;> try contradiction
  rename_i v walked
  have same : Kin v slot := by
    refine loop_preserves (fun a : Slot => Kin a slot) ?_ walked ?_
    · exact ⟨rfl,Translate.step_keymap ..⟩
    intro item a out before step
    split at step <;> cases step <;> exact before
  split at ok <;> try contradiction
  rename_i u moved
  have k := position_quiet unique mem same moved
  repeat' split at ok
  all_goals cases ok; exact k

private theorem resume_quiet (unique : (s.slots.map (·.owner)).Nodup) {events}
    (ok : s.resume = .ok (t,events)) : Quiet s t := by
  simp only [State.resume,bind,Except.bind,pure,Except.pure,← Array.forIn_toList] at ok
  split at ok
  · cases ok; exact .refl _
  split at ok <;> try contradiction
  rename_i loop
  cases ok
  refine loop_preserves (fun v : State lim × Array Batch × Nat => Quiet s v.1)
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,fun _ => id,fun h => ⟨h.jobs,h.tickets,Nat.zero_le _,h.tables,h.shared,h.recent⟩⟩ loop ?_
  intro item a out before step
  split at step <;> try contradiction
  rename_i one
  have k := before.trans (event_quiet (before.unique unique) one)
  repeat' split at step <;> try contradiction
  all_goals cases step
  all_goals first | exact k | exact k.trans (quiet_slots _ fun _ => ⟨rfl,.inr rfl⟩)

private theorem remap_quiet {covered} (ok : s.remap covered = .ok t) : Quiet s t := by
  unfold State.remap at ok
  split at ok
  · cases ok; exact .refl _
  have k := reload_quiet ok
  refine Quiet.trans ?_ k
  refine ⟨by simp [List.map_map,Function.comp_def,face],rfl,rfl,rfl,rfl,rfl,fun _ => id,
    fun h => ⟨h.jobs,h.tickets,by simpa using h.deferred,?_,?_,h.recent⟩⟩
  · refine ⟨nofun,?_,?_,h.tables.monitors⟩
    all_goals
      intro r x some_ has
      dsimp only at some_
      split at some_
      · obtain ⟨q,old,rfl⟩ := Option.map_eq_some_iff.mp some_
        first | exact h.tables.keys q x old has | exact h.tables.symbols q x old has
      · first | exact h.tables.keys r x some_ has | exact h.tables.symbols r x some_ has
  · intro w mem
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp mem
    exact .inl rfl

private theorem keyboard_quiet {n} (ok : s.keyboard n = .ok t) : Quiet s t := by
  unfold State.keyboard at ok
  split at ok
  · cases ok; exact .refl _
  exact remap_quiet ok

private theorem mapping_quiet {n e} (ok : s.mapping n e = .ok t) : Quiet s t := by
  unfold State.mapping at ok
  repeat' split at ok
  all_goals first | (cases ok; exact .refl _) | exact keyboard_quiet ok | exact remap_quiet ok

private theorem quiet_tickets (f : Nat × Ticket → Bool) :
    Quiet s {s with tickets := s.tickets.filter f} := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,fun o h => h.imp id fun h => ?_,
    fun h => ⟨h.jobs,Nat.le_trans (List.length_filter_le ..) h.tickets,h.deferred,h.tables,h.shared,h.recent⟩⟩
  obtain ⟨x,mem,eq⟩ := List.mem_filterMap.mp h
  exact List.mem_filterMap.mpr ⟨x,(List.mem_filter.mp mem).1,eq⟩

private theorem unmapped_quiet (s : State lim) : Quiet s s.unmapped := by
  unfold State.unmapped
  dsimp only
  split
  · have k := quiet_tickets (s := s) (fun x => !match x.2 with
      | .symbols => decide (x.1 ≤ s.client.seq.acknowledged) | _ => false)
    exact ⟨k.slots,k.opening,k.latest,k.recent,k.shares,k.released,k.ending,
      fun h => let c := k.counted h; ⟨c.jobs,c.tickets,c.deferred,c.tables,c.shared,c.recent⟩⟩
  · exact .refl _

private theorem unkeyed_quiet (ok : s.unkeyed = .ok t) : Quiet s t := by
  simp only [State.unkeyed,pure,Except.pure] at ok
  split at ok
  · cases ok; exact .refl _
  · exact (quiet_tickets _).trans (settle_quiet ok)

private theorem quiet_shares (f : Shm.Share lim → Shm.Share lim)
    (same : ∀ x, (f x).handles = x.handles ∧ (f x).refused = x.refused ∧
      (f x).pool.isNone = x.pool.isNone ∧ (f x).pending = x.pending) :
    Quiet s {s with shares := s.shares.map fun x => (x.1,f x.2)} :=
  ⟨rfl,rfl,rfl,rfl,by simp [List.map_map,Function.comp_def,grip,same],rfl,fun _ => id,
    fun h => ⟨h.jobs,h.tickets,h.deferred,h.tables,h.shared,h.recent⟩⟩

private theorem completion_quiet (s : State lim) (r) : Quiet s (s.completion r) := by
  unfold State.completion
  repeat' split
  all_goals first
    | exact .refl _
    | exact quiet_shares (fun x => x.observe s.client.seq _) fun x => ⟨rfl,rfl,by cases h : x.pool <;> simp [Shm.Share.observe,h],rfl⟩

private theorem observe_quiet {msg} (ok : s.observeXdnd msg = .ok t) : Quiet s t := by
  simp only [State.observeXdnd,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok
       exact ⟨by simp only [List.map_map]
                 apply List.map_congr_left
                 intro w _
                 simp only [Function.comp_apply]
                 split <;> rfl,rfl,rfl,rfl,rfl,rfl,fun _ => id,
         fun h => ⟨h.jobs,h.tickets,h.deferred,h.tables,Shared.mapped _ h.shared (fun w _ => by
           split <;> exact .inr rfl),h.recent⟩⟩)
    | (cases ok; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,fun _ => id,fun h => ⟨h.jobs,h.tickets,h.deferred,h.tables,h.shared,h.recent⟩⟩)


/-! ### The windows and their segments -/

-- Generations that were used once are not opened again.
private def Known (s : State lim) (o : Owner) : Prop :=
  o.birth < s.latest ∨ (o.birth = s.latest ∧ o.key ∈ s.recent)

private structure Sane (x : Shm.Share lim) : Prop where
  few : x.handles.length ≤ Shm.segments
  bare : x.pool.isNone = true → x.handles = [] ∧ x.pending = []

private structure Sound (s : State lim) : Prop where
  counted : Counted s
  unique : (s.slots.map (·.owner)).Nodup
  fresh : ∀ o, s.opening.map (·.owner) = some o → o ∉ s.slots.map (·.owner) ∧ ¬ Ending s o
  known : ∀ o, o ∈ s.slots.map (·.owner) ∨ Ending s o ∨ s.opening.map (·.owner) = some o → Known s o
  ending : ∀ o, Ending s o → ∀ w ∈ s.slots, w.owner = o → w.closing = true
  owners : (s.shares.map Prod.fst).Nodup
  live : ∀ x ∈ s.shares, ∃ w ∈ s.slots, w.owner = x.1 ∧ w.closing = false
  sane : ∀ x ∈ s.shares, Sane x.2
  /-- With the window that is being opened. -/
  places : s.slots.length + (s.opening.map (·.owner)).toList.length ≤ 2*lim.children

private theorem face_mem {a b : List Slot} (same : a.map face = b.map face) {w} (mem : w ∈ a) :
    ∃ v ∈ b, v.owner = w.owner ∧ v.closing = w.closing := by
  have h : face w ∈ b.map face := same ▸ List.mem_map_of_mem mem
  obtain ⟨v,hv,eq⟩ := List.mem_map.mp h
  exact ⟨v,hv,congrArg Prod.fst eq,congrArg Prod.snd eq⟩

private theorem grip_mem {a b : List (Owner × Shm.Share lim)} (same : a.map grip = b.map grip) {x}
    (mem : x ∈ a) : ∃ y ∈ b, grip y = grip x := by
  have h : grip x ∈ b.map grip := same ▸ List.mem_map_of_mem mem
  exact List.mem_map.mp h

private theorem face_owners {a b : List Slot} (same : a.map face = b.map face) :
    a.map (·.owner) = b.map (·.owner) := by
  have eq := congrArg (List.map Prod.fst) same
  simp only [List.map_map] at eq
  exact eq

private theorem Sane.same {x y : Shm.Share lim} (h : Sane x) (a : y.handles = x.handles)
    (b : y.pool.isNone = x.pool.isNone) (c : y.pending.isEmpty = x.pending.isEmpty) : Sane y :=
  ⟨a ▸ h.few,fun e => ⟨a.trans (h.bare (b ▸ e)).1,by
    rw [(h.bare (b ▸ e)).2] at c
    exact List.isEmpty_iff.mp c⟩⟩

private theorem Sound.quiet (h : Sound s) (q : Quiet s t) : Sound t := by
  have own := face_owners q.slots
  have count := congrArg List.length q.slots
  simp only [List.length_map] at count
  refine ⟨q.counted h.counted,own ▸ h.unique,?_,?_,?_,?_,?_,?_,by rw [count,q.opening]; exact h.places⟩
  · intro o eq
    rw [q.opening] at eq
    exact ⟨own ▸ (h.fresh o eq).1,fun e => (h.fresh o eq).2 (q.ending o e)⟩
  · intro o c
    rw [own,q.opening] at c
    have k := h.known o (c.imp id (Or.imp (q.ending o) id))
    unfold Known at k ⊢
    rwa [q.latest,q.recent]
  · intro o e w mem eq
    obtain ⟨v,hv,a,b⟩ := face_mem q.slots mem
    exact b ▸ h.ending o (q.ending o e) v hv (a.trans eq)
  · have eq := congrArg (List.map Prod.fst) q.shares
    simp only [List.map_map] at eq
    exact (show t.shares.map Prod.fst = s.shares.map Prod.fst from eq) ▸ h.owners
  · intro x mem
    obtain ⟨y,hy,eq⟩ := grip_mem q.shares mem
    obtain ⟨w,hw,a,b⟩ := h.live y hy
    have : face w ∈ t.slots.map face := q.slots ▸ List.mem_map_of_mem hw
    obtain ⟨v,hv,same⟩ := List.mem_map.mp this
    exact ⟨v,hv,(congrArg Prod.fst same).trans (a.trans (congrArg (fun g => g.1) eq)),
      (congrArg Prod.snd same).trans b⟩
  · intro x mem
    obtain ⟨y,hy,eq⟩ := grip_mem q.shares mem
    simp only [grip,Prod.mk.injEq] at eq
    exact (h.sane y hy).same eq.2.1.symm eq.2.2.2.1.symm eq.2.2.2.2.symm

-- Segments that the host still has to keep or to close.
private abbrev Owed (s : State lim) (id : UInt32) : Prop := s.Owes id

private theorem mem_segments {id : UInt32} :
    id ∈ s.segments ↔ ∃ x ∈ s.shares, x.2.refused = false ∧ ∃ h ∈ x.2.handles, h.id = id := by
  simp only [State.segments,List.mem_flatMap]
  constructor
  · rintro ⟨x,mem,hit⟩
    split at hit
    · contradiction
    · rename_i no
      obtain ⟨h,hh,eq⟩ := List.mem_map.mp hit
      exact ⟨x,mem,by simpa using no,h,hh,eq⟩
  · rintro ⟨x,mem,no,h,hh,eq⟩
    exact ⟨x,mem,by simpa [no] using ⟨h,hh,eq⟩⟩

private theorem Quiet.owed (q : Quiet s t) {id} (h : Owed s id) : Owed t id := by
  rcases h with h | h
  · obtain ⟨x,mem,no,k,hk,eq⟩ := mem_segments.mp h
    obtain ⟨y,hy,same⟩ := grip_mem q.shares.symm mem
    simp only [grip,Prod.mk.injEq] at same
    exact .inl (mem_segments.mpr ⟨y,hy,same.2.2.1.trans no,k,same.2.1 ▸ hk,eq⟩)
  · exact .inr (q.released ▸ h)

-- A step that keeps the account. Only the end of the connection closes it.
private structure Good (s t : State lim) : Prop where
  sound : Sound t
  owed : ∀ id, Owed s id → Owed t id

private theorem Quiet.good (q : Quiet s t) (h : Sound s) : Good s t := ⟨h.quiet q,fun _ => q.owed⟩

private theorem Good.trans (a : Good s u) (b : Good u t) : Good s t :=
  ⟨b.sound,fun id h => b.owed id (a.owed id h)⟩

private theorem unshare_good (h : Sound s) : Good s s.unshare := by
  refine ⟨⟨⟨h.counted.jobs,h.counted.tickets,h.counted.deferred,h.counted.tables,h.counted.shared,h.counted.recent⟩,h.unique,h.fresh,h.known,h.ending,?_,?_,?_,h.places⟩,?_⟩
  · simpa only [State.unshare,List.map_map,Function.comp_def] using h.owners
  · intro x mem
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp mem
    exact h.live y hy
  · intro x mem
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp mem
    exact (h.sane y hy).same rfl rfl rfl
  · rintro id (hit | hit)
    · exact .inr (List.mem_append_right _ hit)
    · exact .inr (List.mem_append_left _ hit)

-- One share is replaced, for an open window. Its old segments stay or are released.
private theorem setShare_good (h : Sound s) {o w} {x : Shm.Share lim} {gone : List UInt32}
    (mem : w ∈ s.slots) (own : w.owner = o) (up : w.closing = false) (sane : Sane x)
    (kept : ∀ y, (o,y) ∈ s.shares → y.refused = false → ∀ k ∈ y.handles,
      k.id ∈ gone ∨ (x.refused = false ∧ k ∈ x.handles)) :
    Good s (State.setShare {s with released := s.released ++ gone} o x) := by
  refine ⟨⟨⟨h.counted.jobs,h.counted.tickets,h.counted.deferred,h.counted.tables,h.counted.shared,h.counted.recent⟩,h.unique,h.fresh,h.known,h.ending,?_,?_,?_,h.places⟩,?_⟩
  · simp only [State.setShare,List.map_cons,List.nodup_cons]
    refine ⟨?_,h.owners.sublist (List.filter_sublist.map _)⟩
    rintro hit
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp hit
    simpa [eq] using (List.mem_filter.mp hy).2
  · intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨w,mem,own,up⟩
    · exact h.live y (List.mem_filter.mp hy).1
  · intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact sane
    · exact h.sane y (List.mem_filter.mp hy).1
  · rintro id (hit | hit)
    · obtain ⟨y,hy,no,k,hk,eq⟩ := mem_segments.mp hit
      by_cases same : y.1 = o
      · subst same
        rcases kept y.2 hy no k hk with a | ⟨a,b⟩
        · exact .inr (List.mem_append_right _ (eq ▸ a))
        · exact .inl (mem_segments.mpr ⟨_,List.mem_cons_self,a,k,b,eq⟩)
      · exact .inl (mem_segments.mpr
          ⟨y,List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hy,by simpa using same⟩),no,k,hk,eq⟩)
    · exact .inr (List.mem_append_left _ hit)

private theorem lookup_share {l : List (Owner × Shm.Share lim)} (unique : (l.map Prod.fst).Nodup)
    {o x} (mem : (o,x) ∈ l) : l.lookup o = some x := by
  induction l with
  | nil => contradiction
  | cons y l ih =>
    obtain ⟨p,z⟩ := y
    rw [List.map_cons,List.nodup_cons] at unique
    rw [List.lookup_cons]
    rcases List.mem_cons.mp mem with eq | there
    · cases eq; simp
    · have : (o == p) = false := by
        rw [beq_eq_false_iff_ne]
        intro same
        exact unique.1 (List.mem_map.mpr ⟨(o,x),there,same⟩)
      rw [this]
      exact ih unique.2 there

private theorem share_mem {l : List (Owner × Shm.Share lim)} {o x} (hit : l.lookup o = some x) :
    (o,x) ∈ l := by
  induction l with
  | nil => contradiction
  | cons y l ih =>
    obtain ⟨p,z⟩ := y
    rw [List.lookup_cons] at hit
    split at hit
    · rename_i eq
      cases hit
      exact eq_of_beq eq ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih hit)

private theorem sane_empty : Sane (lim := lim) .empty := ⟨Nat.zero_le _,fun _ => ⟨rfl,rfl⟩⟩

private theorem sane_lookup (h : Sound s) (o) : Sane ((s.shares.lookup o).getD .empty) := by
  cases hit : s.shares.lookup o with
  | none => exact sane_empty
  | some x => exact h.sane _ (share_mem hit)

-- The share of a window is replaced by one with the same segments.
private theorem reshare_good (h : Sound s) {o} {x y : Shm.Share lim} (hit : s.shares.lookup o = some y)
    (sane : Sane x) (a : x.handles = y.handles) (b : x.refused = y.refused) :
    Good s (s.setShare o x) := by
  obtain ⟨w,mem,own,up⟩ := h.live _ (share_mem hit)
  have g := setShare_good (gone := []) h mem own up sane (by
    intro z hz no k hk
    cases (lookup_share h.owners hz).symm.trans hit
    exact .inr ⟨b.trans no,a ▸ hk⟩)
  simpa only [List.append_nil] using g

private theorem active_ok {o w} (ok : s.active o = .ok w) :
    w ∈ s.slots ∧ w.owner = o ∧ w.closing = false := by
  simp only [State.active,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  cases ok
  exact lookup_mem (by assumption)

private theorem present_quiet {o ops} (ok : s.present o ops = .ok t) : Quiet s t := by
  simp only [State.present,bind,Except.bind] at ok
  repeat' split at ok <;> try contradiction
  exact quiet_add ok (by simp [List.filterMap_map,Function.comp_def,lastJob?])

private theorem frame_ok (x : Shm.Share lim) (sane : Sane x) (w h : Nat) :
    Sane (x.frame w h).1 ∧ ∀ k ∈ x.handles, x.refused = false →
      k ∈ (x.frame w h).2 ∨ ((x.frame w h).1.refused = false ∧ k ∈ (x.frame w h).1.handles) := by
  unfold Shm.Share.frame
  split
  · exact ⟨sane,fun k hk no => .inr ⟨no,hk⟩⟩
  split
  · exact ⟨⟨sane.few,sane.bare⟩,fun k hk no => .inr ⟨no,hk⟩⟩
  · exact ⟨⟨Nat.zero_le _,fun _ => ⟨rfl,rfl⟩⟩,fun k hk no => .inl (by simpa [no] using hk)⟩

private theorem plan_ok {x y : Shm.Share lim} {target ops us} (ok : x.plan target ops = some (y,us)) :
    y.handles = x.handles ∧ y.refused = x.refused ∧ y.pool = x.pool ∧ x.pool.isNone = false := by
  unfold Shm.Share.plan at ok
  split at ok
  · contradiction
  rename_i p has
  split at ok
  · contradiction
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp ok
  split at eq <;> cases eq
  exact ⟨rfl,rfl,rfl,by simp [has]⟩

private theorem prepare_good (h : Sound s) {o ops frame} (ok : s.prepare o ops = .ok (t,frame)) :
    Good s t := by
  simp only [State.prepare,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · split at ok <;> try contradiction
    rename_i shown
    cases ok
    exact (present_quiet shown).good h
  split at ok <;> try contradiction
  rename_i w active
  obtain ⟨mem,own,up⟩ := active_ok active
  split at ok <;> try contradiction
  rename_i raster _
  have f := frame_ok _ (sane_lookup h o) raster.w raster.h
  have kept : ∀ y, (o,y) ∈ s.shares → y.refused = false → ∀ k ∈ y.handles,
      k.id ∈ (((s.shares.lookup o).getD .empty).frame raster.w raster.h).2.map Handle.id ∨
      ((((s.shares.lookup o).getD .empty).frame raster.w raster.h).1.refused = false ∧
        k ∈ (((s.shares.lookup o).getD .empty).frame raster.w raster.h).1.handles) := by
    intro y hy no k hk
    have eq := lookup_share h.owners hy
    have := f.2 k (by simpa [eq] using hk) (by simpa [eq] using no)
    exact this.imp (fun a => List.mem_map_of_mem (f := Handle.id) a) id
  split at ok
  · rename_i x us plan
    cases ok
    obtain ⟨a,b,c,d⟩ := plan_ok plan
    refine setShare_good h mem own up ⟨a ▸ f.1.few,fun e => ?_⟩ ?_
    · rw [c,d] at e; contradiction
    · intro y hy no k hk
      rw [a,b]
      exact kept y hy no k hk
  · split at ok <;> try contradiction
    rename_i u added
    split at ok <;> try contradiction
    rename_i shown
    cases ok
    have g := setShare_good h mem own up f.1 kept
    exact (g.trans ((quiet_add added (detaching_plain ..)).good g.sound)).trans
      ((present_quiet shown).good (g.sound.quiet (quiet_add added (detaching_plain ..))))

private theorem presentShared_good (h : Sound s) {f copied} (ok : s.presentShared f copied = .ok t) :
    Good s t := by
  simp only [State.presentShared,bind,Except.bind] at ok
  split at ok <;> try contradiction
  rename_i w active
  obtain ⟨mem,own,up⟩ := active_ok active
  split at ok
  · exact (quiet_add ok (by simp [List.filterMap_map,Function.comp_def,lastJob?])).good h
  · have g := unshare_good h
    have sane : Sane ((s.shares.lookup f.owner).getD .empty).abandon := by
      have k := sane_lookup h f.owner
      exact ⟨k.few,fun e => ⟨(k.bare e).1,rfl⟩⟩
    have r := setShare_good (gone := []) (s := s.unshare) (o := f.owner) g.sound mem own up sane (by
      intro y hy no
      obtain ⟨z,_,eq⟩ := List.mem_map.mp hy
      rw [← (Prod.mk.inj eq).2] at no
      contradiction)
    simp only [List.append_nil] at r
    exact (g.trans r).trans ((present_quiet ok).good r.sound)

private theorem revoke_same (h : Sound s) {w} (mem : w ∈ s.slots) (gone : List UInt32)
    (kept : ∀ y, (w.owner,y) ∈ s.shares → y.refused = false → ∀ k ∈ y.handles, k.id ∈ gone)
    (add : t = {s with
      jobs := t.jobs,shares := s.shares.filter (·.1 != w.owner),released := s.released ++ gone
      ticker := t.ticker,selections := t.selections,drops := t.drops,client := t.client})
    (few : t.jobs.length ≤ lim.eventQueue ∧ ∀ j ∈ t.jobs, j.op.payload ≤ lim.displayReply)
    (ends : ∀ o, Ending t o → Ending s o ∨ o = w.owner) :
    Good s (t.replace {w with closing := true}) := by
  have slots : (t.replace {w with closing := true}).slots =
      s.slots.map fun v => if w.owner == v.owner then {w with closing := true} else v := by
    rw [add]; rfl
  have own : (t.replace {w with closing := true}).slots.map (·.owner) = s.slots.map (·.owner) := by
    rw [slots,List.map_map]
    apply List.map_congr_left
    intro v _
    simp only [Function.comp_apply]
    split
    · exact eq_of_beq (by assumption)
    · rfl
  have opening : (t.replace {w with closing := true}).opening = s.opening := by rw [add]; rfl
  have shares : (t.replace {w with closing := true}).shares = s.shares.filter (·.1 != w.owner) := by
    rw [add]; rfl
  have released : (t.replace {w with closing := true}).released = s.released ++ gone := by rw [add]; rfl
  have latest : (t.replace {w with closing := true}).latest = s.latest := by rw [add]; rfl
  have recent : (t.replace {w with closing := true}).recent = s.recent := by rw [add]; rfl
  have there : w.owner ∈ s.slots.map (·.owner) := List.mem_map_of_mem mem
  have places := h.places
  refine ⟨⟨⟨few,?_,?_,?_,?_,?_⟩,own ▸ h.unique,?_,?_,?_,?_,?_,?_,by rw [opening,slots,List.length_map]; exact places⟩,?_⟩
  · rw [add]; exact h.counted.tickets
  · rw [add]; exact h.counted.deferred
  · rw [add]; exact h.counted.tables
  · rw [add]; exact h.counted.shared.replaced (next := {w with closing := true}) mem (.inr rfl)
  · rw [recent]; exact h.counted.recent
  · intro o eq
    rw [opening] at eq
    refine ⟨own ▸ (h.fresh o eq).1,fun e => ?_⟩
    rcases ends o e with e | rfl
    · exact (h.fresh o eq).2 e
    · exact (h.fresh _ eq).1 there
  · intro o c
    rw [own,opening] at c
    have k : Known s o := by
      rcases c with c | c | c
      · exact h.known o (.inl c)
      · rcases ends o c with e | rfl
        · exact h.known o (.inr (.inl e))
        · exact h.known _ (.inl there)
      · exact h.known o (.inr (.inr c))
    unfold Known at k ⊢
    rwa [latest,recent]
  · intro o e v hv eq
    rw [slots] at hv
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
    split at eq
    · rename_i hit; simp only [hit,↓reduceIte]
    · rename_i miss
      simp only [miss]
      rcases ends o e with e | rfl
      · exact h.ending o e x hx eq
      · exact absurd (beq_iff_eq.mpr eq.symm) miss
  · rw [shares]
    exact h.owners.sublist (List.filter_sublist.map _)
  · intro x hx
    rw [shares] at hx
    obtain ⟨hx,ne⟩ := List.mem_filter.mp hx
    obtain ⟨v,hv,a,b⟩ := h.live x hx
    refine ⟨v,?_,a,b⟩
    rw [slots]
    refine List.mem_map.mpr ⟨v,hv,?_⟩
    rw [ite_eq_right]
    intro same
    rw [bne_iff_ne] at ne
    exact ne (a.symm.trans (eq_of_beq same).symm)
  · intro x hx
    rw [shares] at hx
    exact h.sane x (List.mem_filter.mp hx).1
  · rintro id (hit | hit)
    · obtain ⟨y,hy,no,k,hk,eq⟩ := mem_segments.mp hit
      by_cases same : y.1 = w.owner
      · refine .inr ?_
        rw [released]
        exact List.mem_append_right _ (eq ▸ kept y.2 (by rw [← same]; exact hy) no k hk)
      · refine .inl (mem_segments.mpr ⟨y,?_,no,k,hk,eq⟩)
        rw [shares]
        exact List.mem_filter.mpr ⟨hy,by simpa using same⟩
    · refine .inr ?_
      rw [released]
      exact List.mem_append_left _ hit

private theorem release_good (h : Sound s) {w} (mem : w ∈ s.slots) (ok : s.release w = .ok t) :
    Good s t := by
  simp only [State.release,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i u added
  cases ok
  obtain ⟨eq,fits⟩ := add_ok added
  refine revoke_same h mem _ ?_ (by rw [eq]) ?_ ?_
  · intro y hy no k hk
    rw [lookup_share h.owners hy]
    simpa [no] using ⟨k,hk,rfl⟩
  · refine (Counted.add (s := {s with
      client := _,selections := _,drops := _,shares := _,released := _,ticker := _}) ?_ added).jobs
    exact ⟨h.counted.jobs,h.counted.tickets,h.counted.deferred,h.counted.tables,h.counted.shared,h.counted.recent⟩
  · intro o e
    rcases ending_add added o e with e | e
    · exact .inl e
    · refine .inr ?_
      rw [List.filterMap_append,List.filterMap_append,detaching_plain] at e
      have none : (unpace s w).filterMap lastJob? = [] := by unfold unpace; split <;> rfl
      rw [none] at e
      simpa [List.filterMap_cons,lastJob?,ending?,wait] using e

private theorem cleanup_good (h : Sound s) (ok : s.cleanup = .ok t) : Good s t := by
  unfold State.cleanup at ok
  split at ok
  · cases ok; exact (Quiet.refl s).good h
  split at ok
  · rename_i eq
    exact release_good h (by rw [eq]; exact List.mem_cons_self) ok
  exact (quiet_add ok (by
    rw [List.filterMap_append,List.filterMap_map]
    simp [Function.comp_def,lastJob?,ending?,wait])).good h

private theorem close_good (h : Sound s) (ok : s.close = .ok t) : Good s t := by
  simp only [State.close,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  · cases ok; exact (Quiet.refl s).good h
  · rename_i u added
    have k := (quiet_add added (by
      rw [List.filterMap_map]
      simp [Function.comp_def,lastJob?])).good h
    refine k.trans (Good.trans ?_ (cleanup_good ?_ ok))
    · exact Quiet.good ⟨rfl,rfl,rfl,rfl,rfl,rfl,fun _ => id,
        fun h => ⟨h.jobs,h.tickets,Nat.zero_le _,h.tables,h.shared,h.recent⟩⟩ k.sound
    · exact k.sound.quiet ⟨rfl,rfl,rfl,rfl,rfl,rfl,fun _ => id,
        fun h => ⟨h.jobs,h.tickets,Nat.zero_le _,h.tables,h.shared,h.recent⟩⟩

private theorem closeWindow_good (h : Sound s) {o} (ok : s.closeWindow o = .ok t) : Good s t := by
  simp only [State.closeWindow,bind,Except.bind] at ok
  split at ok <;> try contradiction
  exact release_good h (active_ok (by assumption)).1 ok

private theorem update_quiet (h : Sound s) {o title options} (ok : s.update o title options = .ok t) :
    Quiet s t := by
  simp only [State.update,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i w active
  obtain ⟨mem,_,_⟩ := active_ok active
  repeat' split at ok <;> try contradiction
  all_goals
    rename_i u added
    cases ok
    have k := quiet_add added (properties_plain ..)
    have eq := (add_ok added).1
    exact k.trans (quiet_replace (k.unique h.unique) (w := w) (by rw [eq]; exact mem) ⟨rfl,.inr rfl⟩)

private theorem openWindow_good (h : Sound s) {o title options}
    (ok : s.openWindow o title options = .ok t) : Good s t := by
  simp only [State.openWindow,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i new
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.contains_iff_mem,
    List.any_eq_true,not_or,not_and,not_exists] at new
  obtain ⟨⟨late,unused⟩,apart⟩ := new
  have unknown : ¬ Known s o := by
    rintro (a | ⟨a,b⟩)
    · exact late a
    · exact unused a b
  have more : ∀ v (l : List WindowKey), (s.latest = o.birth → l = s.recent) → Known s v →
      v.birth < o.birth ∨ (v.birth = o.birth ∧ v.key ∈ o.key :: l) := by
    rintro v l same (a | ⟨a,b⟩)
    · exact .inl (by omega)
    · by_cases eq : s.latest = o.birth
      · exact .inr ⟨a.trans eq,List.mem_cons_of_mem _ (same eq ▸ b)⟩
      · exact .inl (by omega)
  repeat' split at ok <;> try contradiction
  all_goals
    rename_i u added _
    cases ok
    have ends : ∀ v, Ending u v → Ending s v := fun v e =>
      (ending_add added v e).resolve_right (by simp [lastJob?])
    have count := h.counted.add added
    obtain ⟨rfl,_⟩ := add_ok added
    have few := (Limits.check_eq_ok_iff ..).mp ‹lim.check .eventQueue (_ + 1) = .ok _›
    refine ⟨⟨⟨count.jobs,count.tickets,count.deferred,count.tables,count.shared,?_⟩,h.unique,?_,?_,
      fun v e => h.ending v (ends v e),h.owners,h.live,h.sane,by
        simp only [Option.map_some,Option.toList_some,List.length_cons,List.length_nil]; omega⟩,fun _ => id⟩
    · by_cases eq : (s.latest == o.birth) = true
      all_goals
        simp only [eq,ite_true,ite_false,Bool.false_eq_true] at few ⊢
        first | exact few | contradiction
    · intro v eq
      cases eq
      refine ⟨fun hit => ?_,fun e => unknown (h.known o (.inr (.inl (ends o e))))⟩
      exact unknown (h.known o (.inl hit))
    · intro v c
      rcases c with c | c | c
      · exact more v _ (fun e => by simp_all) (h.known v (.inl c))
      · exact more v _ (fun e => by simp_all) (h.known v (.inr (.inl (ends v c))))
      · cases c
        exact .inr ⟨rfl,List.mem_cons_self⟩

private theorem takeScale_quiet (h : Sound s) {o v} (ok : s.takeScale = some (t,o,v)) : Quiet s t := by
  simp only [State.takeScale,bind,Option.bind,pure] at ok
  repeat' split at ok <;> try contradiction
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i found
  cases ok
  exact quiet_replace h.unique (lookup_mem found).1 ⟨rfl,.inr rfl⟩

private theorem installScale_quiet (h : Sound s) (o v) : Quiet s (s.installScale o v) := by
  simp only [State.installScale,Id.run]
  split
  · split
    · exact .refl _
    · rename_i found _
      exact quiet_replace h.unique (lookup_mem found).1 ⟨rfl,.inr rfl⟩
  · exact .refl _

private theorem quiet_client (c) (sel) (dr) :
    Quiet s {s with client := c,selections := sel,drops := dr} :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,fun _ => id,fun h => ⟨h.jobs,h.tickets,h.deferred,h.tables,h.shared,h.recent⟩⟩

private theorem local_good (h : Sound s) (step : LocalStep s t) :
    Good s t := by
  cases step with
  | size => exact Quiet.good ⟨rfl,rfl,rfl,rfl,rfl,rfl,fun _ => id,
      fun h => ⟨h.jobs,h.tickets,h.deferred,h.tables,h.shared,h.recent⟩⟩ h
  | openWindow ok => exact openWindow_good h ok
  | update ok => exact (update_quiet h ok).good h
  | takeScale ok => exact (takeScale_quiet h ok).good h
  | installScale o v => exact (installScale_quiet h o v).good h
  | withdrawClaim n => exact (quiet_client s.client _ s.drops).good h
  | submitSelection ok =>
    simp only [State.submitSelection,bind,Except.bind,pure,Except.pure] at ok
    repeat' split at ok <;> try contradiction
    all_goals cases ok; exact (quiet_client s.client _ s.drops).good h
  | takeSelection ok =>
    simp only [State.takeSelection,bind,Option.bind,pure] at ok
    repeat' split at ok <;> try contradiction
    all_goals cases ok; exact (quiet_client s.client _ s.drops).good h
  | prepare ok => exact prepare_good h ok
  | presentShared ok => exact presentShared_good h ok
  | startPacing ok =>
    unfold State.startPacing at ok
    repeat' split at ok
    all_goals first
      | (cases ok; exact (Quiet.refl s).good h)
      | exact (quiet_add ok (by rfl)).good h
  | requestRefresh ok =>
    unfold State.requestRefresh at ok
    repeat' split at ok
    all_goals first
      | (cases ok; exact (Quiet.refl s).good h)
      | exact (quiet_add ok (by rfl)).good h

private theorem put_ok {x y : Shm.Share lim} {p n} (ok : x.put p n = .ok y) (sane : Sane x) :
    Sane y ∧ y.handles = x.handles ∧ y.refused = x.refused := by
  unfold Shm.Share.put at ok
  split at ok
  · split at ok
    · cases ok
      exact ⟨⟨sane.few,fun e => by cases e⟩,rfl,rfl⟩
    · contradiction
  · contradiction

private theorem popped {j tail} (jobs : s.jobs = j :: tail) (c) :
    Quiet s {s with jobs := tail,client := c} :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,fun o => Or.imp (fun e => by
      rw [jobs,List.filterMap_cons]
      split
      · exact e
      · exact List.mem_cons_of_mem _ e) id,
    fun h => ⟨by
        have := h.jobs
        rw [jobs] at this
        exact ⟨Nat.le_of_succ_le this.1,fun j mem => this.2 j (List.mem_cons_of_mem _ mem)⟩,h.tickets,h.deferred,
      h.tables,h.shared,h.recent⟩⟩

private theorem advance_good (h : Sound s) {j tail w} (jobs : s.jobs = j :: tail)
    (ok : State.advance {s with jobs := tail} j w = .ok t) : Good s t := by
  have q := popped jobs w.state
  have g := q.good h
  unfold State.advance at ok
  simp only [bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · cases ok; exact g
  · rename_i ticket after
    split at ok <;> try contradiction
    rename_i fits
    have fits := (Limits.check_eq_ok_iff ..).mp fits
    cases ok
    refine Quiet.good ⟨rfl,rfl,rfl,rfl,rfl,rfl,?_,fun h => ⟨(q.counted h).jobs,by
      simpa [Limits.get] using fits,h.deferred,h.tables,h.shared,h.recent⟩⟩ h
    rintro o (e | e)
    · exact q.ending o (.inl e)
    · rw [List.filterMap_cons] at e
      split at e
      · exact .inr e
      · rename_i v eq
        rcases List.mem_cons.mp e with rfl | e
        · refine .inl ?_
          rw [jobs]
          exact List.mem_filterMap.mpr ⟨j,List.mem_cons_self,by simp only [lastJob?,after]; exact eq⟩
        · exact .inr e
  · split at ok <;> try contradiction
    rename_i c _
    refine g.trans (Quiet.good (Quiet.trans ?_ (reload_quiet ok)) g.sound)
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,fun _ => id,fun h => ⟨h.jobs,h.tickets,h.deferred,h.tables,h.shared,h.recent⟩⟩
  · split at ok <;> try contradiction
    exact g.trans ((quiet_add ok rfl).good g.sound)
  · repeat' split at ok <;> try contradiction
    refine g.trans ((quiet_add ok ?_).good g.sound)
    rw [List.filterMap_append,properties_plain]
    rfl
  · split at ok <;> try contradiction
    rename_i share found
    split at ok <;> try contradiction
    rename_i x put
    cases ok
    obtain ⟨sane,a,b⟩ := put_ok put (g.sound.sane _ (share_mem found))
    exact g.trans (reshare_good g.sound found sane a b)
  · split at ok <;> try contradiction
    cases ok
    exact g.trans (Quiet.good ⟨rfl,rfl,rfl,rfl,rfl,rfl,fun _ => id,
      fun h => ⟨h.jobs,h.tickets,h.deferred,h.tables,h.shared,h.recent⟩⟩ g.sound)
  · split at ok <;> try contradiction
    rename_i a opening
    cases ok
    have k := g.sound
    have new := k.fresh a.owner (by rw [show State.opening {s with jobs := tail,client := w.state} = _ from opening]; rfl)
    refine g.trans ⟨⟨⟨k.counted.jobs,k.counted.tickets,k.counted.deferred,k.counted.tables,?_,k.counted.recent⟩,?_,?_,?_,?_,k.owners,?_,k.sane,?_⟩,
      fun _ => id⟩
    · intro v hv
      rcases List.mem_append.mp hv with hv | hv
      · exact k.counted.shared v hv
      · rw [List.mem_singleton.mp hv]; exact .inr rfl
    · simp only [List.map_append,List.map_cons,List.map_nil]
      rw [List.nodup_append]
      refine ⟨k.unique,by simp,?_⟩
      intro x hx y hy eq
      rw [List.mem_singleton.mp hy] at eq
      exact new.1 (eq ▸ hx)
    · intro o eq; contradiction
    · intro o c
      refine k.known o ?_
      rcases c with c | c | c
      · simp only [List.map_append,List.map_cons,List.map_nil,List.mem_append,List.mem_singleton] at c
        rcases c with c | rfl
        · exact .inl c
        · exact .inr (.inr (by rw [show State.opening {s with jobs := tail,client := w.state} = _ from opening]; rfl))
      · exact .inr (.inl c)
      · contradiction
    · intro o e v hv eq
      rcases List.mem_append.mp hv with hv | hv
      · exact k.ending o e v hv eq
      · rw [List.mem_singleton.mp hv] at eq
        exact absurd e (eq ▸ new.2)
    · intro x hx
      obtain ⟨v,hv,r⟩ := k.live x hx
      exact ⟨v,List.mem_append_left _ hv,r⟩
    · have := k.places
      rw [show State.opening {s with jobs := tail,client := w.state} = _ from opening] at this
      simpa using this

private theorem poll_good (h : Sound s) {w} (ok : s.poll = .ok (some w)) : Good s w.state := by
  simp only [State.poll,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · cases ok
  split at ok
  case h_2 => cases ok
  rename_i job tail jobs
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok
  case h_2 => cases ok
  rename_i sent _
  split at ok
  · cases ok
    exact (quiet_client sent.state s.selections s.drops).good h
  split at ok <;> try contradiction
  rename_i next moved
  cases ok
  exact advance_good h jobs moved

private theorem loop_count {α β : Type} {xs : List α} {init result : β}
    {f : α → β → Result (ForInStep β)} (P : Nat → β → Prop) {n} (base : P n init)
    (ok : forIn xs init f = .ok result)
    (step : ∀ n item a out, P n a → f item a = .ok out → ∃ b, out = .yield b ∧ P (n+1) b) :
    P (n+xs.length) result := by
  induction xs generalizing init n with
  | nil => cases ok; exact base
  | cons x xs ih =>
    simp only [List.forIn_cons,bind,Except.bind] at ok
    split at ok <;> try contradiction
    rename_i out pass
    obtain ⟨b,rfl,good⟩ := step n x init out base pass
    have := ih good ok
    rwa [List.length_cons,Nat.add_comm xs.length,← Nat.add_assoc]

private theorem attachWith_good (h : Sound s) {ext o share a} (found : s.shares.lookup o = some share)
    (ok : s.attachWith ext o share = .ok a) :
    Good s a.state ∧ (share.wants = true → ∀ b ∈ a.blocks, b.segment ∈ a.state.segments) := by
  simp only [State.attachWith,bind,Except.bind,pure,Except.pure,
    Std.Legacy.Range.forIn_eq_forIn_range'] at ok
  split at ok <;> try contradiction
  rename_i last loop
  have made := loop_count
    (fun n (v : Client.State lim × ByteArray × Array (Handle × Nat) × Array Shm.Block) =>
      v.2.2.1.size = n ∧ v.2.2.2.toList.map (·.segment) = v.2.2.1.toList.map (·.1.id)) (n := 0)
    ⟨rfl,rfl⟩ loop (by
      intro n item a out before step
      repeat' split at step <;> try contradiction
      all_goals cases step
      refine ⟨_,rfl,?_,?_⟩
      · simp [before.1]
      · simp [before.2])
  repeat' split at ok <;> try contradiction
  rename_i sent _ _ pool _
  cases ok
  obtain ⟨w,mem,own,up⟩ := h.live _ (share_mem found)
  have q : Quiet s {s with client := sent.state} := quiet_client sent.state s.selections s.drops
  have k := h.quiet q
  have sane := h.sane _ (share_mem found)
  have few : (last.2.2.1.toList.map Prod.fst).length ≤ Shm.segments := by
    have := made.1
    simp only [List.length_map,Array.length_toList,this]
    simp [Std.Legacy.Range.size]
  refine ⟨(q.good h).trans ?_,?_⟩
  · have g := setShare_good (gone := []) (x := share.attach
        (last.2.2.1.foldl (fun p x => p.attach x.1.id x.2) pool) (last.2.2.1.toList.map Prod.fst))
      k (o := o) mem own up ?_ ?_
    · simpa only [List.append_nil] using g
    · unfold Shm.Share.attach
      split
      · exact ⟨few,fun e => by cases e⟩
      · exact sane
    · intro y hy no j hj
      cases (lookup_share h.owners hy).symm.trans found
      unfold Shm.Share.attach
      split
      · rename_i bare
        simp only [Bool.and_eq_true] at bare
        rw [(sane.bare bare.1).1] at hj
        contradiction
      · exact .inr ⟨no,hj⟩
  · intro wants b hb
    simp only [Shm.Share.wants,Bool.and_eq_true,Bool.not_eq_true'] at wants
    have bare := sane.bare wants.1.1
    refine mem_segments.mpr ⟨_,List.mem_cons_self,?_⟩
    have eq (p : Shm.Pool lim) (hs : List Handle) : (share.attach p hs).refused = share.refused ∧
        (share.attach p hs).handles = hs := by
      unfold Shm.Share.attach
      rw [ite_eq_left]
      · exact ⟨rfl,rfl⟩
      · simp [wants.1.1,show share.pending = [] from bare.2]
    refine ⟨(eq _ _).1.trans wants.1.2,?_⟩
    rw [(eq _ _).2]
    have hit : b.segment ∈ last.2.2.1.toList.map (·.1.id) := made.2 ▸ List.mem_map_of_mem hb
    obtain ⟨x,hx,same⟩ := List.mem_map.mp hit
    exact ⟨x.1,List.mem_map_of_mem hx,same⟩

/-- The batch that hands over the segments of one window is ten words long at most. -/
theorem attach_size (s : State lim) (o : Owner) :
    (s.attach o).bytes.size ≤ 40 ∧ (s.attach o).blocks.length ≤ Shm.segments := by
  unfold State.attach
  dsimp only
  split
  case h_2 => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  rename_i a ok
  split at ok <;> try contradiction
  simp only [State.attachWith,bind,Except.bind,pure,Except.pure,
    Std.Legacy.Range.forIn_eq_forIn_range'] at ok
  split at ok <;> try contradiction
  rename_i last loop
  have made := loop_count
    (fun n (v : Client.State lim × ByteArray × Array (Handle × Nat) × Array Shm.Block) =>
      v.2.1.size ≤ 16*n ∧ v.2.2.2.size = n) (n := 0)
    ⟨Nat.le_refl _,rfl⟩ loop (by
      intro n item a out before step
      split at step <;> try contradiction
      split at step <;> try contradiction
      rename_i sent
      split at step <;> try contradiction
      rename_i made
      cases step
      refine ⟨_,rfl,?_,by simp [before.2]⟩
      have := Client.State.issue_attach_size sent (by rw [made]; rfl)
      have := before.1
      simp only [ByteArray.size_append]
      omega)
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i sent
  split at ok <;> try contradiction
  cases ok
  have := Client.State.issue_fence_size sent
  have size := made.1
  have count := made.2
  simp only [List.length_range',Std.Legacy.Range.size,Shm.segments] at size count
  simp only [ByteArray.size_append,Array.length_toList,Shm.segments]
  omega

/-- The segments of one window together have at most four bytes for each pixel of a square with the
largest side. -/
theorem attach_memory (s : State lim) (o : Owner) :
    ((s.attach o).blocks.map (·.size)).sum ≤ 4*lim.side*lim.side := by
  unfold State.attach
  dsimp only
  split
  case h_2 => exact Nat.zero_le _
  rename_i a ok
  split at ok <;> try contradiction
  rename_i ext share _ _
  simp only [State.attachWith,bind,Except.bind,pure,Except.pure,
    Std.Legacy.Range.forIn_eq_forIn_range'] at ok
  split at ok <;> try contradiction
  rename_i last loop
  have made := loop_count
    (fun n (v : Client.State lim × ByteArray × Array (Handle × Nat) × Array Shm.Block) =>
      v.2.2.1.size = n ∧ (v.2.2.2.toList.map (·.size)).sum = n*(4*share.width*share.height)) (n := 0)
    ⟨rfl,by simp⟩ loop (by
      intro n item a out before step
      repeat' split at step <;> try contradiction
      all_goals cases step
      refine ⟨_,rfl,by simp [before.1],?_⟩
      simp only [Array.toList_push,List.map_append,List.map_cons,List.map_nil,List.sum_append,
        List.sum_cons,List.sum_nil,before.2,Nat.succ_mul,Nat.add_zero])
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i pool create
  cases ok
  have size : pool.slots.length = last.2.2.1.size ∧ pool.bytes = 4*share.width*share.height := by
    simp only [Shm.Pool.create,bind,Except.bind,pure,Except.pure] at create
    repeat' split at create
    all_goals first | contradiction | (cases create; exact ⟨by simp,rfl⟩)
  have budget := pool.budget.1
  rw [size.1,size.2,made.1,← made.2] at budget
  exact budget

/-- A batch of the settings watch keeps to the display limit. -/
theorem settings_size {b : ByteArray} (ok : s.pollSettings = .ok (some (t,b))) :
    b.size ≤ lim.displayReply := by
  simp only [State.pollSettings,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; done) | skip
  rename_i poll
  cases ok
  exact Client.State.pollSettings_size poll

private theorem attach_good (h : Sound s) (o) : Good s (s.attach o).state := by
  unfold State.attach
  dsimp only
  split
  · rename_i ok
    split at ok <;> try contradiction
    exact (attachWith_good h (by assumption) ok).1
  · exact unshare_good h

/-- What the host is asked to make for a window that is ready for it, the window then holds. -/
private theorem attach_blocks (h : Sound s) {o} (ready : s.attachable? = some o) {b : Shm.Block}
    (mem : b ∈ (s.attach o).blocks) : b.segment ∈ (s.attach o).state.segments := by
  have wants : ∃ share, s.shares.lookup o = some share ∧ share.wants = true := by
    simp only [State.attachable?,bind,Option.bind_eq_some_iff,Option.map_eq_some_iff] at ready
    obtain ⟨_,_,x,found,rfl⟩ := ready
    have p := List.find?_some found
    simp only [Bool.and_eq_true] at p
    exact ⟨x.2,lookup_share h.owners (List.mem_of_find?_eq_some found),p.1⟩
  obtain ⟨share,found,wants⟩ := wants
  unfold State.attach at mem ⊢
  dsimp only at mem ⊢
  split at mem
  · rename_i a ok
    split at ok <;> try contradiction
    rename_i hit
    cases found.symm.trans hit
    exact (attachWith_good h hit ok).2 wants b mem
  · contradiction

private theorem snapshot_quiet {n data} (small : (Reply.mk 0 (.randr (.monitors data))).size ≤ lim.displayReply)
    (ok : s.snapshot n data = .ok t) : Quiet s t := by
  simp only [State.snapshot,pure,Except.pure] at ok
  split at ok <;> try contradiction
  have k := quiet_tickets (s := s) (·.1 != n)
  have q : Quiet s {s with tickets := s.tickets.filter (·.1 != n),monitorRead := .idle} :=
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,k.ending,fun h => let c := k.counted h; ⟨c.jobs,c.tickets,c.deferred,c.tables,c.shared,c.recent⟩⟩
  repeat' split at ok
  · cases ok; exact q
  · exact q.trans (invalidate_quiet ok)
  · refine q.trans (Quiet.trans ?_ (discover_quiet ok))
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,fun _ => id,fun h => ⟨h.jobs,h.tickets,h.deferred,
      h.tables.outputs small,h.shared,h.recent⟩⟩
  · cases ok
    refine q.trans ⟨by simp [List.map_map,Function.comp_def,face,State.reconsider],rfl,rfl,rfl,rfl,rfl,
      fun _ => id,fun h => ⟨h.jobs,h.tickets,h.deferred,
      h.tables.outputs small,
      Shared.mapped _ h.shared (fun _ _ => .inr rfl),h.recent⟩⟩

private theorem install_quiet {r mods} (here : s.refresh = some r) (ok : s.install r mods = .ok t) : Quiet s t := by
  simp only [State.install,pure,Except.pure] at ok
  have q : Quiet s {s with refresh := none} :=
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,fun _ => id,fun h => ⟨h.jobs,h.tickets,h.deferred,
      h.tables.renew h.tables.keymap,h.shared,h.recent⟩⟩
  repeat' split at ok <;> try contradiction
  · cases ok; exact q
  · exact q.trans (reload_quiet ok)
  · rename_i got _ _ _ _ made
    cases ok
    refine ⟨by simp [List.map_map,Function.comp_def,face],rfl,rfl,rfl,rfl,rfl,
      fun _ => id,fun h => ⟨h.jobs,h.tickets,h.deferred,h.tables.renew ?_,?_,h.recent⟩⟩
    · intro k has
      rw [← Option.some.inj has]
      exact State.table_bytes made (h.tables.keys r _ here got) fun m has => h.tables.symbols r m here has
    · intro w mem
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp mem
      exact .inr rfl

-- Every answer but the one that confirms the end of a window.
private theorem answer_quiet (h : Sound s) {ticket data} (small : (Reply.mk 0 data).size ≤ lim.displayReply)
    (other : ending? ticket = none)
    (ok : s.answer ticket data = .ok t) : Quiet s t := by
  cases ticket
  case retire => contradiction
  case xkb => exact settle_quiet ok
  case modifiers =>
    simp only [State.answer] at ok
    split at ok <;> try contradiction
    exact install_quiet ‹_› ok
  case origin =>
    simp only [State.answer,pure,Except.pure] at ok
    split at ok
    case h_2 => cases ok; exact .refl _
    rename_i found
    have mem := (lookup_mem found).1
    repeat' split at ok <;> try contradiction
    · cases ok; exact .refl _
    · refine locate_quiet h.unique mem ?_ ok; exact ⟨rfl,.inr rfl⟩
    · cases ok; exact quiet_replace h.unique mem ⟨rfl,.inr rfl⟩
  case keys =>
    simp only [State.answer,pure,Except.pure] at ok
    split at ok <;> try contradiction
    rename_i r here
    cases ok
    refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,fun _ => id,fun h => ⟨h.jobs,h.tickets,h.deferred,
      ⟨h.tables.keymap,?_,?_,h.tables.monitors⟩,h.shared,h.recent⟩⟩
    · intro r' x some_ has; cases some_; cases has; exact small
    · intro r' x some_ has; cases some_; exact h.tables.symbols r x here has
  case symbols =>
    simp only [State.answer,pure,Except.pure] at ok
    split at ok <;> try contradiction
    rename_i r here
    repeat' split at ok <;> try contradiction
    all_goals cases ok
    all_goals first
      | exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,fun _ => id,fun h => ⟨h.jobs,h.tickets,h.deferred,h.tables,h.shared,h.recent⟩⟩
      | skip
    refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,fun _ => id,fun h => ⟨h.jobs,h.tickets,h.deferred,
      ⟨h.tables.keymap,?_,?_,h.tables.monitors⟩,h.shared,h.recent⟩⟩
    · intro r' x some_ has; cases some_; exact h.tables.keys r x here has
    · intro r' x some_ has; cases some_; cases has; exact Nat.le_trans (Nat.le_add_left _ 40) small
  case atoms =>
    simp only [State.answer,bind,Except.bind,pure,Except.pure] at ok
    have start {u v : State lim} {w} (ok : u.add (({op := Client.queryBig} ::
        (if u.config.xkb then [{op := Client.queryKeyboard}] else []) : List Job) ++
          [wait w .dpi]) = .ok v) : Quiet u v := quiet_add ok (by split <;> rfl)
    repeat' split at ok <;> try contradiction
    all_goals first
      | (rename_i a _ _ _ b _
         have k := (start a).trans (quiet_add b rfl)
         first
           | (cases ok; exact (quiet_client _ s.selections s.drops).trans k)
           | exact (quiet_client _ s.selections s.drops).trans (k.trans (quiet_add ok rfl)))
      | (rename_i a _ _
         have k := start a
         first
           | (cases ok; exact (quiet_client _ s.selections s.drops).trans k)
           | exact (quiet_client _ s.selections s.drops).trans (k.trans (quiet_add ok rfl)))
  all_goals
    simp only [State.answer,State.queryRandR,bind,Except.bind,pure,Except.pure] at ok
    repeat' split at ok <;> try contradiction
    all_goals first
      | (cases ok; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,fun _ => id,fun h => ⟨h.jobs,h.tickets,h.deferred,h.tables,h.shared,h.recent⟩⟩)
      | exact quiet_add ok rfl
      | exact discover_quiet ok
      | (refine Quiet.trans ?_ (quiet_add ok rfl)
         exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,fun _ => id,fun h => ⟨h.jobs,h.tickets,h.deferred,h.tables,h.shared,h.recent⟩⟩)
      | (rename_i added
         exact (quiet_add added rfl).trans (invalidate_quiet ok))
      | (simp only [throw,throwThe,MonadExceptOf.throw] at ok; contradiction)
      | trace_state

private theorem lookup_ticket {l : List (Nat × Ticket)} {n x} (hit : l.lookup n = some x) :
    (n,x) ∈ l := by
  induction l with
  | nil => contradiction
  | cons y l ih =>
    obtain ⟨p,z⟩ := y
    rw [List.lookup_cons] at hit
    split at hit
    · rename_i eq
      cases hit
      exact eq_of_beq eq ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih hit)

private theorem response_good (h : Sound s) {d} (small : ∀ x, d.response = .reply x → x.size ≤ lim.displayReply)
    (ok : s.response d = .ok t) : Good s t := by
  simp only [State.response] at ok
  split at ok
  · rename_i got
    exact (snapshot_quiet (by simpa only [Reply.size] using small _ got) ok).good h
  split at ok
  case h_2 => cases ok; exact (Quiet.refl s).good h
  rename_i ticket hit
  split at ok <;> try contradiction
  have small := small _ ‹_›
  have q := quiet_tickets (s := s) (·.1 != d.state.acknowledged)
  have g := q.good h
  by_cases other : ending? ticket = none
  · exact g.trans ((answer_quiet g.sound small other ok).good g.sound)
  cases ticket <;> try (exact absurd rfl other)
  rename_i o
  simp only [State.answer] at ok
  have gone := h.ending o (.inr (List.mem_filterMap.mpr ⟨_,lookup_ticket hit,rfl⟩))
  refine g.trans (Good.trans ?_ (cleanup_good ?_ ok))
  all_goals
    have k := g.sound
    have sound : Sound {s with
        tickets := s.tickets.filter (·.1 != d.state.acknowledged)
        slots := s.slots.filter (·.owner != o),retiring := false} := by
      have sub : ∀ v, v ∈ (s.slots.filter (·.owner != o)).map (·.owner) → v ∈ s.slots.map (·.owner) :=
        fun v hv => (List.filter_sublist.map _).subset hv
      refine ⟨⟨k.counted.jobs,k.counted.tickets,k.counted.deferred,k.counted.tables,
          fun w hw => k.counted.shared w (List.mem_filter.mp hw).1,k.counted.recent⟩,
        k.unique.sublist (List.filter_sublist.map _),
        fun v e => ⟨fun hit => (k.fresh v e).1 (sub v hit),(k.fresh v e).2⟩,
        fun v c => k.known v (c.imp (sub v) id),
        fun v e w hw => k.ending v e w (List.mem_filter.mp hw).1,k.owners,?_,k.sane,
        Nat.le_trans (Nat.add_le_add_right (List.length_filter_le ..) _) k.places⟩
      intro x hx
      obtain ⟨w,hw,a,b⟩ := h.live x hx
      refine ⟨w,List.mem_filter.mpr ⟨hw,?_⟩,a,b⟩
      rw [bne_iff_ne]
      intro eq
      rw [gone w hw eq] at b
      contradiction
  · exact ⟨sound,fun _ => id⟩
  · exact sound

private theorem refusal_good (h : Sound s) (d) : Good s (s.refusal d).1 := by
  have q := quiet_tickets (s := s) (·.1 != d.state.acknowledged)
  exact (q.good h).trans (unshare_good (h.quiet q))

private theorem share_response (x : Shm.Share lim) (n) : (x.response n false).handles = x.handles ∧
    (x.response n false).refused = x.refused ∧ (x.response n false).pool.isNone = x.pool.isNone ∧
    (x.response n false).pending = x.pending := by
  unfold Shm.Share.response
  split
  · exact ⟨rfl,rfl,rfl,rfl⟩
  · rename_i p has
    simp only [Shm.Pool.response,Bool.false_and,Bool.false_eq_true,↓reduceIte]
    simp [has]

private theorem batch_good (h : Sound s) {r msg events next}
    (ok : s.receiveBatches r = .ok (.ready t msg events next)) :
    Sound t ∧ (t.client.closed = false → ∀ id, Owed s id → Owed t id) := by
  obtain ⟨c,keyed⟩ := State.batch_keyed ok
  have small : ∀ d x, msg = .response d → d.response = .reply x → x.size ≤ lim.displayReply := by
    rintro d x rfl reply
    obtain ⟨_,_,path⟩ := State.reply_path ok reply
    have valid := (Sequence.State.read_ok path.decoded).2
    unfold Sequence.Delivery.Valid at valid
    rw [reply] at valid
    obtain ⟨_,_,read⟩ := valid
    exact Reply.read_size read
  simp only [State.receiveBatches,keyed,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · rename_i closed
    cases ok
    refine ⟨⟨⟨⟨Nat.zero_le _,fun _ no => nomatch no⟩,Nat.zero_le _,Nat.zero_le _,
        .cleared h.counted.tables.keymap,.nil,h.counted.recent⟩,List.nodup_nil,?_,?_,?_,
        List.nodup_nil,?_,?_,Nat.zero_le _⟩,
      fun live => by exact absurd (closed.symm.trans live) (by simp)⟩
    · intro o e; cases e
    · intro o c
      rcases c with c | (c | c) | c <;> cases c
    · intro o e w hw; cases hw
    · intro x hx; cases hx
    · intro x hx; cases hx
  suffices Good s t from ⟨this.sound,fun _ => this.owed⟩
  have q0 : Quiet s {s with client := c} := quiet_client c s.selections s.drops
  cases msg <;> simp only at ok
  case' response =>
    split at ok
    · cases ok
      exact (q0.good h).trans (refusal_good (h.quiet q0) _)
  all_goals
    split at ok
    case' isFalse =>
      split at ok <;> try contradiction
      rename_i pair _
      have q1 : Quiet s {s with selections := pair.1,client := pair.2} := quiet_client pair.2 pair.1 s.drops
    case' isTrue =>
      have q1 : Quiet s {s with selections := s.selections,client := c} := quiet_client c s.selections s.drops
  all_goals
    split at ok <;> try contradiction
    rename_i u seen
    have q := q1.trans (observe_quiet seen)
    have k := h.quiet q
    repeat' split at ok <;> try contradiction
    all_goals cases ok
    all_goals first
      | exact q.good h
      | exact (q.trans (invalidate_quiet (by assumption))).good h
      | exact (q.trans (keyboard_quiet (by assumption))).good h
      | exact (q.trans (mapping_quiet (by assumption))).good h
      | (rename_i done
         exact (((q.trans (completion_quiet u r)).trans (unmapped_quiet _)).trans (unkeyed_quiet done)).good h)
      | (rename_i done; exact (q.trans (event_quiet k.unique done)).good h)
      | (rename_i fits
         refine Quiet.good (q.trans ?_) h
         exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,fun _ => id,fun h => ⟨h.jobs,h.tickets,by
           simpa [Limits.get] using (Limits.check_eq_ok_iff ..).mp fits,h.tables,h.shared,h.recent⟩⟩)
      | skip
  all_goals
    rename_i answered _ _ resumed
    have g (n : Nat) := (q.trans (quiet_shares (·.response n false) fun x => share_response x n)).good h
    have g := (g _).trans (response_good (g _).sound (fun x reply => small _ x rfl reply) answered)
    exact g.trans ((resume_quiet g.sound.unique resumed).good g.sound)

private theorem quiet_tick (now) : Quiet s (s.selectionTick now) := by
  simp only [State.selectionTick,SelectionWire.State.tick]
  repeat' split
  all_goals exact quiet_client _ _ _

private theorem spared_quiet (c) : Quiet s (s.spared c) := quiet_client _ s.selections s.drops

private theorem settings_good (h : Sound s) {bytes} (ok : s.pollSettings = .ok (some (t,bytes))) : Good s t := by
  simp only [State.pollSettings,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok
  all_goals exact ((quiet_client _ s.selections s.drops).good h)

private theorem selection_good (h : Sound s) {w} (ok : s.pollSelection = .ok (some w)) : Good s w.state := by
  simp only [State.pollSelection,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok
  all_goals exact ((quiet_client _ _ s.drops).good h)

private theorem xdnd_good (h : Sound s) {w} (ok : s.pollXdnd = .ok (some w)) : Good s w.state := by
  simp only [State.pollXdnd,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok
  all_goals exact ((quiet_client _ s.selections _).good h)

private theorem configure_good (h : Sound s) {owner enabled} (ok : s.setXdnd owner enabled = .ok t) : Good s t := by
  simp only [State.setXdnd,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok
  all_goals exact ((quiet_client _ s.selections _).good h)

private theorem drive_good (h : Sound s) {μ : Type} {owner repair delivery} {targets : Route.FileTargets μ lim}
    (ok : s.driveXdnd owner targets repair = some (t,delivery)) : Good s t := by
  simp only [State.driveXdnd,bind,Option.bind,pure] at ok
  repeat' split at ok <;> try contradiction
  dsimp only at ok
  split at ok <;> try contradiction
  cases ok
  exact ((quiet_client _ s.selections _).good h)

private theorem step_good (step : PacketStep s t) (h : Sound s) : Sound t ∧
    (t.client.closed = false → t = {s with released := []} ∨ ∀ id, Owed s id → Owed t id) := by
  have good {u : State lim} (g : Good s u) : Sound u ∧
      (u.client.closed = false → u = {s with released := []} ∨ ∀ id, Owed s id → Owed u id) :=
    ⟨g.sound,fun _ => .inr g.owed⟩
  cases step with
  | localCall call => exact good (local_good h call)
  | release =>
    refine ⟨⟨⟨h.counted.jobs,h.counted.tickets,h.counted.deferred,h.counted.tables,h.counted.shared,h.counted.recent⟩,h.unique,h.fresh,h.known,h.ending,
      h.owners,h.live,h.sane,h.places⟩,fun _ => .inl rfl⟩
  | batch read =>
    have g := batch_good h read
    exact ⟨g.1,fun live => .inr (g.2 live)⟩
  | paced read =>
    rcases (s.receivePaced_ok _ _ _ read).1 with read | ⟨_,d,_,_,_,_,read,_,_,_,same⟩
    · have g := batch_good h read
      exact ⟨g.1,fun live => .inr (g.2 live)⟩
    · cases same
      have k := quiet_tickets (s := s) (·.1 != d.state.acknowledged)
      exact good (Quiet.good ⟨rfl,rfl,rfl,rfl,rfl,rfl,k.ending,
        fun h => let c := k.counted h; ⟨c.jobs,c.tickets,c.deferred,c.tables,c.shared,c.recent⟩⟩ h)
  | spared | sparedPaced => exact good ((spared_quiet _).good h)
  | write ok => exact good (poll_good h ok)
  | settings ok => exact good (settings_good h ok)
  | selection ok => exact good (selection_good h ok)
  | xdnd ok => exact good (xdnd_good h ok)
  | cursor => exact good ((quiet_client _ s.selections s.drops).good h)
  | attach o => exact good (attach_good h o)
  | allowPacing | allowSharing | xdndTick =>
    exact good (Quiet.good ⟨rfl,rfl,rfl,rfl,rfl,rfl,fun _ => id,
      fun h => ⟨h.jobs,h.tickets,h.deferred,h.tables,h.shared,h.recent⟩⟩ h)
  | selectionTick now => exact good ((quiet_tick now).good h)
  | configure ok => exact good (configure_good h ok)
  | drive ok => exact good (drive_good h ok)
  | closeWindow ok => exact good (closeWindow_good h ok)
  | close ok => exact good (close_good h ok)

private theorem start_sound {cfg client} (ok : start cfg client = .ok s) : Sound s := by
  simp only [start] at ok
  have q := quiet_add ok (by
    rw [List.filterMap_eq_nil_iff]
    intro j hj
    obtain ⟨i,_,rfl⟩ := List.mem_mapIdx.mp hj
    split <;> (split <;> rfl))
  refine Sound.quiet (s := {client,config := cfg}) ⟨⟨⟨Nat.zero_le _,fun _ no => nomatch no⟩,Nat.zero_le _,Nat.zero_le _,
      .cleared fun _ e => (Option.some_ne_none _ e.symm).elim,.nil,Nat.zero_le _⟩,List.nodup_nil,?_,?_,?_,
    List.nodup_nil,?_,?_,Nat.zero_le _⟩ q
  · intro o e; cases e
  · intro o c
    rcases c with c | (c | c) | c <;> cases c
  · intro o e w hw; cases hw
  · intro x hx; cases hx
  · intro x hx; cases hx

private theorem sound (path : PacketReachable s) : Sound s := by
  induction path with
  | setup ok =>
    simp only [connect,bind,Except.bind,pure,Except.pure] at ok
    repeat' split at ok
    all_goals first
      | contradiction
      | (rename_i started
         have good := start_sound started
         cases ok
         exact good)
      | cases ok
  | step _ advance ih => exact (step_good advance ih).1

private theorem segments_short (h : Sound s) :
    s.segments.length ≤ Shm.segments * (s.slots.filter fun w => !w.closing).length := by
  have shares : s.shares.length ≤ (s.slots.filter fun w => !w.closing).length := by
    have := List.Nodup.length_le_of_subset (l₂ := (s.slots.filter fun w => !w.closing).map (·.owner)) h.owners (by
      intro o ho
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ho
      obtain ⟨w,hw,a,b⟩ := h.live x hx
      exact List.mem_map.mpr ⟨w,List.mem_filter.mpr ⟨hw,by simp [b]⟩,a⟩)
    simpa only [List.length_map] using this
  refine Nat.le_trans ?_ (Nat.mul_le_mul_left _ shares)
  have sane := h.sane
  unfold State.segments
  generalize s.shares = l at sane
  induction l with
  | nil => exact Nat.zero_le _
  | cons x l ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ,Nat.add_comm]
    refine Nat.add_le_add (ih fun y hy => sane y (List.mem_cons_of_mem _ hy)) ?_
    split
    · exact Nat.zero_le _
    · rw [List.length_map]; exact (sane x List.mem_cons_self).few

end Keeping

/-- However the connection is used, from its setup on, the requests that wait to be sent, the
requests that wait for an answer and the events that wait for new key tables stay within the event
limit, each on its own. -/
theorem PacketReachable.queues {s : State lim} (path : PacketReachable s) :
    s.pending ≤ lim.eventQueue ∧ s.awaited ≤ lim.eventQueue ∧ s.postponed ≤ lim.eventQueue :=
  let h := (Keeping.sound path).counted
  ⟨h.jobs.1,h.tickets,h.deferred⟩

/-- What is left unread is shorter than before, and a part of the same array. -/
theorem State.receivePaced_shrinks {s t : State lim} {r next msg events answer}
    (ok : s.receivePaced r = .ok (.ready t msg events next,answer)) :
    next.bytes = r.bytes ∧ next.remaining < r.remaining := by
  rcases (s.receivePaced_ok _ _ _ ok).1 with read | ⟨_,_,_,_,_,_,read,_,_,_,same⟩
  · obtain ⟨_,keyed⟩ := batch_keyed read
    exact Client.State.receiveKeyed_shrinks keyed
  · cases same
    obtain ⟨_,keyed⟩ := batch_keyed read
    exact Client.State.receiveKeyed_shrinks keyed

/-- The same without a clock of the display. -/
theorem State.receiveBatches_shrinks {s t : State lim} {r next msg events}
    (ok : s.receiveBatches r = .ok (.ready t msg events next)) :
    next.bytes = r.bytes ∧ next.remaining < r.remaining :=
  (batch_keyed ok).elim fun _ keyed => Client.State.receiveKeyed_shrinks keyed

/-- And for the reply to the setup. -/
theorem connect_shrinks {cfg : Startup.Config} {r next : Reader} {s : State lim}
    (ok : connect lim cfg r = .ok (.ready s next)) : next.bytes = r.bytes ∧ next.remaining ≤ r.remaining := by
  simp only [connect,Client.connect,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; done)
    | skip
  all_goals
    cases ok
    rename_i made _ _
    revert made
    split
    · exact fun made => nomatch made
    rename_i read
    split
    case h_2 | h_3 => exact fun made => nomatch made
    split
    · exact fun made => nomatch made
    intro made
    cases made
    refine ⟨(Setup.read_step read).1.bytes,?_⟩
    rw [(Setup.read_step read).1.remaining.2]
    exact Nat.sub_le ..

/-- Bytes that the requests carry which are not sent yet. -/
def State.pendingBytes (s : State lim) : Nat := (s.jobs.map (·.op.payload)).sum

/-- Bytes of the pixels that the requests for shared memory still stand for, in all windows. -/
def State.sharedPixels (s : State lim) : Nat :=
  (s.shares.map fun x => (x.2.pending.map (·.bytes.size)).sum).sum

private theorem sum_le {α : Type} (f : α → Nat) {n : Nat} : ∀ l : List α, (∀ x ∈ l, f x ≤ n) → (l.map f).sum ≤ l.length*n
  | [],_ => Nat.zero_le _
  | x :: l,h => by
    have here := h x (.head _)
    have rest := sum_le f l fun y mem => h y (.tail _ mem)
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

/-- The requests that wait carry at most `displayReply` bytes each. The windows, those that wait for the server's
last answer included, are at most twice `children`. Each has pixels of at most one frame in its uploads. -/
theorem PacketReachable.carried {s : State lim} (path : PacketReachable s) :
    s.pendingBytes ≤ lim.eventQueue*lim.displayReply ∧ s.slots.length ≤ 2*lim.children ∧
      s.shares.length ≤ s.slots.length ∧ s.sharedPixels ≤ 2*lim.children*(4*(lim.side*lim.side)) := by
  have h := Keeping.sound path
  have slots : s.slots.length ≤ 2*lim.children := Nat.le_trans (Nat.le_add_right ..) h.places
  have shares : s.shares.length ≤ s.slots.length := by
    have sub : s.shares.map Prod.fst ⊆ s.slots.map (·.owner) := by
      intro o mem
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
      obtain ⟨w,hw,own,_⟩ := h.live x hx
      exact List.mem_map.mpr ⟨w,hw,own⟩
    simpa using h.owners.length_le_of_subset sub
  exact ⟨Nat.le_trans (sum_le _ _ h.counted.jobs.2) (Nat.mul_le_mul_right _ h.counted.jobs.1),slots,shares,
    Nat.le_trans (sum_le _ _ fun x _ => x.2.few) (Nat.mul_le_mul_right _ (Nat.le_trans shares slots))⟩

/-- How many keys of the newest generation of windows are remembered. -/
def State.remembered (s : State lim) : Nat := s.recent.length

/-- Bytes of the key table, as the server sent it. -/
def State.keyBytes (s : State lim) : Nat := (s.keymap.map (·.bytes)).getD 0

/-- Bytes of the answers from which the next key table will be made. -/
def State.answerBytes (s : State lim) : Nat :=
  (s.refresh.map fun r => (r.keys.map fun x => (Reply.mk 0 x).size).getD 0 + (r.symbols.map (·.wireSize)).getD 0).getD 0

/-- Bytes of the monitors, as the server sent them. -/
def State.monitorBytes (s : State lim) : Nat :=
  (s.monitors.map fun m => (Reply.mk 0 (.randr (.monitors m))).size).getD 0

/-- Each window has the key table of the connection or none, and not a table of its own. -/
def State.OneTable (s : State lim) : Prop :=
  ∀ w ∈ s.slots, w.translation.keymap = none ∨ w.translation.keymap = s.keymap

private theorem getD_le {α : Type} {x : Option α} {f : α → Nat} {n : Nat} (h : ∀ a, x = some a → f a ≤ n) :
    (x.map f).getD 0 ≤ n := by
  cases x with
  | none => exact Nat.zero_le _
  | some a => exact h a rfl

/-- However the connection is used, the key table, the answers for the next one and the monitors come from
replies within the limit, and the windows share the one table. -/
theorem PacketReachable.tables {s : State lim} (path : PacketReachable s) :
    s.keyBytes ≤ lim.displayReply ∧ s.answerBytes ≤ 2 * lim.displayReply ∧ s.monitorBytes ≤ lim.displayReply ∧
      s.OneTable ∧ s.remembered ≤ lim.eventQueue := by
  have h := (Keeping.sound path).counted
  refine ⟨getD_le h.tables.keymap,?_,getD_le h.tables.monitors,h.shared,h.recent⟩
  refine getD_le fun r here => ?_
  have a := getD_le (x := r.keys) (f := fun x => (Reply.mk 0 x).size) fun x => h.tables.keys r x here
  have b := getD_le (x := r.symbols) (f := (·.wireSize)) fun x => h.tables.symbols r x here
  omega

/-- Windows hold at most two segments each, and only windows that are open hold any. -/
theorem PacketReachable.segments {s : State lim} (path : PacketReachable s) :
    s.segments.length ≤ Shm.segments * (s.slots.filter fun w => !w.closing).length :=
  Keeping.segments_short (Keeping.sound path)

/-- What the host is asked to make for a window that is ready for it, the window then holds. -/
theorem PacketReachable.attached {s : State lim} (path : PacketReachable s) {o}
    (ready : s.attachable? = some o) {b : Shm.Block} (mem : b ∈ (s.attach o).blocks) :
    b.segment ∈ (s.attach o).state.segments :=
  Keeping.attach_blocks (Keeping.sound path) ready mem

/-- A packet from the server drops no segment from the account while the connection lives. -/
theorem PacketReachable.batch_owes {s t : State lim} (path : PacketReachable s) {r msg events next}
    (ok : s.receiveBatches r = .ok (.ready t msg events next)) (live : t.client.closed = false)
    {id} (owed : s.Owes id) : t.Owes id := (Keeping.batch_good (Keeping.sound path) ok).2 live id owed

/-- The same for a connection that is paced by the display. -/
theorem PacketReachable.paced_owes {s t : State lim} (path : PacketReachable s)
    {r msg events next answer} (ok : s.receivePaced r = .ok (.ready t msg events next,answer))
    (live : t.client.closed = false) {id} (owed : s.Owes id) : t.Owes id := by
  rcases (s.receivePaced_ok _ _ _ ok).1 with read | ⟨_,_,_,_,_,_,_,_,_,_,same⟩
  · exact path.batch_owes read live owed
  · cases same; exact owed

/-- A property of the session that every step keeps which keeps the account of the segments. Only the
report to the host, which empties the list of released segments, is not such a step. -/
structure Ledger (lim : Limits) where
  holds : State lim → Prop
  /-- What must be true while there is no session yet. -/
  blank : Prop
  move : ∀ {s t : State lim}, holds s → s.LivePacket → PacketStep s t → t.LivePacket →
    (∀ id, s.Owes id → t.Owes id) → holds t

/-- Nothing is recorded. -/
def Ledger.none (lim : Limits) : Ledger lim := ⟨fun _ => True,True,fun _ _ _ _ _ => trivial⟩

/-- These segments are held or have yet to be released. Before there is a session there are none. -/
def Ledger.account (lim : Limits) (held : List UInt32) : Ledger lim :=
  ⟨fun s => ∀ id ∈ held, s.Owes id,held = [],fun h _ _ _ keep id mem => keep id (h id mem)⟩

/-- A session in use for which the record holds. -/
def State.LiveUnder (P : Ledger lim) (s : State lim) : Prop := s.LivePacket ∧ P.holds s

namespace State.LiveUnder
open Keeping

variable {P : Ledger lim} {s t : State lim} (h : s.LiveUnder P)

include h

private theorem go (step : PacketStep s t) (live : t.LivePacket) (good : Good s t) : t.LiveUnder P :=
  ⟨live,P.move h.2 h.1 step live good.owed⟩

private theorem base : Sound s := Keeping.sound h.1.1

theorem localCall (ok : LocalStep s t) : t.LiveUnder P :=
  h.go (.localCall ok) (h.1.localCall ok) (local_good h.base ok)

theorem close {o} (ok : s.closeWindow o = .ok t) : t.LiveUnder P :=
  h.go (.closeWindow ok) (h.1.close ok) (closeWindow_good h.base ok)

theorem finish (ok : s.close = .ok t) : t.LiveUnder P :=
  h.go (.close ok) (h.1.finish ok) (close_good h.base ok)

theorem configure {o on} (ok : s.setXdnd o on = .ok t) : t.LiveUnder P :=
  h.go (.configure ok) (h.1.configure ok) (configure_good h.base ok)

theorem drive {μ : Type} {owner repair delivery} {targets : Route.FileTargets μ lim}
    (ok : s.driveXdnd owner targets repair = some (t,delivery)) : t.LiveUnder P :=
  h.go (.drive ok) (h.1.drive ok) (drive_good h.base ok)

theorem tick (now) : ((s.selectionTick now).xdndTick now).LiveUnder P := by
  have first : (s.selectionTick now).LivePacket := by
    refine ⟨.step h.1.1 (.selectionTick now),?_⟩
    simp only [State.selectionTick,SelectionWire.State.tick]
    repeat' split
    all_goals exact h.1.2
  have a := h.go (.selectionTick now) first ((quiet_tick now).good h.base)
  exact a.go (.xdndTick now) (h.1.tick now) ((quiet_client _ _ _).good a.base)

theorem poll {w} (ok : s.poll = .ok (some w)) : w.state.LiveUnder P :=
  h.go (.write ok) (h.1.poll ok) (poll_good h.base ok)

theorem selection {w} (ok : s.pollSelection = .ok (some w)) : w.state.LiveUnder P :=
  h.go (.selection ok) (h.1.selection ok) (selection_good h.base ok)

theorem xdnd {w} (ok : s.pollXdnd = .ok (some w)) : w.state.LiveUnder P :=
  h.go (.xdnd ok) (h.1.xdnd ok) (xdnd_good h.base ok)

theorem settings {bytes} (ok : s.pollSettings = .ok (some (t,bytes))) : t.LiveUnder P :=
  h.go (.settings ok) (h.1.settings ok) (settings_good h.base ok)

theorem cursor {pointer : Pointer.State} {ending w}
    (ok : pointer.poll s.client ending s.windowOf = .ok (some w)) :
    State.LiveUnder P {s with client := w.client} :=
  h.go (.cursor ok) (h.1.cursor ok) ((quiet_client _ s.selections s.drops).good h.base)

theorem attach (o) : (s.attach o).state.LiveUnder P :=
  h.go (.attach o) (h.1.attach o) (attach_good h.base o)

end State.LiveUnder

/-- A frame that no segment takes is submitted at once with the ordinary requests. -/
theorem State.prepare_ordinary {s t : State lim} {o : Owner} {ops : Array PresentOp}
    (ok : s.prepare o ops = .ok (t,none)) : ∃ u : State lim, u.slots = s.slots ∧ u.present o ops = .ok t := by
  simp only [prepare,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; done) | skip
  · rename_i sent
    cases ok
    exact ⟨s,rfl,sent⟩
  · rename_i queued _ _ sent
    cases ok
    refine ⟨_,?_,sent⟩
    simp only [State.add,bind,Except.bind,pure,Except.pure] at queued
    repeat' split at queued
    all_goals first | contradiction | (cases queued; rfl)

end LeanGtk.X11.MultiSession
