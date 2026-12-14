import LeanGtk.Backend.X11.Startup
import LeanGtk.Backend.X11.Translate

/-! # A single X11 window over incremental byte streams (Plan.md §3.4, §4.10)

Start with Startup.begin, then Startup.connect. Drain State.poll while the
transport has room. On none, wait for input or application work. Commit one
output only when its entire packet has been accepted by the transport queue.
Feed State.receive a Reader over unread bytes, retaining incomplete prefixes.
Any decoder or write error terminates the connection.
-/

namespace LeanGtk.X11.Session
open Wire Bytes
open Ids (Handle)
variable {lim : Limits}

private inductive Ticket where
  | atoms | dpi | big | keys | modifiers | finish

private inductive After where
  | ordinary | colormap | window | gc | mapped | wait (ticket : Ticket)

private structure Job where
  op : Sequence.Operation
  auth : List Handle := []
  tag : Nat := 0
  after : After := .ordinary

private structure Refresh where
  revision : Nat
  keys : Option ReplyData := none

/-- All protocol state for the current connection. The window and GC handles
are assigned only by committed creation requests. -/
structure State (lim : Limits) where
  client : Client.State lim
  config : Startup.Config
  scale : Scale := .one
  logicalSize : Size
  colormap : Option Handle := none
  gc : Option Handle := none
  translation : Option Translate.State := none
  mapped : Bool := false
  closing : Bool := false
  private jobs : List Job := []
  private tickets : List (Nat × Ticket) := []
  private refresh : Option Refresh := none
  -- A MappingNotify can precede the very first key press. Keep window
  -- events in wire order until both halves of the new keymap are current.
  -- One bit marks a superseding map after the queued packet. Repeated
  -- notifications cannot grow the event queue without a window message.
  private deferred : Array (Client.Message × Bool) := #[]

/-- The live top-level generation, if already allocated. -/
def State.window? (s : State lim) : Option Handle := s.translation.map (·.window)

/-- A mapped window with open submission privileges. -/
def State.ready (s : State lim) : Bool := s.mapped && !s.closing && !s.client.closed

/-- Number of unissued operations, including a request displaced by a barrier. -/
def State.pending (s : State lim) : Nat := s.jobs.length

/-- True only if immediate polling can produce another write. -/
def State.writable (s : State lim) : Bool :=
  !s.client.closed && !s.client.seq.locked && !s.jobs.isEmpty &&
    s.client.seq.count < Sequence.capacity lim

/-- Get the actual negotiated drawable, GC and byte order. -/
def State.target? (s : State lim) : Option Present.Target := do
  guard s.ready
  return .ofChoice s.client.choice s.client.caps (← s.window?).id (← s.gc).id

/-- The matching initial runtime presentation target. Set the background in
the backend according to its window theme. -/
def State.raster (s : State lim) : Result Presentation.Target :=
  Startup.target lim s.logicalSize s.scale s.client.choice.pixels

private def State.add (s : State lim) (jobs : List Job) : Result (State lim) := do
  lim.check .eventQueue (s.pending + jobs.length)
  return {s with jobs := s.jobs ++ jobs}

private def request (op : Sequence.Operation) (ticket : Ticket) : Job :=
  {op, after := .wait ticket}

private def windowJobs (w : Handle) (ops : List WindowRequest) : List Job :=
  ops.map fun op => {op := .window op, auth := [w]}

/-- Start from an established client. Intern all WM and icon names before
querying the resource database. Zero-credential transports use Startup.begin. -/
def start (cfg : Startup.Config) (client : Client.State lim) : Result (State lim) := do
  let names := Startup.atomNames
  let jobs := names.mapIdx fun i name =>
    let op := Sequence.Operation.window (.internAtom false name)
    if i+1 == names.length then request op .atoms else {op}
  let s : State lim := {client, config := cfg, logicalSize := cfg.size}
  s.add jobs

private def State.createWindow (s : State lim) : Result (State lim) := do
  let choice := s.client.choice
  let some cmap := (s.colormap.map (·.id)) <|> choice.defaultColormap?
    | throw (.protocol "X11" "missing colormap")
  let op := Startup.window choice (← s.raster) cmap
  s.add [{op := .window op,auth := s.colormap.toList,after := .window}]

private def State.allocate (s : State lim) : Result (State lim) := do
  let c := s.client.choice
  if c.defaultColormap?.isSome then return ← s.createWindow
  s.add [{op := .window (.createColormap 0 0 c.screen.root c.visual.id),after := .colormap}]

private def State.reload (s : State lim) : Result (State lim) := do
  if s.refresh.isSome || s.closing then return s
  let some tr := s.translation | return s
  let [keys,mods] := Translate.requests s.client.info
    | throw (.protocol "X11" "missing mapping requests")
  let next := {s with refresh := some ⟨tr.revision,none⟩}
  next.add [request keys .keys,request mods .modifiers]

private def State.activate (s : State lim) (w : Handle) : Result (State lim) := do
  let props ← Startup.properties s.client w s.config
  let map : Job := {op := .window (.mapWindow w.id),auth := [w],after := .mapped}
  s.add (windowJobs w props ++ [map])

private def State.advance (s : State lim) (job : Job) (w : Client.Write lim) :
    Result (State lim) := do
  let s := {s with client := w.state}
  match job.after with
  | .ordinary => return s
  | .wait ticket =>
    lim.check .eventQueue (s.tickets.length + 1)
    return {s with tickets := (w.out.sent.serial,ticket) :: s.tickets}
  | .mapped => return {s with mapped := true, config.icons := #[]}
  | .colormap =>
    let some id := w.created | throw (.protocol "X11" "colormap creation failed")
    State.createWindow {s with colormap := some id}
  | .window =>
    let some id := w.created | throw (.protocol "X11" "window creation failed")
    let tr : Translate.State := {window := id, scale := s.scale}
    let next := {s with translation := some tr}
    next.add [{op := .graphics (Startup.copyGC id),auth := [id],after := .gc}]
  | .gc =>
    let some id := w.created | throw (.protocol "X11" "GC creation failed")
    State.reload {s with gc := some id}

/-- One complete wire packet, with its successor and any new authority. -/
structure Write (lim : Limits) where
  state : State lim
  bytes : ByteArray
  retry : Bool
  created : Option Handle
  serial : Nat

/-- Drain one packet. No request is dropped on a sync barrier. A blocked
or idle session returns none without generating polling traffic. -/
def State.poll (s : State lim) : Result (Option (Write lim)) := do
  if !s.writable then return none
  let job :: rest := s.jobs | return none
  let some w ← s.client.issue job.op job.auth job.tag | return none
  let next ← if w.retry then pure {s with client := w.state}
    else State.advance {s with jobs := rest} job w
  return some ⟨next,w.bytes,w.retry,w.created,w.out.sent.serial⟩

private def State.answer (s : State lim) (ticket : Ticket) (data : ReplyData) :
    Result (State lim) := do
  match ticket with
  | .atoms =>
    let dpi ← Wm.resourceQuery s.client
    s.add [{op := Client.queryBig}, request (.window dpi) .dpi]
  | .dpi =>
    let scale := s.config.scale.getD (Wm.scale lim data)
    let next := {s with scale}
    let some opcode := s.client.big.opcode | return ← next.allocate
    next.add [request (.graphics (.bigRequestsEnable opcode)) .big]
  | .big => s.allocate
  | .keys =>
    let some r := s.refresh | throw (.protocol "X11" "unexpected key mapping")
    return {s with refresh := some {r with keys := some data}}
  | .modifiers =>
    let some r := s.refresh | throw (.protocol "X11" "unexpected modifier mapping")
    let some keys := r.keys | throw (.protocol "X11" "missing key mapping")
    let some tr := s.translation | throw (.protocol "X11" "missing translation state")
    let installed ← tr.install s.client.info r.revision keys data
    let next := {s with translation := some installed, refresh := none}
    if s.closing then return next
    if r.revision != tr.revision then return ← next.reload
    if s.mapped || s.jobs.any (fun j => match j.after with | .mapped => true | _ => false) then
      return next
    next.activate tr.window
  | .finish => return {s with client := s.client.close, mapped := false}

private def State.response (s : State lim) (d : Sequence.Delivery) : Result (State lim) := do
  let n := d.state.acknowledged
  let some ticket := s.tickets.lookup n | return s
  let .reply reply := d.response | throw (.protocol "X11" "failed startup request")
  State.answer {s with tickets := s.tickets.filter (·.1 != n)} ticket reply.data

private def State.event (s : State lim) (msg : Client.Message) :
    Result (State lim × List RawEvent) := do
  let some tr := s.translation | return (s,[])
  if s.closing then return (s,[])
  match Wm.handle s.client msg with
  | .close h _ =>
    if h == tr.window then return (s,[.window .closeRequested])
  | .pong h op =>
    if h == tr.window then return (← s.add (windowJobs h [op]),[])
  | .ignore => pure ()
  let result := Translate.step lim tr msg
  let mut next := {s with translation := some result.state}
  if result.refresh then
    let deferred := s.deferred.modify (s.deferred.size-1) fun x => (x.1,true)
    next ← State.reload {next with deferred}
  for e in result.events do
    if let .window (.resized size) := e then next := {next with logicalSize := size}
  return (next,result.events)

private def State.resume (s : State lim) : Result (State lim × List RawEvent) := do
  if s.closing then return ({s with deferred := #[]},[])
  if s.refresh.isSome || s.deferred.isEmpty then return (s,[])
  let mut next := {s with deferred := #[]}
  let mut events := #[]
  for (msg,barrier) in s.deferred do
    let (updated,batch) ← next.event msg
    lim.check .eventQueue (events.size + batch.length)
    next := updated
    events := events ++ batch.toArray
    if barrier then
      if let some tr := next.translation then
        let reset := tr.endMapping
        lim.check .eventQueue (events.size + reset.events.length)
        next := {next with translation := some reset.state}
        events := events ++ reset.events.toArray
  return (next,events.toList)

/-- Partial input requests more bytes. A full input exposes the matched
client message as well as the translated events and the unread tail. -/
inductive Progress (lim : Limits) where
  | need (additional : Nat)
  | ready (state : State lim) (message : Client.Message) (events : List RawEvent) (next : Reader)

/-- Consume exactly one packet, advancing startup, coalescing MappingNotify
refreshes and answering WM pings. A matched server failure is terminal. -/
def State.receive (s : State lim) (r : Reader) : Result (Progress lim) := do
  match ← s.client.receive r with
  | .need n => return .need n
  | .ready client msg next =>
    let s := {s with client}
    if client.closed then
      let dead := {s with jobs := [],tickets := [],refresh := none,deferred := #[],mapped := false}
      return .ready dead msg [.window .disconnected] next
    match msg with
    | .response d =>
      let (t,events) ← (← s.response d).resume
      return .ready t msg events next
    | .window .. =>
      if s.refresh.isSome && s.mapped && !s.closing then
        lim.check .eventQueue (s.deferred.size + 1)
        return .ready {s with deferred := s.deferred.push (msg,false)} msg [] next
      let (t,events) ← s.event msg
      return .ready t msg events next
    | _ =>
      let (t,events) ← s.event msg
      return .ready t msg events next

private def State.activeWindow (s : State lim) : Result Handle := do
  if !s.ready then throw (.protocol "X11" "window not ready")
  let some w := s.window? | throw (.protocol "X11" "missing window")
  return w

/-- Queue an application operation. The actual handle generation, request
caps and packet shape are checked when polling, including after any retry.
Use close for disposal of the session's own resources. -/
def State.enqueue (s : State lim) (op : Sequence.Operation) (auth : List Handle := [])
    (tag : Nat := 0) : Result (State lim) := do
  let w ← s.activeWindow
  let reserved : Bool := match op with
    | .window (.destroyWindow id) => id == w.id
    | .window (.freeColormap id) => s.colormap.any (fun (h : Handle) => h.id == id)
    | .graphics (.freeGC id) => s.gc.any (fun (h : Handle) => h.id == id)
    | _ => false
  if reserved then throw (.invalidArgument "X11 session owns this resource")
  s.add [{op,auth,tag}]

/-- Keep the legacy and UTF-8 names synchronized. Unchanged titles cost no packets. -/
def State.setTitle (s : State lim) (title : String) : Result (State lim) := do
  let w ← s.activeWindow
  if title == s.config.title then return s
  let next ← s.add (windowJobs w (← Icon.title s.client.atoms w title))
  return {next with config.title := title}

private def ceilDiv (a b : Nat) : Nat := (a + b - 1) / b

-- Count full-row bands or partial scanlines before allocating any tiles.
private def packetCount (cap : Nat) (op : PresentOp) : Nat :=
  let w := op.rect.width.toNat
  let h := op.rect.height.toNat
  let maxWidth := min 65535 cap
  if w == 0 || h == 0 then 0
  else if w ≤ maxWidth then ceilDiv h (min 65535 (cap / w))
  else h * ceilDiv w maxWidth

/-- Validate a complete frame against the shared queue and display limits,
then split its pixels into requests for precisely this window and GC. -/
def frameRequests (lim : Limits) (target : Present.Target) (pending : Nat)
    (ops : Array PresentOp) : Result (List GraphicsRequest) := do
  lim.check .eventQueue ops.size
  if ops.isEmpty then return []
  let cap := Present.capacity lim target.caps
  if cap == 0 then throw (.invalidArgument "X11 PutImage has zero capacity")
  let mut count := pending
  let mut pixels := 0
  for op in ops do
    lim.check .side op.rect.width.toNat
    lim.check .side op.rect.height.toNat
    pixels := pixels + Present.area op
    if pixels > lim.side * lim.side then throw (.invalidArgument "X11 frame area limit")
    count := count + packetCount cap op
    lim.check .eventQueue count
  let mut rev : List GraphicsRequest := []
  for op in ops do
    for chunk in ← Present.encode lim target op do
      rev := chunk.request target :: rev
  return rev.reverse

/-- Atomically append a native frame in input order. Bound total pixel
area, sides, operation count and resulting queue length before chunking.
The actual PutImage operations go through the same guards as all other writes. -/
def State.present (s : State lim) (ops : Array PresentOp) : Result (State lim) := do
  let w ← s.activeWindow
  let some gc := s.gc | throw (.protocol "X11" "missing graphics context")
  let some target := s.target? | throw (.protocol "X11" "missing target")
  let requests ← frameRequests lim target s.pending ops
  s.add (requests.map fun req => {op := .graphics req,auth := [w,gc]})

/-- Finish queued work, release the GC, window and optional private colormap,
then wait for a final round trip. A second close is a no-op. -/
def State.close (s : State lim) : Result (State lim) := do
  if s.closing || s.client.closed then return s
  let w ← s.activeWindow
  let some gc := s.gc | throw (.protocol "X11" "missing graphics context")
  let releases : List Job :=
    [{op := .graphics (.freeGC gc.id),auth := [gc]},
     {op := .window (.destroyWindow w.id),auth := [w]}] ++
    s.colormap.toList.map (fun cm => {op := .window (.freeColormap cm.id),auth := [cm]})
  let next ← s.add (releases ++ [request (.window .getInputFocus) .finish])
  return {next with closing := true}

end LeanGtk.X11.Session

namespace LeanGtk.X11.Startup
open Bytes

/-- The setup prefix may arrive in fragments or share a read with events. -/
inductive Progress (lim : Limits) where
  | need (additional : Nat)
  | ready (state : Session.State lim) (next : Reader)

/-- Complete connection setup and schedule discovery. The session becomes
ready for runtime publication when MapWindow enters the ordered output queue. -/
def connect (lim : Limits) (cfg : Config) (r : Reader) : Result (Progress lim) := do
  let need ← Client.setupNeed lim r
  if need > 0 then return .need need
  let (client,next) ← Client.connect lim r cfg.screen
  return .ready (← Session.start cfg client) next

end LeanGtk.X11.Startup
