import LeanGtk.App.Arrivals
import LeanGtk.App.Capabilities
import LeanGtk.App.History
import LeanGtk.App.ScopedHistory
import LeanGtk.App.Tidy
import LeanGtk.App.Windows
import LeanGtk.App.Fast.Latency
import LeanGtk.Backend.X11.Backend
import LeanGtk.Backend.X11.Pointer
import LeanGtk.Backend.X11.Windows

/-!
# Shared-model X11 backend (Plan.md §3.3, §4.7 V-5/V-9/V-10, §4.10)

`start` emits the setup packet. Queue each display batch once and consume
receipts in output order. Return the receipt's owner and ID on completion.
Drive `step` with `.pump` while `more`. Otherwise read at most `readLimit`
bytes and supply monotone nanosecond clock samples at `wakeAt` and before
external input. The runtime clock starts at discovery. The backend retains
the incomplete input tail, window work and command suffixes. The driver
retains its unwritten byte suffix.

Only X11 packets can supply physical input. With startWithInputMethod,
poll the separately granted socket via inputReadLimit and inputWrite? on
the current state. Acknowledge exact short writes and feed one transport
result via .inputMethod after a monotone .clock sample. As for X11, finish
.more continuations first. Recheck readiness before each syscall. Pause
this socket during a settings grab. Close it on inputRetired and inspect
inputError. Continue X11 pumping to drain any pending local fallbacks.
A zero X11 readLimit while idle can mean the next key awaits IBus.
In that case retain other producer work, poll IBus and honor wakeAt.

A normal `.quit` waits for acknowledged cleanup. Use `.disconnected` for EOF. A
protocol or framing error terminates the stream. No effect executes here.

The conventional clipboard has one transaction in flight. Its owner and
continuation stay in the runtime while the wire holds only a tag and data.
A refusal, timeout or invalid payload produces a denied receipt, with no
paste callback. A paste into a text field reads in the same way, but its text
goes back to the router of the window that asked, with its ticket, and never
to the program. The native driver ignores these nonfatal receipts. Explicit
selection work shares the ordinary connection's sequence fences and budget.

An output carrying `claim` ends with SetSelectionOwner. Stop before its
offset and call `State.permitClaim` on the returned state with a fresh
sample at each attempt to begin the request. The sequence number of the
request is already committed, so a denied start sends `Output.withdraw`
instead, and the next input is `.withdrawn`.

With `State.pace` the clock of `App/Fast/Vsync` decides when animations draw. It hears every
clock reading, every completion for the one window that is asked, and every publication, and it
sets `Windows.Machine.drive`. The driver sees only other values of `wakeAt`.

With `latch` a waiting pointer sample lets the packets behind it be decoded first. Its frame then
shows the newest sample that no other input separates from it (`App/Fast/Latency`). Skipping
follows the rules of `Runtime.Latency.allowed`, decided once for each frame.

Advertise file drops lazily for handler-bearing mapped windows. The wire
receiver serializes one drag on this connection and checks the latest
presentation both on publication and on delivery. The application gets
only validated paths, without activation or filesystem access. External
sources are untrusted. Only copy of local text/uri-list is supported.

With `share` the backend draws through MIT-SHM segments once the server allows it. The host
then handles `attach`, `fills` and `released` of each output, and answers a nonempty `fills`
with `.filled`. No request that reads those bytes exists before that answer.

The shape of the mouse pointer that the runtime reports for a window goes to `pointer`
(`Backend/X11/Pointer.lean`). Its requests are sent when nothing else is, the newest shape only.
At the end its cursors are freed before the windows close. An error for one of them is reported in
`refused` and changes nothing else.
-/

namespace LeanGtk.X11.Multi
open Bytes
open WindowRoster (Owner)
variable {σ μ ε ρ : Type} {lim : Limits}

/-- Only a decoded wire event can enter the runtime's native input channel. -/
inductive Input (μ ρ : Type) where
  | display (bytes : ByteArray)
  | inputMethod (result : InputMethod.Input)
  | assist (owner : Owner) (action : Windows.Assist)
  | service (owner : Owner) (msg : μ)
  | clock (time : Instant)
  | taskDone (owner : Owner) (id : TaskId) (message : μ)
  | effectDone (owner : Owner) (id : EffectId) (response : ρ)
  | acknowledge (owner : Owner) (id : EffectId)
  | appearance (value : Appearance)
  | settings (value : Portal.Settings.Preferences)
  | reopen (key : WindowKey)
  | quit
  | disconnected
  | pump
  /-- The answer to `Output.fills`: true if every copy succeeded. -/
  | filled (copied : Bool)
  /-- The host replaced the claim with this serial, see `Output.withdraw`. -/
  | withdrawn (serial : Nat)

/-- How many bytes of the display server this input brings. -/
def Input.arrived {μ ρ : Type} : Input μ ρ → Nat
  | .display bytes => bytes.size
  | _ => 0

/-- How many bytes of the input method this input brings. -/
def Input.typed {μ ρ : Type} : Input μ ρ → Nat
  | .inputMethod (.read bytes) => bytes.size
  | _ => 0

/-- SetSelectionOwner ends the batch. All earlier bytes are outside
the protected frame. The serial identifies its pending wire transaction. -/
structure ClaimFrame where
  offset : Nat
  serial : Nat

/-- A bounded transport turn and its ordered application transcript.
Only the outer wake and exit govern the driver. Frame pixels go exclusively
to display bytes. The upload list counts final packets, including on retry. -/
structure Output (μ ε : Type) where
  display : ByteArray := {}
  /-- Stop before this offset and authorize the first byte separately. -/
  claim : Option ClaimFrame := none
  uploadedOwners : Array Owner := #[]
  outputs : Array (Windows.Output μ ε) := #[]
  more : Bool := false
  wakeAt : Option Instant := none
  readLimit : Nat := 0
  exit : Option UInt32 := none
  /-- Segments to make and hand over within `display`, in order of their offsets. -/
  attach : List Shm.Block := []
  /-- Copies to make now, in any order. Answer with `.filled` instead of `.pump`. -/
  fills : Array Shm.Fill := #[]
  /-- Segments to close when `display` has been sent. -/
  released : List UInt32 := []
  /-- Why the server did not give a cursor. The pointer keeps its shape and the run goes on. -/
  refused : List Error := []
  /-- The serial of a claim that the host replaced in `display`. Answer with `.withdrawn` instead
  of `.pump`. A turn never sets it. -/
  withdrawn : Option Nat := none

/-- The next bytes to send from `offset`: the end of the piece, and the segment whose
descriptor goes with its first byte. A piece never runs over the start of another handover
or of a claim. -/
def Output.piece (o : Output μ ε) (offset : Nat) : Nat × Option Shm.Block :=
  let stop := (o.attach.find? (·.offset > offset)).elim o.display.size (·.offset)
  let stop := match o.claim with
    | some f => if offset < f.offset then min stop f.offset else stop
    | none => stop
  (stop,o.attach.find? (·.offset == offset))

/-- Put a request without effect and of the same length in the place of the claim. Its sequence
number is already given to the claim, so a gap would shift every later answer. -/
def Output.withdraw (o : Output μ ε) (f : ClaimFrame) : Output μ ε :=
  {o with
    display := o.display.extract 0 f.offset ++
      SelectionWire.blank (o.display.extract f.offset o.display.size)
    claim := none,withdrawn := some f.serial}

/-- Number of nonempty frames whose final packet is in this batch. -/
def Output.uploaded (o : Output μ ε) : Nat := o.uploadedOwners.size

private inductive Action where
  | remove (o : Owner)
  | create (o : Owner)
  | metadata (frame : Windows.Frame)
  | upload (o : Owner) (ops : Array PresentOp)

/-- One waiting input. A key and its printable companion stay together until the filter
decision. All other inputs retain their place in the ordinary runtime stream. -/
inductive Queued (μ ρ : Type) where
  | ordinary (e : Windows.Input μ ρ)
  | key (batch : MultiSession.Batch)

/-- The inputs of the application behind one entry of the queue. -/
def Queued.inputs : Queued μ ρ → List (Windows.Input μ ρ)
  | .ordinary e => [e]
  | .key b => b.events.map (.native b.owner)

/-- The raw events of one window. Everything else separates its pointer samples. -/
def Queued.view (o : Owner) : Queued μ ρ → Option RawEvent
  | .ordinary (.native p e) => if p = o then some e else none
  | _ => none

private def cost (xs : List (Queued μ ρ)) : Nat :=
  xs.foldl (fun n x => n + match x with | .ordinary _ => 1 | .key b => b.events.length) 0

/-- One connection and one application. The program and mode are fixed
at startup. Each publication is serialized before the next runtime budget. -/
structure State (σ μ ε ρ : Type) (lim : Limits) where
  cfg : Backend.Config μ lim
  session : Option (MultiSession.State lim) := none
  runtime : Option (Windows.Machine σ μ ε ρ lim) := none
  now : Instant := 0
  epoch : Instant := 0
  private restriction : Option Windows.Restricted.Profile := none
  private launch : Runtime.Config μ lim →
    Result (Windows.Machine σ μ ε ρ lim × Windows.Output μ ε)
  private advance : Windows.Machine σ μ ε ρ lim → Windows.Input μ ρ →
    Result (Windows.Machine σ μ ε ρ lim × Windows.Output μ ε)
  private resume : Windows.Machine σ μ ε ρ lim →
    Windows.Machine σ μ ε ρ lim × Windows.Output μ ε
  private reader : Reader := Reader.ofBytes .empty "X11"
  private inspect : Bool := false
  private inputs : List (Queued μ ρ) := []
  private ime : Option (InputMethod.State lim) := none
  private tick : Bool := false
  private actions : List Action := []
  private remaining : Nat := 0
  private portal : Portal.Settings.Preferences := {}
  private clipboardTag : Nat := 0
  private submitted : Bool := false
  private claimFrame : Option ClaimFrame := none
  /-- The typed ID of the scoped transfer behind `clipboardTag`, from its submission to its reply. -/
  private transferId : Option Windows.Restricted.Scoped.TransferId := none
  /-- When a scoped transfer last found the wire occupied. Its grant is checked once per instant. -/
  private stalledAt : Option Instant := none
  private driveDrops : Bool := false
  private repairDrops : Bool := false
  private stopped : Bool := false
  private lost : Bool := false
  private exitCode : Option UInt32 := none
  private shared : Bool := false
  -- Planned, but its bytes are not known to be in the segments yet.
  private transfer : Option (Shm.Frame Owner) := none
  /-- The frame clock that the display paces. None is the timer, and then nothing below asks
  the server for anything. -/
  vsync : Option Vsync.Link := none
  /-- The window whose answers the clock in `vsync` expects. -/
  asked : Option MultiSession.Refresher := none
  /-- Whether a frame may show the newest waiting pointer sample instead of the oldest. -/
  latching : Bool := false
  /-- The mouse pointer over the windows, and the cursors of the connection. -/
  pointer : Pointer.State := {}
  /-- What the events that the application got say about the clock of the display. -/
  private arrivals : Option SecureAction.Arrival := none

/-- What the loop knows about the clock of the display. -/
def State.monitor (s : State σ μ ε ρ lim) : Option SecureAction.Arrival := s.arrivals

/-- The policy installed alongside the runtime closures. No profile means
the original unrestricted host. -/
def State.profile? (s : State σ μ ε ρ lim) : Option Windows.Restricted.Profile := s.restriction

-- An unsolicited packet is still decoded. Only an authorized target may
-- be advertised or receive a drop.
private def State.acceptsDrops (s : State σ μ ε ρ lim) : Bool :=
  s.profile?.all (fun cfg => (cfg.policy.check .dragDrop).isOk)

/-- Grant shared memory, before the first step. The host must be able to make segments. -/
def State.share (s : State σ μ ε ρ lim) (shared : Bool) : State σ μ ε ρ lim := {s with shared}

/-- Let the display pace the frames, before the first step. Until the server has agreed, and
whenever its answers fail, the timer does. -/
def State.pace (s : State σ μ ε ρ lim) (vsync : Bool) : State σ μ ε ρ lim :=
  let cfg : Vsync.Config := {interval := s.cfg.host.interval,cap := s.cfg.host.frameCap}
  {s with vsync := if vsync then some {cfg} else none}

/-- Let frames skip replaced pointer samples, before the first step. The caller promises that
nothing outside the window tree depends on intermediate positions. -/
def State.latch (s : State σ μ ε ρ lim) (latching : Bool) : State σ μ ε ρ lim := {s with latching}

/-- The adapter of the input method, if there is a connection to one. -/
def State.inputMethod? (s : State σ μ ε ρ lim) : Option (InputMethod.State lim) := s.ime

/-- Accepted inputs that the application has not received yet, oldest first. -/
def State.waiting (s : State σ μ ε ρ lim) : List (Windows.Input μ ρ) :=
  s.inputs.flatMap Queued.inputs

/-- A change of the windows that an application turn asked for and that waits to be carried out. -/
inductive WindowChange where
  | remove (o : Owner)
  | create (o : Owner)
  /-- The title and options of a window, its pixels, or both. -/
  | present (o : Owner)
  deriving DecidableEq

private def Action.change : Action → WindowChange
  | .remove o => .remove o
  | .create o => .create o
  | .metadata f => .present f.owner
  | .upload o _ => .present o

/-- What the last application turn asked of the display and what has not reached the session yet, in
order. -/
def State.staged (s : State σ μ ε ρ lim) : List WindowChange := s.actions.map Action.change

private def Action.due : Action → Nat
  | .metadata _ => 2
  | _ => 1

/-- The iterations that the waiting changes still need. A frame needs one for its properties and one
for its pixels. -/
def State.due (s : State σ μ ε ρ lim) : Nat := (s.actions.map Action.due).sum

/-- Bytes of the pixels of one frame. -/
def framePixels (ops : Array PresentOp) : Nat := ops.foldl (fun n op => n + op.bytes.size) 0

private def Action.pixels : Action → Nat
  | .metadata f => framePixels f.present
  | .upload _ ops => framePixels ops
  | _ => 0

/-- Bytes of the pixels of the frames that have not reached the session yet. -/
def State.stagedPixels (s : State σ μ ε ρ lim) : Nat := (s.actions.map Action.pixels).sum

/-- Bytes of the pixels that the host copies into shared memory now. Its frame and its plan have them both, so
this counts them twice. -/
def State.copyingPixels (s : State σ μ ε ρ lim) : Nat :=
  (s.transfer.map fun f => framePixels f.ops + (f.uploads.map (·.bytes.size)).sum).getD 0

/-- One input of the frame clock. -/
private def State.tell (s : State σ μ ε ρ lim) (i : Vsync.Input) : State σ μ ε ρ lim :=
  {s with vsync := s.vsync.map fun v => (v.step i).1}

/-- Follow a change of the window that answers. A new one starts a new conversation, a refusal
ends all of them, and in between the timer runs. -/
def State.relink (s : State σ μ ε ρ lim) : State σ μ ε ρ lim :=
  let ticker := s.session.bind (·.ticker)
  if s.vsync.isNone || ticker == s.asked then s else
  let s := {s with asked := ticker,vsync := s.vsync.map Vsync.Link.restart}
  if ticker.isSome then s.tell .offer else s

/-- After a publication: ask for the next refresh if something animates. The request goes out
before the pixels of the frame. -/
def State.arm (s : State σ μ ε ρ lim) (rt : Windows.Machine σ μ ε ρ lim) :
    Result (State σ μ ε ρ lim) := do
  if s.vsync.isNone || rt.busy then return s
  let s := s.relink
  let some v := s.vsync | return s
  let (v,out) := v.step (.arm (Windows.animating rt))
  let s := {s with vsync := some v}
  let some serial := out.request | return s
  let some wire := s.session | return s
  return {s with session := some (← wire.requestRefresh serial)}

/-- Tell the runtime what the next clock reading means for its frames. -/
def State.timed (s : State σ μ ε ρ lim) (rt : Windows.Machine σ μ ε ρ lim) (time : Instant) :
    State σ μ ε ρ lim × Windows.Machine σ μ ε ρ lim :=
  let s := s.relink
  match s.vsync with
  | none => (s,rt)
  | some v =>
    let (v,drive) := v.clock time
    ({s with vsync := some v},{rt with drive})

/-- The typed ID of the scoped transfer that waits for its result. -/
def State.transfer? (s : State σ μ ε ρ lim) : Option Windows.Restricted.Scoped.TransferId :=
  s.transferId

/-- When the application needs a clock reading. While the display leads, its clock replaces the
frame deadlines of the runtime. -/
def State.wake (s : State σ μ ε ρ lim) (rt : Windows.Machine σ μ ε ρ lim) : Option Instant :=
  match s.vsync.filter (·.state.pacer.leads) with
  | none => (Windows.plan rt).wakeAt
  | some v => ((Windows.otherPlan rt).wakeAt.toList ++ (Vsync.wake v.cfg v.state).toList).min?

/-- Give an answer of the ticker to the frame clock. -/
def State.hear (s : State σ μ ε ρ lim) : Option Vsync.Notice → State σ μ ε ρ lim
  | none => s
  | some n => s.relink.tell (.notice n (s.now-s.epoch))

/-- Read one packet. An answer of the ticker comes only with pacing. -/
def State.receive (s : State σ μ ε ρ lim) (wire : MultiSession.State lim) (r : Reader) :
    Result (MultiSession.Batched lim × Option Vsync.Notice) :=
  if s.vsync.isSome then wire.receivePaced r else (·,none) <$> wire.receiveBatches r

/-- As `receive`, but an error for a request about cursors leaves the connection open. -/
def State.receivePointed (s : State σ μ ε ρ lim) (wire : MultiSession.State lim) (r : Reader) :
    Result (MultiSession.Batched lim × Option Vsync.Notice) := do
  let got ← s.receive wire r
  match got with
  | (.ready t msg _ rest,_) =>
    if (Pointer.refusal? msg).isSome then return (.ready (wire.spared t.client) msg [] rest,none)
    return got
  | _ => return got

/-- A request about cursors is the next thing to send. After the exit these free the cursors. -/
def State.pointing (s : State σ μ ε ρ lim) (wire : MultiSession.State lim) : Bool :=
  wire.pointable s.exitCode.isSome && (s.pointer.next s.exitCode.isSome wire.windowOf).isSome

/-- The reported shapes as cursors. -/
def shapes (ps : List (Owner × PointerShape)) : List (Owner × Cursor.Shape) :=
  ps.map fun p => (p.1,.ofPointer p.2)

/-- Take the shapes that the runtime reports. -/
def State.point (s : State σ μ ε ρ lim) (ps : List (Owner × PointerShape)) : Pointer.State :=
  (shapes ps).foldl (fun s p => s.point p.1 p.2) s.pointer

/-- Bytes retained by the stream parser, excluded from the driver's read budget. -/
def State.buffered (s : State σ μ ε ρ lim) : Nat := s.reader.remaining

/-- Bytes of the array that the stream parser holds. What it has read stays in the array until more input comes
or everything is read. -/
def State.retained (s : State σ μ ε ρ lim) : Nat := s.reader.bytes.size

/-- What is left unread is a part of that array. -/
theorem State.buffered_le (s : State σ μ ε ρ lim) : s.buffered ≤ s.retained :=
  Nat.le_trans (Nat.sub_le ..) s.reader.stop_le_size

/-- True for application-wide shutdown, never for an individual window close. -/
def State.closing (s : State σ μ ε ρ lim) : Bool :=
  s.stopped || s.exitCode.isSome || s.runtime.any (·.state.stopping)

/-- The last output has not been made. A program that is closing its windows, or whose connection is lost, still
runs, until its last effects are out. After the last output it gets no turn. -/
def State.running (s : State σ μ ε ρ lim) : Bool := s.exitCode.isNone

private def State.stop (s : State σ μ ε ρ lim) (lost : Bool) : State σ μ ε ρ lim :=
  {s with
    inputs := if s.ime.isSome then [] else s.inputs,ime := none,tick := false
    stopped := true,lost := s.lost || lost,inspect := false,reader := Reader.ofBytes .empty "X11"
    actions := [],remaining := 0,submitted := false,transferId := none,transfer := none
    clipboardTag := s.clipboardTag + 1
    runtime := s.runtime.map fun rt => {rt with clipboard := none}
    session := s.session.map fun w => {w with client := w.client.close,drops := {},selections := w.selections.disconnect}
    exitCode := if s.runtime.isNone then some 1 else s.exitCode}

private def State.enqueue (s : State σ μ ε ρ lim) (xs : List (Queued μ ρ)) :
    Result (State σ μ ε ρ lim) := do
  if xs.isEmpty || s.closing then return s
  lim.check .eventQueue (cost s.inputs + cost xs)
  return {s with inputs := s.inputs ++ xs}

private def State.offer (s : State σ μ ε ρ lim) (xs : List (Windows.Input μ ρ)) :=
  s.enqueue (xs.map Queued.ordinary)

private def localEvents (b : MultiSession.Batch) : List (Queued μ ρ) :=
  b.events.map fun e => .ordinary (.native b.owner e)

private def State.events (s : State σ μ ε ρ lim) (batches : List MultiSession.Batch) :=
  s.enqueue (batches.flatMap fun b =>
    if s.ime.isSome && (b.events matches .key _ :: _) then [.key b] else localEvents b)

/-- The next translated key must stay at the head of the producer queue.
Clocks and IBus still run, even when the replay fills every queue slot. -/
private def State.queuedKeyWait (s : State σ μ ε ρ lim) : Bool :=
  (s.inputs matches .key _ :: _) && s.ime.any (·.waiting)

-- Resolve at the display boundary so a delayed bus update never carries
-- a stale XSETTINGS fallback. Keep masked changes for the next transition.
private def State.appearance (s : State σ μ ε ρ lim) : Appearance :=
  Appearance.resolve s.portal ((s.session.map (·.preferences)).getD {})

private def State.refresh (s previous : State σ μ ε ρ lim) : Result (State σ μ ε ρ lim) :=
  let value := s.appearance
  if value == previous.appearance then .ok s else s.offer [.appearance value]

private def State.accept (s : State σ μ ε ρ lim) (input : Input μ ρ) :
    Result (State σ μ ε ρ lim) := do
  match input with
  | .pump => return s
  | .filled copied =>
    let some f := s.transfer | throw (.invalidArgument "no copy in progress")
    let some wire := s.session | throw (.protocol "X11" "missing presentation session")
    let wire ← wire.presentShared f copied
    return {s with session := some wire,remaining := wire.pending,transfer := none}
  | .disconnected => return s.stop true
  | .withdrawn serial => return {s with session := s.session.map (·.withdrawClaim serial)}
  | .inputMethod result =>
    let some ime := s.ime | throw (.invalidArgument "no input method connection")
    if s.closing || s.session.any (·.critical) then
      throw (.invalidArgument "input method unavailable during grab or shutdown")
    return {s with ime := some (ime.step s.now result)}
  | .display bytes =>
    if s.stopped then throw (.protocol "X11" "read after disconnect")
    if bytes.isEmpty then return s
    return {s with reader := ← Client.append lim s.reader bytes,inspect := true}
  | .clock time =>
    let now := max s.now time
    let next := {s with
      now,session := s.session.map fun w => (w.selectionTick now).xdndTick now
      driveDrops := s.session.any (fun w => w.xdndOwner?.isSome)}
    if s.runtime.isNone then return next
    -- Advance the activation clock before a just-expired key falls back.
    if s.ime.any (·.waiting) then return {next with tick := true}
    next.offer [.clock (next.now - s.epoch)]
  | .assist o a => s.offer [.assist o a]
  | .service o m => s.offer [.service o m]
  | .taskDone o id m => s.offer [.taskDone o id m]
  | .effectDone o id v => s.offer [.effectDone o id v]
  | .acknowledge o id => s.offer [.acknowledge o id]
  | .appearance a => s.offer [.appearance a]
  | .settings p => State.refresh {s with portal := p} s
  | .reopen k => s.offer [.reopen k]
  | .quit => s.offer [.quit]

private def State.tail (s : State σ μ ε ρ lim) (wire : MultiSession.State lim) (r : Reader) :
    State σ μ ε ρ lim :=
  {s with session := some wire,inspect := !r.atEnd
          reader := if r.atEnd then Reader.ofBytes .empty "X11" else r}

private def State.need (s : State σ μ ε ρ lim) (n : Nat) : Result (State σ μ ε ρ lim) := do
  if n == 0 then throw (.protocol "X11" "empty read demand")
  lim.check .displayReply (s.buffered+n)
  return {s with inspect := false}

private def State.read (s : State σ μ ε ρ lim) : Result (State σ μ ε ρ lim) := do
  let some wire := s.session | do
    match ← MultiSession.connect lim s.cfg.startup s.reader with
    | .need n => s.need n
    | .ready t rest =>
      let t := if s.shared then t.allowSharing else t
      let t := if s.vsync.isSome then t.allowPacing else t
      return s.tail ((t.selectionTick s.now).xdndTick s.now) rest
  match ← s.receivePointed wire s.reader with
  | (.need n,_) => s.need n
  | (.ready t msg events rest,answer) =>
    let next := {s.tail t rest with
      driveDrops := t.xdndOwner?.isSome,pointer := s.pointer.hear msg}
    let next := next.hear answer
    if t.client.closed then
      if wire.critical then throw (.protocol "X11" "connection lost during settings grab")
      if let .response d := msg then
        if let .error err := d.response then
          throw (.protocol "X11" s!"server error at sequence {err.sequence}, opcode {err.major}")
      return next.stop s.exitCode.isNone
    let next ← next.events events
    if wire.preferences == t.preferences then return next
    -- Preserve native XSETTINGS notifications without a portal override.
    if s.portal == {} then return ← next.offer [.appearance next.appearance]
    next.refresh s

private def State.config (s : State σ μ ε ρ lim) (wire : MultiSession.State lim) :
    Result (Runtime.Config μ lim) := do
  let raster ← Startup.target lim s.cfg.startup.size wire.openingScale wire.client.choice.pixels
  return {
    context := {fonts := s.cfg.fonts,env := s.cfg.env,scale := wire.openingScale,
                constraints := .tight s.cfg.startup.size}
    target := {raster with background := s.cfg.background}
    host := s.cfg.host,controlMotion := s.cfg.controlMotion,applicationName := s.cfg.applicationName}

-- There is a place for each frame, and none has more pixels than the largest surface.
private def framesFit (lim : Limits) (frames : Array Windows.Frame) : Result Unit := do
  lim.check .eventQueue frames.size
  if frames.any fun f => 4*(lim.side*lim.side) < framePixels f.present then
    throw (.invalidArgument "X11 frame area limit")

private theorem framesFit_ok {frames : Array Windows.Frame} (ok : framesFit lim frames = .ok ()) :
    frames.size ≤ lim.eventQueue ∧ ∀ f ∈ frames.toList, framePixels f.present ≤ 4*(lim.side*lim.side) := by
  simp only [framesFit,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i fits
  split at ok <;> try contradiction
  rename_i none
  refine ⟨(Limits.check_eq_ok_iff ..).mp fits,fun f mem => Nat.le_of_not_lt fun big => none ?_⟩
  rw [← Array.any_toList,List.any_eq_true]
  exact ⟨f,mem,decide_eq_true big⟩

private def State.install (s : State σ μ ε ρ lim) (rt : Windows.Machine σ μ ε ρ lim)
    (out : Windows.Output μ ε) : Result (State σ μ ε ρ lim) := do
  let ime := if rt.state.stopping || out.exit.isSome then none
    else s.ime.map (·.sync rt.state)
  let pointer := (s.point out.pointers).keep rt.state.roster.live lim.children
  let next := {s with runtime := some rt,exitCode := out.exit,ime,pointer}
  if out.exit.isSome then
    return {next with
      inputs := [],actions := [],submitted := false,transferId := none
      -- A transfer that the end cuts off keeps its tag for itself.
      clipboardTag := if s.submitted then s.clipboardTag + 1 else s.clipboardTag
      runtime := some {rt with clipboard := none}}
  if s.stopped then return next
  let next ← next.arm rt
  lim.check .eventQueue (out.removed.length + out.added.length)
  framesFit lim out.frames
  let actions := out.removed.map Action.remove ++ out.added.map Action.create ++
    out.frames.toList.map Action.metadata
  return {next with actions}

-- Every turn of the application comes through here. One that asks for more than the limits allow is an
-- error before anything of it is kept or carried out. The last output is not refused, because the end must not fail
-- for a limit. The turns after a lost connection are checked like all others: a program could answer each message
-- that still comes with more commands.
private def State.commit (s : State σ μ ε ρ lim) (rt : Windows.Machine σ μ ε ρ lim)
    (out : Windows.Output μ ε) : Result (State σ μ ε ρ lim) := do
  if out.exit.isNone then rt.allow out
  s.install rt out

private theorem commit_split {s t : State σ μ ε ρ lim} {rt : Windows.Machine σ μ ε ρ lim}
    {out : Windows.Output μ ε} (ok : s.commit rt out = .ok t) :
    (out.exit = none → rt.allow out = .ok ()) ∧ s.install rt out = .ok t := by
  simp only [State.commit,bind,Except.bind] at ok
  split at ok
  · split at ok
    · contradiction
    · rename_i fits; exact ⟨fun _ => fits,ok⟩
  · rename_i ending
    exact ⟨fun last => absurd (by simp [last]) ending,ok⟩

-- The last output does not meet the limits.
private theorem commit_ending {s : State σ μ ε ρ lim} {rt : Windows.Machine σ μ ε ρ lim}
    {out : Windows.Output μ ε} (ending : out.exit.isSome = true) :
    s.commit rt out = s.install rt out := by
  have skip : out.exit.isNone = false := by
    cases e : out.exit with
    | none => rw [e] at ending; contradiction
    | some _ => rfl
  rw [State.commit,skip]
  rfl

-- All typed actions are submitted behind older packets. Opening must wait
-- for the retirement reply, even if the previous DestroyWindow was written.
private def State.stage (s : State σ μ ε ρ lim) (wire : MultiSession.State lim) :
    Result (State σ μ ε ρ lim) := do
  let action :: rest := s.actions | throw (.protocol "X11" "missing window action")
  let next := {s with actions := rest}
  match action with
  | .remove o =>
    return {next with session := some (← wire.closeWindow o),pointer := s.pointer.forget o}
  | .create o =>
    let some rt := s.runtime | throw (.protocol "X11" "missing window roster")
    let some w := rt.state.declared.lookup o.key | throw (.notFound "new X11 window")
    return {next with session := some (← wire.openWindow o w.title w.options)}
  | .metadata f =>
    let some live := s.runtime.bind (fun rt => rt.state.windows[f.owner]?)
      | throw (.notFound "missing retained X11 window")
    let wire := wire.installScale f.owner live.cfg.context.scale
    let wire ← wire.update f.owner f.title f.options
    let some slot := wire.lookup f.owner | throw (.notFound "missing X11 presentation")
    let root := live.host.route.root
    let registered := s.acceptsDrops && root.any fun t =>
      (HitTarget.frontToBack t).any (fun hit => hit.handlers.onFileDrop.isSome)
    let wire ← if wire.drops.enabled slot.window == registered then pure wire
      else wire.setXdnd f.owner registered
    let repairDrops := s.repairDrops || wire.xdndOwner? == some f.owner
    let actions := if f.present.isEmpty then rest else .upload f.owner f.present :: rest
    return {next with session := some wire,actions,repairDrops}
  | .upload o ops =>
    let (wire,transfer) ← wire.prepare o ops
    return {next with session := some wire,remaining := wire.pending,transfer}

/-- Decode one more packet before the waiting sample gets its frame. Only a sample that every
input behind it could still replace waits for that. -/
def State.ahead (s : State σ μ ε ρ lim) : Bool :=
  s.latching && s.inspect && match s.inputs with
    | .ordinary (.native o e) :: rest =>
      let a : Queued μ ρ := .ordinary (.native o e)
      !Latency.barrier (Queued.view o) a && rest.getLast?.all (Latency.supersedes (Queued.view o) a)
    | _ => false

private inductive Work where
  | filter | inputPump | waitInput
  | fill | attach | pace | settingsWrite | write | selectionWrite | dropWrite | dropDrive | cursorWrite | clipboard | grant | read | ahead | launch | runtime | stage | shutdown | idle
  deriving DecidableEq

private def State.work (s : State σ μ ε ρ lim) : Work := Id.run do
  if s.stopped then return if s.exitCode.isSome then .idle else .runtime
  if s.transfer.isSome then return .fill
  let receiveNext := if s.inspect then Work.read else Work.idle
  if !s.closing && !s.session.any (·.critical) && s.ime.any (·.immediate s.now) then
    return .inputPump
  let some wire := s.session | return receiveNext
  if wire.critical then return if wire.settingsWritable then .settingsWrite else receiveNext
  if wire.writable then return .write
  if wire.selectionWritable && s.exitCode.isNone then return .selectionWrite
  -- If an operation is held behind a sequence or retirement fence, read
  -- every packet preceding its reply before resubmitting it.
  if wire.pending != 0 || !wire.ready then return receiveNext
  if s.exitCode.isSome then
    if s.pointer.held.isEmpty then return .shutdown
    return if s.pointing wire then .cursorWrite else receiveNext
  if wire.settingsWritable then return .settingsWrite
  if wire.attachable?.isSome then return .attach
  if s.vsync.isSome && wire.pacable?.isSome then return .pace
  let some rt := s.runtime | return .launch
  if let job :: _ := s.actions then
    if let .create _ := job then
      if !wire.canOpen then return receiveNext
    return .stage
  if s.pointing wire then return .cursorWrite
  -- Repair before a deferred Status is sent. A complete file message
  -- enters the same ordered retry queue used for ordinary owner input.
  if !s.repairDrops && wire.xdndWritable then return .dropWrite
  if rt.busy then return .runtime
  if s.repairDrops || s.driveDrops then return .dropDrive
  if rt.clipboard.isSome then
    -- A scoped transfer is also visited while the wire is occupied, to drop a lapsed grant.
    if rt.scope.isSome then
      if s.submitted then
        if wire.selections.completion.isSome then return .grant
      else if wire.selections.available || s.stalledAt != some s.now then return .grant
    else if s.submitted then
      if wire.selections.completion.isSome then return .clipboard
    else if wire.selections.available then return .clipboard
  if s.tick || s.ime.any (·.delivering) then return .runtime
  if s.queuedKeyWait then return .waitInput
  if s.inputs matches .key _ :: _ then return .filter
  let rescale := wire.scaleChange?.isSome
  if s.ahead && !rescale then return .ahead
  if !s.inputs.isEmpty || rescale then return .runtime
  return receiveNext

-- A display protocol fence can require more X11 reads even while a key
-- waits. Only apply backpressure once the scheduler reaches that key.
private def Work.runnable (work : Work) : Bool :=
  work != .idle && work != .waitInput

/-- Pause new display bytes and producer work until IBus or a clock wake.
An older X11 fence or settings grab retains normal read priority. -/
def State.inputWaiting (s : State σ μ ε ρ lim) : Bool := s.work == .waitInput

-- At most one typed transition per quantum. A frame repair runs once,
-- then normal transitions continue until the receiver needs a new packet.
private def State.dropDrive (s : State σ μ ε ρ lim) : Result (State σ μ ε ρ lim) := do
  let some wire := s.session | throw (.protocol "X11" "missing drop session")
  let some rt := s.runtime | throw (.protocol "X11" "missing drop runtime")
  let idle := {s with repairDrops := false,driveDrops := false}
  let some owner := wire.xdndOwner? | return idle
  let some targets := if s.acceptsDrops then rt.fileTargets owner else none
    | return {idle with session := some (← wire.setXdnd owner false)}
  let some (wire,delivery) := wire.driveXdnd owner targets s.repairDrops
    | return {idle with driveDrops := s.repairDrops}
  let next := {idle with session := some wire,driveDrops := true}
  let some d := delivery | return next
  let some queued := rt.fileDrop owner d | throw (.protocol "X11" "stale file target")
  return {next with runtime := some queued}

-- The same owner may have been removed by a previous event in this read,
-- between a press and a release, or while a background task was completing.
private def addressed : Windows.Input μ ρ → Option Owner
  | .native o _ | .assist o _ | .service o _ | .scale o _ | .taskDone o .. | .effectDone o .. | .acknowledge o .. => some o
  | _ => none

-- Consult the installed editor only when the entire preceding batch and
-- its runtime continuations have settled. A retry retains the whole pair.
private def State.filter (s : State σ μ ε ρ lim) : Result (State σ μ ε ρ lim) := do
  let .key b :: rest := s.inputs | throw (.protocol "X11" "missing key batch")
  let some rt := s.runtime | throw (.protocol "X11" "missing runtime")
  let next := {s with inputs := rest}
  if !rt.state.roster.live b.owner then return next
  let some ime := s.ime | return {next with inputs := localEvents b ++ rest}
  let (ime,verdict) := ime.filter rt.state s.now b.key
  let inputs := match verdict with
    | .retry => s.inputs
    | .held => rest
    | .bypass => localEvents b ++ rest
  return {s with ime := some ime,inputs}

-- One event of the application, and its publication.
private def State.deliver (s : State σ μ ε ρ lim) (rt : Windows.Machine σ μ ε ρ lim)
    (e : Windows.Input μ ρ) : Result (State σ μ ε ρ lim × Windows.Output μ ε) := do
  let (rt,out) ← s.advance rt e
  return (← s.commit rt out,out)

-- What the input method and the frame clock must see before the application does.
private def State.observe (s : State σ μ ε ρ lim) (rt : Windows.Machine σ μ ε ρ lim) :
    Windows.Input μ ρ → State σ μ ε ρ lim × Windows.Machine σ μ ε ρ lim
  | .native o raw =>
    ({s with
      ime := s.ime.map (fun ime => InputMethod.State.observe ime o raw)
      arrivals := rt.hear (ρ := ρ) (.native o raw) s.arrivals},rt)
  | .clock time => s.timed rt time
  | _ => (s,rt)

/-- The next input of the application, and how many samples it replaces. -/
structure Taken (μ ρ : Type) where
  input : Windows.Input μ ρ
  rest : List (Queued μ ρ)
  skipped : Nat := 0

/-- Whether samples for this window may be skipped now. -/
def State.permits (s : State σ μ ε ρ lim) (rt : Windows.Machine σ μ ε ρ lim) (o : Owner) : Bool :=
  s.latching && rt.state.roster.live o &&
    rt.state.windows[o]?.any (Runtime.Latency.allowed .hover)

/-- Take the oldest input, or the newest sample that may replace it. -/
def State.choose (s : State σ μ ε ρ lim) (rt : Windows.Machine σ μ ε ρ lim)
    (e : Windows.Input μ ρ) (tail : List (Queued μ ρ)) : Taken μ ρ :=
  match e with
  | .native o _ =>
    if s.latching && tail.head?.any (Latency.supersedes (Queued.view o) (.ordinary e)) &&
        s.permits rt o then
      let l := Latency.newest lim (Queued.view o) ⟨.ordinary e,0⟩ tail
      match l.held.event with
      | .ordinary e => ⟨e,l.rest,l.held.skipped⟩
      | .key _ => ⟨e,tail,0⟩
    else ⟨e,tail,0⟩
  | _ => ⟨e,tail,0⟩

/-- Take the next ordinary input. Without one, the connection was lost. -/
def State.take (s : State σ μ ε ρ lim) (rt : Windows.Machine σ μ ε ρ lim) : Result (Taken μ ρ) :=
  match s.inputs with
  | .ordinary e :: tail => .ok (s.choose rt e tail)
  | .key _ :: _ => .error (.protocol "X11" "unfiltered key")
  | [] => match rt.state.roster.owners.head? with
    | none => .error (.protocol "X11" "missing disconnect owner")
    | some o => .ok ⟨.native o (.window .disconnected),[],0⟩

/-- A secure dwell must not continue across samples that nobody observed. -/
def Taken.start (t : Taken μ ρ) (rt : Windows.Machine σ μ ε ρ lim) : Windows.Machine σ μ ε ρ lim :=
  if t.skipped = 0 then rt else match t.input with
    | .native o _ =>
      {rt with state.windows := rt.state.windows.modify o Runtime.Latency.interrupt}
    | _ => rt

/-- The machine that gets a taken input. A press that was made before the rest of its target was over must not
count because the program read it late. So its window forgets the rest first. -/
def State.started (s : State σ μ ε ρ lim) (t : Taken μ ρ) (rt : Windows.Machine σ μ ε ρ lim) :
    Windows.Machine σ μ ε ρ lim := (t.start rt).restrain s.monitor t.input

private def State.ordinary (s : State σ μ ε ρ lim) (rt : Windows.Machine σ μ ε ρ lim) :
    Result (State σ μ ε ρ lim × Windows.Output μ ε) := do
  let t ← s.take rt
  let next := {s with inputs := t.rest}
  if (addressed t.input).any (fun o => !rt.state.roster.live o) then return (next,{})
  let (next,rt) := next.observe (s.started t rt) t.input
  next.deliver rt t.input

private def State.run (s : State σ μ ε ρ lim) : Result (State σ μ ε ρ lim × Windows.Output μ ε) := do
  let some rt := s.runtime | throw (.protocol "X11" "missing application runtime")
  if rt.busy then
    let (rt,out) := s.resume rt
    return (← s.commit rt out,out)
  if s.tick then
    let (s,rt) := s.timed rt (s.now-s.epoch)
    return ← State.deliver {s with tick := false} rt (.clock (s.now-s.epoch))
  if let some ime := s.ime then
    if ime.delivering then
      let (ime,event) := ime.drain (ρ := ρ) rt.state
      let next := {s with ime := some ime}
      let some e := event | return (next,{})
      return ← next.deliver rt e
  -- Finish the old coordinate batch before requesting the new frame.
  -- Publication installs its input mapping in the metadata action above.
  if s.inputs.isEmpty && !s.stopped then
    if let some (wire,o,value) := s.session.bind (·.takeScale) then
      let next := {s with session := some wire}
      if !rt.state.roster.live o then return (next,{})
      return ← next.deliver rt (.scale o value)
  s.ordinary rt

/-- Start the transfer of the command in the slot. A paste into a text field reads as a read for the
program does. Recheck the submitting generation and its activation ledger at handoff, including any
time spent waiting for a previous conversion's cleanup. -/
def beginSelection (wire : MultiSession.State lim) (rt : Windows.Machine σ μ ε ρ lim)
    (owner : Owner) (receipt : Commands.Receipt μ ε) (tag now : Nat) :
    Result (MultiSession.State lim) := do
  let some w := rt.state.windows[owner]?.filter (fun _ => rt.state.roster.live owner)
    | throw (.notFound "retired clipboard window")
  let ledger := w.host.route.activation.tick lim now
  match ← Clipboard.request lim ledger receipt.request with
  | some (.copy p) => wire.submitSelection owner tag .clipboard (.claim p)
  | some (.paste _) | some (.fieldPaste _) => wire.submitSelection owner tag .clipboard (.read .utf8)
  | none => throw (.invalidArgument "unexpected clipboard request")

/-- Recheck the slot decision before constructing a request. In particular
the placeholder command of a field paste has no bearing on authorization.
This is application submission, separate from receiving selection traffic
or servicing protocol replies on the display connection. -/
def State.submit (s : State σ μ ε ρ lim) (wire : MultiSession.State lim)
    (rt : Windows.Machine σ μ ε ρ lim) (owner : Owner) (r : Commands.Receipt μ ε) :
    Result (MultiSession.State lim) := do
  if let some cfg := s.profile? then
    let some cap := Capability.receipt r | throw (.invalidArgument "denied clipboard request")
    if let .error denied := cfg.policy.check cap then throw (Windows.Restricted.reason denied)
  beginSelection wire rt owner r s.clipboardTag (s.now-s.epoch)

private def delivery (request : Commands.Request μ ε) (result : Result (SelectionWire.Value lim)) :
    Result (Option μ) := do
  match request,← result with
  | .privileged _ (.clipboardWrite _),.owned => return none
  | .clipboardRead k,.text payload => return some (k payload.text)
  | _,_ => throw (.protocol "X11" "mismatched clipboard result")

/-- The text of a finished read for a text field. -/
def fieldText (result : Result (SelectionWire.Value lim)) : Result String := do
  match ← result with
  | .text payload => return payload.text
  | _ => throw (.protocol "X11" "mismatched clipboard result")

private def reason {α : Type} : Result α → Option Error
  | .ok _ => none
  | .error e => some e

/-- Free the slot and give the result to whoever asked: a text to the field with this ticket, anything
else to the program. Also the reason to report, if there is no result. For a field it is always the same
one (`Clipboard.told`), because that of the wire can have the size of the text. -/
def finishSelection (rt : Windows.Machine σ μ ε ρ lim) (o : Owner) (r : Commands.Receipt μ ε)
    (result : Result (SelectionWire.Value lim)) :
    Result (Windows.Machine σ μ ε ρ lim × Option Error) := do
  let result := if rt.state.roster.live o then result
    else .error (.notFound "retired clipboard owner")
  if r.request.ticket?.isSome then
    let text := fieldText result
    return (← rt.completePaste o text.toOption,(reason text).map (Clipboard.told r.request))
  let delivered := delivery r.request result
  return (← rt.completeClipboard o delivered.toOption.join,reason delivered)

/-- Whether the command in the clipboard slot was given to the wire. Its result is not here yet. -/
def State.awaiting (s : State σ μ ε ρ lim) : Bool := s.submitted

/-- The transaction identifier used for this slot until the runtime consumes its result. -/
def State.selectionTag (s : State σ μ ε ρ lim) : Nat := s.clipboardTag

/-- The pending application slot is the grant. Never use the X server
timestamp as an activation clock or start a fresh lifetime on discovery.
The frame and slot must still name the same transaction and payload. -/
def State.permitClaim (s : State σ μ ε ρ lim) (frame : ClaimFrame) (sample : Instant) : Bool :=
  match s.session,s.runtime with
  | some wire,some rt =>
    match wire.selections.claim? frame.serial,rt.clipboard with
    | some (o,tag,payload),some (owner,receipt) =>
      match receipt.request,rt.state.windows[o]? with
      | .privileged token (.clipboardWrite text),some w =>
        s.awaiting && o == owner && tag == s.selectionTag && rt.state.roster.live o &&
          (w.host.route.activation.tick lim (max s.now sample - s.epoch)).accepts lim token &&
          decide (payload.bytes = Utf8.encode text)
      | _,_ => false
    | _,_ => false
  | _,_ => false

/-- A positive decision identifies the current live owner, UTF-8 bytes,
pending serial and original command authorization at the fresh sample. -/
theorem State.permitClaim_checked {s : State σ μ ε ρ lim} {frame : ClaimFrame} {sample}
    (permitted : s.permitClaim frame sample = true) :
    ∃ wire rt o receipt payload token text w,
      s.session = some wire ∧ s.runtime = some rt ∧ s.awaiting = true ∧
      wire.selections.claim? frame.serial = some (o,s.selectionTag,payload) ∧
      rt.clipboard = some (o,receipt) ∧ receipt.request = .privileged token (.clipboardWrite text) ∧
      payload.bytes = Utf8.encode text ∧ rt.state.roster.live o = true ∧
      rt.state.windows[o]? = some w ∧
      (w.host.route.activation.tick lim (max s.now sample - s.epoch)).accepts lim token = true := by
  unfold permitClaim at permitted
  split at permitted <;> try contradiction
  rename_i wire rt present active
  split at permitted <;> try contradiction
  rename_i o tag payload owner receipt claim slot
  split at permitted <;> try contradiction
  rename_i token text w request stored
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at permitted
  obtain ⟨⟨⟨⟨⟨waiting,rfl⟩,rfl⟩,live⟩,allowed⟩,bytes⟩ := permitted
  exact ⟨_,_,_,_,_,_,_,_,present,active,waiting,claim,slot,request,bytes,live,stored,allowed⟩

/-- With the actual slot and serialized bytes matched, the start check
is exactly the activation check, including its inclusive deadline. -/
theorem State.permitClaim_of_slot {s : State σ μ ε ρ lim} {frame : ClaimFrame} {sample}
    {wire rt o receipt payload token text w}
    (session : s.session = some wire) (runtime : s.runtime = some rt) (waiting : s.awaiting = true)
    (claim : wire.selections.claim? frame.serial = some (o,s.selectionTag,payload))
    (slot : rt.clipboard = some (o,receipt))
    (request : receipt.request = .privileged token (.clipboardWrite text))
    (bytes : payload.bytes = Utf8.encode text) (live : rt.state.roster.live o = true)
    (stored : rt.state.windows[o]? = some w) :
    s.permitClaim frame sample =
      (w.host.route.activation.tick lim (max s.now sample - s.epoch)).accepts lim token := by
  simp [permitClaim,session,runtime,waiting,claim,slot,request,bytes,live,stored]

/-- The rest of an input, as the program given to `start` handles it. -/
def State.proceed (s : State σ μ ε ρ lim) (rt : Windows.Machine σ μ ε ρ lim) :
    Windows.Machine σ μ ε ρ lim × Windows.Output μ ε := s.resume rt

/-- One step for the command in the clipboard slot: give it to the wire, or take its result and let
the application go on. The loop does this only when the application has settled. -/
def State.clipboard (s : State σ μ ε ρ lim) :
    Result (State σ μ ε ρ lim × Windows.Output μ ε) := do
  let some wire := s.session | throw (.protocol "X11" "missing selection session")
  let some rt := s.runtime | throw (.protocol "X11" "missing clipboard runtime")
  let some (o,r) := rt.clipboard | throw (.protocol "X11" "missing clipboard command")
  let (wire,result) ← if s.submitted then do
      let some (c,w) := wire.takeSelection | throw (.protocol "X11" "missing selection response")
      if c.owner != o || c.tag != s.clipboardTag || c.channel != .clipboard then
        throw (.protocol "X11" "misaddressed selection response")
      pure (w,c.result)
    else do
      match s.submit wire rt o r with
      | .ok w => return ({s with session := some w,submitted := true},{})
      | .error e => pure (wire,.error e)
  let (rt,failed) ← finishSelection rt o r result
  let (rt,out) := s.resume rt
  let out := match failed with
    | none => out
    | some e => {out with records := #[(o,⟨r.command,.denied e⟩)] ++ out.records}
  let next := {s with session := some wire,submitted := false,clipboardTag := s.clipboardTag + 1}
  return (← next.commit rt out,out)

/-! ### Scoped transfers

The slot of a scoped session has a grant with a typed ID. `clipboardTag` names the transaction on
the wire and `transferId` names the grant that it was submitted for. The two are set together and
end together.
-/

/-- What the wire reports, for the grant protocol. A list of formats answers no transfer. -/
def terminal : Result (SelectionWire.Value lim) → Clipboard.Permissions.Terminal
  | .ok (.text payload) => .received payload.bytes
  | .ok .owned => .written
  | .ok (.targets _) | .error _ => .failed

/-- The reason in a refusal: that of the wire, or the fixed one of the class. It has no payload. For a
text field it is always the same one (`Clipboard.told`). -/
def refusal (r : Commands.Receipt μ ε) (result : Result (SelectionWire.Value lim)) : Error :=
  Clipboard.told r.request <| match result with
    | .error e => e
    | .ok _ => Windows.Restricted.reason ((Capability.receipt r).getD .clipboardRead)

/-- After a transfer ended, let the application go on with its next command. The wire tag and the
typed ID retire together. A refusal is reported without the command. -/
private def State.settle (s : State σ μ ε ρ lim) (wire : MultiSession.State lim)
    (rt : Windows.Machine σ μ ε ρ lim) (o : Owner) (failed : Option Error) :
    Result (State σ μ ε ρ lim × Windows.Output μ ε) := do
  let (rt,out) := s.resume rt
  let out := match failed with
    | none => out
    | some e => {out with records := #[(o,Windows.Restricted.denial e)] ++ out.records}
  let next := {s with
    session := some wire,submitted := false,clipboardTag := s.clipboardTag + 1
    transferId := none,stalledAt := none}
  return (← next.commit rt out,out)

/-- One step for a scoped transfer. A new one is submitted only by its grant, in the same step as
the wire command. With an occupied wire it waits, and its grant is checked again. A result ends the
transfer with the ID that was stored at submission, never the one that is in the slot by now. -/
def State.grant (s : State σ μ ε ρ lim) :
    Result (State σ μ ε ρ lim × Windows.Output μ ε) := do
  let some wire := s.session | throw (.protocol "X11" "missing selection session")
  let some rt := s.runtime | throw (.protocol "X11" "missing clipboard runtime")
  let some (o,r) := rt.clipboard | throw (.protocol "X11" "missing clipboard command")
  let some cfg := s.profile? | throw (.protocol "X11" "scoped clipboard without a profile")
  let some held := Windows.Restricted.Scoped.unpack? cfg rt
    | throw (.protocol "X11" "missing clipboard scope")
  let now := s.now-s.epoch
  if s.submitted then
    let some (c,w) := wire.takeSelection | throw (.protocol "X11" "missing selection response")
    if c.owner != o || c.tag != s.clipboardTag || c.channel != .clipboard then
      throw (.protocol "X11" "misaddressed selection response")
    let some id := s.transferId | throw (.protocol "X11" "missing transfer identity")
    let (next,reply) := held.complete now id (terminal c.result)
    match reply with
    | .busy | .stale => throw (.protocol "X11" "stale clipboard transfer")
    | .delivered | .written => s.settle w next.pack o none
    | .refused => s.settle w next.pack o (some (refusal r c.result))
  else
    let (bound,choice) := held.prepare now
    match choice with
    | .idle => throw (.protocol "X11" "unsettled clipboard transfer")
    | .refused => s.settle wire bound.pack o (some (refusal (lim := lim) r (.ok .owned)))
    | .selected c =>
      let (next,action) := bound.handoff now c (.start wire.selections.available)
      match action with
      | .submit sent =>
        match s.submit wire next.pack o r with
        | .ok w =>
          return ({s with session := some w,runtime := some next.pack,submitted := true
                          transferId := some (Windows.Restricted.Scoped.identity sent)
                          stalledAt := none},{})
        | .error e =>
          s.settle wire (next.retire (Windows.Restricted.Scoped.identity sent)).pack o
            (some (refusal (lim := lim) r (.error e)))
      | .stalled => return ({s with runtime := some next.pack,stalledAt := some s.now},{})
      | .retired => s.settle wire next.pack o (some (refusal (lim := lim) r (.ok .owned)))
      | .continue .. | .ignored => throw (.protocol "X11" "inconsistent clipboard transfer")

open Windows.Restricted.Scoped (Session TransferId unpack? identity) in
/-- Everything that a step for a scoped transfer can do, with the session before and after. -/
inductive Grant (s : State σ μ ε ρ lim) : State σ μ ε ρ lim → Windows.Output μ ε → Prop where
  /-- The grant is submitted with its wire command, and its typed ID is stored. -/
  | submit {cfg wire rt o r w} {held bound next : Session cfg σ μ ε ρ lim} {c sent}
      (profile : s.profile? = some cfg) (session : s.session = some wire)
      (runtime : s.runtime = some rt) (slot : rt.clipboard = some (o,r))
      (opened : unpack? cfg rt = some held) (fresh : s.submitted = false)
      (prepared : held.prepare (s.now-s.epoch) = (bound,.selected c))
      (passed : bound.handoff (s.now-s.epoch) c (.start wire.selections.available) =
        (next,.submit sent))
      (call : s.submit wire next.pack o r = .ok w) :
      Grant s {s with session := some w,runtime := some next.pack,submitted := true
                      transferId := some (identity sent),stalledAt := none} {}
  /-- The wire is occupied. The grant is still good and keeps its place. -/
  | stall {cfg wire rt o r} {held bound next : Session cfg σ μ ε ρ lim} {c}
      (profile : s.profile? = some cfg) (session : s.session = some wire)
      (runtime : s.runtime = some rt) (slot : rt.clipboard = some (o,r))
      (opened : unpack? cfg rt = some held) (fresh : s.submitted = false)
      (prepared : held.prepare (s.now-s.epoch) = (bound,.selected c))
      (passed : bound.handoff (s.now-s.epoch) c (.start wire.selections.available) = (next,.stalled)) :
      Grant s {s with runtime := some next.pack,stalledAt := some s.now} {}
  /-- The command in the slot gets no grant. -/
  | refuse {cfg wire rt o r t out e} {held bound : Session cfg σ μ ε ρ lim}
      (profile : s.profile? = some cfg) (session : s.session = some wire)
      (runtime : s.runtime = some rt) (slot : rt.clipboard = some (o,r))
      (opened : unpack? cfg rt = some held) (fresh : s.submitted = false)
      (prepared : held.prepare (s.now-s.epoch) = (bound,.refused))
      (done : s.settle wire bound.pack o (some e) = .ok (t,out)) : Grant s t out
  /-- The grant lapsed before its submission. -/
  | lapse {cfg wire rt o r t out e} {held bound next : Session cfg σ μ ε ρ lim} {c}
      (profile : s.profile? = some cfg) (session : s.session = some wire)
      (runtime : s.runtime = some rt) (slot : rt.clipboard = some (o,r))
      (opened : unpack? cfg rt = some held) (fresh : s.submitted = false)
      (prepared : held.prepare (s.now-s.epoch) = (bound,.selected c))
      (passed : bound.handoff (s.now-s.epoch) c (.start wire.selections.available) = (next,.retired))
      (done : s.settle wire next.pack o (some e) = .ok (t,out)) : Grant s t out
  /-- The wire refused the command, so the grant ends too. -/
  | reject {cfg wire rt o r t out e} {held bound next : Session cfg σ μ ε ρ lim} {c sent}
      (profile : s.profile? = some cfg) (session : s.session = some wire)
      (runtime : s.runtime = some rt) (slot : rt.clipboard = some (o,r))
      (opened : unpack? cfg rt = some held) (fresh : s.submitted = false)
      (prepared : held.prepare (s.now-s.epoch) = (bound,.selected c))
      (passed : bound.handoff (s.now-s.epoch) c (.start wire.selections.available) =
        (next,.submit sent))
      (call : s.submit wire next.pack o r = .error e)
      (done : s.settle wire (next.retire (identity sent)).pack o
        (some (refusal (lim := lim) r (.error e))) = .ok (t,out)) : Grant s t out
  /-- The result of the wire command ends the transfer with the stored ID. -/
  | reply {cfg wire rt o r t out w answer id reply failed} {held next : Session cfg σ μ ε ρ lim}
      (profile : s.profile? = some cfg) (session : s.session = some wire)
      (runtime : s.runtime = some rt) (slot : rt.clipboard = some (o,r))
      (opened : unpack? cfg rt = some held) (sent : s.submitted = true)
      (took : wire.takeSelection = some (answer,w)) (owner : answer.owner = o)
      (tag : answer.tag = s.clipboardTag) (channel : answer.channel = .clipboard)
      (stored : s.transferId = some id)
      (ended : held.complete (s.now-s.epoch) id (terminal answer.result) = (next,reply))
      (known : reply ≠ .busy ∧ reply ≠ .stale)
      (told : failed = none ↔ reply = .delivered ∨ reply = .written)
      (done : s.settle w next.pack o failed = .ok (t,out)) : Grant s t out

/-- A successful step is one of these. -/
theorem State.grant_ok {s t : State σ μ ε ρ lim} {out : Windows.Output μ ε}
    (ok : s.grant = .ok (t,out)) : Grant s t out := by
  simp only [State.grant,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  split at ok <;> try contradiction
  rename_i wire session
  split at ok <;> try contradiction
  rename_i rt runtime
  split at ok <;> try contradiction
  rename_i o r slot
  split at ok <;> try contradiction
  rename_i cfg profile
  split at ok <;> try contradiction
  rename_i held opened
  split at ok
  · rename_i sent
    split at ok <;> try contradiction
    rename_i answer w took
    split at ok <;> try contradiction
    rename_i addressed
    simp only [Bool.or_eq_true,bne_iff_ne,ne_eq,not_or,Decidable.not_not] at addressed
    split at ok <;> try contradiction
    rename_i id stored
    generalize ended : held.complete (s.now-s.epoch) id (terminal answer.result) = pair at ok
    obtain ⟨next,reply⟩ := pair
    cases reply <;> try contradiction
    all_goals
      exact .reply profile session runtime slot opened sent took addressed.1.1 addressed.1.2
        addressed.2 stored ended (by simp) (by simp) ok
  · rename_i fresh
    have fresh : s.submitted = false := by simpa using fresh
    generalize prepared : held.prepare (s.now-s.epoch) = pair at ok
    obtain ⟨bound,choice⟩ := pair
    cases choice with
    | idle => contradiction
    | refused => exact .refuse profile session runtime slot opened fresh prepared ok
    | selected c =>
      dsimp only at ok
      generalize passed : bound.handoff (s.now-s.epoch) c (.start wire.selections.available) = pair at ok
      obtain ⟨next,action⟩ := pair
      cases action <;> try contradiction
      case submit sent =>
        dsimp only at ok
        split at ok
        · rename_i w call
          cases ok
          exact .submit profile session runtime slot opened fresh prepared passed call
        · rename_i e call
          exact .reject profile session runtime slot opened fresh prepared passed call ok
      case stalled =>
        cases ok
        exact .stall profile session runtime slot opened fresh prepared passed
      case retired => exact .lapse profile session runtime slot opened fresh prepared passed ok

/-- The same step without the grants: a submission of the command in the slot, a wait, or an end that
empties the slot. -/
theorem Grant.outline {s t : State σ μ ε ρ lim} {out : Windows.Output μ ε} (h : Grant s t out) :
    ∃ wire rt o r, s.session = some wire ∧ s.runtime = some rt ∧ rt.clipboard = some (o,r) ∧
      ((∃ w m id, m.clipboard = rt.clipboard ∧ s.submit wire m o r = .ok w ∧ out = {} ∧
          t = {s with session := some w,runtime := some m,submitted := true
                      transferId := some id,stalledAt := none}) ∨
       (∃ m, m.clipboard = rt.clipboard ∧ s.submitted = false ∧ out = {} ∧
          t = {s with runtime := some m,stalledAt := some s.now}) ∨
       ∃ w m failed, (w = wire ∨ ∃ c, wire.takeSelection = some (c,w)) ∧ m.clipboard = none ∧
          s.settle w m o failed = .ok (t,out)) := by
  open Windows.Restricted.Scoped in
  cases h with
  | submit _ session runtime slot opened _ prepared passed call =>
    refine ⟨_,_,_,_,session,runtime,slot,.inl ⟨_,_,_,?_,call,rfl,rfl⟩⟩
    show _ = _
    rw [← (Windows.Restricted.Scoped.pack_unpack opened).1,← (Session.prepared prepared).1,← (Session.submitted passed).2.2.2.1]
    rfl
  | stall _ session runtime slot opened fresh prepared passed =>
    refine ⟨_,_,_,_,session,runtime,slot,.inr (.inl ⟨_,?_,fresh,rfl,rfl⟩)⟩
    cases (Session.stalled passed).2.1
    rw [← (Windows.Restricted.Scoped.pack_unpack opened).1,← (Session.prepared prepared).1]
    rfl
  | refuse _ session runtime slot opened _ prepared done =>
    refine ⟨_,_,_,_,session,runtime,slot,.inr (.inr ⟨_,_,_,.inl rfl,?_,done⟩)⟩
    cases (Session.prepare_refused prepared).1
    rfl
  | lapse _ session runtime slot opened _ prepared passed done =>
    refine ⟨_,_,_,_,session,runtime,slot,.inr (.inr ⟨_,_,_,.inl rfl,?_,done⟩)⟩
    obtain ⟨here,rfl⟩ := Session.handoff_retired passed
    exact (Session.retired here).2.1
  | reject _ session runtime slot opened _ prepared passed call done =>
    refine ⟨_,_,_,_,session,runtime,slot,.inr (.inr ⟨_,_,_,.inl rfl,?_,done⟩)⟩
    exact (Session.retired (Session.submitted_current passed)).2.1
  | @reply _ _ _ _ _ _ _ _ _ id reply _ held next _ session runtime slot opened _ took _ _ _ _ ended known _ done =>
    refine ⟨_,_,_,_,session,runtime,slot,.inr (.inr ⟨_,_,_,.inr ⟨_,took⟩,?_,done⟩)⟩
    cases busy : held.machine.busy with
    | true =>
      rw [Session.complete_busy busy] at ended
      cases ended
      exact absurd rfl known.1
    | false =>
      by_cases same : held.current.map identity = some id
      · obtain ⟨c,current,rfl⟩ := Option.map_eq_some_iff.mp same
        exact (Session.complete_clears busy current ended).2.1
      · rw [Session.complete_stale busy same] at ended
        cases ended
        exact absurd rfl known.2

-- Preserve the logical transcript, never handing pixel buffers or an early
-- runtime exit back to the host for a second interpretation.
private def external (out : Windows.Output μ ε) : Windows.Output μ ε :=
  {out with frames := out.frames.map fun f => {f with present := #[]}
            plan := ⟨false,none⟩,exit := none}

-- The low-level clipboard result preserves the original command for the
-- legacy transcript. Never expose its payload on a restricted refusal.
private def State.selectionOutput (s : State σ μ ε ρ lim) (out : Windows.Output μ ε) :
    Windows.Output μ ε :=
  {out with records := if s.profile?.isNone then out.records else
    out.records.map fun x => match x.2.request with
      | .denied e => (x.1,Windows.Restricted.denial e)
      | _ => x}

/-- Do only bounded display transport work until the server acknowledges
ungrab. On a stall or malformed packet, immediately close the connection. -/
def State.critical (s : State σ μ ε ρ lim) := s.session.any (·.critical)

/-- True when there is no live input socket. Outstanding local fallback
delivery still uses the normal continuation and runtime machinery. -/
def State.inputRetired (s : State σ μ ε ρ lim) : Bool :=
  s.closing || s.ime.all (·.retired)

/-- Terminal transport diagnostic for the optional input method only. -/
def State.inputError (s : State σ μ ε ρ lim) : Option Error :=
  s.ime.bind (·.diagnostic)

/-- Poll only when the display continuation is settled. Never expose
the socket while XSETTINGS owns the server grab. -/
def State.inputReadLimit (s : State σ μ ε ρ lim) : Nat :=
  if s.critical || s.closing || s.work.runnable then 0 else (s.ime.map (·.readLimit)).getD 0

/-- Each read is small. -/
theorem State.inputReadLimit_le (s : State σ μ ε ρ lim) : s.inputReadLimit ≤ 65536 := by
  unfold State.inputReadLimit
  split
  · exact Nat.zero_le _
  cases s.ime with
  | none => exact Nat.zero_le _
  | some i => exact i.readLimit_le

/-- Current immutable buffer and first unsent byte for the dedicated peer. -/
def State.inputWrite? (s : State σ μ ε ρ lim) : Option (ByteArray × Nat) := do
  guard (!s.critical && !s.closing && !s.work.runnable)
  (← s.ime).write?

/-- Close the windows and the connection. Every cursor and the font were given back before. -/
def State.finish (s : State σ μ ε ρ lim) : Result (State σ μ ε ρ lim) := do
  if !s.pointer.held.isEmpty then throw (.protocol "X11" "cursors are still held")
  let some wire := s.session | throw (.protocol "X11" "missing closing session")
  return {s with session := some (← wire.close)}

private def State.output (s : State σ μ ε ρ lim) (bytes : ByteArray)
    (outputs : Array (Windows.Output μ ε)) (uploadedOwners : Array Owner) : Output μ ε :=
  let work := s.work
  let more := work.runnable
  let wake := do
    guard (!s.critical && !more && !s.closing && s.actions.isEmpty)
    let wire ← s.session
    guard (wire.pending == 0)
    let rt ← s.runtime
    let time ← s.wake rt
    return s.epoch + time
  let deadline := if more || s.closing then none else s.session.bind (·.selectionDeadline)
  let drops := if more || s.closing then none else s.session.bind (·.xdndDeadline)
  let input := if more || s.closing || s.critical then none
    else s.ime.bind fun i => if i.delivering then none else i.wakeAt
  let wake := (wake.toList ++ deadline.toList ++ drops.toList ++ input.toList).min?
  let exit := if s.stopped && !more then
      (if s.lost then some 1 else s.exitCode) else none
  {display := bytes,uploadedOwners,outputs,more,wakeAt := wake,exit
   readLimit := if more || s.stopped || work == .waitInput then 0 else lim.displayReply - s.buffered}

/-- The exact accumulator of a transport turn. Naming this type and the
single transition lets a proof follow every handoff in a multi-action turn
without retaining a second copy of the traffic or recording a trace in IO. -/
abbrev Batch (σ μ ε ρ : Type) (lim : Limits) :=
  State σ μ ε ρ lim × ByteArray × Array (Windows.Output μ ε) × Array Owner ×
    List Shm.Block × Array Shm.Fill

/-- Run one iteration of the bounded transport loop, including its early
stops. A stopped loop never consumes another item of the budget. -/
def iteration (batch : Batch σ μ ε ρ lim) : Result (ForInStep (Batch σ μ ε ρ lim)) := do
  let mut s := batch.1
  let mut bytes := batch.2.1
  let mut outputs := batch.2.2.1
  let mut uploaded := batch.2.2.2.1
  let mut attach := batch.2.2.2.2.1
  let mut fills := batch.2.2.2.2.2
  match s.work with
  | .idle | .waitInput => return .done (s,bytes,outputs,uploaded,attach,fills)
  | .filter => s ← s.filter
  | .inputPump => s := {s with ime := s.ime.map (·.step s.now .pump)}
  | .read =>
    s ← s.read
    -- Recheck the transport deadline after each packet under a grab.
    if s.critical then return .done (s,bytes,outputs,uploaded,attach,fills)
  | .ahead =>
    -- A packet that cannot be accepted yet is read again once the sample is delivered.
    match s.read with
    | .ok next =>
      s := next
      if s.critical then return .done (s,bytes,outputs,uploaded,attach,fills)
    | .error _ =>
      let (next,out) ← s.run
      s := next
      outputs := outputs.push (external out)
  | .settingsWrite =>
    -- Flush older bytes and receipts before starting an exclusive batch.
    if !bytes.isEmpty || !outputs.isEmpty then return .done (s,bytes,outputs,uploaded,attach,fills)
    let some wire := s.session | throw (.protocol "X11" "missing settings session")
    let some (w,payload) ← wire.pollSettings | throw (.protocol "X11" "inconsistent settings readiness")
    bytes := payload
    s := {s with session := some w}
    return .done (s,bytes,outputs,uploaded,attach,fills)
  | .fill =>
    fills := (s.transfer.map (·.uploads.toArray.map (·.fill))).getD #[]
    return .done (s,bytes,outputs,uploaded,attach,fills)
  | .attach =>
    -- The host sends this batch in pieces, so nothing else goes with it.
    if !bytes.isEmpty || !outputs.isEmpty then return .done (s,bytes,outputs,uploaded,attach,fills)
    let some wire := s.session | throw (.protocol "X11" "missing presentation session")
    let some owner := wire.attachable? | throw (.protocol "X11" "inconsistent attach readiness")
    let a := wire.attach owner
    bytes := a.bytes
    attach := a.blocks
    s := {s with session := some a.state}
    if !bytes.isEmpty then return .done (s,bytes,outputs,uploaded,attach,fills)
  | .pace =>
    let some wire := s.session | throw (.protocol "X11" "missing pacing session")
    s := {s with session := some (← wire.startPacing)}
  | .dropDrive => s ← s.dropDrive
  | .dropWrite =>
    let some wire := s.session | throw (.protocol "X11" "missing XDND session")
    -- Recheck deferred work before constructing any packet. A disabled
    -- profile may still reject an offer or clean up an old resource.
    if !s.acceptsDrops && !wire.drops.maintenance wire.client then
      throw (Windows.Restricted.reason .dragDrop)
    let some w ← wire.pollXdnd | throw (.protocol "X11" "inconsistent XDND readiness")
    lim.check .displayReply w.sent.bytes.size
    if bytes.size + w.sent.bytes.size > lim.displayReply then return .done (s,bytes,outputs,uploaded,attach,fills)
    bytes := bytes ++ w.sent.bytes
    s := {s with session := some w.state}
  | .selectionWrite =>
    let some wire := s.session | throw (.protocol "X11" "missing selection session")
    let some w ← wire.pollSelection | throw (.protocol "X11" "inconsistent selection readiness")
    lim.check .displayReply w.sent.bytes.size
    if bytes.size + w.sent.bytes.size > lim.displayReply then return .done (s,bytes,outputs,uploaded,attach,fills)
    if SelectionWire.setsOwner w.sent then
      -- Freeze the submitted slot and verification task until the host
      -- sends this batch. The prefix can contain unrelated packets.
      let frame : ClaimFrame := ⟨bytes.size,w.sent.serial⟩
      s := {s with session := some w.state,claimFrame := some frame}
      return .done (s,bytes ++ w.sent.bytes,outputs,uploaded,attach,fills)
    bytes := bytes ++ w.sent.bytes
    s := {s with session := some w.state}
  | .clipboard =>
    let (next,out) ← s.clipboard
    outputs := outputs.push (external (s.selectionOutput out))
    s := next
  | .grant =>
    let (next,out) ← s.grant
    outputs := outputs.push (external (s.selectionOutput out))
    s := next
  | .write =>
    let some wire := s.session | throw (.protocol "X11" "missing write session")
    let some w ← wire.poll | throw (.protocol "X11" "inconsistent write readiness")
    lim.check .displayReply w.bytes.size
    if bytes.size + w.bytes.size > lim.displayReply then return .done (s,bytes,outputs,uploaded,attach,fills)
    bytes := bytes ++ w.bytes
    -- Later pongs or keymap refreshes can queue behind this upload.
    -- Count just its original PutImage requests, ignoring sync packets.
    if s.remaining > 0 && !w.retry then
      let some owner := w.owner | throw (.protocol "X11" "missing upload owner")
      if s.remaining == 1 then uploaded := uploaded.push owner
      s := {s with remaining := s.remaining-1}
    s := {s with session := some w.state}
  | .stage =>
    let some wire := s.session | throw (.protocol "X11" "missing presentation session")
    s ← s.stage wire
  | .cursorWrite =>
    let some wire := s.session | throw (.protocol "X11" "missing cursor session")
    let some w ← s.pointer.poll wire.client s.exitCode.isSome wire.windowOf
      | throw (.protocol "X11" "inconsistent cursor readiness")
    lim.check .displayReply w.bytes.size
    if bytes.size + w.bytes.size > lim.displayReply then return .done (s,bytes,outputs,uploaded,attach,fills)
    bytes := bytes ++ w.bytes
    s := {s with session := some {wire with client := w.client},pointer := w.state}
  | .shutdown => s ← s.finish
  | .launch =>
    let some wire := s.session | throw (.protocol "X11" "missing launch session")
    let cfg ← s.config wire
    let (rt,out) ← s.launch cfg
    -- Match Windows.opening's inverse conversion of the default raster.
    let logical := fun n : Nat => Len.ofRat ((n : Rat) / wire.openingScale.factor)
    let size : Size := ⟨logical cfg.target.w,logical cfg.target.h⟩
    let wire := {wire with config.size := size}
    s ← State.commit {s with epoch := s.now,session := some wire} rt out
    outputs := outputs.push (external out)
  | .runtime =>
    let (next,out) ← s.run
    s := next
    outputs := outputs.push (external out)
  return .yield (s,bytes,outputs,uploaded,attach,fills)

/-- Return the completed batch to the host and reset the per-turn release
and refusal fields. No new application work is admitted here. -/
def completeBatch (batch : Batch σ μ ε ρ lim) : Result (State σ μ ε ρ lim × Output μ ε) := do
  let mut s := batch.1
  let (bytes,outputs,uploaded,attach,fills) := batch.2
  let released := (s.session.map (·.released)).getD []
  if !released.isEmpty then
    s := {s with session := s.session.map fun wire => {wire with released := []}}
  let refused := s.pointer.refused
  s := State.relink {s with pointer := s.pointer.quiet,claimFrame := none}
  return (s,{s.output bytes outputs uploaded with attach,fills,released,refused,claim := batch.1.claimFrame})

-- The transitions of one turn, after its input was accepted.
private def State.turn (accepted : State σ μ ε ρ lim) :
    Result (State σ μ ε ρ lim × Output μ ε) := do
  let batch ← forIn [:min lim.eventQueue accepted.cfg.quantum]
    (accepted,ByteArray.empty,#[],#[],[],#[]) (fun _ => iteration)
  completeBatch batch

/-- One bounded turn. Consume at most the configured quantum of protocol,
publication or message-budget transitions. A packet that will not fit is
left wholly uncommitted for the next turn. -/
def step (state : State σ μ ε ρ lim) (input : Input μ ρ) :
    Result (State σ μ ε ρ lim × Output μ ε) := do
  if state.critical && (input matches .disconnected) then
    throw (.protocol "X11" "disconnected during settings grab")
  match input with
  | .pump | .disconnected | .filled _ | .withdrawn _ => pure ()
  | _ =>
    if state.work.runnable then throw (.invalidArgument "pump X11 continuations first")
  if state.inputWaiting && (input matches .display _) then
    throw (.invalidArgument "resolve the pending input method key first")
  (← state.accept input).turn

/-- Admission at the start of a successful step. The caller observes only
the actual accepted state, before the transport loop. -/
def Admitted (s : State σ μ ε ρ lim) (input : Input μ ρ) (a : State σ μ ε ρ lim) : Prop :=
  s.accept input = .ok a

/-- Every successful step runs the bounded production loop on its admitted
state. This exposes all intermediate work, including actions whose outputs
are not present in the final application transcript. -/
theorem step_body {s t : State σ μ ε ρ lim} {input : Input μ ρ} {out : Output μ ε}
    (ok : step s input = .ok (t,out)) :
    ∃ a, Admitted s input a ∧ ∃ batch,
      forIn [:min lim.eventQueue a.cfg.quantum] (a,ByteArray.empty,#[],#[],[],#[])
        (fun _ => iteration) = .ok batch ∧ completeBatch batch = .ok (t,out) := by
  simp only [step,bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (rename_i h; refine ⟨_,h,?_⟩
       simp only [State.turn,bind,Except.bind] at ok
       split at ok <;> first | contradiction | (rename_i e; exact ⟨_,e,ok⟩))

/-- The clipboard branch of an iteration, identified independently from
the slot's contents and the success of any particular request. -/
def State.handlingSlot (s : State σ μ ε ρ lim) : Prop := s.work = .clipboard

/-- The branch for a scoped transfer. A class-only or unrestricted slot never takes it. -/
def State.granting (s : State σ μ ε ρ lim) : Prop := s.work = .grant

instance (s : State σ μ ε ρ lim) : Decidable s.granting :=
  inferInstanceAs (Decidable (s.work = .grant))

/-- This branch runs exactly the scoped transition. -/
theorem iteration_grant {b : Batch σ μ ε ρ lim} {r : ForInStep (Batch σ μ ε ρ lim)}
    (kind : b.1.granting) (ok : iteration b = .ok r) :
    ∃ out, b.1.grant = .ok (r.value.1,out) ∧
      r = .yield (r.value.1,b.2.1,b.2.2.1.push (external (b.1.selectionOutput out)),b.2.2.2) := by
  unfold State.granting at kind
  simp only [iteration,kind,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i h
  cases ok
  exact ⟨_,h,rfl⟩

/-- The clipboard branch runs exactly the real slot transition. -/
theorem iteration_slot {b : Batch σ μ ε ρ lim} {r : ForInStep (Batch σ μ ε ρ lim)}
    (kind : b.1.handlingSlot) (ok : iteration b = .ok r) :
    ∃ out, b.1.clipboard = .ok (r.value.1,out) := by
  unfold State.handlingSlot at kind
  simp only [iteration,kind,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i h
  cases ok
  exact ⟨_,h⟩

/-- Create a new connection. The application initializes once, after
shared discovery. The existing single-window backend uses the same config. -/
def start (p : Program σ μ ε ρ) (cfg : Backend.Config μ lim) (authName authData : ByteArray := {})
    (mode : Runtime.Mode μ := .ordinary) (now : Instant := 0) :
    Result (State σ μ ε ρ lim × Output μ ε) := do
  if cfg.quantum == 0 || lim.eventQueue == 0 || lim.msgsPerFrame == 0 then
    throw (.invalidArgument "X11 bridge needs positive turn and message budgets")
  let bytes ← Startup.begin lim cfg.startup authName authData
  let s : State σ μ ε ρ lim := {
    cfg,now,launch := fun settings => Windows.start p settings mode true
    advance := fun m e => Windows.step p m e mode
    resume := fun m => Windows.resume p m mode}
  return (s,s.output bytes #[] #[])

/-- Connect with a single fixed window profile. The ordinary startup
packet performs only display discovery. No application code runs until the
launch closure, which already uses the restricted command path. All later
input, completion, retry and shutdown budgets use the same profile. -/
def startRestricted (profile : Windows.Restricted.Profile) (p : Program σ μ ε ρ)
    (cfg : Backend.Config μ lim) (authName authData : ByteArray := {})
    (mode : Runtime.Mode μ := .ordinary) (now : Instant := 0) :
    Result (State σ μ ε ρ lim × Output μ ε) := do
  let (s,out) ← start p cfg authName authData mode now
  let launch := fun settings => do
    let (session,first) ← Windows.Restricted.start profile p settings mode true
    pure (session.machine,first)
  return ({s with restriction := some profile,launch
                  advance := fun m e => Windows.Restricted.stepMachine profile p m e mode
                  resume := fun m => Windows.Restricted.resumeMachine profile p m mode},out)

/-- Connect with a single fixed window profile and scoped clipboard transfers. Every read and write
needs its own grant of one owner, gesture and deadline, checked at the wire and again at the reply.
`startRestricted` is the class-only launch: there the profile alone decides about a whole class. -/
def startScoped (profile : Windows.Restricted.Profile)
    (config : Windows.Restricted.Scoped.Config μ) (p : Program σ μ ε ρ)
    (cfg : Backend.Config μ lim) (authName authData : ByteArray := {})
    (mode : Runtime.Mode μ := .ordinary) (now : Instant := 0) :
    Result (State σ μ ε ρ lim × Output μ ε) := do
  let (s,out) ← start p cfg authName authData mode now
  return ({s with restriction := some profile
                  launch := fun settings =>
                    Windows.Restricted.Scoped.startMachine profile p settings config mode
                  advance := fun m e => Windows.Restricted.Scoped.stepMachine profile p m e mode
                  resume := fun m => Windows.Restricted.Scoped.resumeMachine profile p m mode},out)

/-- Connect with a fixed window profile, and with the way to decide about the clipboard that the
host chose. -/
def startProfile (profile : Windows.Restricted.Profile)
    (access : Windows.Restricted.Scoped.Access μ) (p : Program σ μ ε ρ)
    (cfg : Backend.Config μ lim) (authName authData : ByteArray := {})
    (mode : Runtime.Mode μ := .ordinary) (now : Instant := 0) :
    Result (State σ μ ε ρ lim × Output μ ε) :=
  match access with
  | .scoped config => startScoped profile config p cfg authName authData mode now
  | .classOnly => startRestricted profile p cfg authName authData mode now

/-- Explicitly grant a dedicated connected IBus endpoint. The ordinary
start function and the display output constructor are unchanged. -/
def startWithInputMethod (p : Program σ μ ε ρ) (cfg : Backend.Config μ lim)
    (address : DBus.Address) (uid : UInt32) (authName authData : ByteArray := {})
    (mode : Runtime.Mode μ := .ordinary) (now : Instant := 0) (timeout : Duration := 250000000) :
    Result (State σ μ ε ρ lim × Output μ ε) := do
  let ime ← InputMethod.start lim address cfg.applicationName uid now timeout
  let (s,out) ← start p cfg authName authData mode now
  let next := {s with ime := some ime}
  return (next,next.output out.display #[] #[])

/-! ## Capacity of the waiting inputs (Plan.md §4.1 S-7) -/

/-- The actual queue admission result, including the typed refusal on overflow. -/
def State.Admission (s : State σ μ ε ρ lim) (xs : List (Queued μ ρ))
    (r : Result (State σ μ ε ρ lim)) : Prop :=
  s.enqueue xs = r

private theorem cost_exact (xs : List (Queued μ ρ)) :
    cost xs = (xs.flatMap Queued.inputs).length := by
  have aux (ys : List (Queued μ ρ)) (n : Nat) :
      ys.foldl (fun k x => k + match x with | .ordinary _ => 1 | .key b => b.events.length) n =
        n + (ys.flatMap Queued.inputs).length := by
    induction ys generalizing n with
    | nil => simp
    | cons a rest ih =>
      rw [List.foldl_cons, ih, List.flatMap_cons, List.length_append, Nat.add_assoc]
      cases a <;> simp [Queued.inputs]
  simpa only [cost, Nat.zero_add] using aux xs 0

/-- The check uses the expanded size, including the printable companion of a key. -/
theorem admission_exact (s : State σ μ ε ρ lim) (xs : List (Queued μ ρ)) :
    let all := s.waiting ++ xs.flatMap Queued.inputs
    if xs.isEmpty || s.closing then s.Admission xs (.ok s)
    else if all.length ≤ lim.eventQueue then ∃ t, s.Admission xs (.ok t) ∧ t.waiting = all
    else s.Admission xs (.error (.limitExceeded .eventQueue all.length lim.eventQueue)) := by
  dsimp only [State.Admission, State.enqueue, State.waiting]
  simp only [cost_exact, List.length_append, Limits.check, Limits.get]
  split
  · rfl
  split
  · exact ⟨_, rfl, by simp⟩
  · rfl

/-- A successful enqueue preserves an existing bound, also when the queue is closing. -/
theorem enqueue_bounded {s t : State σ μ ε ρ lim} {xs : List (Queued μ ρ)}
    (bound : s.waiting.length ≤ lim.eventQueue) (ok : s.Admission xs (.ok t)) :
    t.waiting.length ≤ lim.eventQueue := by
  have h := admission_exact s xs
  dsimp only at h
  unfold State.Admission at ok h
  rw [ok] at h
  split at h
  · cases h; exact bound
  split at h
  · rename_i fits
    obtain ⟨u, eq, size⟩ := h
    cases eq
    rwa [size]
  · contradiction

/-- Connection setup queues no inputs before display discovery. -/
theorem start_empty {p : Program σ μ ε ρ} {cfg : Backend.Config μ lim}
    {name data : ByteArray} {mode : Runtime.Mode μ} {now : Instant}
    {s : State σ μ ε ρ lim} {o : Output μ ε}
    (ok : start p cfg name data mode now = .ok (s,o)) : s.waiting = [] := by
  simp only [start, bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; rfl)

/-- Initializing IBus leaves the same empty queue. -/
theorem start_ime_empty {p : Program σ μ ε ρ} {cfg : Backend.Config μ lim}
    {address : DBus.Address} {uid : UInt32} {name data : ByteArray}
    {mode : Runtime.Mode μ} {now : Instant} {timeout : Duration}
    {s : State σ μ ε ρ lim} {o : Output μ ε}
    (ok : startWithInputMethod p cfg address uid name data mode now timeout = .ok (s,o)) :
    s.waiting = [] := by
  simp only [startWithInputMethod, bind, Except.bind, pure, Except.pure] at ok
  split at ok
  · contradiction
  cases h : start p cfg name data mode now with
  | error e => rw [h] at ok; contradiction
  | ok pair =>
    obtain ⟨t,out⟩ := pair
    rw [h] at ok
    cases ok
    change t.waiting = []
    exact start_empty h

/-! ## The frame clock over a whole turn

Every function of a turn either leaves the clock alone or feeds it inputs. -/

private abbrev Keeps (s t : State σ μ ε ρ lim) : Prop := Vsync.Link.Follows s.vsync t.vsync

private theorem Keeps.same {s t : State σ μ ε ρ lim} (h : t.vsync = s.vsync) : Keeps s t := by
  show Vsync.Link.Follows _ _
  rw [h]; exact .refl _

private theorem enqueue_same {s t : State σ μ ε ρ lim} {xs : List (Queued μ ρ)}
    (ok : s.enqueue xs = .ok t) : t.vsync = s.vsync := by
  simp only [State.enqueue,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; rfl)

private theorem tell_keeps (s : State σ μ ε ρ lim) (i : Vsync.Input) : Keeps s (s.tell i) :=
  .input _ _

private theorem relink_keeps (s : State σ μ ε ρ lim) : Keeps s s.relink := by
  unfold State.relink
  dsimp only
  split
  · exact .refl _
  · split
    · exact Vsync.Link.Follows.trans (.again _) (.input _ _)
    · exact .again _

private theorem relink_after {s t u : State σ μ ε ρ lim} (h : Keeps s t)
    (same : t.vsync = u.vsync) : Keeps s u.relink :=
  h.trans (same ▸ relink_keeps u)

private theorem timed_keeps (s : State σ μ ε ρ lim) (rt : Windows.Machine σ μ ε ρ lim)
    (time : Instant) : Keeps s (s.timed rt time).1 := by
  have h := relink_keeps s
  unfold State.timed
  dsimp only
  split
  · exact h
  · rename_i v eq
    refine h.trans ?_
    rw [eq]
    exact (Vsync.Link.Run.refl v).step (.clock time)

private theorem arm_keeps {s t : State σ μ ε ρ lim} {rt : Windows.Machine σ μ ε ρ lim}
    (ok : s.arm rt = .ok t) : Keeps s t := by
  have h := relink_keeps s
  simp only [State.arm,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · cases ok; exact .refl _
  split at ok
  · rename_i v eq
    have next : Vsync.Link.Follows s.vsync (some (v.step (.arm (Windows.animating rt))).1) := by
      refine h.trans ?_
      rw [eq]
      exact (Vsync.Link.Run.refl v).step _
    repeat' split at ok
    all_goals first | contradiction | (cases ok; exact next)
  · cases ok; exact h

private theorem commit_keeps {s t : State σ μ ε ρ lim} {rt : Windows.Machine σ μ ε ρ lim}
    {out : Windows.Output μ ε} (ok : s.commit rt out = .ok t) : Keeps s t := by
  replace ok := (commit_split ok).2
  simp only [State.install,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · cases ok; exact .refl _
  split at ok
  · cases ok; exact .refl _
  split at ok <;> try contradiction
  rename_i armed
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  have k := arm_keeps armed
  cases ok
  exact k

private theorem accept_keeps {s t : State σ μ ε ρ lim} {i : Input μ ρ}
    (ok : s.accept i = .ok t) : Keeps s t := by
  apply Keeps.same
  unfold State.accept at ok
  cases i <;> simp only [State.refresh,State.offer,bind,Except.bind,pure,Except.pure] at ok <;>
    repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; rfl)
    | exact (enqueue_same ok).trans rfl

private theorem need_same {s t : State σ μ ε ρ lim} {n : Nat} (ok : s.need n = .ok t) :
    t.vsync = s.vsync := by
  simp only [State.need,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; rfl)

private theorem refresh_same {s old t : State σ μ ε ρ lim} (ok : s.refresh old = .ok t) :
    t.vsync = s.vsync := by
  simp only [State.refresh] at ok
  split at ok
  · cases ok; rfl
  · exact enqueue_same ok

private theorem hear_keeps (s : State σ μ ε ρ lim) (n : Option Vsync.Notice) :
    Keeps s (s.hear n) := by
  cases n with
  | none => exact .refl _
  | some n => exact (relink_keeps s).trans (tell_keeps _ _)

private theorem read_keeps {s t : State σ μ ε ρ lim} (ok : s.read = .ok t) : Keeps s t := by
  simp only [State.read,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · split at ok <;> try contradiction
    split at ok <;> try contradiction
    · exact .same (need_same ok)
    · rename_i wire msg events rest answer _
      have kept : Keeps s (State.hear {s.tail wire rest with
          driveDrops := wire.xdndOwner?.isSome,pointer := s.pointer.hear msg} answer) :=
        hear_keeps {s.tail wire rest with
          driveDrops := wire.xdndOwner?.isSome,pointer := s.pointer.hear msg} answer
      revert ok kept
      generalize State.hear _ answer = u
      intro ok kept
      repeat' split at ok
      all_goals first
        | contradiction
        | (cases ok; exact kept)
        | exact Vsync.Link.Follows.trans kept (Keeps.same (enqueue_same ok))
        | (rename_i e _; cases ok; exact Vsync.Link.Follows.trans kept (Keeps.same (enqueue_same e)))
        | (rename_i e _ _; exact Vsync.Link.Follows.trans kept (Keeps.same ((enqueue_same ok).trans (enqueue_same e))))
        | (rename_i e _ _; exact Vsync.Link.Follows.trans kept (Keeps.same ((refresh_same ok).trans (enqueue_same e))))
  · repeat' split at ok
    all_goals first
      | contradiction
      | exact .same (need_same ok)
      | (cases ok; exact .refl _)

private theorem stage_same {s t : State σ μ ε ρ lim} {wire : MultiSession.State lim}
    (ok : s.stage wire = .ok t) : t.vsync = s.vsync := by
  simp only [State.stage,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; rfl)

private theorem filter_same {s t : State σ μ ε ρ lim} (ok : s.filter = .ok t) :
    t.vsync = s.vsync := by
  simp only [State.filter,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; rfl)

private theorem dropDrive_same {s t : State σ μ ε ρ lim} (ok : s.dropDrive = .ok t) :
    t.vsync = s.vsync := by
  simp only [State.dropDrive,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; rfl)

private theorem finish_same {s t : State σ μ ε ρ lim} (ok : s.finish = .ok t) :
    t.vsync = s.vsync := by
  simp only [State.finish,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; rfl)

private theorem deliver_keeps {s t : State σ μ ε ρ lim} {rt : Windows.Machine σ μ ε ρ lim}
    {e : Windows.Input μ ρ} {out : Windows.Output μ ε} (ok : s.deliver rt e = .ok (t,out)) :
    Keeps s t := by
  simp only [State.deliver,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i c
  have k := commit_keeps c
  cases ok
  exact k

private theorem observe_keeps (s : State σ μ ε ρ lim) (rt : Windows.Machine σ μ ε ρ lim)
    (e : Windows.Input μ ρ) : Keeps s (s.observe rt e).1 := by
  cases e <;> first | exact timed_keeps _ _ _ | exact .refl _

private theorem ordinary_keeps {s t : State σ μ ε ρ lim} {rt : Windows.Machine σ μ ε ρ lim}
    {out : Windows.Output μ ε} (ok : s.ordinary rt = .ok (t,out)) : Keeps s t := by
  simp only [State.ordinary,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i x _
  split at ok
  · cases ok; exact .refl _
  · exact (observe_keeps {s with inputs := x.rest} (s.started x rt) x.input).trans (deliver_keeps ok)

private theorem run_keeps {s t : State σ μ ε ρ lim} {out : Windows.Output μ ε}
    (ok : s.run = .ok (t,out)) : Keeps s t := by
  unfold State.run at ok
  split at ok <;> try contradiction
  rename_i rt _
  by_cases busy : rt.busy
  · simp only [busy,↓reduceIte,bind,Except.bind,pure,Except.pure] at ok
    split at ok <;> try contradiction
    rename_i e
    have k := commit_keeps e
    cases ok
    exact k
  simp only [busy,Bool.false_eq_true,↓reduceIte] at ok
  by_cases tick : s.tick
  · simp only [tick,↓reduceIte] at ok
    have k := deliver_keeps ok
    exact (timed_keeps s rt (s.now-s.epoch)).trans k
  simp only [tick,Bool.false_eq_true,↓reduceIte,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; exact .refl _)
    | (have k := deliver_keeps ok; exact k)
    | exact ordinary_keeps ok

private theorem clipboard_keeps {s t : State σ μ ε ρ lim} {out : Windows.Output μ ε}
    (ok : s.clipboard = .ok (t,out)) : Keeps s t := by
  simp only [State.clipboard,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; exact .refl _)
    | (rename_i e; have k := commit_keeps e; cases ok; exact k)
    | (rename_i e _ _ _; have k := commit_keeps e; cases ok; exact k)
    | (rename_i e _ _; have k := commit_keeps e; cases ok; exact k)

private theorem settle_keeps {s t : State σ μ ε ρ lim} {w rt o failed} {out : Windows.Output μ ε}
    (ok : s.settle w rt o failed = .ok (t,out)) : Keeps s t := by
  simp only [State.settle,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i e
  have k := commit_keeps e
  cases ok
  exact k

private theorem grant_keeps {s t : State σ μ ε ρ lim} {out : Windows.Output μ ε}
    (ok : s.grant = .ok (t,out)) : Keeps s t := by
  obtain ⟨_,_,_,_,_,_,_,⟨_,_,_,_,_,_,rfl⟩ | ⟨_,_,_,_,rfl⟩ | ⟨_,_,_,_,_,done⟩⟩ := (State.grant_ok ok).outline
  · exact .refl _
  · exact .refl _
  · exact settle_keeps done

/-- An invariant of the turns of a loop. -/
private theorem loop_keeps {α β : Type} (P : β → Prop) (f : α → β → Result (ForInStep β))
    (keep : ∀ a b r, P b → f a b = .ok r → P r.value) (xs : List α) (b c : β) (h : P b)
    (ok : forIn xs b f = .ok c) : P c := by
  induction xs generalizing b with
  | nil => simp only [List.forIn_nil,pure,Except.pure] at ok; cases ok; exact h
  | cons x xs ih =>
    simp only [List.forIn_cons,bind,Except.bind,pure,Except.pure] at ok
    split at ok <;> try contradiction
    rename_i r e
    have k := keep _ _ _ h e
    cases r with
    | done b => cases ok; exact k
    | yield b => exact ih _ k ok

private theorem turn_keeps {s t : State σ μ ε ρ lim} {out : Output μ ε}
    (ok : s.turn = .ok (t,out)) : Keeps s t := by
  simp only [State.turn,completeBatch,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i v e
  simp only [Std.Legacy.Range.forIn_eq_forIn_range'] at e
  have k := loop_keeps (fun b : State σ μ ε ρ lim × _ => Keeps s b.1) _ (by
    intro x b r h ok
    simp only [iteration,bind,Except.bind,pure,Except.pure] at ok
    split at ok
    all_goals
      repeat' split at ok
      all_goals first
        | contradiction
        | (cases ok; exact h)
        | (rename_i e; have k := h.trans (Keeps.same (filter_same e)); cases ok; exact k)
        | (rename_i e; have k := h.trans (Keeps.same (dropDrive_same e)); cases ok; exact k)
        | (rename_i e; have k := h.trans (Keeps.same (finish_same e)); cases ok; exact k)
        | (rename_i e; have k := h.trans (Keeps.same (stage_same e)); cases ok; exact k)
        | (rename_i e; have k := h.trans (run_keeps e); cases ok; exact k)
        | (rename_i e; have k := h.trans (clipboard_keeps e); cases ok; exact k)
        | (rename_i e; have k := h.trans (grant_keeps e); cases ok; exact k)
        | (rename_i e; have k := commit_keeps e; cases ok; exact Vsync.Link.Follows.trans h k)
        | (rename_i e; have k := h.trans (read_keeps e); cases ok; exact k)
        | (rename_i e _; have k := h.trans (read_keeps e); cases ok; exact k)) _ _ _ (.refl _) e
  split at ok <;> cases ok <;> exact relink_after k rfl

/-- One turn changes the frame clock only through its inputs. -/
theorem step_follows {s t : State σ μ ε ρ lim} {i : Input μ ρ} {out : Output μ ε}
    (ok : step s i = .ok (t,out)) : Vsync.Link.Follows s.vsync t.vsync := by
  simp only [step,bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (rename_i e; exact (accept_keeps e).trans (turn_keeps ok))

/-! ## A paste into a text field

`State.clipboard` handles the slot of the runtime. The statements are in
`Spec/Correctness/X11FieldPaste.lean`. -/

private theorem arm_runtime {s t : State σ μ ε ρ lim} {rt : Windows.Machine σ μ ε ρ lim}
    (ok : s.arm rt = .ok t) : t.runtime = s.runtime ∧ t.submitted = s.submitted := by
  have h : s.relink.runtime = s.runtime ∧ s.relink.submitted = s.submitted := by
    unfold State.relink
    dsimp only
    repeat' split
    all_goals exact ⟨rfl,rfl⟩
  simp only [State.arm,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; exact ⟨rfl,rfl⟩) | (cases ok; exact h)

private theorem commit_runtime {s t : State σ μ ε ρ lim} {rt : Windows.Machine σ μ ε ρ lim}
    {out : Windows.Output μ ε} (idle : s.submitted = false) (ok : s.commit rt out = .ok t) :
    t.awaiting = false ∧ (out.exit = none → t.runtime = some rt) := by
  replace ok := (commit_split ok).2
  simp only [State.install,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · rename_i gone
    cases ok
    exact ⟨rfl,fun none => by simp [none] at gone⟩
  split at ok
  · cases ok; exact ⟨idle,fun _ => rfl⟩
  split at ok <;> try contradiction
  rename_i armed
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  have k := arm_runtime armed
  cases ok
  exact ⟨k.2.trans idle,fun _ => k.1⟩

/-- What the end of a request of a text field does with the application. -/
private theorem finish_field {rt next : Windows.Machine σ μ ε ρ lim} {o : Owner}
    {r : Commands.Receipt μ ε} {ticket : Nat} {result : Result (SelectionWire.Value lim)}
    {failed : Option Error} (slot : rt.clipboard = some (o,r)) (ask : r.request.ticket? = some ticket)
    (ok : finishSelection rt o r result = .ok (next,failed)) :
    rt.todo = [] ∧
    (∀ p, result = .ok (.text p) → rt.state.roster.live o = true → rt.state.stopping = false →
      next = {rt with clipboard := none,todo := [(o,.pasted ticket p.text)]} ∧ failed = none) ∧
    ((rt.state.roster.live o = true → ∀ p, result ≠ .ok (.text p)) →
      next = {rt with clipboard := none} ∧ failed = some Clipboard.noText) := by
  have settled : rt.busy = false ∧ rt.todo = [] := by
    simp only [finishSelection,ask,Option.isSome_some,↓reduceIte,bind,Except.bind] at ok
    split at ok <;> try contradiction
    rename_i done
    have idle := (Windows.completePaste_ok done).1
    exact ⟨idle,by simpa [Windows.Machine.busy] using idle⟩
  refine ⟨settled.2,?_,?_⟩
  · intro p eq live going
    subst eq
    have paste : rt.completePaste o (some p.text) =
        .ok {rt with clipboard := none,todo := [(o,.pasted ticket p.text)]} := by
      simp only [Windows.Machine.completePaste,Windows.Machine.completeClipboard,slot,ask,
        Option.bind_some,settled.1,Option.any_some,BEq.rfl,Bool.not_true,Bool.or_self,
        Bool.false_eq_true,↓reduceIte,bind,Except.bind,pure,Except.pure,live,going,Bool.not_false,
        Bool.and_self]
      show (if rt.state.roster.live o = true then Except.ok _ else Except.error _) = _
      rw [live]; rfl
    simp only [finishSelection,live,ask,Option.isSome_some,↓reduceIte,fieldText,bind,Except.bind,pure,
      Except.pure,Except.toOption,paste,reason,Option.map_none] at ok
    cases ok
    exact ⟨rfl,rfl⟩
  · intro other
    have refuse : rt.completePaste o none = .ok {rt with clipboard := none} := by
      simp [Windows.Machine.completePaste,Windows.Machine.completeClipboard,slot,ask,settled.1,bind,
        Except.bind,pure,Except.pure]
    have failing : ∃ e, fieldText (if rt.state.roster.live o then result
        else .error (.notFound "retired clipboard owner")) = .error e := by
      cases live : rt.state.roster.live o with
      | false => exact ⟨_,rfl⟩
      | true =>
        cases result with
        | error e => exact ⟨e,rfl⟩
        | ok v =>
          cases v with
          | text p => exact absurd rfl (other live p)
          | owned => exact ⟨_,rfl⟩
          | targets b => exact ⟨_,rfl⟩
    obtain ⟨e,failing⟩ := failing
    simp only [finishSelection,ask,Option.isSome_some,↓reduceIte,failing,bind,Except.bind,pure,
      Except.pure,Except.toOption,refuse,reason,Option.map_some,Clipboard.told_field ask] at ok
    cases ok
    exact ⟨rfl,rfl⟩

/-- The two ways of one step for the slot: the command goes to the wire, or its end is handled. -/
private theorem clipboard_ends {s t : State σ μ ε ρ lim} {out : Windows.Output μ ε}
    {wire : MultiSession.State lim} {rt : Windows.Machine σ μ ε ρ lim} {o : Owner}
    {r : Commands.Receipt μ ε} (session : s.session = some wire) (runtime : s.runtime = some rt)
    (slot : rt.clipboard = some (o,r)) (ok : s.clipboard = .ok (t,out)) :
    (s.awaiting = false ∧ t.awaiting = true ∧ t.runtime = s.runtime ∧ out = {} ∧
      ∃ w, s.submit wire rt o r = .ok w ∧ t.session = some w) ∨
    ∃ result next failed, finishSelection rt o r result = .ok (next,failed) ∧
      (if s.awaiting then ∃ c, wire.selections.completion = some c ∧ c.owner = o ∧ result = c.result
        else ∃ e, result = .error e) ∧
      out = (match failed with
        | none => (s.proceed next).2
        | some e => {(s.proceed next).2 with
            records := #[(o,⟨r.command,.denied e⟩)] ++ (s.proceed next).2.records}) ∧
      t.awaiting = false ∧ (out.exit = none → t.runtime = some (s.proceed next).1) := by
  simp only [State.clipboard,session,runtime,slot,bind,Except.bind,pure,Except.pure] at ok
  by_cases waits : s.submitted = true
  · simp only [waits,↓reduceIte] at ok
    split at ok <;> try contradiction
    rename_i c w taken
    split at ok
    · contradiction
    rename_i same
    split at ok <;> try contradiction
    rename_i ended done
    split at ok <;> try contradiction
    rename_i committed
    cases ok
    have k := commit_runtime rfl committed
    refine .inr ⟨c.result,ended.1,ended.2,done,?_,rfl,k⟩
    have own : c.owner = o := by
      simp only [Bool.or_eq_true,not_or,bne_iff_ne,ne_eq,Decidable.not_not] at same
      exact same.1.1
    simp only [State.awaiting,waits,↓reduceIte]
    simp only [MultiSession.State.takeSelection,bind,Option.bind_eq_some_iff] at taken
    obtain ⟨x,found,eq⟩ := taken
    cases eq
    exact ⟨_,found,own,rfl⟩
  · have off : s.submitted = false := by simpa using waits
    simp only [off,Bool.false_eq_true,↓reduceIte] at ok
    cases begun : s.submit wire rt o r with
    | ok w =>
      simp only [begun] at ok
      cases ok
      exact .inl ⟨off,rfl,runtime.symm,rfl,w,rfl,rfl⟩
    | error e =>
      simp only [begun] at ok
      split at ok <;> try contradiction
      rename_i ended done
      split at ok <;> try contradiction
      rename_i committed
      cases ok
      have k := commit_runtime rfl committed
      exact .inr ⟨.error e,ended.1,ended.2,done,by simp [State.awaiting,off],rfl,k⟩

/-- A newly outstanding selection witnesses the exact call that submitted
it on this connection, including the owner, slot decision and updated wire. -/
theorem clipboard_submitted {s t : State σ μ ε ρ lim} {out : Windows.Output μ ε}
    (ok : s.clipboard = .ok (t,out)) (after : t.awaiting = true) :
    ∃ wire rt o r w, s.session = some wire ∧ s.runtime = some rt ∧
      rt.clipboard = some (o,r) ∧ s.awaiting = false ∧
      s.submit wire rt o r = .ok w ∧ t.session = some w := by
  cases session : s.session with
  | none => simp [State.clipboard,session,throw,throwThe,MonadExceptOf.throw] at ok
  | some wire =>
    cases runtime : s.runtime with
    | none => simp [State.clipboard,session,runtime,throw,throwThe,MonadExceptOf.throw] at ok
    | some rt =>
      cases slot : rt.clipboard with
      | none => simp [State.clipboard,session,runtime,slot,throw,throwThe,MonadExceptOf.throw] at ok
      | some x =>
        rcases clipboard_ends session runtime slot ok with ⟨idle,_,_,_,w,sub,found⟩ | ⟨_,_,_,_,_,_,idle,_⟩
        · exact ⟨_,_,_,_,_,rfl,rfl,slot,idle,sub,found⟩
        · simp [after] at idle

/-- A successful restricted submission passed the profile check before
calling the ordinary live-owner and activation checks. -/
theorem submit_checked {s : State σ μ ε ρ lim} {cfg : Windows.Restricted.Profile}
    {wire w : MultiSession.State lim} {rt : Windows.Machine σ μ ε ρ lim}
    {o : Owner} {r : Commands.Receipt μ ε} (fixed : s.profile? = some cfg)
    (ok : s.submit wire rt o r = .ok w) :
    (∃ cap, Capability.receipt r = some cap ∧ cap ∈ cfg.policy.grants) ∧
      beginSelection wire rt o r s.clipboardTag (s.now-s.epoch) = .ok w := by
  simp only [State.submit,fixed,Capability.Policy.check,bind,Except.bind,
    throw,throwThe,MonadExceptOf.throw] at ok
  split at ok <;> try contradiction
  rename_i cap found
  by_cases grant : cap ∈ cfg.policy.grants
  · simp only [grant,↓reduceIte] at ok
    exact ⟨⟨cap,found,grant⟩,ok⟩
  · simp [grant] at ok

/-- A finished read for a text field gives the text to the window that asked. -/
theorem clipboard_text {s t : State σ μ ε ρ lim} {out : Windows.Output μ ε}
    {wire : MultiSession.State lim} {rt : Windows.Machine σ μ ε ρ lim} {o : Owner}
    {r : Commands.Receipt μ ε} {ticket : Nat} {c : SelectionWire.Completion lim}
    {p : Clipboard.Payload lim} (session : s.session = some wire) (runtime : s.runtime = some rt)
    (slot : rt.clipboard = some (o,r)) (ask : r.request.ticket? = some ticket)
    (waits : s.awaiting = true) (done : wire.selections.completion = some c)
    (text : c.result = .ok (.text p)) (live : rt.state.roster.live o = true)
    (going : rt.state.stopping = false) (ok : s.clipboard = .ok (t,out)) :
    let next := {rt with clipboard := none,todo := [(o,.pasted ticket p.text)]}
    c.owner = o ∧ rt.todo = [] ∧ out = (s.proceed next).2 ∧ t.awaiting = false ∧
    (out.exit = none → t.runtime = some (s.proceed next).1) := by
  rcases clipboard_ends session runtime slot ok with ⟨no,_⟩ | ⟨result,next,failed,ended,source,eq,idle,rest⟩
  · simp [waits] at no
  · simp only [waits,↓reduceIte,done,Option.some.injEq] at source
    obtain ⟨x,rfl,own,rfl⟩ := source
    have k := finish_field slot ask ended
    obtain ⟨rfl,rfl⟩ := k.2.1 p text live going
    exact ⟨own,k.1,eq,idle,rest⟩

/-- Every other end of a request of a text field frees the slot and gives nobody a text. The reported
reason is always the same. -/
theorem clipboard_no_text {s t : State σ μ ε ρ lim} {out : Windows.Output μ ε}
    {wire : MultiSession.State lim} {rt : Windows.Machine σ μ ε ρ lim} {o : Owner}
    {r : Commands.Receipt μ ε} {ticket : Nat} (session : s.session = some wire)
    (runtime : s.runtime = some rt) (slot : rt.clipboard = some (o,r))
    (ask : r.request.ticket? = some ticket) (ok : s.clipboard = .ok (t,out))
    (refused : s.awaiting = false → t.awaiting = false)
    (other : s.awaiting = true → rt.state.roster.live o = true →
      ∀ c, wire.selections.completion = some c → ∀ p, c.result ≠ .ok (.text p)) :
    let next := {rt with clipboard := none}
    rt.todo = [] ∧ t.awaiting = false ∧
    out = {(s.proceed next).2 with
      records := #[(o,⟨r.command,.denied Clipboard.noText⟩)] ++ (s.proceed next).2.records} ∧
    (out.exit = none → t.runtime = some (s.proceed next).1) := by
  rcases clipboard_ends session runtime slot ok with ⟨no,yes,_⟩ | ⟨result,next,failed,ended,source,eq,idle,rest⟩
  · simp [refused no] at yes
  · have k := finish_field slot ask ended
    obtain ⟨rfl,rfl⟩ := k.2.2 (by
      intro live p same
      subst same
      by_cases waits : s.awaiting = true
      · simp only [waits,↓reduceIte] at source
        obtain ⟨c,found,_,same⟩ := source
        exact other waits live c found p same.symm
      · simp [waits] at source)
    exact ⟨k.1,idle,eq,rest⟩

/-- What the application is after the transfer of this state ended without a text. The wire has no part in it. -/
def State.failing (s : State σ μ ε ρ lim) (rt : Windows.Machine σ μ ε ρ lim) :
    Option (Windows.Machine σ μ ε ρ lim) := do
  let held ← Windows.Restricted.Scoped.unpack? (← s.profile?) rt
  return (held.complete (s.now-s.epoch) (← s.transferId) .failed).1.pack

/-- A scoped read for a text field that the wire ended with an error. The application goes on from a state
that the error has no part in, and the reported reason is always the same. -/
theorem grant_no_text {s t : State σ μ ε ρ lim} {out : Windows.Output μ ε}
    {wire : MultiSession.State lim} {rt : Windows.Machine σ μ ε ρ lim} {o : Owner}
    {r : Commands.Receipt μ ε} {ticket : Nat} {c : SelectionWire.Completion lim} {e : Error}
    (session : s.session = some wire) (runtime : s.runtime = some rt)
    (slot : rt.clipboard = some (o,r)) (ask : r.request.ticket? = some ticket)
    (waits : s.awaiting = true) (done : wire.selections.completion = some c) (failed : c.result = .error e)
    (ok : s.grant = .ok (t,out)) :
    ∃ m, s.failing rt = some m ∧
      out = {(s.proceed m).2 with
        records := #[(o,Windows.Restricted.denial Clipboard.noText)] ++ (s.proceed m).2.records} ∧
      (out.exit = none → t.runtime = some (s.proceed m).1) := by
  have sent : s.submitted = true := waits
  simp only [State.grant,session,runtime,slot,sent,MultiSession.State.takeSelection,done,failed,terminal,
    ↓reduceIte,bind,Except.bind,Option.bind_some,pure,throw,throwThe,MonadExceptOf.throw] at ok
  split at ok <;> try contradiction
  rename_i cfg profile
  split at ok <;> try contradiction
  rename_i held opened
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i id stored
  generalize ended : held.complete (s.now-s.epoch) id .failed = pair at ok
  obtain ⟨next,reply⟩ := pair
  have known : s.failing rt = some next.pack := by
    simp only [State.failing,profile,opened,stored,ended,bind,Option.bind_some,pure]
  have kind : reply = .busy ∨ reply = .stale ∨ reply = .refused := by
    cases busy : held.machine.busy with
    | true => rw [Windows.Restricted.Scoped.Session.complete_busy busy] at ended; cases ended; exact .inl rfl
    | false =>
      by_cases same : held.current.map Windows.Restricted.Scoped.identity = some id
      · obtain ⟨x,current,rfl⟩ := Option.map_eq_some_iff.mp same
        rw [Windows.Restricted.Scoped.Session.complete_failed busy current (.inl rfl)] at ended
        cases ended
        exact .inr (.inr rfl)
      · rw [Windows.Restricted.Scoped.Session.complete_stale busy same] at ended
        cases ended
        exact .inr (.inl rfl)
  rcases kind with rfl | rfl | rfl <;> try contradiction
  simp only [State.settle,refusal,Clipboard.told_field ask,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i committed
  cases ok
  exact ⟨_,known,rfl,(commit_runtime rfl committed).2⟩

/-- Two runs that differ only in why the wire ended the read of a text field. -/
theorem paste_silent {s t t' : State σ μ ε ρ lim} {out out' : Windows.Output μ ε}
    {wire wire' : MultiSession.State lim} {rt : Windows.Machine σ μ ε ρ lim} {o : Owner}
    {r : Commands.Receipt μ ε} {ticket : Nat} {c c' : SelectionWire.Completion lim} {e e' : Error}
    (session : s.session = some wire) (runtime : s.runtime = some rt)
    (slot : rt.clipboard = some (o,r)) (ask : r.request.ticket? = some ticket) (waits : s.awaiting = true)
    (done : wire.selections.completion = some c) (failed : c.result = .error e)
    (done' : wire'.selections.completion = some c') (failed' : c'.result = .error e')
    (ok : (s.clipboard = .ok (t,out) ∧ {s with session := some wire'}.clipboard = .ok (t',out')) ∨
      (s.grant = .ok (t,out) ∧ {s with session := some wire'}.grant = .ok (t',out'))) :
    out' = out ∧ (out.exit = none → t'.runtime = t.runtime) ∧
      ∃ first rest, out.records = #[first] ++ rest ∧ first.1 = o ∧
        first.2.request = .denied Clipboard.noText := by
  rcases ok with ⟨a,b⟩ | ⟨a,b⟩
  · have x := clipboard_no_text session runtime slot ask a (by simp [waits]) (fun _ _ d has p text => by
      cases done.symm.trans has; rw [failed] at text; cases text)
    have y := clipboard_no_text (s := {s with session := some wire'}) rfl runtime slot ask b
      (fun no => by simp [State.awaiting] at waits no; simp [waits] at no) (fun _ _ d has p text => by
      cases done'.symm.trans has; rw [failed'] at text; cases text)
    obtain ⟨_,_,rfl,went⟩ := x
    obtain ⟨_,_,rfl,went'⟩ := y
    exact ⟨rfl,fun live => (went' live).trans (went live).symm,_,_,rfl,rfl,rfl⟩
  · obtain ⟨m,known,rfl,went⟩ := grant_no_text session runtime slot ask waits done failed a
    obtain ⟨m',known',rfl,went'⟩ :=
      grant_no_text (s := {s with session := some wire'}) rfl runtime slot ask waits done' failed' b
    cases known.symm.trans known'
    exact ⟨rfl,fun live => (went' live).trans (went live).symm,_,_,rfl,rfl,rfl⟩

/-- Handing a command to the wire changes nothing in the application. -/
theorem clipboard_waits {s t : State σ μ ε ρ lim} {out : Windows.Output μ ε}
    (after : t.awaiting = true) (ok : s.clipboard = .ok (t,out)) :
    t.runtime = s.runtime ∧ out = {} := by
  cases session : s.session with
  | none => simp [State.clipboard,session,throw,throwThe,MonadExceptOf.throw] at ok
  | some wire =>
    cases runtime : s.runtime with
    | none => simp [State.clipboard,session,runtime,throw,throwThe,MonadExceptOf.throw] at ok
    | some rt =>
      cases slot : rt.clipboard with
      | none => simp [State.clipboard,session,runtime,slot,throw,throwThe,MonadExceptOf.throw] at ok
      | some x =>
        rcases clipboard_ends session runtime slot ok with ⟨_,_,same,nothing,_⟩ | ⟨_,_,_,_,_,_,idle,_⟩
        · exact ⟨by rw [same,runtime],nothing⟩
        · simp [after] at idle

/-! ## The waiting inputs over a whole turn -/

/-- One input of the application, as the program given to `start` handles it. -/
def State.give (s : State σ μ ε ρ lim) (rt : Windows.Machine σ μ ε ρ lim) (e : Windows.Input μ ρ) :
    Result (Windows.Machine σ μ ε ρ lim × Windows.Output μ ε) := s.advance rt e

/-- An entry of `Output.outputs`, as the driver sees one output of the application. -/
def Reported (o r : Windows.Output μ ε) : Prop := r = external o

/-- What can happen to waiting inputs. -/
inductive Passage (μ ε ρ : Type) where
  /-- Accepted from the server, the host or the input method. -/
  | arrived (xs : List (Windows.Input μ ρ))
  /-- Taken for the application together with the samples that it replaces, and what the turn
  reported for it. -/
  | taken (skipped : List (Windows.Input μ ρ)) (next : Windows.Input μ ρ)
      (report : Windows.Output μ ε)
  /-- A key that the input method keeps, or that belongs to a closed window. -/
  | withheld (xs : List (Windows.Input μ ρ))
  /-- Left over when the application or the connection ended. -/
  | dropped (xs : List (Windows.Input μ ρ))

/-- The inputs that join the end of the queue. -/
def Passage.joins : Passage μ ε ρ → List (Windows.Input μ ρ)
  | .arrived xs => xs
  | _ => []

/-- The inputs that leave the front of the queue. -/
def Passage.leaves : Passage μ ε ρ → List (Windows.Input μ ρ)
  | .arrived _ => []
  | .taken skipped next _ => skipped ++ [next]
  | .withheld xs | .dropped xs => xs

/-- A sample of window `o` that a hover observer does not need once it has seen `q`. -/
def Replaced (o : Owner) (q : PointerEvent) (x : Windows.Input μ ρ) : Prop :=
  ∃ p, x = .native o (.pointer p) ∧ p.action = .move ∧ p.modifiers = q.modifiers ∧
    p.gestureTimeMs.isSome = q.gestureTimeMs.isSome

/-- The conditions for skipping. The next input is a newer sample of the same window, the number is
below the queue budget, and at that moment the window was live and gave its permission. -/
def Skips (σ ε : Type) (lim : Limits) (skipped : List (Windows.Input μ ρ))
    (next : Windows.Input μ ρ) (rt : Windows.Machine σ μ ε ρ lim) : Prop :=
  ∃ o q w, next = .native o (.pointer q) ∧ q.action = .move ∧ (∀ x ∈ skipped, Replaced o q x) ∧
    skipped.length < lim.eventQueue ∧ rt.state.roster.live o ∧ rt.state.windows[o]? = some w ∧
    Runtime.Latency.allowed .hover w

/-- The report of an input that was taken, if it was one. -/
def Passage.report? : Passage μ ε ρ → Option (Windows.Output μ ε)
  | .taken _ _ report => some report
  | _ => none

/-- The application `give` received `next` and `report` is its answer. If samples were skipped, the
switch was on, the conditions of `Skips` held, and the dwell of that window starts again. An
input for a closed window is dropped with an empty report. -/
def Received (give : Windows.Machine σ μ ε ρ lim → Windows.Input μ ρ →
      Result (Windows.Machine σ μ ε ρ lim × Windows.Output μ ε))
    (latching : Bool) (skipped : List (Windows.Input μ ρ)) (next : Windows.Input μ ρ)
    (report : Windows.Output μ ε) : Prop :=
  (skipped = [] ∧ Reported {} report) ∨
  ∃ m m' o, give m next = .ok (m',o) ∧ Reported o report ∧
    (skipped ≠ [] → latching ∧ ∃ rt, Skips σ ε lim skipped next rt ∧
      ∀ x w, next = .native x w → m.state.windows[x]? =
        rt.state.windows[x]?.map Runtime.Latency.interrupt)

/-- Every input that is taken is received. -/
def Passage.Fair (s : State σ μ ε ρ lim) : Passage μ ε ρ → Prop
  | .taken skipped next report => Received s.give s.latching skipped next report
  | _ => True

private theorem view_input {o : Owner} {a : Queued μ ρ} {e : RawEvent}
    (h : a.view o = some e) : a = .ordinary (.native o e) := by
  unfold Queued.view at h
  split at h
  · split at h
    · rename_i same
      cases h
      rw [same]
    · contradiction
  · contradiction

/-- One decision. The queue splits into the skipped samples, the next input and the rest. -/
theorem take_split {s : State σ μ ε ρ lim} {rt : Windows.Machine σ μ ε ρ lim} {t : Taken μ ρ}
    (some' : s.waiting ≠ []) (ok : s.take rt = .ok t) :
    ∃ skipped, s.waiting = skipped ++ t.input :: t.rest.flatMap Queued.inputs ∧
      skipped.length = t.skipped ∧
      (skipped ≠ [] → s.latching ∧ Skips σ ε lim skipped t.input rt) := by
  unfold State.take at ok
  split at ok
  · rename_i e tail eq
    have plain : ∀ u : Taken μ ρ, u = ⟨e,tail,0⟩ → ∃ skipped,
        s.waiting = skipped ++ u.input :: u.rest.flatMap Queued.inputs ∧
        skipped.length = u.skipped ∧
        (skipped ≠ [] → s.latching ∧ Skips σ ε lim skipped u.input rt) := by
      rintro _ rfl
      exact ⟨[],by simp [State.waiting,eq,Queued.inputs],rfl,fun h => absurd rfl h⟩
    cases ok
    unfold State.choose
    split
    · rename_i o raw
      split
      · rename_i go
        simp only [Bool.and_eq_true] at go
        obtain ⟨⟨on,_⟩,allow⟩ := go
        simp only [State.permits,Bool.and_eq_true] at allow
        obtain ⟨⟨_,live⟩,window⟩ := allow
        obtain ⟨skipped,split',len,all⟩ := Latency.newest_split (lim := lim)
          (view := Queued.view o) ⟨.ordinary (.native o raw),0⟩ tail
        have bound := Latency.newest_bound (lim := lim) (view := Queued.view o)
          ⟨.ordinary (.native o raw),0⟩ tail (by simp only; omega)
        dsimp only at split' len ⊢
        split
        · rename_i e' held
          rw [held] at split' all
          have single : ∀ x ∈ skipped, ∃ p, x = .ordinary (.native o (.pointer p)) ∧ p.action = .move ∧
              ∃ q, e' = .native o (.pointer q) ∧ q.action = .move ∧ p.modifiers = q.modifiers ∧
                p.gestureTimeMs.isSome = q.gestureTimeMs.isSome := by
            intro x mem
            obtain ⟨p,q,hp,hq,mods,clock⟩ := Latency.supersedes_iff.mp (all x mem)
            obtain ⟨vp,ap⟩ := Latency.view_move hp
            obtain ⟨vq,aq⟩ := Latency.view_move hq
            have same := view_input vq
            injection same with same
            exact ⟨p,view_input vp,ap,q,same,aq,mods,clock⟩
          have count : ∀ xs : List (Queued μ ρ), (∀ x ∈ xs, x.inputs.length = 1) →
              (xs.flatMap Queued.inputs).length = xs.length := by
            intro xs
            induction xs with
            | nil => simp
            | cons x xs ih =>
              intro h
              simp only [List.flatMap_cons,List.length_append,h x (by simp),
                ih fun y m => h y (by simp [m]),List.length_cons]
              omega
          have number := count skipped fun x mem => by
            obtain ⟨p,rfl,_⟩ := single x mem
            rfl
          refine ⟨skipped.flatMap Queued.inputs,?_,by rw [number]; simpa using len,fun ne => ⟨on,?_⟩⟩
          · simp [State.waiting,eq,split',Queued.inputs]
          obtain ⟨x,mem⟩ := List.exists_mem_of_ne_nil skipped (by rintro rfl; simp at ne)
          obtain ⟨_,_,_,q,next,act,_⟩ := single x mem
          obtain ⟨w,found,allowed⟩ : ∃ w, rt.state.windows[o]? = some w ∧
              Runtime.Latency.allowed .hover w := by
            revert window
            cases rt.state.windows[o]? with
            | none => exact fun h => nomatch h
            | some w => exact fun h => ⟨w,rfl,h⟩
          refine ⟨o,q,w,next,act,?_,?_,live,found,allowed⟩
          · intro y my
            obtain ⟨z,mz,hz⟩ := List.mem_flatMap.mp my
            obtain ⟨p,rfl,ap,r,next',_,mods,clock⟩ := single z mz
            rw [next] at next'
            cases next'
            simp only [Queued.inputs,List.mem_singleton] at hz
            exact ⟨p,hz,ap,mods,clock⟩
          · have := List.length_pos_of_mem mem
            rw [number]
            omega
        · exact plain _ rfl
      · exact plain _ rfl
    · exact plain _ rfl
  · contradiction
  · rename_i eq
    exact absurd (by simp [State.waiting,eq]) some'

/-- Only pointer motion at the front of the queue lets a packet be decoded ahead. -/
theorem ahead_front {s : State σ μ ε ρ lim} (h : s.ahead) : s.latching ∧ s.inspect ∧
    ∃ o p rest, s.waiting = .native o (.pointer p) :: rest ∧ p.action = .move := by
  unfold State.ahead at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨on,bytes⟩,front⟩ := h
  refine ⟨on,bytes,?_⟩
  split at front
  · rename_i o e rest eq
    simp only [Bool.and_eq_true,Latency.barrier,Bool.not_eq_true',Option.isNone_eq_false_iff,
      Option.isSome_iff_exists] at front
    obtain ⟨⟨p,hp⟩,_⟩ := front
    obtain ⟨view,act⟩ := Latency.view_move hp
    have same := view_input view
    exact ⟨o,p,rest.flatMap Queued.inputs,by simp [State.waiting,eq,same,Queued.inputs],act⟩
  · contradiction

/-- The queue works first in, first out, and every departure is fair. The switch and the program
stay. `reports` contains the answers to the inputs that were taken, in order. -/
def Moves (s : State σ μ ε ρ lim) (reports : List (Windows.Output μ ε)) (t : State σ μ ε ρ lim) :
    Prop :=
  t.latching = s.latching ∧ t.give = s.give ∧ ∃ log : List (Passage μ ε ρ),
    s.waiting ++ log.flatMap Passage.joins = log.flatMap Passage.leaves ++ t.waiting ∧
    (∀ x ∈ log, x.Fair s) ∧ (log.filterMap Passage.report?).Sublist reports

/-- Host bindings fixed at startup. Includes all three runtime entry points
so a profile cannot be replaced by switching just the continuation. -/
def State.bindings (s : State σ μ ε ρ lim) :=
  (s.give,s.profile?,s.launch,s.proceed)

/-- What a connection keeps from its start: the bindings, and the options of the host that the driver gave. -/
def State.fixed (s : State σ μ ε ρ lim) := (s.bindings,s.cfg.host)

-- Keep the public FIFO statement unchanged. The loop maintains capacity alongside
-- it, since an abstract log of arrivals alone gives no upper bound on their number.
private def BoundedMoves (s : State σ μ ε ρ lim) (reports : List (Windows.Output μ ε))
    (t : State σ μ ε ρ lim) : Prop :=
  Moves s reports t ∧ (s.waiting.length ≤ lim.eventQueue → t.waiting.length ≤ lim.eventQueue) ∧
    t.fixed = s.fixed

private theorem BoundedMoves.shrink {s t : State σ μ ε ρ lim} {a : List (Windows.Output μ ε)}
    (same : t.fixed = s.fixed) (le : t.waiting.length ≤ s.waiting.length) (h : Moves s a t) : BoundedMoves s a t :=
  ⟨h, fun bound => Nat.le_trans le bound,same⟩

private theorem BoundedMoves.trans {s t u : State σ μ ε ρ lim} {a b : List (Windows.Output μ ε)}
    (h : BoundedMoves s a t) (k : BoundedMoves t b u) : BoundedMoves s (a ++ b) u := by
  refine ⟨?_,fun bound => k.2.1 (h.2.1 bound),k.2.2.trans h.2.2⟩
  obtain ⟨l,g,xs,eq,fair,sub⟩ := h.1
  obtain ⟨l',g',ys,eq',fair',sub'⟩ := k.1
  refine ⟨l'.trans l,g'.trans g,xs ++ ys,?_,?_,?_⟩
  · rw [List.flatMap_append,List.flatMap_append,← List.append_assoc,eq,List.append_assoc,eq',
      List.append_assoc]
  · intro x mem
    rcases List.mem_append.mp mem with mem | mem
    · exact fair x mem
    · have f := fair' x mem
      cases x <;> simp only [Passage.Fair] at f ⊢
      rwa [l,g] at f
  · rw [List.filterMap_append]
    exact sub.append sub'

/-- Work that takes no input does not have to explain its reports. -/
private theorem BoundedMoves.more {s t : State σ μ ε ρ lim} (h : BoundedMoves s [] t)
    (xs : List (Windows.Output μ ε)) : BoundedMoves s xs t := by
  refine ⟨?_,h.2⟩
  obtain ⟨l,g,log,eq,fair,sub⟩ := h.1
  exact ⟨l,g,log,eq,fair,sub.trans (List.nil_sublist _)⟩

private theorem BoundedMoves.push {s t u : State σ μ ε ρ lim} {a : Array (Windows.Output μ ε)}
    {x : Windows.Output μ ε} (h : BoundedMoves s a.toList t) (k : BoundedMoves t [x] u) :
    BoundedMoves s (a.push x).toList u := by
  rw [Array.toList_push]
  exact h.trans k

private abbrev Still (s t : State σ μ ε ρ lim) : Prop :=
  t.inputs = s.inputs ∧ t.latching = s.latching ∧ t.fixed = s.fixed

private theorem BoundedMoves.still {s t : State σ μ ε ρ lim} (h : Still s t) : BoundedMoves s [] t :=
  .shrink h.2.2 (by simp [State.waiting,h.1]) ⟨h.2.1,congrArg (·.1.1) h.2.2,[],by simp [State.waiting,h.1],by simp,.slnil⟩

private theorem BoundedMoves.refl (s : State σ μ ε ρ lim) : BoundedMoves s [] s := .still ⟨rfl,rfl,rfl⟩

/-- Only the queue, the switch and the program matter at the end. -/
private theorem BoundedMoves.congr {s t u : State σ μ ε ρ lim} {a : List (Windows.Output μ ε)}
    (h : BoundedMoves s a t) (k : Still t u) : BoundedMoves s a u := by
  have := h.trans (.still k)
  rwa [List.append_nil] at this

private theorem BoundedMoves.then {s t u : State σ μ ε ρ lim} {a : List (Windows.Output μ ε)}
    (h : BoundedMoves s a t) (k : BoundedMoves t [] u) : BoundedMoves s a u := by
  have := h.trans k
  rwa [List.append_nil] at this

private theorem BoundedMoves.drop {s t : State σ μ ε ρ lim} (l : t.latching = s.latching)
    (g : t.fixed = s.fixed) (empty : t.inputs = []) : BoundedMoves s [] t :=
  .shrink g (by simp [State.waiting,empty])
    ⟨l,congrArg (·.1.1) g,[.dropped s.waiting],by simp [State.waiting,Passage.joins,Passage.leaves,empty],
    by simp [Passage.Fair],.slnil⟩

private theorem enqueue_moves {s t : State σ μ ε ρ lim} {xs : List (Queued μ ρ)}
    (ok : s.enqueue xs = .ok t) : BoundedMoves s [] t := by
  refine ⟨?_,fun bound => enqueue_bounded bound ok,?_⟩
  all_goals
    simp only [State.enqueue,bind,Except.bind,pure,Except.pure] at ok
    repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; rfl)
    | (cases ok; exact (BoundedMoves.refl _).1)
    | (cases ok
       exact ⟨rfl,rfl,[.arrived (xs.flatMap Queued.inputs)],
        by simp [State.waiting,Passage.joins,Passage.leaves],by simp [Passage.Fair],.slnil⟩)

private theorem stop_moves (s : State σ μ ε ρ lim) (lost : Bool) : BoundedMoves s [] (s.stop lost) := by
  cases h : s.ime.isSome
  · exact .still ⟨by simp [State.stop,h],rfl,rfl⟩
  · exact .drop rfl rfl (by simp [State.stop,h])

private theorem relink_still (s : State σ μ ε ρ lim) : Still s s.relink := by
  unfold State.relink
  dsimp only
  repeat' split
  all_goals exact ⟨rfl,rfl,rfl⟩

private theorem timed_still (s : State σ μ ε ρ lim) (rt : Windows.Machine σ μ ε ρ lim)
    (time : Instant) : Still s (s.timed rt time).1 := by
  have h := relink_still s
  unfold State.timed
  dsimp only
  split <;> exact h

private theorem timed_bindings (s : State σ μ ε ρ lim) (rt : Windows.Machine σ μ ε ρ lim)
    (time : Instant) : (s.timed rt time).1.bindings = s.bindings := congrArg (·.1) (timed_still s rt time).2.2

private theorem arm_still {s t : State σ μ ε ρ lim} {rt : Windows.Machine σ μ ε ρ lim}
    (ok : s.arm rt = .ok t) : Still s t := by
  have h := relink_still s
  simp only [State.arm,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; exact ⟨rfl,rfl,rfl⟩) | (cases ok; exact h)

private theorem commit_moves {s t : State σ μ ε ρ lim} {rt : Windows.Machine σ μ ε ρ lim}
    {out : Windows.Output μ ε} (ok : s.commit rt out = .ok t) : BoundedMoves s [] t := by
  replace ok := (commit_split ok).2
  simp only [State.install,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · cases ok; exact .drop rfl rfl rfl
  split at ok
  · cases ok; exact .still ⟨rfl,rfl,rfl⟩
  split at ok <;> try contradiction
  rename_i armed
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  have k := arm_still armed
  cases ok
  exact .still k

private theorem refresh_moves {s old t : State σ μ ε ρ lim} (ok : s.refresh old = .ok t) :
    BoundedMoves s [] t := by
  simp only [State.refresh] at ok
  split at ok
  · cases ok; exact .refl _
  · exact enqueue_moves ok

private theorem accept_moves {s t : State σ μ ε ρ lim} {i : Input μ ρ}
    (ok : s.accept i = .ok t) : BoundedMoves s [] t := by
  unfold State.accept at ok
  cases i <;> simp only [State.offer,bind,Except.bind,pure,Except.pure] at ok <;>
    repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; exact .still ⟨rfl,rfl,rfl⟩)
    | (cases ok; exact stop_moves _ _)
    | exact enqueue_moves ok
    | (refine BoundedMoves.then ?_ (enqueue_moves ok); exact .still ⟨rfl,rfl,rfl⟩)
    | (refine BoundedMoves.then ?_ (refresh_moves ok); exact .still ⟨rfl,rfl,rfl⟩)

private theorem need_still {s t : State σ μ ε ρ lim} {n : Nat} (ok : s.need n = .ok t) :
    Still s t := by
  simp only [State.need,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; exact ⟨rfl,rfl,rfl⟩)

private theorem hear_still (s : State σ μ ε ρ lim) (n : Option Vsync.Notice) :
    Still s (s.hear n) := by
  cases n with
  | none => exact ⟨rfl,rfl,rfl⟩
  | some n => exact relink_still s

private theorem read_moves {s t : State σ μ ε ρ lim} (ok : s.read = .ok t) : BoundedMoves s [] t := by
  simp only [State.read,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · split at ok <;> try contradiction
    split at ok <;> try contradiction
    · exact .still (need_still ok)
    · rename_i wire msg events rest answer _
      have kept : BoundedMoves s [] (State.hear {s.tail wire rest with
          driveDrops := wire.xdndOwner?.isSome,pointer := s.pointer.hear msg} answer) :=
        .still (hear_still {s.tail wire rest with
          driveDrops := wire.xdndOwner?.isSome,pointer := s.pointer.hear msg} answer)
      revert ok kept
      generalize State.hear _ answer = u
      intro ok kept
      repeat' split at ok
      all_goals first
        | contradiction
        | (cases ok; exact kept.trans (stop_moves _ _))
        | exact kept.trans (enqueue_moves ok)
        | (rename_i e _; cases ok; exact kept.trans (enqueue_moves e))
        | (rename_i e _ _; exact (kept.trans (enqueue_moves e)).trans (enqueue_moves ok))
        | (rename_i e _ _; exact (kept.trans (enqueue_moves e)).trans (refresh_moves ok))
  · repeat' split at ok
    all_goals first
      | contradiction
      | exact .still (need_still ok)
      | (cases ok; exact .still ⟨rfl,rfl,rfl⟩)

private theorem stage_still {s t : State σ μ ε ρ lim} {wire : MultiSession.State lim}
    (ok : s.stage wire = .ok t) : Still s t := by
  simp only [State.stage,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; exact ⟨rfl,rfl,rfl⟩)

private theorem dropDrive_still {s t : State σ μ ε ρ lim} (ok : s.dropDrive = .ok t) :
    Still s t := by
  simp only [State.dropDrive,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; exact ⟨rfl,rfl,rfl⟩)

private theorem finish_still {s t : State σ μ ε ρ lim} (ok : s.finish = .ok t) : Still s t := by
  simp only [State.finish,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; exact ⟨rfl,rfl,rfl⟩)

private theorem filter_moves {s t : State σ μ ε ρ lim} (ok : s.filter = .ok t) : BoundedMoves s [] t := by
  have key : ∀ {b : MultiSession.Batch} {rest : List (Queued μ ρ)} {u : State σ μ ε ρ lim},
      s.inputs = .key b :: rest → u.latching = s.latching → u.fixed = s.fixed →
      (u.inputs = s.inputs ∨ u.inputs = rest ∨ u.inputs = localEvents b ++ rest) → BoundedMoves s [] u := by
    intro b rest u eq l g h
    rcases h with h | h | h
    · exact .still ⟨h,l,g⟩
    · refine .shrink g (by simp [State.waiting,eq,h]) ?_
      exact ⟨l,congrArg (·.1.1) g,[.withheld (Queued.key b : Queued μ ρ).inputs],
        by simp [State.waiting,eq,h,Passage.joins,Passage.leaves],by simp [Passage.Fair],.slnil⟩
    · have same : ∀ es : List RawEvent, (es.map (Windows.Input.native (μ := μ) (ρ := ρ) b.owner)) =
          (es.map fun e => Queued.ordinary (.native b.owner e)).flatMap Queued.inputs := by
        intro es
        induction es with
        | nil => rfl
        | cons e es ih => simp only [List.map_cons,List.flatMap_cons,ih]; rfl
      have keep : s.waiting = u.waiting := by
        simp only [State.waiting,eq,h,localEvents,List.flatMap_cons,List.flatMap_append,← same]
        rfl
      exact .shrink g (by simp [keep]) ⟨l,congrArg (·.1.1) g,[],by simp [keep],by simp,.slnil⟩
  simp only [State.filter,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; exact key (by assumption) rfl rfl (by simp))

private theorem deliver_moves {s t : State σ μ ε ρ lim} {rt : Windows.Machine σ μ ε ρ lim}
    {e : Windows.Input μ ρ} {out : Windows.Output μ ε} (ok : s.deliver rt e = .ok (t,out)) :
    BoundedMoves s [] t := by
  simp only [State.deliver,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i c
  have k := commit_moves c
  cases ok
  exact k

private theorem observe_still (s : State σ μ ε ρ lim) (rt : Windows.Machine σ μ ε ρ lim)
    (e : Windows.Input μ ρ) : Still s (s.observe rt e).1 := by
  cases e <;> first | exact timed_still _ _ _ | exact ⟨rfl,rfl,rfl⟩

private theorem observe_bindings (s : State σ μ ε ρ lim) (rt : Windows.Machine σ μ ε ρ lim)
    (e : Windows.Input μ ρ) : (s.observe rt e).1.bindings = s.bindings := congrArg (·.1) (observe_still s rt e).2.2

private theorem addressed_native {e : Windows.Input μ ρ} {o : Owner} {raw : RawEvent}
    (h : e = .native o raw) : addressed e = some o := by rw [h]; rfl

/-- The one place where an input of the queue reaches the application. -/
private theorem ordinary_moves {s t : State σ μ ε ρ lim} {rt : Windows.Machine σ μ ε ρ lim}
    {out : Windows.Output μ ε} (ok : s.ordinary rt = .ok (t,out)) : BoundedMoves s [external out] t := by
  simp only [State.ordinary,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i x taken
  -- Whoever answers, the queue has moved by this entry.
  have step : ∀ (report : Windows.Output μ ε),
      (∀ skipped, (skipped ≠ [] → s.latching ∧ Skips σ ε lim skipped x.input rt) →
        (skipped ≠ [] → x.skipped ≠ 0) →
        Received s.give s.latching skipped x.input report) →
      BoundedMoves s [report] {s with inputs := x.rest} := by
    intro report received
    by_cases empty : s.waiting = []
    · -- Only a disconnect comes without having waited.
      have got := received [] (fun no => absurd rfl no) (fun no => absurd rfl no)
      unfold State.take at taken
      split at taken
      · rename_i eq
        simp [State.waiting,eq,Queued.inputs] at empty
      · contradiction
      · rename_i nothing
        split at taken
        · contradiction
        · rename_i o _
          cases taken
          refine .shrink rfl (by simp [State.waiting,nothing]) ?_
          exact ⟨rfl,rfl,[.arrived [.native o (.window .disconnected)],
            .taken [] (.native o (.window .disconnected)) report],
            by simp [State.waiting,Passage.joins,Passage.leaves,nothing],
            (by
              intro y mem
              rcases List.mem_cons.mp mem with rfl | mem
              · trivial
              · obtain rfl := List.mem_singleton.mp mem
                exact got),.refl _⟩
    · obtain ⟨skipped,eq,len,fair⟩ := take_split empty taken
      refine .shrink rfl ?_ ?_
      · rw [eq, List.length_append, List.length_cons]
        change (x.rest.flatMap Queued.inputs).length ≤ _
        omega
      refine ⟨rfl,rfl,[.taken skipped x.input report],
        by simpa [Passage.joins,Passage.leaves,State.waiting] using eq,?_,by simp [Passage.report?]⟩
      have got := received skipped fair (by
        intro ne none
        exact ne (List.eq_nil_of_length_eq_zero (len.trans none)))
      simpa [Passage.Fair] using got
  split at ok
  · rename_i dead
    cases ok
    refine step _ fun skipped fair _ => .inl ⟨?_,rfl⟩
    refine Classical.byContradiction fun ne => ?_
    obtain ⟨_,o,q,_,next,_,_,_,live,_⟩ := fair ne
    rw [addressed_native next] at dead
    simp only [Option.any_some,Bool.not_eq_true'] at dead
    exact absurd live (by simp [dead])
  · simp only [State.deliver,bind,Except.bind,pure,Except.pure] at ok
    split at ok <;> try contradiction
    rename_i r given
    split at ok <;> try contradiction
    rename_i done
    cases ok
    have seen := observe_still {s with inputs := x.rest} (s.started x rt) x.input
    refine ((step _ ?_).congr seen).then (commit_moves done)
    intro skipped fair count
    refine .inr ⟨_,_,_,(congrFun (congrFun (congrArg (·.1.1) seen.2.2) _) _).symm.trans given,rfl,fun ne => ?_⟩
    obtain ⟨on,skips⟩ := fair ne
    refine ⟨on,rt,skips,fun o raw next => ?_⟩
    have quiet : ∀ p e, x.input = .native p e → SecureAction.isPress e = false := by
      obtain ⟨_,q,_,input,move,_⟩ := skips
      intro p e eq
      rw [input] at eq
      cases eq
      simp only [SecureAction.isPress,move]
    simp only [State.started,Windows.Machine.restrain_quiet quiet]
    simp only [next,State.observe,Taken.start,count ne,↓reduceIte]
    rw [Std.HashMap.getElem?_modify]
    simp

private theorem run_moves {s t : State σ μ ε ρ lim} {out : Windows.Output μ ε}
    (ok : s.run = .ok (t,out)) : BoundedMoves s [external out] t := by
  unfold State.run at ok
  split at ok <;> try contradiction
  rename_i rt _
  by_cases busy : rt.busy
  · simp only [busy,↓reduceIte,bind,Except.bind,pure,Except.pure] at ok
    split at ok <;> try contradiction
    rename_i e
    have k := commit_moves e
    cases ok
    exact k.more _
  simp only [busy,Bool.false_eq_true,↓reduceIte] at ok
  by_cases tick : s.tick
  · simp only [tick,↓reduceIte] at ok
    have k := deliver_moves ok
    exact ((BoundedMoves.still (timed_still s rt (s.now-s.epoch))).trans
      ((BoundedMoves.still ⟨rfl,rfl,rfl⟩).trans k)).more _
  simp only [tick,Bool.false_eq_true,↓reduceIte,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; exact (BoundedMoves.still ⟨rfl,rfl,rfl⟩).more _)
    | exact ordinary_moves ok
    | (refine (BoundedMoves.trans (a := []) ?_ (deliver_moves ok)).more _; exact .still ⟨rfl,rfl,rfl⟩)

private theorem clipboard_moves {s t : State σ μ ε ρ lim} {out : Windows.Output μ ε}
    (ok : s.clipboard = .ok (t,out)) : BoundedMoves s [] t := by
  simp only [State.clipboard,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; exact .still ⟨rfl,rfl,rfl⟩)
    | (rename_i e; have k := (BoundedMoves.still ⟨rfl,rfl,rfl⟩).trans (commit_moves e); cases ok; exact k)
    | (rename_i e _ _ _; have k := (BoundedMoves.still ⟨rfl,rfl,rfl⟩).trans (commit_moves e); cases ok; exact k)
    | (rename_i e _ _; have k := (BoundedMoves.still ⟨rfl,rfl,rfl⟩).trans (commit_moves e); cases ok; exact k)

private theorem grant_moves {s t : State σ μ ε ρ lim} {out : Windows.Output μ ε}
    (ok : s.grant = .ok (t,out)) : BoundedMoves s [] t := by
  obtain ⟨_,_,_,_,_,_,_,⟨_,_,_,_,_,rfl,rfl⟩ | ⟨_,_,_,rfl,rfl⟩ | ⟨_,_,_,_,_,done⟩⟩ := (State.grant_ok ok).outline
  · exact .still ⟨rfl,rfl,rfl⟩
  · exact .still ⟨rfl,rfl,rfl⟩
  · simp only [State.settle,bind,Except.bind,pure,Except.pure] at done
    split at done <;> try contradiction
    rename_i e
    have k := (BoundedMoves.still ⟨rfl,rfl,rfl⟩).trans (commit_moves e)
    cases done
    exact k

private theorem iteration_moves {s : State σ μ ε ρ lim} {b : Batch σ μ ε ρ lim}
    {r : ForInStep (Batch σ μ ε ρ lim)} (h : BoundedMoves s b.2.2.1.toList b.1)
    (ok : iteration b = .ok r) : BoundedMoves s r.value.2.2.1.toList r.value.1 := by
    simp only [iteration,bind,Except.bind,pure,Except.pure] at ok
    split at ok
    all_goals
      repeat' split at ok
      all_goals first
        | contradiction
        | (cases ok; exact h)
        | (cases ok; exact h.congr ⟨rfl,rfl,rfl⟩)
        | (rename_i e; have k := h.then (filter_moves e); cases ok; exact k)
        | (rename_i e; have k := h.congr (dropDrive_still e); cases ok; exact k)
        | (rename_i e; have k := h.congr (finish_still e); cases ok; exact k)
        | (rename_i e; have k := h.congr (stage_still e); cases ok; exact k)
        | (rename_i e; have k := h.push (run_moves e); cases ok; exact k)
        | (rename_i e; have k := clipboard_moves e; cases ok; exact h.push (k.more _))
        | (rename_i e; have k := grant_moves e; cases ok; exact h.push (k.more _))
        | (rename_i e; have k := commit_moves e; cases ok; refine BoundedMoves.push ?_ (k.more _)
           exact h.congr ⟨rfl,rfl,rfl⟩)
        | (rename_i e; have k := h.then (read_moves e); cases ok; exact k)
        | (rename_i e _; have k := h.then (read_moves e); cases ok; exact k)

/-- The application, profile and continuation closures are unchanged even
between two handoffs in the same turn. -/
theorem iteration_bindings {b : Batch σ μ ε ρ lim} {r : ForInStep (Batch σ μ ε ρ lim)}
    (ok : iteration b = .ok r) : r.value.1.bindings = b.1.bindings :=
  congrArg (·.1) (iteration_moves ((BoundedMoves.refl b.1).more _) ok).2.2

/-- The options of the host stay those that the driver gave. -/
theorem iteration_host {b : Batch σ μ ε ρ lim} {r : ForInStep (Batch σ μ ε ρ lim)}
    (ok : iteration b = .ok r) : r.value.1.cfg.host = b.1.cfg.host :=
  congrArg (·.2) (iteration_moves ((BoundedMoves.refl b.1).more _) ok).2.2

private theorem turn_moves {s t : State σ μ ε ρ lim} {out : Output μ ε}
    (ok : s.turn = .ok (t,out)) : BoundedMoves s out.outputs.toList t := by
  simp only [State.turn,completeBatch,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i v e
  simp only [Std.Legacy.Range.forIn_eq_forIn_range'] at e
  have k := loop_keeps (fun b : State σ μ ε ρ lim × _ => BoundedMoves s b.2.2.1.toList b.1) _ (by
    intro _ b r h ok
    exact iteration_moves h ok) _ _ _ (.refl _) e
  split at ok <;> cases ok <;> exact k.congr (relink_still _)

private theorem step_bounded_moves {s t : State σ μ ε ρ lim} {i : Input μ ρ} {out : Output μ ε}
    (ok : step s i = .ok (t,out)) : BoundedMoves s out.outputs.toList t := by
  simp only [step,bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (rename_i e; exact (accept_moves e).trans (turn_moves ok))

/-- One turn moves the waiting inputs only as `Moves` describes, and reports each one it takes. -/
theorem step_moves {s t : State σ μ ε ρ lim} {i : Input μ ρ} {out : Output μ ε}
    (ok : step s i = .ok (t,out)) : Moves s out.outputs.toList t :=
  (step_bounded_moves ok).1

/-- Every successful X11 step preserves the limit on expanded pending application inputs.
The count includes each key's printable companion even before the input method answers. -/
theorem step_input_bounded {s t : State σ μ ε ρ lim} {i : Input μ ρ} {out : Output μ ε}
    (ok : step s i = .ok (t,out)) (bound : s.waiting.length ≤ lim.eventQueue) :
    t.waiting.length ≤ lim.eventQueue :=
  (step_bounded_moves ok).2.1 bound

/-- Admission of input, including a disconnect, leaves the bindings alone. -/
theorem admitted_bindings {s a : State σ μ ε ρ lim} {i : Input μ ρ}
    (h : Admitted s i a) : a.bindings = s.bindings :=
  congrArg (·.1) (accept_moves h).2.2

/-- Admission of input also keeps the options of the host. -/
theorem admitted_host {s a : State σ μ ε ρ lim} {i : Input μ ρ}
    (h : Admitted s i a) : a.cfg.host = s.cfg.host :=
  congrArg (·.2) (accept_moves h).2.2

/-- Every transport step keeps the original profile and all three runtime entry points. -/
theorem step_bindings {s t : State σ μ ε ρ lim} {i : Input μ ρ} {out : Output μ ε}
    (ok : step s i = .ok (t,out)) : t.bindings = s.bindings :=
  congrArg (·.1) (step_bounded_moves ok).2.2

/-- So does a whole turn. -/
theorem step_host {s t : State σ μ ε ρ lim} {i : Input μ ρ} {out : Output μ ε}
    (ok : step s i = .ok (t,out)) : t.cfg.host = s.cfg.host :=
  congrArg (·.2) (step_bounded_moves ok).2.2

/-! ## The mouse pointer over a whole turn -/

/-- The shapes that some outputs of the application report, in order. -/
def reported (outs : List (Windows.Output μ ε)) : List (Owner × Cursor.Shape) :=
  outs.flatMap fun o => shapes o.pointers

/-- The cursors change only by a history of `Backend/X11/Pointer.lean`, in which the application
reported these shapes. -/
def Points (s : State σ μ ε ρ lim) (rs : List (Owner × Cursor.Shape)) (t : State σ μ ε ρ lim) :
    Prop :=
  ∃ xs, Pointer.Run s.pointer xs t.pointer ∧ Pointer.reports xs = rs ∧
    (s.pointer.views.length ≤ lim.children → t.pointer.views.length ≤ lim.children)

private theorem Points.still {s t : State σ μ ε ρ lim} {xs : List Pointer.Step}
    (run : Pointer.Run s.pointer xs t.pointer) (none : Pointer.reports xs = []) : Points s [] t :=
  ⟨xs,run,none,Nat.le_trans (run.views none)⟩

/-- Turns follow each other. -/
theorem Points.trans {s t u : State σ μ ε ρ lim} {a b : List (Owner × Cursor.Shape)}
    (h : Points s a t) (k : Points t b u) : Points s (a ++ b) u := by
  obtain ⟨xs,run,rfl,few⟩ := h
  obtain ⟨ys,run',rfl,few'⟩ := k
  exact ⟨xs ++ ys,run.trans run',by simp [Pointer.reports],few' ∘ few⟩

private theorem Points.then {s t u : State σ μ ε ρ lim} {a : List (Owner × Cursor.Shape)}
    (h : Points s a t) (k : Points t [] u) : Points s a u := by
  have := h.trans k
  rwa [List.append_nil] at this

private theorem Points.same {s t : State σ μ ε ρ lim} (h : t.pointer = s.pointer) :
    Points s [] t := by
  refine .still (xs := []) ?_ rfl
  rw [h]
  exact .refl _

private theorem Points.push {s t u : State σ μ ε ρ lim} {a : Array (Windows.Output μ ε)}
    {x : Windows.Output μ ε} (h : Points s (reported a.toList) t) (k : Points t (shapes x.pointers) u) :
    Points s (reported (a.push x).toList) u := by
  rw [Array.toList_push]
  simpa [reported] using h.trans k

private theorem enqueue_pointer {s t : State σ μ ε ρ lim} {xs : List (Queued μ ρ)}
    (ok : s.enqueue xs = .ok t) : t.pointer = s.pointer := by
  simp only [State.enqueue,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; rfl)

private theorem relink_pointer (s : State σ μ ε ρ lim) : s.relink.pointer = s.pointer := by
  unfold State.relink
  dsimp only
  repeat' split
  all_goals rfl

private theorem timed_pointer (s : State σ μ ε ρ lim) (rt : Windows.Machine σ μ ε ρ lim)
    (time : Instant) : (s.timed rt time).1.pointer = s.pointer := by
  have h := relink_pointer s
  unfold State.timed
  dsimp only
  split <;> exact h

private theorem relink_monitor (s : State σ μ ε ρ lim) : s.relink.monitor = s.monitor := by
  unfold State.relink
  dsimp only
  repeat' split
  all_goals rfl

private theorem timed_monitor (s : State σ μ ε ρ lim) (rt : Windows.Machine σ μ ε ρ lim)
    (time : Instant) : (s.timed rt time).1.monitor = s.monitor := by
  have h := relink_monitor s
  unfold State.timed
  dsimp only
  split <;> exact h

private theorem arm_pointer {s t : State σ μ ε ρ lim} {rt : Windows.Machine σ μ ε ρ lim}
    (ok : s.arm rt = .ok t) : t.pointer = s.pointer := by
  have h := relink_pointer s
  simp only [State.arm,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; rfl) | (cases ok; exact h)

private theorem commit_points {s t : State σ μ ε ρ lim} {rt : Windows.Machine σ μ ε ρ lim}
    {out : Windows.Output μ ε} (ok : s.commit rt out = .ok t) : Points s (shapes out.pointers) t := by
  obtain ⟨xs,first,_,all⟩ := s.pointer.points_run (shapes out.pointers)
  obtain ⟨ys,rest,_,none⟩ := (s.point out.pointers).keep_run rt.state.roster.live lim.children
  have run := first.trans rest
  have few := ((s.point out.pointers).keep_few rt.state.roster.live lim.children).1
  suffices t.pointer = (s.point out.pointers).keep rt.state.roster.live lim.children from
    ⟨xs ++ ys,this ▸ run,by rw [← all]; simp only [Pointer.reports] at none ⊢; simp [none],fun _ => this ▸ few⟩
  replace ok := (commit_split ok).2
  simp only [State.install,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · cases ok; rfl
  split at ok
  · cases ok; rfl
  split at ok <;> try contradiction
  rename_i armed
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  have k := arm_pointer armed
  cases ok
  exact k

private theorem refresh_pointer {s old t : State σ μ ε ρ lim} (ok : s.refresh old = .ok t) :
    t.pointer = s.pointer := by
  simp only [State.refresh] at ok
  split at ok
  · cases ok; rfl
  · exact enqueue_pointer ok

private theorem accept_pointer {s t : State σ μ ε ρ lim} {i : Input μ ρ}
    (ok : s.accept i = .ok t) : t.pointer = s.pointer := by
  unfold State.accept at ok
  cases i <;> simp only [State.refresh,State.offer,bind,Except.bind,pure,Except.pure] at ok <;>
    repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; rfl)
    | exact (enqueue_pointer ok).trans rfl

private theorem need_pointer {s t : State σ μ ε ρ lim} {n : Nat} (ok : s.need n = .ok t) :
    t.pointer = s.pointer := by
  simp only [State.need,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; rfl)

private theorem hear_pointer (s : State σ μ ε ρ lim) (n : Option Vsync.Notice) :
    (s.hear n).pointer = s.pointer := by
  cases n with
  | none => rfl
  | some n => exact relink_pointer s

private theorem read_points {s t : State σ μ ε ρ lim} (ok : s.read = .ok t) : Points s [] t := by
  simp only [State.read,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · split at ok <;> try contradiction
    split at ok <;> try contradiction
    · exact .same (need_pointer ok)
    · rename_i wire msg events rest answer _
      have kept : Points s [] (State.hear {s.tail wire rest with
          driveDrops := wire.xdndOwner?.isSome,pointer := s.pointer.hear msg} answer) := by
        obtain ⟨xs,run,_,none⟩ := s.pointer.hear_run msg
        refine .still (xs := xs) ?_ none
        rw [hear_pointer]
        exact run
      revert ok kept
      generalize State.hear _ answer = u
      intro ok kept
      repeat' split at ok
      all_goals first
        | contradiction
        | (cases ok; exact kept)
        | exact kept.then (.same (enqueue_pointer ok))
        | (rename_i e _; cases ok; exact kept.then (.same (enqueue_pointer e)))
        | (rename_i e _ _; exact kept.then (.same ((enqueue_pointer ok).trans (enqueue_pointer e))))
        | (rename_i e _ _; exact kept.then (.same ((refresh_pointer ok).trans (enqueue_pointer e))))
  · repeat' split at ok
    all_goals first
      | contradiction
      | exact .same (need_pointer ok)
      | (cases ok; exact .same rfl)

private theorem stage_points {s t : State σ μ ε ρ lim} {wire : MultiSession.State lim}
    (ok : s.stage wire = .ok t) : Points s [] t := by
  simp only [State.stage,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; exact .same rfl)
    | (cases ok; exact .still (.one (.forget _) trivial) rfl)

private theorem filter_pointer {s t : State σ μ ε ρ lim} (ok : s.filter = .ok t) :
    t.pointer = s.pointer := by
  simp only [State.filter,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; rfl)

private theorem dropDrive_pointer {s t : State σ μ ε ρ lim} (ok : s.dropDrive = .ok t) :
    t.pointer = s.pointer := by
  simp only [State.dropDrive,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; rfl)

private theorem deliver_points {s t : State σ μ ε ρ lim} {rt : Windows.Machine σ μ ε ρ lim}
    {e : Windows.Input μ ρ} {out : Windows.Output μ ε} (ok : s.deliver rt e = .ok (t,out)) :
    Points s (shapes out.pointers) t := by
  simp only [State.deliver,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i c
  have k := commit_points c
  cases ok
  exact k

private theorem Points.after {s t u : State σ μ ε ρ lim} {a : List (Owner × Cursor.Shape)}
    (same : t.pointer = s.pointer) (h : Points t a u) : Points s a u := by
  obtain ⟨xs,run,all,few⟩ := h
  exact ⟨xs,same ▸ run,all,same ▸ few⟩

private theorem observe_pointer (s : State σ μ ε ρ lim) (rt : Windows.Machine σ μ ε ρ lim)
    (e : Windows.Input μ ρ) : (s.observe rt e).1.pointer = s.pointer := by
  cases e <;> first | exact timed_pointer _ _ _ | rfl

private theorem ordinary_points {s t : State σ μ ε ρ lim} {rt : Windows.Machine σ μ ε ρ lim}
    {out : Windows.Output μ ε} (ok : s.ordinary rt = .ok (t,out)) :
    Points s (shapes out.pointers) t := by
  simp only [State.ordinary,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i x _
  split at ok
  · cases ok; exact .same rfl
  · exact .after (observe_pointer {s with inputs := x.rest} (s.started x rt) x.input) (deliver_points ok)

private theorem run_points {s t : State σ μ ε ρ lim} {out : Windows.Output μ ε}
    (ok : s.run = .ok (t,out)) : Points s (shapes out.pointers) t := by
  unfold State.run at ok
  split at ok <;> try contradiction
  rename_i rt _
  by_cases busy : rt.busy
  · simp only [busy,↓reduceIte,bind,Except.bind,pure,Except.pure] at ok
    split at ok <;> try contradiction
    rename_i e
    have k := commit_points e
    cases ok
    exact k
  simp only [busy,Bool.false_eq_true,↓reduceIte] at ok
  by_cases tick : s.tick
  · simp only [tick,↓reduceIte] at ok
    have k := deliver_points ok
    exact .after (timed_pointer s rt (s.now-s.epoch)) (.after rfl k)
  simp only [tick,Bool.false_eq_true,↓reduceIte,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; exact .same rfl)
    | (have k := deliver_points ok; exact .after rfl k)
    | exact ordinary_points ok

private theorem clipboard_points {s t : State σ μ ε ρ lim} {out : Windows.Output μ ε}
    (ok : s.clipboard = .ok (t,out)) : Points s (shapes out.pointers) t := by
  simp only [State.clipboard,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; exact .same rfl)
    | (rename_i e; have k := commit_points e; cases ok; exact .after rfl k)
    | (rename_i e _ which; have k := commit_points e; rw [which] at k; cases ok; exact .after rfl k)
    | (rename_i e _ _ which; have k := commit_points e; rw [which] at k; cases ok; exact .after rfl k)
    | (rename_i e _ _ _; have k := commit_points e; cases ok; exact .after rfl k)
    | (rename_i e _ _; have k := commit_points e; cases ok; exact .after rfl k)

private theorem grant_points {s t : State σ μ ε ρ lim} {out : Windows.Output μ ε}
    (ok : s.grant = .ok (t,out)) : Points s (shapes out.pointers) t := by
  obtain ⟨_,_,_,_,_,_,_,⟨_,_,_,_,_,rfl,rfl⟩ | ⟨_,_,_,rfl,rfl⟩ | ⟨_,_,_,_,_,done⟩⟩ := (State.grant_ok ok).outline
  · exact .same rfl
  · exact .same rfl
  · rename_i failed _ _
    simp only [State.settle,bind,Except.bind,pure,Except.pure] at done
    split at done <;> try contradiction
    rename_i e
    have k := commit_points e
    cases done
    cases failed <;> exact .after rfl k

/-- The connection closes only after every cursor was given back. -/
theorem State.finish_held {s t : State σ μ ε ρ lim} (ok : s.finish = .ok t) :
    s.pointer.held = [] ∧ t.pointer = s.pointer := by
  simp only [State.finish,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; exact ⟨by simp_all,rfl⟩)

private theorem turn_points {s t : State σ μ ε ρ lim} {out : Output μ ε}
    (ok : s.turn = .ok (t,out)) : Points s (reported out.outputs.toList) t := by
  simp only [State.turn,completeBatch,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i v e
  simp only [Std.Legacy.Range.forIn_eq_forIn_range'] at e
  have k := loop_keeps (fun b : State σ μ ε ρ lim × _ => Points s (reported b.2.2.1.toList) b.1) _ (by
    intro x b r h ok
    simp only [iteration,bind,Except.bind,pure,Except.pure] at ok
    split at ok
    all_goals
      repeat' split at ok
      all_goals first
        | contradiction
        | (cases ok; exact h)
        | (cases ok; exact h.then (.same rfl))
        | (rename_i e; have k := h.then (.same (filter_pointer e)); cases ok; exact k)
        | (rename_i e; have k := h.then (.same (dropDrive_pointer e)); cases ok; exact k)
        | (rename_i e; have k := h.then (stage_points e); cases ok; exact k)
        | (rename_i e; have k := h.then (.same (State.finish_held e).2); cases ok; exact k)
        | (rename_i e; have k := run_points e; cases ok; exact h.push k)
        | (rename_i e; have k := clipboard_points e; cases ok; exact h.push k)
        | (rename_i e; have k := grant_points e; cases ok; exact h.push k)
        | (rename_i e; have k := commit_points e; cases ok; exact h.push k)
        | (rename_i e; have k := h.then (read_points e); cases ok; exact k)
        | (rename_i e _; have k := h.then (read_points e); cases ok; exact k)
        | (rename_i e _ _ _ _; obtain ⟨xs,run,_,none,_⟩ := Pointer.State.poll_run e; cases ok
           exact h.then (.still run none))
        | (rename_i e _ _ _; obtain ⟨xs,run,_,none,_⟩ := Pointer.State.poll_run e; cases ok
           exact h.then (.still run none))) _ _ _ (.same rfl) e
  have quiet : Points v.1 [] {v.1 with pointer := v.1.pointer.quiet} :=
    .still (.one .quiet trivial) rfl
  split at ok <;> cases ok <;> refine k.then (.trans (a := []) quiet (.same (relink_pointer _)))

/-- One turn changes the cursors only by such a history, with the shapes that its outputs report. -/
theorem step_points {s t : State σ μ ε ρ lim} {i : Input μ ρ} {out : Output μ ε}
    (ok : step s i = .ok (t,out)) : Points s (reported out.outputs.toList) t := by
  simp only [step,bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (rename_i e; exact .after (accept_pointer e) (turn_points ok))

/-- Turns of one connection, with everything that the application put out. -/
inductive Turns : State σ μ ε ρ lim → List (Windows.Output μ ε) → State σ μ ε ρ lim → Prop where
  | refl (s : State σ μ ε ρ lim) : Turns s [] s
  | step {s t u : State σ μ ε ρ lim} {outs : List (Windows.Output μ ε)} {i : Input μ ρ}
      {out : Output μ ε} (before : Turns s outs t) (ok : step t i = .ok (u,out)) :
      Turns s (outs ++ out.outputs.toList) u

/-- The same for any number of turns. -/
theorem Turns.points {s t : State σ μ ε ρ lim} {outs : List (Windows.Output μ ε)}
    (h : Turns s outs t) : Points s (reported outs) t := by
  induction h with
  | refl => exact .same rfl
  | step _ ok ih => simpa [reported] using ih.trans (step_points ok)

/-! ## Application authority through one transport iteration -/

namespace Authority
open Windows.Restricted

variable {cfg : Profile}

/-- Check the decision, including an automatic paste, never its placeholder command. -/
def Permitted (cfg : Profile) (r : Commands.Receipt μ ε) : Prop :=
  ∀ c, Capability.receipt r = some c → c ∈ cfg.policy.grants

/-- Invariant of the pending serialized transfer, including during discovery and shutdown. -/
def Slot (cfg : Profile) (s : State σ μ ε ρ lim) : Prop :=
  ∀ m, s.runtime = some m → ∀ x ∈ m.clipboard, Permitted cfg x.2

/-- The only non-infrastructure channels are decisions and task cancellation. -/
def Report (cfg : Profile) (a : Windows.Output μ ε) : Prop :=
  (∀ x ∈ a.records.toList, Permitted cfg x.2) ∧
    (a.cancelTasks.isEmpty = false → Capability.task ∈ cfg.policy.grants)

/-- The application adapter contract before any X11 commit. -/
def Ready (cfg : Profile) (m : Windows.Machine σ μ ε ρ lim) (a : Windows.Output μ ε) : Prop :=
  (∀ x ∈ m.clipboard, Permitted cfg x.2) ∧ Report cfg a

/-- Obligations for the three functions in the host bindings. -/
def Entries (cfg : Profile) (s : State σ μ ε ρ lim) : Prop :=
  (∀ settings m out, s.bindings.2.2.1 settings = .ok (m,out) → Ready cfg m out) ∧
  (∀ m, (∀ x ∈ m.clipboard, Permitted cfg x.2) →
    Ready cfg (s.bindings.2.2.2 m).1 (s.bindings.2.2.2 m).2) ∧
  (∀ m input t out, (∀ x ∈ m.clipboard, Permitted cfg x.2) →
    s.bindings.1 m input = .ok (t,out) → Ready cfg t out)

private theorem empty : Report (μ := μ) (ε := ε) cfg {} :=
  ⟨by simp,by simp⟩

private theorem stopped (s : State σ μ ε ρ lim) (lost : Bool) : Slot cfg (s.stop lost) := by
  intro m hm
  simp only [State.stop,Option.map_eq_some_iff] at hm
  obtain ⟨_,_,rfl⟩ := hm
  simp

private theorem enqueued {s t : State σ μ ε ρ lim} {xs : List (Queued μ ρ)}
    (h : Slot cfg s) (ok : s.enqueue xs = .ok t) : Slot cfg t := by
  simp only [State.enqueue,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; exact h)

private theorem refreshed {s old t : State σ μ ε ρ lim} (h : Slot cfg s)
    (ok : s.refresh old = .ok t) : Slot cfg t := by
  unfold State.refresh at ok
  dsimp only at ok
  split at ok
  · cases ok; exact h
  · exact enqueued h ok

/-- Admission can clear the slot on disconnect. It cannot install a request. -/
theorem admitted {s t : State σ μ ε ρ lim} {i : Input μ ρ}
    (h : Slot cfg s) (ok : Admitted s i t) : Slot cfg t := by
  unfold Admitted State.accept at ok
  cases i <;> simp only [State.offer,bind,Except.bind,pure,Except.pure] at ok <;>
    repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; exact h)
    | (cases ok; exact stopped _ _)
    | (refine enqueued ?_ ok; exact h)
    | (refine refreshed ?_ ok; exact h)

private theorem relink (s : State σ μ ε ρ lim) : s.relink.runtime = s.runtime := by
  unfold State.relink
  dsimp only
  repeat' split
  all_goals rfl

private theorem heard (s : State σ μ ε ρ lim) (n : Option Vsync.Notice) :
    (s.hear n).runtime = s.runtime := by
  cases n
  · rfl
  · exact relink s

private theorem need {s t : State σ μ ε ρ lim} {n : Nat} (h : Slot cfg s)
    (ok : s.need n = .ok t) : Slot cfg t := by
  simp only [State.need,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; exact h)

private theorem read {s t : State σ μ ε ρ lim} (h : Slot cfg s) (ok : s.read = .ok t) : Slot cfg t := by
  simp only [State.read,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · split at ok <;> try contradiction
    split at ok <;> try contradiction
    · exact need h ok
    · rename_i wire msg events rest answer _
      have kept : Slot cfg (State.hear {s.tail wire rest with
          driveDrops := wire.xdndOwner?.isSome,pointer := s.pointer.hear msg} answer) := by
        unfold Slot
        rw [heard]
        exact h
      revert ok kept
      generalize State.hear _ answer = u
      intro ok kept
      repeat' split at ok
      all_goals first
        | contradiction
        | (cases ok; exact stopped _ _)
        | exact enqueued kept ok
        | (rename_i e _; cases ok; exact enqueued kept e)
        | (rename_i e _ _; exact enqueued (enqueued kept e) ok)
        | (rename_i e _ _; exact refreshed (enqueued kept e) ok)
  · repeat' split at ok
    all_goals first | contradiction | exact need h ok | (cases ok; exact h)

private theorem stage {s t : State σ μ ε ρ lim} {wire : MultiSession.State lim}
    (h : Slot cfg s) (ok : s.stage wire = .ok t) : Slot cfg t := by
  simp only [State.stage,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; exact h)

private theorem filter {s t : State σ μ ε ρ lim} (h : Slot cfg s)
    (ok : s.filter = .ok t) : Slot cfg t := by
  simp only [State.filter,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; exact h)

private theorem finish {s t : State σ μ ε ρ lim} (h : Slot cfg s)
    (ok : s.finish = .ok t) : Slot cfg t := by
  simp only [State.finish,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; exact h)

private theorem drop {s t : State σ μ ε ρ lim} (h : Slot cfg s)
    (ok : s.dropDrive = .ok t) : Slot cfg t := by
  simp only [State.dropDrive,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i rt rtEq
  have allowed := h rt rtEq
  repeat' split at ok
  all_goals try first | contradiction | (cases ok; exact h)
  rename_i got
  simp only [Windows.Machine.fileDrop,bind,Option.bind_eq_some_iff,pure] at got
  obtain ⟨_,_,_,_,eq⟩ := got
  cases eq
  cases ok
  intro m hm
  cases hm
  exact allowed

private theorem commit {s t : State σ μ ε ρ lim} {rt : Windows.Machine σ μ ε ρ lim}
    {out : Windows.Output μ ε} (h : Ready cfg rt out) (ok : s.commit rt out = .ok t) :
    Slot cfg t ∧ Report cfg out := by
  refine ⟨?_,h.2⟩
  replace ok := (commit_split ok).2
  simp only [State.install,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · cases ok
    intro m hm
    cases hm
    simp
  split at ok
  · cases ok
    intro m hm
    cases hm
    exact h.1
  split at ok <;> try contradiction
  rename_i armed
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  cases ok
  intro m hm
  have same : some rt = some m := (arm_runtime armed).1.symm.trans hm
  cases same
  exact h.1

private theorem deliver {s t : State σ μ ε ρ lim} {rt : Windows.Machine σ μ ε ρ lim}
    {e : Windows.Input μ ρ} {out : Windows.Output μ ε} (entry : Entries cfg s)
    (slot : ∀ x ∈ rt.clipboard, Permitted cfg x.2) (ok : s.deliver rt e = .ok (t,out)) :
    Slot cfg t ∧ Report cfg out := by
  simp only [State.deliver,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i call
  split at ok <;> try contradiction
  rename_i committed
  cases ok
  exact commit (entry.2.2 rt e _ _ slot call) committed

private theorem timed (s : State σ μ ε ρ lim) (rt : Windows.Machine σ μ ε ρ lim) (time : Instant) :
    (s.timed rt time).2.clipboard = rt.clipboard := by
  unfold State.timed
  dsimp only
  split <;> rfl

private theorem observe (s : State σ μ ε ρ lim) (rt : Windows.Machine σ μ ε ρ lim)
    (e : Windows.Input μ ρ) : (s.observe rt e).2.clipboard = rt.clipboard := by
  cases e <;> first | rfl | exact timed _ _ _

private theorem ordinary {s t : State σ μ ε ρ lim} {rt : Windows.Machine σ μ ε ρ lim}
    {out : Windows.Output μ ε} (entry : Entries cfg s) (h : Slot cfg s)
    (slot : ∀ x ∈ rt.clipboard, Permitted cfg x.2) (ok : s.ordinary rt = .ok (t,out)) :
    Slot cfg t ∧ Report cfg out := by
  simp only [State.ordinary,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i x _
  split at ok
  · cases ok; exact ⟨h,empty⟩
  · refine deliver ?_ ?_ ok
    · unfold Entries
      rw [observe_bindings]
      exact entry
    · rw [observe,State.started,(Windows.Machine.restrain_rest ..).1]
      unfold Taken.start
      repeat' split
      all_goals exact slot

private theorem run {s t : State σ μ ε ρ lim} {out : Windows.Output μ ε} (entry : Entries cfg s)
    (h : Slot cfg s) (ok : s.run = .ok (t,out)) : Slot cfg t ∧ Report cfg out := by
  unfold State.run at ok
  split at ok <;> try contradiction
  rename_i rt runtime
  have slot := h rt runtime
  by_cases busy : rt.busy
  · simp only [busy,↓reduceIte,bind,Except.bind,pure,Except.pure] at ok
    split at ok <;> try contradiction
    rename_i committed
    cases ok
    exact commit (entry.2.1 rt slot) committed
  simp only [busy,Bool.false_eq_true,↓reduceIte] at ok
  by_cases tick : s.tick
  · simp only [tick,↓reduceIte] at ok
    refine deliver ?_ ?_ ok
    · have same : Entries cfg (s.timed rt (s.now-s.epoch)).1 := by
        unfold Entries
        rw [timed_bindings]
        exact entry
      exact same
    · rw [timed]; exact slot
  simp only [tick,Bool.false_eq_true,↓reduceIte,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; exact ⟨h,empty⟩)
    | exact ordinary entry h slot ok
    | (refine deliver ?_ slot ok; exact entry)

private theorem freed {rt t : Windows.Machine σ μ ε ρ lim} {o : Owner} {r : Commands.Receipt μ ε}
    {result : Result (SelectionWire.Value lim)} {err : Option Error}
    (ok : finishSelection rt o r result = .ok (t,err)) : t.clipboard = none := by
  simp only [finishSelection,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> split at ok <;> try contradiction
  · rename_i e
    cases ok
    exact (Windows.completePaste_ok e).2.2.2.2.1
  · rename_i e
    cases ok
    exact (Windows.completeClipboard_ok e).2.2.2

private theorem continuation {s : State σ μ ε ρ lim} (entry : Entries cfg s)
    {rt : Windows.Machine σ μ ε ρ lim} {o : Owner} {r : Commands.Receipt μ ε}
    {result : Result (SelectionWire.Value lim)} {endResult : Windows.Machine σ μ ε ρ lim × Option Error}
    (ok : finishSelection rt o r result = .ok endResult) :
    let b := s.resume endResult.1
    Ready cfg b.1 (match endResult.2 with
      | none => b.2
      | some e => {b.2 with records := #[(o,⟨r.command,.denied e⟩)] ++ b.2.records}) := by
  have h : Ready cfg (s.resume endResult.1).1 (s.resume endResult.1).2 :=
    entry.2.1 _ (by rw [freed ok]; simp)
  dsimp only
  split
  · exact h
  · refine ⟨h.1,fun x hx => ?_,h.2.2⟩
    simp at hx
    rcases hx with rfl | hx
    · intro c hc; contradiction
    · exact h.2.1 _ (by simpa using hx)

private theorem clipboard {s t : State σ μ ε ρ lim} {out : Windows.Output μ ε}
    (entry : Entries cfg s) (h : Slot cfg s) (ok : s.clipboard = .ok (t,out)) :
    Slot cfg t ∧ Report cfg out := by
  simp only [State.clipboard,bind,Except.bind,pure,Except.pure] at ok
  repeat' first
    | contradiction
    | (cases ok; exact ⟨h,empty⟩)
    | (rename_i done _ _ c; have k := commit (continuation entry done) c; cases ok; exact k)
    | split at ok

private theorem grant {s t : State σ μ ε ρ lim} {out : Windows.Output μ ε}
    (entry : Entries cfg s) (h : Slot cfg s) (ok : s.grant = .ok (t,out)) :
    Slot cfg t ∧ Report cfg out := by
  obtain ⟨_,rt,o,_,_,runtime,_,⟨_,_,_,same,_,rfl,rfl⟩ | ⟨_,same,_,rfl,rfl⟩ | ⟨_,m,failed,_,free,done⟩⟩ :=
    (State.grant_ok ok).outline
  · exact ⟨fun _ eq => by cases eq; rw [same]; exact h rt runtime,empty⟩
  · exact ⟨fun _ eq => by cases eq; rw [same]; exact h rt runtime,empty⟩
  · simp only [State.settle,bind,Except.bind,pure,Except.pure] at done
    split at done <;> try contradiction
    rename_i c
    have ready : Ready cfg (s.resume m).1 (s.resume m).2 := entry.2.1 _ (by rw [free]; simp)
    cases failed with
    | none => have k := commit ready c; cases done; exact k
    | some e =>
      have more : Ready cfg (s.resume m).1 {(s.resume m).2 with
          records := #[(o,Windows.Restricted.denial e)] ++ (s.resume m).2.records} := by
        refine ⟨ready.1,fun x hx => ?_,ready.2.2⟩
        simp at hx
        rcases hx with rfl | hx
        · intro c hc; contradiction
        · exact ready.2.1 _ (by simpa using hx)
      have k := commit more c
      cases done
      exact k

private theorem selection (s : State σ μ ε ρ lim) {out : Windows.Output μ ε}
    (h : Report cfg out) : Report cfg (s.selectionOutput out) := by
  refine ⟨fun x hx => ?_,h.2⟩
  simp only [State.selectionOutput] at hx
  split at hx
  · exact h.1 _ hx
  rw [Array.toList_map] at hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  split
  · intro c hc; contradiction
  · exact h.1 _ hy

/-- Slot and every accumulated report, including earlier iterations. -/
def BatchAllowed (cfg : Profile) (b : Batch σ μ ε ρ lim) : Prop :=
  Slot cfg b.1 ∧ ∀ a ∈ b.2.2.1, Report cfg a

private theorem push {a : Array (Windows.Output μ ε)} {out : Windows.Output μ ε}
    (old : ∀ r ∈ a, Report cfg r) (h : Report cfg out) :
    ∀ r ∈ a.push (external out), Report cfg r := by
  intro r hr
  rcases Array.mem_push.mp hr with hr | rfl
  · exact old _ hr
  · exact h

/-- One real transport iteration. This also applies to each successful
iteration before an error later in the same turn. -/
theorem iteration_allowed {b : Batch σ μ ε ρ lim} {r : ForInStep (Batch σ μ ε ρ lim)}
    (entry : Entries cfg b.1) (h : BatchAllowed cfg b)
    (ok : iteration b = .ok r) : BatchAllowed cfg r.value := by
  simp only [iteration,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  all_goals
    repeat' split at ok
    all_goals first
      | contradiction
      | (cases ok; exact ⟨h.1,h.2⟩)
      | (rename_i e; have k := filter h.1 e; cases ok; exact ⟨k,h.2⟩)
      | (rename_i e; have k := drop h.1 e; cases ok; exact ⟨k,h.2⟩)
      | (rename_i e; have k := finish h.1 e; cases ok; exact ⟨k,h.2⟩)
      | (rename_i e; have k := stage h.1 e; cases ok; exact ⟨k,h.2⟩)
      | (rename_i e; have k := run entry h.1 e; cases ok; exact ⟨k.1,push h.2 k.2⟩)
      | (rename_i e; have k := clipboard entry h.1 e; cases ok; exact ⟨k.1,push h.2 (selection _ k.2)⟩)
      | (rename_i e; have k := grant entry h.1 e; cases ok; exact ⟨k.1,push h.2 (selection _ k.2)⟩)
      | (rename_i call _ _ c; have k := commit (entry.1 _ _ _ call) c
         cases ok; exact ⟨k.1,push h.2 k.2⟩)
      | (rename_i e; have k := read h.1 e; cases ok; exact ⟨k,h.2⟩)
      | (rename_i e _; have k := read h.1 e; cases ok; exact ⟨k,h.2⟩)

/-- Batch finalization cannot lose an output or replace a pending request. -/
theorem complete_allowed {b : Batch σ μ ε ρ lim} {t : State σ μ ε ρ lim} {out : Output μ ε}
    (h : BatchAllowed cfg b) (ok : completeBatch b = .ok (t,out)) :
    Slot cfg t ∧ ∀ a ∈ out.outputs, Report cfg a := by
  simp only [completeBatch,pure,Except.pure] at ok
  repeat' split at ok
  all_goals
    cases ok
    refine ⟨?_,h.2⟩
    unfold Slot
    rw [relink]
    exact h.1


/-- Endpoint preservation for the production loop, independently of the
number of protocol and application actions in this quantum. -/
theorem step_allowed {s t : State σ μ ε ρ lim} {i : Input μ ρ} {out : Output μ ε}
    (entry : Entries cfg s) (h : Slot cfg s) (ok : step s i = .ok (t,out)) :
    Slot cfg t ∧ ∀ a ∈ out.outputs, Report cfg a := by
  obtain ⟨a,got,last,loop,done⟩ := step_body ok
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at loop
  have keep (_ : Nat) (b : Batch σ μ ε ρ lim) (r : ForInStep (Batch σ μ ε ρ lim))
      (inv : Entries cfg b.1 ∧ BatchAllowed cfg b) (call : iteration b = .ok r) :
      Entries cfg r.value.1 ∧ BatchAllowed cfg r.value := by
    refine ⟨?_,iteration_allowed inv.1 inv.2 call⟩
    unfold Entries
    rw [iteration_bindings call]
    exact inv.1
  have start : Entries cfg a := by
    unfold Entries
    rw [admitted_bindings got]
    exact entry
  have k := loop_keeps (fun b : Batch σ μ ε ρ lim => Entries cfg b.1 ∧ BatchAllowed cfg b)
    (fun _ => iteration) keep _ _ _ ⟨start,admitted h got,by simp⟩ loop
  exact complete_allowed k.2 done

end Authority

/-- An accepted submission immediately installs the returned wire. No receipt
is emitted and the runtime retains the command for completion. -/
theorem clipboard_of_submit {s t : State σ μ ε ρ lim} {out : Windows.Output μ ε}
    {wire w : MultiSession.State lim} {rt : Windows.Machine σ μ ε ρ lim}
    {o : Owner} {r : Commands.Receipt μ ε} (ok : s.clipboard = .ok (t,out))
    (session : s.session = some wire) (runtime : s.runtime = some rt)
    (slot : rt.clipboard = some (o,r)) (idle : s.awaiting = false)
    (sub : s.submit wire rt o r = .ok w) :
    t.awaiting = true ∧ t.session = some w ∧ t.runtime = some rt ∧ out = {} := by
  unfold State.awaiting at idle
  simp only [State.clipboard,session,runtime,slot,pure,Except.pure,
    idle,Bool.false_eq_true,↓reduceIte,sub] at ok
  cases ok
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- The same owner and tag reach the activation check on both entry paths. -/
theorem submit_begin {s : State σ μ ε ρ lim} {wire w : MultiSession.State lim}
    {rt : Windows.Machine σ μ ε ρ lim} {o : Owner} {r : Commands.Receipt μ ε}
    (sub : s.submit wire rt o r = .ok w) :
    beginSelection wire rt o r s.selectionTag (s.now-s.epoch) = .ok w := by
  cases fixed : s.profile? with
  | some cfg => exact (submit_checked fixed sub).2
  | none =>
    simp only [State.submit,fixed] at sub
    exact sub

/-! ## Application callbacks for initialized window histories -/

/-- All three installed functions for one program, mode and optional
profile. X11 serializes the clipboard from the very first budget. This
predicate can be used before the window machine exists. -/
def Callbacks (profile : Option Windows.Restricted.Profile) (p : Program σ μ ε ρ)
    (mode : Runtime.Mode μ) (s : State σ μ ε ρ lim) : Prop :=
  s.bindings = ((fun m i => Windows.History.advance profile p m i mode),profile,
    (fun settings => Windows.History.launch profile p settings mode true),
    (fun m => Windows.History.proceed profile p m mode))

namespace Callbacks

variable {profile : Option Windows.Restricted.Profile} {p : Program σ μ ε ρ}
  {mode : Runtime.Mode μ} {s t : State σ μ ε ρ lim}

/-- Transport updates may change other fields of the connection. -/
theorem congr (h : Callbacks profile p mode s) (same : t.bindings = s.bindings) :
    Callbacks profile p mode t := same.trans h

/-- The wire check sees the very same profile as the application. -/
theorem fixed (h : Callbacks profile p mode s) : s.profile? = profile :=
  congrArg (fun b => b.2.1) h

/-- Delayed launch uses the supplied negotiated settings. -/
theorem launch (h : Callbacks profile p mode s) (settings : Runtime.Config μ lim) :
    s.bindings.2.2.1 settings = Windows.History.launch profile p settings mode true := by
  rw [h]

/-- The installed advance callback on every input, including a rejected one. -/
theorem advance (h : Callbacks profile p mode s) (m : Windows.Machine σ μ ε ρ lim)
    (i : Windows.Input μ ρ) : s.give m i = Windows.History.advance profile p m i mode :=
  congrArg (fun b => b.1 m i) h

/-- Both a busy machine and a finished transfer use this continuation. -/
theorem proceed (h : Callbacks profile p mode s) (m : Windows.Machine σ μ ε ρ lim) :
    s.proceed m = Windows.History.proceed profile p m mode :=
  congrArg (fun b => b.2.2.2 m) h

end Callbacks
/-! ## Automatic file-drop handoffs -/

namespace DropGuard

variable {s t : State σ μ ε ρ lim} {wire next : MultiSession.State lim}
  {cfg : Windows.Restricted.Profile}

/-- Metadata for this exact frame is next in the live scheduler. -/
def Registering (s : State σ μ ε ρ lim) (f : Windows.Frame) : Prop :=
  s.work = .stage ∧ ∃ rest, s.actions = .metadata f :: rest

/-- Includes repair after a presentation change. -/
def Driving (s : State σ μ ε ρ lim) : Prop := s.work = .dropDrive

/-- Every conversion and advertisement from the deferred XDND poll goes
through this branch. Incoming display reads use a different branch. -/
def Writing (s : State σ μ ε ρ lim) : Prop := s.work = .dropWrite

/-- Exact result of registration when the application lacks permission.
After the ordinary title and scale update, either the target is already
disabled or the only extra operation is disabling it. -/
def NoRegistration (s t : State σ μ ε ρ lim) (f : Windows.Frame) : Prop :=
  ∃ wire live updated slot next, s.session = some wire ∧
    s.runtime.bind (fun rt => rt.state.windows[f.owner]?) = some live ∧
    (wire.installScale f.owner live.cfg.context.scale).update f.owner f.title f.options = .ok updated ∧
    updated.lookup f.owner = some slot ∧ t.session = some next ∧
    (if updated.drops.enabled slot.window then updated.setXdnd f.owner false = .ok next
      else next = updated) ∧
    (updated.drops.passive = true → next.drops.passive = true)

/-- Only idle and withdrawal remain possible. In particular no retry
message can be enqueued and the entire application machine is unchanged. -/
def NoDrive (s t : State σ μ ε ρ lim) : Prop :=
  t.runtime = s.runtime ∧ t.repairDrops = false ∧ t.driveDrops = false ∧
    ∃ wire, s.session = some wire ∧
      ((wire.xdndOwner? = none ∧ t.session = some wire) ∨
        ∃ owner next, wire.xdndOwner? = some owner ∧ wire.setXdnd owner false = .ok next ∧
          t.session = some next ∧ (wire.drops.passive = true → next.drops.passive = true))

/-- A negative response or cleanup is still allowed. The exact packet
either fits and is appended once, or is left uncommitted for retry. -/
def Maintenance (b : Batch σ μ ε ρ lim) (r : ForInStep (Batch σ μ ε ρ lim)) : Prop :=
  ∃ wire, b.1.session = some wire ∧ ∃ w, wire.pollXdnd = .ok (some w) ∧
    XdndWire.MaintenanceWrite wire.client w.state.client w.sent ∧
    if b.2.1.size + w.sent.bytes.size > lim.displayReply then r = .done b else
      r.value.1.session = some w.state ∧ r.value.2.1 = b.2.1 ++ w.sent.bytes

/-- Denied application work, checked separately at all three handoff sites. -/
def Blocked (b : Batch σ μ ε ρ lim) (r : ForInStep (Batch σ μ ε ρ lim)) : Prop :=
  (∀ f, Registering b.1 f → NoRegistration b.1 r.value.1 f) ∧
  (Driving b.1 → NoDrive b.1 r.value.1) ∧
  (Writing b.1 → Maintenance b r)

private theorem disabled (fixed : s.profile? = some cfg)
    (missing : Capability.dragDrop ∉ cfg.policy.grants) : s.acceptsDrops = false := by
  simp [State.acceptsDrops,fixed,Capability.Policy.check,missing]
  rfl

private theorem withdrawn {o : Owner} (ok : wire.setXdnd o false = .ok next)
    (off : wire.drops.passive = true) : next.drops.passive = true := by
  simp only [MultiSession.State.setXdnd,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i result done
  cases ok
  exact XdndWire.State.passive_disable off done

private theorem stage {f : Windows.Frame} (kind : Registering s f)
    (session : s.session = some wire) (off : s.acceptsDrops = false) (ok : s.stage wire = .ok t) :
    NoRegistration s t f := by
  obtain ⟨_,rest,head⟩ := kind
  simp only [State.stage,head,bind,Except.bind,pure,Except.pure,off,Bool.false_and] at ok
  split at ok <;> try contradiction
  rename_i live present
  split at ok <;> try contradiction
  rename_i updated changed
  split at ok <;> try contradiction
  rename_i slot found
  cases en : updated.drops.enabled slot.window with
  | false =>
    simp only [en,beq_self_eq_true,↓reduceIte] at ok
    cases ok
    exact ⟨wire,live,updated,slot,updated,session,present,changed,found,rfl,by simp [en],id⟩
  | true =>
    simp only [en,show (true == false) = false from rfl,Bool.false_eq_true,↓reduceIte] at ok
    split at ok <;> try contradiction
    rename_i next set
    cases ok
    exact ⟨wire,live,updated,slot,next,session,present,changed,found,rfl,by simpa [en] using set,
      withdrawn set⟩

private theorem drive (off : s.acceptsDrops = false) (ok : s.dropDrive = .ok t) :
    NoDrive s t := by
  simp only [State.dropDrive,off,Bool.false_eq_true,↓reduceIte,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i wire session
  split at ok <;> try contradiction
  split at ok
  · rename_i owner found
    split at ok <;> try contradiction
    rename_i next set
    cases ok
    exact ⟨rfl,rfl,rfl,wire,session,.inr ⟨owner,next,found,set,rfl,withdrawn set⟩⟩
  · rename_i none
    cases ok
    exact ⟨rfl,rfl,rfl,wire,session,.inl ⟨by cases e : wire.xdndOwner? with
      | none => rfl
      | some o => exact (none o e).elim,session⟩⟩

private theorem poll {w : MultiSession.XdndWrite wire} (safe : wire.drops.maintenance wire.client)
    (ok : wire.pollXdnd = .ok (some w)) : XdndWire.MaintenanceWrite wire.client w.state.client w.sent := by
  simp only [MultiSession.State.pollXdnd,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | (solve | cases ok) |
    (rename_i call; have sent := XdndWire.State.maintenance_poll _ safe call; cases ok; exact sent)

/-- Fix the host profile at entry. Even with a stale transfer in the input
state, any successful iteration under a denied profile is limited to
withdrawal and protocol maintenance at the file-drop sites. -/
theorem iteration_blocked {b : Batch σ μ ε ρ lim} {r : ForInStep (Batch σ μ ε ρ lim)}
    (fixed : b.1.profile? = some cfg) (missing : Capability.dragDrop ∉ cfg.policy.grants)
    (ok : iteration b = .ok r) : Blocked b r := by
  have off := disabled fixed missing
  refine ⟨?_,?_,?_⟩
  · intro f kind
    simp only [iteration,kind.1,bind,Except.bind,pure,Except.pure] at ok
    split at ok <;> try contradiction
    rename_i wire found
    split at ok <;> try contradiction
    rename_i call
    cases ok
    exact stage kind found off call
  · intro kind
    unfold Driving at kind
    simp only [iteration,kind,bind,Except.bind,pure,Except.pure] at ok
    split at ok <;> try contradiction
    rename_i call
    cases ok
    exact drive off call
  · intro kind
    unfold Writing at kind
    simp only [iteration,kind,off,Bool.not_false,Bool.true_and,bind,Except.bind,
      pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
    split at ok <;> try contradiction
    rename_i wire found
    split at ok <;> try contradiction
    rename_i guardOK
    have safe : wire.drops.maintenance wire.client = true := by simpa using guardOK
    split at ok <;> try contradiction
    rename_i w sent
    cases w with
    | none => contradiction
    | some w =>
      dsimp only at ok
      refine ⟨wire,found,w,sent,poll safe sent,?_⟩
      split at ok <;> try contradiction
      split at ok
      · rename_i full
        cases ok
        rw [ite_eq_left full]
      · rename_i fits
        cases ok
        rw [ite_eq_right fits]
        exact ⟨rfl,rfl⟩

/-- A conflicting deferred request fails explicitly before the poll. It
cannot spin by reporting another successful turn with the same request. -/
theorem refused {b : Batch σ μ ε ρ lim} (fixed : b.1.profile? = some cfg)
    (missing : Capability.dragDrop ∉ cfg.policy.grants) (kind : Writing b.1)
    (present : b.1.session = some wire) (conflict : wire.drops.maintenance wire.client = false) :
    iteration b = .error (Windows.Restricted.reason .dragDrop) := by
  unfold Writing at kind
  simp only [iteration,kind,present,disabled fixed missing,conflict,Bool.not_false,
    Bool.true_and,↓reduceIte,bind,Except.bind,throw,throwThe,MonadExceptOf.throw]

end DropGuard

/-! ## Installation and shutdown of the window machine -/

namespace Installation

variable {s t : State σ μ ε ρ lim} {rt : Windows.Machine σ μ ε ρ lim}
  {out : Windows.Output μ ε}

/-- The only application change during exit or disconnect. In particular
the stored windows, reservation counter and waiting commands survive. -/
def retained (clear : Bool) (m : Windows.Machine σ μ ε ρ lim) : Windows.Machine σ μ ε ρ lim :=
  if clear then {m with clipboard := none} else m

/-- Successful installation after a budget. The runtime argument is the
result of the budget, which need not equal the previous machine. -/
def Committed (s : State σ μ ε ρ lim) (rt : Windows.Machine σ μ ε ρ lim)
    (out : Windows.Output μ ε) (t : State σ μ ε ρ lim) : Prop :=
  s.commit rt out = .ok t

/-- What the scheduler can observe after installing the budget. An exit
clears any submitted selection and drops the remaining input and frames.
It leaves wire cleanup to a later transition. -/
structure Installed (s : State σ μ ε ρ lim) (rt : Windows.Machine σ μ ε ρ lim)
    (out : Windows.Output μ ε) (t : State σ μ ε ρ lim) : Prop where
  runtime : t.runtime = some (retained out.exit.isSome rt)
  status : t.exitCode = out.exit
  stopped : t.stopped = s.stopped
  submitted : t.awaiting = if out.exit.isSome then false else s.awaiting
  exit : out.exit.isSome = true → t.closing = true ∧ t.waiting = [] ∧ t.actions = [] ∧
    t.session = s.session ∧ t.inputRetired = true

private theorem arm_status (ok : s.arm rt = .ok t) :
    t.exitCode = s.exitCode ∧ t.stopped = s.stopped := by
  have h : s.relink.exitCode = s.exitCode ∧ s.relink.stopped = s.stopped := by
    unfold State.relink
    dsimp only
    repeat' split
    all_goals exact ⟨rfl,rfl⟩
  simp only [State.arm,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; exact ⟨rfl,rfl⟩) | (cases ok; exact h)

/-- Covers installation while draining an already stopped connection, as
well as ordinary publication, frame clock rearming and immediate exit. -/
theorem commit (ok : Committed s rt out t) : Installed s rt out t := by
  replace ok := (commit_split ok).2
  simp only [State.install,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · rename_i exit
    cases ok
    refine ⟨?_,rfl,rfl,?_,fun _ => ⟨?_,rfl,rfl,rfl,?_⟩⟩
    · rw [retained,ite_eq_left exit]
    · rw [ite_eq_left exit]; rfl
    · simp [State.closing,exit]
    · simp [State.inputRetired,State.closing,exit]
  rename_i live
  split at ok
  · cases ok
    refine ⟨?_,rfl,rfl,?_,fun h => (live h).elim⟩
    · rw [retained,ite_eq_right live]
    · rw [ite_eq_right live]; rfl
  split at ok <;> try contradiction
  rename_i armed
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  have machine := arm_runtime armed
  have status := arm_status armed
  cases ok
  refine ⟨?_,status.1,status.2,?_,fun h => (live h).elim⟩
  · rw [retained,ite_eq_right live]; exact machine.1
  · rw [ite_eq_right live]; exact machine.2

/-- The last output cannot fail during installation, and after a lost connection only a limit of the program can
refuse a turn. An error in the publication path leaves no installed result for that call. -/
theorem commit_failure {e : Error} (failed : s.commit rt out = .error e) :
    out.exit = none ∧ (s.stopped = true → rt.allow out = .error e) ∧ ∀ t, ¬ Committed s rt out t := by
  refine ⟨?_,fun stop => ?_,fun t ok => ?_⟩
  · cases last : out.exit with
    | none => rfl
    | some _ =>
      rw [commit_ending (by rw [last]; rfl)] at failed
      simp only [State.install,last,Option.isSome_some,↓reduceIte,pure,Except.pure] at failed
      contradiction
  · simp only [State.commit,State.install,stop,↓reduceIte,bind,Except.bind,pure,Except.pure] at failed
    split at failed
    · split at failed
      · rename_i err; cases failed; exact err
      · split at failed <;> contradiction
    · split at failed <;> contradiction
  · unfold Committed at ok
    rw [failed] at ok
    contradiction

/-- Both explicit disconnect and the terminal branch of the wire reader
call the same stop operation. Before launch there is no machine to clear. -/
def Stopped (s : State σ μ ε ρ lim) (lost : Bool) (t : State σ μ ε ρ lim) : Prop :=
  t = s.stop lost

/-- A stop is distinct from graceful close. It actually closes the client,
disconnects the selection peer and retires the input method. -/
theorem stop {lost : Bool} (ok : Stopped s lost t) :
    t.runtime = s.runtime.map (retained true) ∧
    t.session = (s.session.map fun w =>
      {w with client := w.client.close,drops := {},selections := w.selections.disconnect}) ∧
    t.awaiting = false ∧ t.closing = true ∧ t.inputRetired = true ∧
    t.lost = (s.lost || lost) ∧ t.exitCode = (if s.runtime.isNone then some 1 else s.exitCode) := by
  unfold Stopped at ok
  subst t
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- After the outer grab check, the disconnect input always stops. -/
theorem disconnected (ok : Admitted s .disconnected t) : Stopped s true t :=
  (Except.ok.inj ok).symm

/-- A successful graceful close replaces only the wire state. The call
may queue releases for later and need not close the client immediately. -/
theorem finish (ok : s.finish = .ok t) :
    s.pointer.held.isEmpty = true ∧ t.runtime = s.runtime ∧
    ∃ wire next, s.session = some wire ∧ wire.close = .ok next ∧
      t = {s with session := some next} := by
  simp only [State.finish,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i empty
  split at ok <;> try contradiction
  rename_i wire found
  split at ok <;> try contradiction
  rename_i next closed
  cases ok
  exact ⟨by simpa using empty,rfl,wire,next,found,closed,rfl⟩

/-- The actual scheduler selected graceful shutdown. -/
def ShuttingDown (s : State σ μ ε ρ lim) : Prop := s.work = .shutdown

/-- The scheduler never asks for graceful termination while the host is
still running or while the last cursor is awaiting release. -/
theorem shutdown_ready (kind : ShuttingDown s) :
    s.exitCode.isSome = true ∧ s.stopped = false ∧ s.pointer.held.isEmpty = true ∧
    ∃ wire, s.session = some wire ∧ wire.critical = false ∧ wire.writable = false ∧
      wire.pending = 0 ∧ wire.ready = true := by
  have choice (p : Prop) [Decidable p] (a b : Work) :
      ((if p then a else b) = Work.shutdown) ↔
        (p ∧ a = .shutdown) ∨ (¬p ∧ b = .shutdown) := by
    by_cases h : p <;> simp [h]
  unfold ShuttingDown at kind
  cases hs : s.session with
  | none => simp [State.work,hs,Id.run,pure,choice] at kind
  | some wire =>
    cases hr : s.runtime
    case' none => simp [State.work,hs,hr,Id.run,pure,choice] at kind
    case' some =>
      cases ha : s.actions
      case' cons job rest => cases job
      all_goals simp [State.work,hs,hr,ha,Id.run,pure,choice] at kind
    all_goals
      obtain ⟨off,_,_,safe,idle,_,drained,code,free⟩ := kind
      exact ⟨code,off,by simp [free],wire,rfl,safe,idle,drained⟩

/-- An error returns no new runtime. Success replaces the wire through
finish and preserves all accumulated output, including earlier reports. -/
theorem multi_shutdown_history (b : Batch σ μ ε ρ lim) (kind : ShuttingDown b.1) :
    iteration b = match b.1.finish with
      | .error e => .error e
      | .ok next => .ok (.yield (next,b.2)) := by
  unfold ShuttingDown at kind
  simp only [iteration,kind,bind,Except.bind,pure,Except.pure]
  cases b.1.finish <;> rfl

end Installation

/-! ## Delayed application launch after display discovery -/

namespace Installation

variable {s t : State σ μ ε ρ lim} {b : Batch σ μ ε ρ lim}
  {r : ForInStep (Batch σ μ ε ρ lim)} {wire : MultiSession.State lim}

/-- Selected by the actual work scheduler, independently of the outcome. -/
def Launching (s : State σ μ ε ρ lim) : Prop := s.work = .launch

/-- Display discovery must have completed. Neither a stopped connection
nor one with an installed application can take the launch branch. -/
theorem launch_ready (kind : Launching s) :
    s.runtime = none ∧ s.stopped = false ∧ s.exitCode = none ∧
    ∃ wire, s.session = some wire ∧ wire.critical = false ∧ wire.writable = false ∧
      wire.pending = 0 ∧ wire.ready = true := by
  have choice (p : Prop) [Decidable p] (a b : Work) :
      ((if p then a else b) = Work.launch) ↔
        (p ∧ a = .launch) ∨ (¬p ∧ b = .launch) := by
    by_cases h : p <;> simp [h]
  unfold Launching at kind
  cases hs : s.session with
  | none => simp [State.work,hs,Id.run,pure,choice] at kind
  | some wire =>
    cases hr : s.runtime
    · simp [State.work,hs,hr,Id.run,pure,choice] at kind
      obtain ⟨off,_,_,safe,idle,_,drained,code,_⟩ := kind
      exact ⟨rfl,off,code,wire,rfl,safe,idle,drained⟩
    cases ha : s.actions
    case' cons job rest => cases job
    all_goals simp [State.work,hs,hr,ha,Id.run,pure,choice] at kind

/-- Negotiated raster, scale, font layout and host options supplied to
the application. Failure occurs before any application callback. -/
def negotiatedConfig (s : State σ μ ε ρ lim) (wire : MultiSession.State lim) :
    Result (Runtime.Config μ lim) := s.config wire

/-- The application starts with the options of the host that the driver gave. -/
theorem negotiated_host {s : State σ μ ε ρ lim} {wire : MultiSession.State lim} {settings : Runtime.Config μ lim}
    (ok : negotiatedConfig s wire = .ok settings) : settings.host = s.cfg.host := by
  simp only [negotiatedConfig,State.config,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  cases ok
  rfl

/-- The host's epoch and opening dimensions at the point of installation. -/
def prepared (s : State σ μ ε ρ lim) (wire : MultiSession.State lim)
    (cfg : Runtime.Config μ lim) : State σ μ ε ρ lim :=
  let logical := fun n : Nat => Len.ofRat ((n : Rat) / wire.openingScale.factor)
  let size : Size := ⟨logical cfg.target.w,logical cfg.target.h⟩
  {s with epoch := s.now,session := some {wire with config.size := size}}

/-- Exactly what a report contributes to the host-facing batch. Present
buffers and the inner plan and exit are consumed inside the backend. -/
def disclosed (out : Windows.Output μ ε) : Windows.Output μ ε := external out

theorem disclosed_eq (out : Windows.Output μ ε) :
    disclosed out = {out with frames := out.frames.map fun f => {f with present := #[]}
                              plan := ⟨false,none⟩,exit := none} := rfl

/-- The whole launch branch with each error propagated unchanged. -/
theorem launch_branch (kind : Launching b.1) (session : b.1.session = some wire) :
    iteration b = (do
      let settings ← negotiatedConfig b.1 wire
      let (m,out) ← b.1.bindings.2.2.1 settings
      let next ← (prepared b.1 wire settings).commit m out
      pure (.yield (next,b.2.1,b.2.2.1.push (disclosed out),b.2.2.2))) := by
  unfold Launching at kind
  simp only [iteration,kind,session]
  rfl

/-- The exact error boundary. An installation failure follows a successful
budget but returns neither an installed runtime nor a host report. -/
def LaunchFailure (s : State σ μ ε ρ lim) (wire : MultiSession.State lim)
    (launch : Runtime.Config μ lim → Result (Windows.Machine σ μ ε ρ lim × Windows.Output μ ε))
    (e : Error) : Prop :=
  negotiatedConfig s wire = .error e ∨ ∃ settings, negotiatedConfig s wire = .ok settings ∧
    (launch settings = .error e ∨ ∃ m report, launch settings = .ok (m,report) ∧
      (prepared s wire settings).commit m report = .error e ∧ report.exit = none ∧
      ∀ t, ¬ Committed (prepared s wire settings) m report t)

theorem launch_failed {e : Error} (kind : Launching b.1) (session : b.1.session = some wire)
    (failed : iteration b = .error e) : LaunchFailure b.1 wire b.1.bindings.2.2.1 e := by
  rw [launch_branch kind session] at failed
  simp only [bind,Except.bind,pure,Except.pure] at failed
  split at failed
  · rename_i eq; cases failed; exact .inl eq
  rename_i settings config
  refine .inr ⟨settings,config,?_⟩
  split at failed
  · rename_i eq; cases failed; exact .inl eq
  rename_i pair call
  obtain ⟨m,report⟩ := pair
  split at failed <;> try contradiction
  rename_i eq
  cases failed
  exact .inr ⟨m,report,call,eq,(commit_failure eq).1,(commit_failure eq).2.2⟩

/-- Successful branch before identifying the installed closure. -/
theorem launch_ok (kind : Launching b.1) (session : b.1.session = some wire)
    (ok : iteration b = .ok r) :
    ∃ settings m report next, negotiatedConfig b.1 wire = .ok settings ∧
      b.1.bindings.2.2.1 settings = .ok (m,report) ∧
      Committed (prepared b.1 wire settings) m report next ∧
      r = .yield (next,b.2.1,b.2.2.1.push (disclosed report),b.2.2.2) := by
  rw [launch_branch kind session] at ok
  simp only [bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i settings config
  split at ok <;> try contradiction
  rename_i pair call
  obtain ⟨m,report⟩ := pair
  split at ok <;> try contradiction
  rename_i next done
  cases ok
  exact ⟨settings,m,report,next,config,call,done,rfl⟩


/-- A transition that neither installs nor loses an application. -/
def SamePresence (s t : State σ μ ε ρ lim) : Prop := t.runtime = none ↔ s.runtime = none

private theorem enqueued {xs : List (Queued μ ρ)} (ok : s.enqueue xs = .ok t) :
    t.runtime = s.runtime := by
  simp only [State.enqueue,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; rfl)

private theorem refreshed {old : State σ μ ε ρ lim} (ok : s.refresh old = .ok t) :
    t.runtime = s.runtime := by
  unfold State.refresh at ok
  dsimp only at ok
  split at ok
  · cases ok; rfl
  · exact enqueued ok

private theorem stopped (s : State σ μ ε ρ lim) (lost : Bool) :
    SamePresence s (s.stop lost) := by simp [SamePresence,State.stop]

theorem admission_presence {i : Input μ ρ} (ok : Admitted s i t) : SamePresence s t := by
  unfold Admitted State.accept at ok
  cases i <;> simp only [State.offer,bind,Except.bind,pure,Except.pure] at ok <;>
    repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; exact Iff.rfl)
    | (cases ok; exact stopped _ _)
    | (unfold SamePresence; rw [enqueued ok])
    | (unfold SamePresence; rw [refreshed ok])

private theorem need {n : Nat} (ok : s.need n = .ok t) : SamePresence s t := by
  simp only [State.need,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; exact Iff.rfl)

private theorem read (ok : s.read = .ok t) : SamePresence s t := by
  simp only [State.read,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · split at ok <;> try contradiction
    split at ok <;> try contradiction
    · exact need ok
    · rename_i wire msg events rest answer _
      have kept : (State.hear {s.tail wire rest with
          driveDrops := wire.xdndOwner?.isSome,pointer := s.pointer.hear msg} answer).runtime =
          s.runtime := Authority.heard _ _
      revert ok kept
      generalize State.hear _ answer = u
      intro ok kept
      unfold SamePresence
      repeat' split at ok
      all_goals first
        | contradiction
        | (cases ok; rw [← kept]; exact stopped _ _)
        | (rw [enqueued ok,kept])
        | (rename_i e _; cases ok; rw [enqueued e,kept])
        | (rename_i e _ _; rw [enqueued ok,enqueued e,kept])
        | (rename_i e _ _; rw [refreshed ok,enqueued e,kept])
  · repeat' split at ok
    all_goals first | contradiction | exact need ok | (cases ok; exact Iff.rfl)

private theorem stage (ok : s.stage wire = .ok t) : SamePresence s t := by
  simp only [State.stage,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; exact Iff.rfl)

private theorem filter (ok : s.filter = .ok t) : SamePresence s t := by
  simp only [State.filter,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; exact Iff.rfl)

private theorem drop (ok : s.dropDrive = .ok t) : SamePresence s t := by
  simp only [State.dropDrive,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i rt rtEq
  repeat' split at ok
  all_goals first | contradiction | (cases ok; exact Iff.rfl) |
    (cases ok; simp [SamePresence,rtEq])

private theorem present {m : Windows.Machine σ μ ε ρ lim} {out : Windows.Output μ ε}
    (ok : s.commit m out = .ok t) : t.runtime ≠ none := by
  rw [(commit ok).runtime]
  simp

private theorem delivered {m : Windows.Machine σ μ ε ρ lim} {out : Windows.Output μ ε}
    {i : Windows.Input μ ρ} (ok : s.deliver m i = .ok (t,out)) : t.runtime ≠ none := by
  simp only [State.deliver,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (rename_i c; cases ok; exact present c)

private theorem ordinary {m : Windows.Machine σ μ ε ρ lim} {out : Windows.Output μ ε}
    (had : s.runtime ≠ none) (ok : s.ordinary m = .ok (t,out)) : t.runtime ≠ none := by
  simp only [State.ordinary,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok
  · cases ok; exact had
  · exact delivered ok

private theorem run {out : Windows.Output μ ε} (ok : s.run = .ok (t,out)) :
    s.runtime ≠ none ∧ t.runtime ≠ none := by
  simp only [State.run,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i m hm
  have had : s.runtime ≠ none := by simp [hm]
  refine ⟨had,?_⟩
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; exact had)
    | (rename_i c; cases ok; exact present c)
    | exact delivered ok
    | exact ordinary had ok

private theorem clipboard {out : Windows.Output μ ε} (ok : s.clipboard = .ok (t,out)) :
    s.runtime ≠ none ∧ t.runtime ≠ none := by
  simp only [State.clipboard,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i m hm
  have had : s.runtime ≠ none := by simp [hm]
  refine ⟨had,?_⟩
  repeat' first
    | contradiction
    | (cases ok; exact had)
    | (rename_i c; have k := present c; cases ok; exact k)
    | split at ok


/-- Non-launch work never creates or removes the application. Even the
clipboard and runtime branches that push empty reports require a machine. -/
private theorem grant {out : Windows.Output μ ε} (ok : s.grant = .ok (t,out)) :
    s.runtime ≠ none ∧ t.runtime ≠ none := by
  obtain ⟨_,_,_,_,_,live,_,⟨_,_,_,_,_,_,rfl⟩ | ⟨_,_,_,_,rfl⟩ | ⟨_,_,_,_,_,done⟩⟩ := (State.grant_ok ok).outline
  · exact ⟨by simp [live],by simp⟩
  · exact ⟨by simp [live],by simp⟩
  · simp only [State.settle,bind,Except.bind,pure,Except.pure] at done
    split at done <;> try contradiction
    rename_i e
    have k := present e
    cases done
    exact ⟨by simp [live],k⟩

theorem nonlaunch (other : ¬ Launching b.1) (ok : iteration b = .ok r) :
    SamePresence b.1 r.value.1 ∧
      (b.1.runtime = none → r.value.2.2.1 = b.2.2.1) := by
  unfold Launching at other
  simp only [iteration,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  all_goals
    repeat' split at ok
    all_goals first
      | contradiction
      | (cases ok; exact ⟨Iff.rfl,fun _ => rfl⟩)
      | (rename_i e; have k := filter e; cases ok; exact ⟨k,fun _ => rfl⟩)
      | (rename_i e; have k := drop e; cases ok; exact ⟨k,fun _ => rfl⟩)
      | (rename_i e; have k := (finish e).2.1; cases ok; exact ⟨iff_of_eq (congrArg (· = none) k),fun _ => rfl⟩)
      | (rename_i e; have k := stage e; cases ok; exact ⟨k,fun _ => rfl⟩)
      | (rename_i e; have k := run e; cases ok
         exact ⟨iff_of_false k.2 k.1,fun h => (k.1 h).elim⟩)
      | (rename_i e; have k := clipboard e; cases ok
         exact ⟨iff_of_false k.2 k.1,fun h => (k.1 h).elim⟩)
      | (rename_i e; have k := grant e; cases ok
         exact ⟨iff_of_false k.2 k.1,fun h => (k.1 h).elim⟩)
      | (rename_i e; have k := read e; cases ok; exact ⟨k,fun _ => rfl⟩)
      | (rename_i e _; have k := read e; cases ok; exact ⟨k,fun _ => rfl⟩)

/-- A successful launch always installs a machine, even on immediate exit. -/
theorem launch_present (kind : Launching b.1) (ok : iteration b = .ok r) :
    r.value.1.runtime ≠ none := by
  obtain ⟨_,_,_,wire,session,_⟩ := launch_ready kind
  obtain ⟨_,_,_,_,_,_,done,rfl⟩ := launch_ok kind session ok
  exact present done

/-- A batch with no runtime cannot have passed a successful launch. -/
theorem no_prior (ok : iteration b = .ok r) (empty : r.value.1.runtime = none) :
    b.1.runtime = none ∧ r.value.2.2.1 = b.2.2.1 ∧ ¬ Launching b.1 := by
  have other : ¬ Launching b.1 := fun h => launch_present h ok empty
  obtain ⟨same,quiet⟩ := nonlaunch other ok
  exact ⟨same.mp empty,quiet (same.mp empty),other⟩

/-- End-of-turn bookkeeping preserves the installed application and
the full sequence of reports accumulated during this turn. -/
theorem complete_presence {out : Output μ ε} (ok : completeBatch b = .ok (t,out)) :
    t.runtime = b.1.runtime ∧ out.outputs = b.2.2.1 := by
  simp only [completeBatch,pure,Except.pure] at ok
  repeat' split at ok
  all_goals cases ok; exact ⟨Authority.relink _,rfl⟩

/-- Count the launch branch of the scheduler, independently of the
machine installed or the number of reports already present. -/
def launchFlag (s : State σ μ ε ρ lim) : Bool :=
  match s.work with
  | .launch => true
  | _ => false

theorem launchFlag_iff : launchFlag s = true ↔ Launching s := by
  unfold launchFlag Launching
  cases s.work <;> simp

/-- Successful launch is exactly the transition from no runtime to a
runtime. In particular, neither a window reopen nor a retry can relaunch. -/
theorem iteration_count (ok : iteration b = .ok r) :
    r.value.1.runtime.isSome.toNat =
      b.1.runtime.isSome.toNat + (launchFlag b.1).toNat := by
  cases flag : launchFlag b.1 with
  | true =>
    have kind := launchFlag_iff.mp flag
    have live := launch_present kind ok
    rw [(launch_ready kind).1,Option.isSome_iff_ne_none.mpr live]
    rfl
  | false =>
    have same := (nonlaunch (by simp [← launchFlag_iff,flag]) ok).1
    have eq : r.value.1.runtime.isSome = b.1.runtime.isSome := by
      rw [Bool.eq_iff_iff,Option.isSome_iff_ne_none,Option.isSome_iff_ne_none]
      exact not_congr same
    rw [eq]
    rfl

/-- No successful iteration can erase or reorder a preceding report. -/
theorem iteration_reports (ok : iteration b = .ok r) :
    ∃ rest, r.value.2.2.1.toList = b.2.2.1.toList ++ rest := by
  simp only [iteration,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  all_goals
    repeat' split at ok
    all_goals first
      | contradiction
      | (cases ok; exact ⟨[],(List.append_nil _).symm⟩)
      | (cases ok; exact ⟨[_],Array.toList_push⟩)

end Installation

/-! ## Frame scheduling and clock admission in a window history -/

namespace Pacing

variable {s t : State σ μ ε ρ lim} {m : Windows.Machine σ μ ε ρ lim}

/-- A pacing or input-method update in the host. The stored application,
pending inputs and clock origin stay put. The frame clock has its own
history, separate from the application and owner clocks. -/
structure Control (s t : State σ μ ε ρ lim) : Prop where
  runtime : t.runtime = s.runtime
  bindings : t.bindings = s.bindings
  inputs : t.inputs = s.inputs
  tick : t.tick = s.tick
  now : t.now = s.now
  epoch : t.epoch = s.epoch
  link : Vsync.Link.Follows s.vsync t.vsync

/-- Replacing the tracked display resets its pacing conversation. It
does not replace the window machine or change the frame clock reading. -/
theorem relink (s : State σ μ ε ρ lim) :
    Control s s.relink ∧ s.relink.vsync.map (·.state.clock) = s.vsync.map (·.state.clock) := by
  refine ⟨⟨Authority.relink s,(congrArg (·.1) (relink_still s).2.2),(relink_still s).1,?_,?_,?_,relink_keeps s⟩,?_⟩
  all_goals
    unfold State.relink
    dsimp only
    repeat' split
    all_goals first | rfl | (cases s.vsync <;> rfl)

/-- A refresh notice uses elapsed host time, with the normal monotone
tick on the connection's clock. It issues no window budget. -/
theorem hear (s : State σ μ ε ρ lim) (answer : Option Vsync.Notice) :
    Control s (s.hear answer) ∧
    (s.hear answer).vsync.map (·.state.clock) = match answer with
      | none => s.vsync.map (·.state.clock)
      | some _ => s.vsync.map (fun v => v.state.clock.tick (s.now - s.epoch)) := by
  have h := (relink s).1
  cases answer with
  | none => exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,.refl _⟩,rfl⟩
  | some n =>
    refine ⟨⟨h.runtime,h.bindings,h.inputs,h.tick,h.now,h.epoch,hear_keeps s (some n)⟩,?_⟩
    have same := congrArg (Option.map (fun c : Scheduler.Clock => c.tick (s.now - s.epoch)))
      (relink s).2
    simp only [State.hear,State.tell,Option.map_map,Function.comp_def,Vsync.Link.step,Vsync.step]
    simpa only [Option.map_map,Function.comp_def] using same

/-- Refresh requests after publication can update the transport, but
arming a display never edits the installed machine. -/
theorem arm (ok : s.arm m = .ok t) : Control s t := by
  refine ⟨(arm_runtime ok).1,(congrArg (·.1) (arm_still ok).2.2),(arm_still ok).1,?_,?_,?_,arm_keeps ok⟩
  all_goals
    have h := (relink s).1
    simp only [State.arm,bind,Except.bind,pure,Except.pure] at ok
    repeat' split at ok
    all_goals first | contradiction | (cases ok; first | rfl | exact h.tick | exact h.now | exact h.epoch)

/-- Select a drive only on a clock input, from the link *after* checking
the current answering window. The sample here may be an older queued
reading, rather than the current host time. -/
def source (s : State σ μ ε ρ lim) : Windows.Input μ ρ → Option Scheduler.Drive
  | .clock time => s.relink.vsync.map fun v => (v.clock time).2
  | _ => none

/-- The actual pre-delivery observation, including native IME work. -/
def observed (s : State σ μ ε ρ lim) (m : Windows.Machine σ μ ε ρ lim)
    (i : Windows.Input μ ρ) := s.observe m i

/-- The only allowed between-budget edit for this operation. -/
def Driven (m next : Windows.Machine σ μ ε ρ lim) (source : Option Scheduler.Drive) : Prop :=
  match source with
  | none => next = m
  | some d => Windows.History.Between m (.drive d) next

/-- Even a regressing queued sample updates only the frame clock and
the drive. Clock admission to the window machine happens later. -/
theorem timed (s : State σ μ ε ρ lim) (m : Windows.Machine σ μ ε ρ lim) (time : Instant) :
    Control s (s.timed m time).1 ∧
    Driven m (s.timed m time).2 (source s (.clock time)) ∧
    (s.timed m time).1.vsync.map (·.state.clock.now) =
      s.vsync.map (fun v => max v.state.clock.now time) := by
  have h := (relink s).1
  have same := congrArg (Option.map (fun c : Scheduler.Clock => max c.now time)) (relink s).2
  simp only [Option.map_map,Function.comp_def] at same
  refine ⟨?_,?_,?_⟩
  · have k := timed_keeps s m time
    unfold State.timed at k ⊢
    dsimp only at k ⊢
    cases eq : s.relink.vsync <;> rw [eq] at k <;>
      exact ⟨h.runtime,h.bindings,h.inputs,h.tick,h.now,h.epoch,k⟩
  · unfold State.timed source
    dsimp only
    cases s.relink.vsync
    · rfl
    · exact .drive _
  · rw [← same]
    unfold State.timed
    dsimp only
    cases eq : s.relink.vsync with
    | none => exact congrArg (Option.map (fun v : Vsync.Link => v.state.clock.now)) eq
    | some v =>
      simp only [Option.map_some,Vsync.Link.clock,Vsync.Link.step,Vsync.step,Scheduler.Clock.advance]
      repeat' split
      all_goals rfl

/-- Native observation affects the host IME, never an owner ledger.
A clock reading follows exactly the timed case. -/
theorem observe (s : State σ μ ε ρ lim) (m : Windows.Machine σ μ ε ρ lim) (i : Windows.Input μ ρ) :
    Control s (observed s m i).1 ∧ Driven m (observed s m i).2 (source s i) := by
  cases i <;> first
    | exact ⟨(timed s m _).1,(timed s m _).2.1⟩
    | exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,.refl _⟩,rfl⟩


/-- The host and both wire timeouts take a clamped absolute sample.
The pending window input, if any, uses elapsed time since launch. -/
def sampled (s : State σ μ ε ρ lim) (time : Instant) : State σ μ ε ρ lim :=
  let now := max s.now time
  {s with now,session := s.session.map fun w => (w.selectionTick now).xdndTick now
          driveDrops := s.session.any (fun w => w.xdndOwner?.isSome)}

/-- Complete clock admission, including the event queue limit. The IME
tick takes priority over the regular enqueue path and its closing test. -/
theorem clock_route (s : State σ μ ε ρ lim) (time : Instant) :
    s.accept (.clock time) =
    let next := sampled s time
    if s.runtime.isNone then .ok next
    else if s.ime.any (·.waiting) then .ok {next with tick := true}
    else if s.closing then .ok next
    else do
      lim.check .eventQueue (cost s.inputs + 1)
      return {next with inputs := s.inputs ++ [.ordinary (.clock (next.now - s.epoch))]} := by
  simp only [State.accept,State.offer,State.enqueue,List.map,List.isEmpty_cons,
    Bool.false_or,pure,Except.pure]
  rfl

/-- A deferred priority sample is consumed by the tick branch of run.
Ordinary samples are appended in order, including repeated timestamps. -/
def ClockRoute (s t : State σ μ ε ρ lim) : Prop :=
  if s.runtime.isNone then t.tick = s.tick ∧ t.waiting = s.waiting
  else if s.ime.any (·.waiting) then t.tick = true ∧ t.waiting = s.waiting
  else if s.closing then t.tick = s.tick ∧ t.waiting = s.waiting
  else t.tick = s.tick ∧ t.waiting = s.waiting ++ [.clock (t.now - s.epoch)]

/-- Successful admission does not yet apply a clock to any owner.
In particular rollback cannot decrease the elapsed host sample. -/
structure Sample (s : State σ μ ε ρ lim) (time : Instant) (t : State σ μ ε ρ lim) : Prop where
  absolute : t.now = max s.now time
  epoch : t.epoch = s.epoch
  elapsed : s.now - s.epoch ≤ t.now - t.epoch
  rollback : time ≤ s.now → t.now = s.now
  runtime : t.runtime = s.runtime
  bindings : t.bindings = s.bindings
  link : t.vsync = s.vsync
  wire : t.session = s.session.map fun w => (w.selectionTick t.now).xdndTick t.now
  route : ClockRoute s t

theorem sample {time : Instant} (ok : Admitted s (.clock time) t) : Sample s time t := by
  unfold Admitted at ok
  rw [clock_route] at ok
  simp only [bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok
       refine ⟨rfl,rfl,Nat.sub_le_sub_right (Nat.le_max_left ..) _,Nat.max_eq_left,rfl,rfl,rfl,rfl,?_⟩
       simp_all only [ClockRoute,Bool.false_eq_true,↓reduceIte,State.waiting,sampled,List.flatMap_append,
         List.flatMap_cons,List.flatMap_nil,Queued.inputs,List.append_nil,true_and])

/-- The priority clock call site after the pending IME wait, before
ordinary input selection. The scheduler still has to choose runtime work. -/
def Priority (s : State σ μ ε ρ lim) (m : Windows.Machine σ μ ε ρ lim) : Prop :=
  s.work = .runtime ∧ s.runtime = some m ∧ m.busy = false ∧ s.tick = true

/-- After choosing the drive the host clears its deferred tick bit. -/
def clearTick (s : State σ μ ε ρ lim) : State σ μ ε ρ lim := {s with tick := false}

theorem clearTick_bindings (s : State σ μ ε ρ lim) : (clearTick s).bindings = s.bindings := rfl

/-- The actual callback receives the elapsed host sample. Any error is
returned unchanged, including an installation error after a raw budget. -/
theorem priority_branch {b : Batch σ μ ε ρ lim} (kind : Priority b.1 m) :
    iteration b = (do
      let time := b.1.now - b.1.epoch
      let (host,rt) := b.1.timed m time
      let (next,report) ← (clearTick host).bindings.1 rt (.clock time)
      let final ← (clearTick host).commit next report
      pure (.yield (final,b.2.1,b.2.2.1.push (Installation.disclosed report),b.2.2.2))) := by
  obtain ⟨work,rt,idle,tick⟩ := kind
  simp only [iteration,work,State.run,rt,idle,tick,Bool.false_eq_true,↓reduceIte,
    State.bindings,State.give,clearTick,State.deliver,bind,Except.bind,pure,Except.pure]
  have control := (timed b.1 m (b.1.now - b.1.epoch)).1
  rw [control.now,control.epoch]
  cases (b.1.timed m (b.1.now - b.1.epoch)).1.advance
    (b.1.timed m (b.1.now - b.1.epoch)).2 (.clock (b.1.now - b.1.epoch)) with
  | error => rfl
  | ok pair =>
    dsimp only
    generalize State.commit _ pair.1 pair.2 = result
    cases result <;> rfl

/-- The installed callback and the precise host state used to commit
its result. The caller can apply the history rule for this clock input. -/
theorem priority_ok {b : Batch σ μ ε ρ lim} {r : ForInStep (Batch σ μ ε ρ lim)}
    (kind : Priority b.1 m) (ok : iteration b = .ok r) :
    let time := b.1.now - b.1.epoch
    let (host,rt) := b.1.timed m time
    ∃ next report final, b.1.bindings.1 rt (.clock time) = .ok (next,report) ∧
      Installation.Committed (clearTick host) next report final ∧
      r = .yield (final,b.2.1,b.2.2.1.push (Installation.disclosed report),b.2.2.2) := by
  rw [priority_branch kind] at ok
  simp only [bind,Except.bind,pure,Except.pure,clearTick_bindings,
    (timed b.1 m (b.1.now - b.1.epoch)).1.bindings] at ok
  split at ok <;> try contradiction
  rename_i pair call
  obtain ⟨next,report⟩ := pair
  split at ok <;> try contradiction
  rename_i final done
  cases ok
  exact ⟨next,report,final,call,done,rfl⟩

/-- A rejected clock input and an installation failure have different
histories. The latter has a successful budget, but no installed result. -/
theorem priority_failed {b : Batch σ μ ε ρ lim} {e : Error} (kind : Priority b.1 m)
    (failed : iteration b = .error e) :
    let time := b.1.now - b.1.epoch
    let (host,rt) := b.1.timed m time
    b.1.bindings.1 rt (.clock time) = .error e ∨ ∃ next report,
      b.1.bindings.1 rt (.clock time) = .ok (next,report) ∧
      (clearTick host).commit next report = .error e ∧
      ∀ t, ¬ Installation.Committed (clearTick host) next report t := by
  rw [priority_branch kind] at failed
  simp only [bind,Except.bind,pure,Except.pure,clearTick_bindings,
    (timed b.1 m (b.1.now - b.1.epoch)).1.bindings] at failed
  split at failed
  · rename_i call; cases failed; exact .inl call
  rename_i pair call
  obtain ⟨next,report⟩ := pair
  split at failed <;> try contradiction
  rename_i err
  cases failed
  exact .inr ⟨next,report,call,err,(Installation.commit_failure err).2.2⟩

end Pacing

/-! ## Input admission and deferred display work -/

namespace Admission

variable {s t : State σ μ ε ρ lim} {i : Input μ ρ} {e : Error}
  {b : Batch σ μ ε ρ lim} {r : ForInStep (Batch σ μ ε ρ lim)}

/-- The three outer checks and the actual producer admission. An error
here precedes every iteration, unlike an error inside the turn. -/
def enter (s : State σ μ ε ρ lim) (i : Input μ ρ) : Result (State σ μ ε ρ lim) := do
  if s.critical && (i matches .disconnected) then
    throw (.protocol "X11" "disconnected during settings grab")
  match i with
  | .pump | .disconnected | .filled _ | .withdrawn _ => pure ()
  | _ =>
    if s.work.runnable then throw (.invalidArgument "pump X11 continuations first")
  if s.inputWaiting && (i matches .display _) then
    throw (.invalidArgument "resolve the pending input method key first")
  s.accept i

theorem step_enter (s : State σ μ ε ρ lim) (i : Input μ ρ) :
    step s i = (enter s i >>= State.turn) := by
  simp only [step,enter,bind,Except.bind,throw,throwThe,MonadExceptOf.throw]
  repeat' first | rfl | contradiction | assumption | split

theorem entered (ok : enter s i = .ok t) : Admitted s i t := by
  simp only [enter,bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at ok
  repeat' split at ok
  all_goals first | contradiction | exact ok

theorem rejected (failed : enter s i = .error e) :
    step s i = .error e ∧ ∀ t, enter s i ≠ .ok t := by
  rw [step_enter,failed]
  exact ⟨rfl,fun _ eq => by contradiction⟩

/-- Successful enqueue, after any capacity check. Closing suppresses new
inputs. The queued values include complete owner generations. -/
def appended (s : State σ μ ε ρ lim) (xs : List (Queued μ ρ)) : State σ μ ε ρ lim :=
  if xs.isEmpty || s.closing then s else {s with inputs := s.inputs ++ xs}

private theorem enqueued {xs : List (Queued μ ρ)} (ok : s.enqueue xs = .ok t) :
    t = appended s xs := by
  simp only [State.enqueue,bind,Except.bind,pure,Except.pure] at ok
  unfold appended
  split at ok
  · rename_i h; cases ok; rw [ite_eq_left h]
  rename_i h
  split at ok <;> try contradiction
  cases ok
  rw [ite_eq_right h]

theorem appended_runtime (s : State σ μ ε ρ lim) (xs : List (Queued μ ρ)) :
    (appended s xs).runtime = s.runtime := by unfold appended; split <;> rfl

/-- A masked or repeated settings change contributes no event. -/
def refreshed (s previous : State σ μ ε ρ lim) : State σ μ ε ρ lim :=
  if s.appearance == previous.appearance then s else
    appended s [.ordinary (.appearance s.appearance)]

private theorem refresh {old : State σ μ ε ρ lim} (ok : s.refresh old = .ok t) :
    t = refreshed s old := by
  unfold State.refresh at ok
  dsimp only at ok
  unfold refreshed
  split at ok
  · rename_i h; cases ok; rw [ite_eq_left h]
  rename_i h
  rw [ite_eq_right h]
  exact enqueued ok

/-- Queue sources of host inputs. Display bytes are only buffered and an
IME reply updates its adapter. Neither directly injects a native event. -/
def Accepted (s : State σ μ ε ρ lim) (t : State σ μ ε ρ lim) : Input μ ρ → Prop
  | .pump => t = s
  | .filled copied => ∃ f wire next, s.transfer = some f ∧ s.session = some wire ∧
      wire.presentShared f copied = .ok next ∧
      t = {s with session := some next,remaining := next.pending,transfer := none}
  | .disconnected => Installation.Stopped s true t
  | .withdrawn serial => t = {s with session := s.session.map (·.withdrawClaim serial)}
  | .inputMethod result => ∃ ime, s.ime = some ime ∧
      (s.closing || s.session.any (·.critical)) = false ∧
      t = {s with ime := some (ime.step s.now result)}
  | .display bytes => s.stopped = false ∧
      (if bytes.isEmpty then t = s else ∃ reader, Client.append lim s.reader bytes = .ok reader ∧
        t = {s with reader,inspect := true})
  | .clock time => Pacing.Sample s time t
  | .assist o a => t = appended s [.ordinary (.assist o a)]
  | .service o msg => t = appended s [.ordinary (.service o msg)]
  | .taskDone o id msg => t = appended s [.ordinary (.taskDone o id msg)]
  | .effectDone o id v => t = appended s [.ordinary (.effectDone o id v)]
  | .acknowledge o id => t = appended s [.ordinary (.acknowledge o id)]
  | .appearance a => t = appended s [.ordinary (.appearance a)]
  | .settings prefs => t = refreshed {s with portal := prefs} s
  | .reopen key => t = appended s [.ordinary (.reopen key)]
  | .quit => t = appended s [.ordinary .quit]

theorem accepted (ok : Admitted s i t) : Accepted s t i := by
  cases i
  case clock => exact Pacing.sample ok
  case disconnected => exact Installation.disconnected ok
  case settings => exact refresh ok
  case filled =>
    simp only [Admitted,State.accept,bind,Except.bind,pure,Except.pure] at ok
    repeat' split at ok
    all_goals try contradiction
    rename_i f found _ wire session _ next done
    cases ok
    exact ⟨f,wire,next,found,session,done,rfl⟩
  case inputMethod =>
    simp only [Admitted,State.accept,bind,Except.bind,pure,Except.pure] at ok
    repeat' split at ok
    all_goals try contradiction
    rename_i ime found live
    cases ok
    exact ⟨ime,found,Bool.eq_false_iff.mpr live,rfl⟩
  case display =>
    simp only [Admitted,State.accept,bind,Except.bind,pure,Except.pure] at ok
    split at ok <;> try contradiction
    rename_i live
    refine ⟨Bool.eq_false_iff.mpr live,?_⟩
    split at ok
    · rename_i empty; cases ok; rw [ite_eq_left empty]
    rename_i nonempty
    split at ok <;> try contradiction
    rename_i reader done
    cases ok
    rw [ite_eq_right nonempty]
    exact ⟨_,done,rfl⟩
  case pump => exact (Except.ok.inj ok).symm
  case withdrawn => exact (Except.ok.inj ok).symm
  all_goals exact enqueued ok

/-- Disconnect is the only host input that clears a slot. All other
changes to the connection leave even pending application work intact. -/
theorem machine (ok : Admitted s i t) :
    if i matches .disconnected then Installation.Stopped s true t else t.runtime = s.runtime := by
  cases i
  case disconnected => exact Installation.disconnected ok
  case clock => exact (Pacing.sample ok).runtime
  all_goals
    simp only [Admitted,State.accept,State.offer,bind,Except.bind,pure,Except.pure] at ok
    repeat' split at ok
    all_goals first
      | contradiction
      | (cases ok; rfl)
      | exact Installation.enqueued ok
      | (have h := Installation.refreshed ok; exact h)


/-- The selected key always belongs to its full owner generation. A
retired key is dropped before consulting the input method. A retry
keeps the head, a hold removes it, and bypass restores the raw events
in front of the same suffix. -/
def Filtered (s t : State σ μ ε ρ lim) : Prop :=
  ∃ batch rest rt, s.inputs = .key batch :: rest ∧ s.runtime = some rt ∧
    (if !rt.state.roster.live batch.owner then t = {s with inputs := rest}
     else match s.ime with
       | none => t = {s with inputs := localEvents batch ++ rest}
       | some ime =>
         let (next,decision) := ime.filter rt.state s.now batch.key
         t = {s with ime := some next,inputs := match decision with
           | .retry => s.inputs
           | .held => rest
           | .bypass => localEvents batch ++ rest})

theorem filtered (ok : s.filter = .ok t) : Filtered s t ∧ t.runtime = s.runtime := by
  simp only [State.filter,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i batch rest front
  split at ok <;> try contradiction
  rename_i rt live
  refine ⟨⟨batch,rest,rt,front,live,?_⟩,?_⟩
  · split at ok
    · rename_i stale; cases ok; rw [ite_eq_left stale]
    rename_i active
    rw [ite_eq_right active]
    cases found : s.ime <;> rw [found] at ok <;> cases ok <;> rfl
  · repeat' split at ok
    all_goals cases ok; rfl

/-- The reader preserves the batch for filtering exactly when an IME
is installed and the first event is a key. -/
def pending (s : State σ μ ε ρ lim) (batches : List MultiSession.Batch) : List (Queued μ ρ) :=
  batches.flatMap fun batch =>
    if s.ime.isSome && (batch.events matches .key _ :: _) then [.key batch] else localEvents batch

/-- Deferring a key never changes the source owner or its event order. -/
theorem pending_inputs (s : State σ μ ε ρ lim) (batches : List MultiSession.Batch) :
    (pending s batches).flatMap Queued.inputs =
      batches.flatMap fun batch => batch.events.map (.native batch.owner) := by
  induction batches with
  | nil => rfl
  | cons batch rest ih =>
    simp only [pending,List.flatMap_cons,List.flatMap_append] at ih ⊢
    rw [ih]
    have plain : (localEvents batch).flatMap (Queued.inputs (μ := μ) (ρ := ρ)) =
        batch.events.map (.native batch.owner) := by
      unfold localEvents
      generalize batch.events = events
      induction events with
      | nil => rfl
      | cons _ _ h => simp [Queued.inputs,h]
    repeat' split
    all_goals simp [Queued.inputs,plain]

/-- The state just after decoding, before stop or event admission. -/
def heard (s : State σ μ ε ρ lim) (wire : MultiSession.State lim) (msg : Client.Message)
    (rest : Reader) (answer : Option Vsync.Notice) :=
  State.hear {s.tail wire rest with
    driveDrops := wire.xdndOwner?.isSome,pointer := s.pointer.hear msg} answer

/-- Changed native preferences are queued after the packet's events.
Under a portal override only a changed resolved appearance is queued. -/
def preferences (s next : State σ μ ε ρ lim) (old wire : MultiSession.State lim) :=
  if old.preferences == wire.preferences then next
  else if s.portal == {} then appended next [.ordinary (.appearance next.appearance)]
  else refreshed next s

/-- Successful wire reads. Only the terminal packet can change an
application field, by clearing the slot through the actual stop. -/
inductive Read (s : State σ μ ε ρ lim) : State σ μ ε ρ lim → Bool → Prop where
  | more {next n} (need : s.need n = .ok next)
      (source : (s.session = none ∧ MultiSession.connect lim s.cfg.startup s.reader = .ok (.need n)) ∨
        ∃ old answer, s.session = some old ∧ s.receivePointed old s.reader = .ok (.need n,answer)) :
      Read s next false
  | connected {wire rest} (absent : s.session = none)
      (start : MultiSession.connect lim s.cfg.startup s.reader = .ok (.ready wire rest)) :
      Read s (let w := if s.shared then wire.allowSharing else wire
              let w := if s.vsync.isSome then w.allowPacing else w
              s.tail ((w.selectionTick s.now).xdndTick s.now) rest) false
  | terminal {old wire msg events rest answer next} (session : s.session = some old)
      (packet : s.receivePointed old s.reader = .ok (.ready wire msg events rest,answer))
      (closed : wire.client.closed = true) (safe : old.critical = false)
      (stop : Installation.Stopped (heard s wire msg rest answer) s.exitCode.isNone next) :
      Read s next true
  | events {old wire msg events rest answer} (session : s.session = some old)
      (packet : s.receivePointed old s.reader = .ok (.ready wire msg events rest,answer))
      (live : wire.client.closed = false) :
      Read s (let ready := heard s wire msg rest answer
              preferences s (appended ready (pending ready events)) old wire) false

private theorem post_events {old wire : MultiSession.State lim} {msg : Client.Message}
    {events : List MultiSession.Batch} {rest : Reader} {answer : Option Vsync.Notice}
    {ready next : State σ μ ε ρ lim}
    (session : s.session = some old)
    (packet : s.receivePointed old s.reader = .ok (.ready wire msg events rest,answer))
    (live : ¬ wire.client.closed = true)
    (eq : ready = heard s wire msg rest answer)
    (got : ready.events events = .ok next)
    (done : t = preferences s next old wire) : Read s t false := by
  have h := enqueued got
  subst next ready t
  exact .events session packet (Bool.eq_false_iff.mpr live)

theorem read (ok : s.read = .ok t) : ∃ stopped, Read s t stopped := by
  simp only [State.read,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · rename_i old session
    split at ok <;> try contradiction
    rename_i pair packet
    split at ok
    · rename_i n answer
      exact ⟨false,.more ok (.inr ⟨old,answer,session,packet⟩)⟩
    rename_i wire msg events rest answer
    generalize eq : State.hear _ answer = ready at ok
    split at ok
    · rename_i closed
      split at ok <;> try contradiction
      rename_i safe
      repeat' split at ok
      all_goals first | contradiction |
        (cases ok; subst ready
         exact ⟨true,.terminal session packet closed (Bool.eq_false_iff.mpr safe) rfl⟩)
    rename_i live
    split at ok <;> try contradiction
    rename_i next got
    refine ⟨false,post_events session packet live eq.symm got ?_⟩
    unfold preferences
    split at ok
    · rename_i same; cases ok; rw [ite_eq_left same]
    rename_i changed
    rw [ite_eq_right changed]
    split at ok
    · rename_i native
      rw [ite_eq_left native]
      exact enqueued ok
    rename_i portal
    rw [ite_eq_right portal]
    exact refresh ok
  · rename_i absent
    have missing : s.session = none := by cases h : s.session with
      | none => rfl
      | some wire => exact (absent wire h).elim
    split at ok <;> try contradiction
    rename_i result start
    split at ok
    · rename_i n
      exact ⟨false,.more ok (.inl ⟨missing,start⟩)⟩
    rename_i wire rest
    cases ok
    exact ⟨false,.connected missing start⟩

/-- A terminal packet clears the slot on the just-updated connection.
All post-decode edits preceding that stop leave the machine intact. -/
def Effect (s t : State σ μ ε ρ lim) (stopped : Bool) : Prop :=
  if stopped then ∃ ready lost, ready.runtime = s.runtime ∧ Installation.Stopped ready lost t
  else t.runtime = s.runtime

private theorem preferences_runtime (s next : State σ μ ε ρ lim) (old wire : MultiSession.State lim) :
    (preferences s next old wire).runtime = next.runtime := by
  unfold preferences refreshed
  repeat' split
  all_goals first | rfl | exact appended_runtime _ _

private theorem heard_runtime (s : State σ μ ε ρ lim) (wire : MultiSession.State lim)
    (msg : Client.Message) (rest : Reader) (answer : Option Vsync.Notice) :
    (heard s wire msg rest answer).runtime = s.runtime :=
  (Pacing.hear _ answer).1.runtime

theorem Read.machine {stopped : Bool} (path : Read s t stopped) : Effect s t stopped := by
  cases path with
  | more ok _ =>
    simp only [State.need,bind,Except.bind,pure,Except.pure] at ok
    repeat' split at ok
    all_goals first | contradiction | (cases ok; rfl)
  | connected => rfl
  | terminal _ _ _ _ stop => exact ⟨_,_,heard_runtime ..,stop⟩
  | events =>
    simp only [Effect,Bool.false_eq_true,↓reduceIte,preferences_runtime,
      appended_runtime,heard_runtime]

/-- A successful input-only iteration records its actual producer and
contains no budget. A failed speculative read instead calls run. -/
inductive Deferred (s : State σ μ ε ρ lim) : State σ μ ε ρ lim → Bool → Prop where
  | wait (kind : s.work = .waitInput) : Deferred s s false
  | pump (kind : s.work = .inputPump) :
      Deferred s {s with ime := s.ime.map (·.step s.now .pump)} false
  | filter {next : State σ μ ε ρ lim} (kind : s.work = .filter)
      (ok : s.filter = .ok next) (path : Filtered s next) : Deferred s next false
  | packet {next : State σ μ ε ρ lim} {stopped : Bool} (kind : s.work = .read ∨ s.work = .ahead)
      (ok : s.read = .ok next) (path : Read s next stopped) : Deferred s next stopped

theorem Deferred.machine {stopped : Bool} (path : Deferred s t stopped) : Effect s t stopped := by
  cases path with
  | wait | pump => rfl
  | filter _ ok _ => exact (filtered ok).2
  | packet _ _ path => exact path.machine

/-- Only these scheduler branches perform input work before delivery. -/
def InputWork (s : State σ μ ε ρ lim) : Prop :=
  s.work = .waitInput ∨ s.work = .inputPump ∨ s.work = .filter ∨ s.work = .read ∨ s.work = .ahead

/-- The actual application budget, shared with ordinary runtime work. -/
def Budget (s t : State σ μ ε ρ lim) (out : Windows.Output μ ε) : Prop := s.run = .ok (t,out)

/-- A failed lookahead consumes no packet. The original state, including
the original reader, is used for the application budget. -/
def Retry (b : Batch σ μ ε ρ lim) (r : ForInStep (Batch σ μ ε ρ lim)) : Prop :=
  b.1.work = .ahead ∧ ∃ e next out, b.1.read = .error e ∧ Budget b.1 next out ∧
    r = .yield (next,b.2.1,b.2.2.1.push (Installation.disclosed out),b.2.2.2)

/-- Commit the entire input-only transition without appending a report.
Under a settings grab the scheduler returns immediately after this read. -/
theorem deferred (kind : InputWork b.1) (ok : iteration b = .ok r) :
    (∃ stopped, Deferred b.1 r.value.1 stopped ∧ r.value.2 = b.2) ∨ Retry b r := by
  rcases kind with wait | pump | filter | direct | ahead
  · simp only [iteration,wait,pure,Except.pure] at ok
    cases ok
    exact .inl ⟨false,.wait wait,rfl⟩
  · simp only [iteration,pump,pure,Except.pure] at ok
    cases ok
    exact .inl ⟨false,.pump pump,rfl⟩
  · simp only [iteration,filter,bind,Except.bind,pure,Except.pure] at ok
    split at ok <;> try contradiction
    rename_i result
    cases ok
    exact .inl ⟨false,.filter filter result (filtered result).1,rfl⟩
  · simp only [iteration,direct,bind,Except.bind,pure,Except.pure] at ok
    split at ok <;> try contradiction
    rename_i result
    obtain ⟨stopped,path⟩ := read result
    split at ok <;> cases ok <;> exact .inl ⟨stopped,.packet (.inl direct) result path,rfl⟩
  · simp only [iteration,ahead,bind,Except.bind,pure,Except.pure] at ok
    split at ok
    · rename_i result
      obtain ⟨stopped,path⟩ := read result
      split at ok <;> cases ok <;> exact .inl ⟨stopped,.packet (.inr ahead) result path,rfl⟩
    · rename_i err failed
      split at ok <;> try contradiction
      rename_i pair budget
      obtain ⟨next,out⟩ := pair
      cases ok
      exact .inr ⟨ahead,err,next,out,failed,budget,rfl⟩

/-- A direct read error is terminal for the iteration. Failure in
lookahead is terminal only if the fallback budget also fails. -/
theorem input_failed (kind : InputWork b.1) (failed : iteration b = .error e) :
    (b.1.work = .filter ∧ b.1.filter = .error e) ∨
    (b.1.work = .read ∧ b.1.read = .error e) ∨
    (b.1.work = .ahead ∧ (∃ err, b.1.read = .error err) ∧ b.1.run = .error e) := by
  rcases kind with h | h | h | h | h <;>
    simp only [iteration,h,bind,Except.bind,pure,Except.pure] at failed
  all_goals repeat' split at failed
  all_goals first
    | contradiction
    | (rename_i eq; cases failed; exact .inl ⟨h,eq⟩)
    | (rename_i eq; cases failed; exact .inr (.inl ⟨h,eq⟩))
    | (rename_i err got _ _ eq; cases failed; exact .inr (.inr ⟨h,⟨err,got⟩,eq⟩))

private theorem ahead_selected (kind : s.work = .ahead) : s.ahead = true := by
  have choice (p : Prop) [Decidable p] (a b : Work) :
      ((if p then a else b) = Work.ahead) ↔
        (p ∧ a = .ahead) ∨ (¬p ∧ b = .ahead) := by
    by_cases h : p <;> simp [h]
  cases h : s.ahead
  case true => rfl
  cases hs : s.session with
  | none => simp [State.work,hs,Id.run,pure,choice] at kind
  | some wire =>
    cases hr : s.runtime
    case none => simp [State.work,hs,hr,Id.run,pure,choice] at kind
    cases ha : s.actions
    case' cons job rest => cases job
    all_goals simp [State.work,hs,hr,ha,Id.run,pure,choice,h] at kind

/-- Lookahead only runs while a replaceable pointer sample is first in
line. A failed read therefore cannot manufacture a new producer event. -/
theorem Retry.front (retry : Retry b r) :
    b.1.latching ∧ b.1.inspect ∧
      ∃ o p rest, b.1.waiting = .native o (.pointer p) :: rest ∧ p.action = .move := by
  exact ahead_front (ahead_selected retry.1)

end Admission

/-! ## Selection of the ordinary input and interruption before delivery -/

namespace Taking

open Windows.History

variable {s t : State σ μ ε ρ lim} {m : Windows.Machine σ μ ε ρ lim}
  {x : Taken μ ρ} {skipped : List (Windows.Input μ ρ)} {out : Windows.Output μ ε} {e : Error}

/-- The exact set of inputs checked for a stale generation by the X11
queue. A ticketed paste is handled separately by clipboard completion. -/
def recipient (i : Windows.Input μ ρ) : Option Owner := addressed i

/-- Either the actual choice from the ordinary queue with its skipped
prefix and untouched suffix, or a disconnect synthesized for the first
live owner of an empty queue. An unfiltered key cannot use either path. -/
structure Selected (s : State σ μ ε ρ lim) (m : Windows.Machine σ μ ε ρ lim)
    (x : Taken μ ρ) (skipped : List (Windows.Input μ ρ)) : Prop where
  call : s.take m = .ok x
  origin :
    (∃ head tail, s.inputs = .ordinary head :: tail ∧ x = s.choose m head tail ∧
      s.waiting = skipped ++ x.input :: x.rest.flatMap Queued.inputs) ∨
    (s.inputs = [] ∧ skipped = [] ∧ ∃ o, m.state.roster.owners.head? = some o ∧
      m.state.roster.live o = true ∧ x = ⟨.native o (.window .disconnected),[],0⟩)
  count : skipped.length = x.skipped
  fair : skipped ≠ [] → s.latching ∧ Skips σ ε lim skipped x.input m

private theorem first_live {roster : WindowRoster.State} {o : Owner}
    (first : roster.owners.head? = some o) : roster.live o = true := by
  have mem : o ∈ roster.owners := by
    obtain ⟨_,eq⟩ := List.head?_eq_some_iff.mp first
    rw [eq]
    exact .head _
  obtain ⟨k,_,found⟩ := List.mem_filterMap.mp mem
  have key : o.key = k := by
    unfold WindowRoster.State.owner? at found
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp found
    rfl
  simp [WindowRoster.State.live,key,found]

theorem selected (ok : s.take m = .ok x) : ∃ skipped, Selected s m x skipped := by
  have call := ok
  unfold State.take at ok
  split at ok
  · rename_i head tail front
    have nonempty : s.waiting ≠ [] := by simp [State.waiting,front,Queued.inputs]
    obtain ⟨prefix',eq,count,fair⟩ := take_split nonempty call
    cases ok
    exact ⟨prefix',call,.inl ⟨head,tail,front,rfl,eq⟩,count,fair⟩
  · contradiction
  · rename_i empty
    split at ok <;> try contradiction
    rename_i owner first
    cases ok
    exact ⟨[],call,.inr ⟨empty,rfl,owner,first,first_live first,rfl⟩,rfl,fun h => (h rfl).elim⟩

theorem take_error (failed : s.take m = .error e) :
    (∃ batch rest, s.inputs = .key batch :: rest ∧ e = .protocol "X11" "unfiltered key") ∨
    (s.inputs = [] ∧ m.state.roster.owners.head? = none ∧
      e = .protocol "X11" "missing disconnect owner") := by
  unfold State.take at failed
  split at failed
  · contradiction
  · rename_i batch rest front
    cases failed
    exact .inl ⟨batch,rest,front,rfl⟩
  · rename_i empty
    split at failed <;> try contradiction
    rename_i absent
    cases failed
    exact .inr ⟨empty,absent,rfl⟩

/-- An interruption is possible only for the exact live owner of the
selected move. The runtime resets that window's dwell gate and keeps all
owner ledgers. An empty skip performs no edit. -/
theorem Selected.interrupt (h : Selected s m x skipped) :
    (skipped = [] ∧ x.start m = m) ∨
    (skipped ≠ [] ∧ ∃ o q w, x.input = .native o (.pointer q) ∧ recipient x.input = some o ∧
      m.state.roster.live o = true ∧ m.state.windows[o]? = some w ∧
      Between m (.interrupt o) (x.start m) ∧
      (x.start m).state.windows[o]? = some {w with host.route.gate := {}} ∧
      ∀ owner, ledger? (x.start m) owner = ledger? m owner) := by
  by_cases empty : skipped = []
  · have count := h.count
    rw [empty,List.length_nil] at count
    exact .inl ⟨empty,by simp [Taken.start,count.symm]⟩
  obtain ⟨_,o,q,w,input,_,_,_,live,found,_⟩ := h.fair empty
  have count : x.skipped ≠ 0 := fun eq => empty (List.eq_nil_of_length_eq_zero (h.count.trans eq))
  have edit : Between m (.interrupt o) (x.start m) := by
    simp only [Taken.start,count,↓reduceIte,input]
    exact .interrupt _
  refine .inr ⟨empty,o,q,w,input,addressed_native input,live,found,edit,?_,edit.keeps.2.2.2⟩
  simp [Taken.start,count,input,found,Runtime.Latency.interrupt]

/-- Skips cannot conceal delivery to an expired generation. A stale
recipient must be the very next queued input and no gate is reset. -/
theorem Selected.stale (h : Selected s m x skipped) {o : Owner}
    (to : recipient x.input = some o) (dead : m.state.roster.live o = false) :
    skipped = [] ∧ x.start m = m ∧ s.waiting = x.input :: x.rest.flatMap Queued.inputs := by
  rcases h.interrupt with ⟨empty,same⟩ | ⟨_,_,_,_,_,who,live,_⟩
  · rcases h.origin with ⟨_,_,_,_,eq⟩ | ⟨_,_,_,_,live,input⟩
    · exact ⟨empty,same,by simpa [empty] using eq⟩
    · rw [input] at to
      cases to
      simp [dead] at live
  · rw [to] at who
    cases who
    simp [dead] at live

/-- A completed ordinary budget branch. -/
def Ordinary (s : State σ μ ε ρ lim) (m : Windows.Machine σ μ ε ρ lim)
    (t : State σ μ ε ρ lim) (out : Windows.Output μ ε) : Prop := s.ordinary m = .ok (t,out)

/-- Remove exactly the selected prefix, before any possible shutdown
can clear the rest of the queue. -/
def consumed (s : State σ μ ε ρ lim) (x : Taken μ ρ) := {s with inputs := x.rest}

theorem consumed_bindings (s : State σ μ ε ρ lim) (x : Taken μ ρ) :
    (consumed s x).bindings = s.bindings := rfl

/-- A stale action advances the queue only. No application entry
corresponds to the empty output placeholder. -/
def Stale (s : State σ μ ε ρ lim) (m : Windows.Machine σ μ ε ρ lim) (x : Taken μ ρ)
    (t : State σ μ ε ρ lim) (out : Windows.Output μ ε) : Prop :=
  ∃ o, recipient x.input = some o ∧ m.state.roster.live o = false ∧
    t = consumed s x ∧ out = {}

/-- Checked against the actual roster, before observing the input. -/
def Current (m : Windows.Machine σ μ ε ρ lim) (x : Taken μ ρ) :=
  ∀ o, recipient x.input = some o → m.state.roster.live o = true

private theorem current (ok : ¬ (addressed x.input).any (fun o => !m.state.roster.live o) = true) :
    Current m x := by
  intro o eq
  unfold recipient at eq
  simpa [eq] using ok

/-- Either no callback at all, or the one actual advance of the
observed machine followed by installation of the raw budget result. -/
theorem ordinary (ok : Ordinary s m t out) :
    ∃ x skipped, Selected s m x skipped ∧
      (Stale s m x t out ∨ (Current m x ∧
        let (host,rt) := Pacing.observed (consumed s x) (s.started x m) x.input
        ∃ next, host.bindings.1 rt x.input = .ok (next,out) ∧
          Installation.Committed host next out t)) := by
  simp only [Ordinary,State.ordinary,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i x taken
  obtain ⟨skipped,decision⟩ := selected taken
  refine ⟨x,skipped,decision,?_⟩
  split at ok
  · rename_i dead
    cases ok
    cases to : addressed x.input with
    | none => simp [to] at dead
    | some o => exact .inl ⟨o,to,by simpa [to] using dead,rfl,rfl⟩
  rename_i active
  simp only [State.deliver,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i pair given
  obtain ⟨next,report⟩ := pair
  split at ok <;> try contradiction
  rename_i done
  cases ok
  exact .inr ⟨current active,next,given,done⟩

/-- An unsuccessful ordinary call reaches either selection, advance
or commit. Staleness alone returns success without delivering. -/
theorem ordinary_failed (failed : s.ordinary m = .error e) :
    s.take m = .error e ∨ ∃ x skipped, Selected s m x skipped ∧ Current m x ∧
      let (host,rt) := Pacing.observed (consumed s x) (s.started x m) x.input
      host.bindings.1 rt x.input = .error e ∨ ∃ next report,
        host.bindings.1 rt x.input = .ok (next,report) ∧ host.commit next report = .error e ∧
        ∀ t, ¬ Installation.Committed host next report t := by
  simp only [State.ordinary,bind,Except.bind,pure,Except.pure] at failed
  split at failed
  · rename_i eq; cases failed; exact .inl eq
  rename_i x taken
  obtain ⟨skipped,decision⟩ := selected taken
  split at failed <;> try contradiction
  rename_i active
  refine .inr ⟨x,skipped,decision,current active,?_⟩
  simp only [State.deliver,bind,Except.bind,pure,Except.pure] at failed
  split at failed
  · rename_i eq; cases failed; exact .inl eq
  rename_i pair given
  obtain ⟨next,report⟩ := pair
  split at failed <;> try contradiction
  rename_i err
  cases failed
  exact .inr ⟨next,report,given,err,(Installation.commit_failure err).2.2⟩

/-- A requested rescale always has an active slot with that owner.
An empty queue can therefore never fall through a pending rescale to
produce a spurious disconnect. -/
private theorem scale_found {wire : MultiSession.State lim}
    (missing : wire.takeScale = none) : wire.scaleChange? = none := by
  cases request : wire.scaleChange? with
  | none => rfl
  | some pair =>
    obtain ⟨o,scale⟩ := pair
    simp only [MultiSession.State.takeScale,request,bind,Option.bind,pure] at missing
    cases ready : wire.ready with
    | false => simp [MultiSession.State.scaleChange?,ready,guard] at request; cases request
    | true =>
      simp only [MultiSession.State.scaleChange?,ready,guard,↓reduceIte,bind,Option.bind,pure] at request
      obtain ⟨w,mem,eq⟩ := List.exists_of_findSome?_eq_some request
      split at eq <;> try contradiction
      rename_i live
      obtain ⟨_,_,pair⟩ := Option.map_eq_some_iff.mp eq
      cases pair
      unfold MultiSession.State.lookup at missing
      rw [ite_eq_left ready] at missing
      split at missing
      · rename_i absent
        have := List.find?_eq_none.mp absent w mem
        simp [live] at this
      · contradiction

/-- Guards on the ordinary branch of State.run. A read-ahead failure
uses the same branch selection as an ordinary runtime iteration. -/
structure OrdinaryAt (s : State σ μ ε ρ lim) (m : Windows.Machine σ μ ε ρ lim) : Prop where
  site : s.work = .runtime ∨ (s.work = .ahead ∧ ∃ err, s.read = .error err)
  machine : s.runtime = some m
  idle : m.busy = false
  tick : s.tick = false
  ime : s.ime.any (·.delivering) = false
  scale : s.inputs.isEmpty && !s.stopped → s.session.bind (·.takeScale) = none

theorem OrdinaryAt.calls (atRun : OrdinaryAt s m) : s.run = s.ordinary m := by
  have ime := atRun.ime
  simp only [State.run,atRun.machine,atRun.idle,atRun.tick,Bool.false_eq_true,↓reduceIte]
  cases eq : s.ime
  case' some =>
    rw [eq,Option.any_some] at ime
    simp only [ime,Bool.false_eq_true,↓reduceIte]
  all_goals
    by_cases scale : (s.inputs.isEmpty && !s.stopped) = true
    · simp only [scale,↓reduceIte,atRun.scale scale]
    · rw [ite_eq_right scale]

/-- The scheduler cannot select a generated disconnect while the host
is still connected. In particular the rescale branch cannot fall through
when a nonclosing slot has a pending scale. -/
theorem OrdinaryAt.empty (atRun : OrdinaryAt s m) (empty : s.inputs = []) :
    s.stopped = true := by
  rcases atRun.site with kind | ⟨ahead,_⟩
  · cases stopped : s.stopped
    case true => rfl
    have noScale := atRun.scale (by simp [empty,stopped])
    have choice (p : Prop) [Decidable p] (a b : Work) :
        ((if p then a else b) = Work.runtime) ↔
          (p ∧ a = .runtime) ∨ (¬p ∧ b = .runtime) := by
      by_cases h : p <;> simp [h]
    cases hs : s.session with
    | none => simp [State.work,hs,stopped,Id.run,pure,choice] at kind
    | some wire =>
      rw [hs,Option.bind_some] at noScale
      have absent := scale_found noScale
      cases ha : s.actions
      case' cons job rest => cases job
      all_goals simp [State.work,hs,ha,stopped,atRun.machine,Id.run,pure,choice,
        atRun.idle,atRun.tick,atRun.ime,empty,absent] at kind
  · have front := Admission.ahead_selected ahead
    simp [State.ahead,empty] at front

/-- Host-generated disconnect for the first owner of a stopped
application, with no skipped input. -/
def Generated (s : State σ μ ε ρ lim) (m : Windows.Machine σ μ ε ρ lim)
    (x : Taken μ ρ) (skipped : List (Windows.Input μ ρ)) : Prop :=
  s.stopped = true ∧ skipped = [] ∧ ∃ o, m.state.roster.owners.head? = some o ∧
    m.state.roster.live o = true ∧ x = ⟨.native o (.window .disconnected),[],0⟩

/-- A selected input that did not come from the producer queue has a
specific origin even after a speculative read. -/
theorem OrdinaryAt.disconnect (atRun : OrdinaryAt s m) (picked : Selected s m x skipped)
    (none : s.waiting = []) : Generated s m x skipped := by
  rcases picked.origin with ⟨_,_,_,_,eq⟩ | ⟨empty,generated⟩
  · simp [none] at eq
  · exact ⟨atRun.empty empty,generated⟩

theorem OrdinaryAt.budget (atRun : OrdinaryAt s m) (ok : Admission.Budget s t out) :
    Ordinary s m t out := by
  unfold Admission.Budget at ok
  rw [atRun.calls] at ok
  exact ok

/-- No branch of an unsuccessful budget returns a replacement machine. -/
def Failed (s : State σ μ ε ρ lim) (m : Windows.Machine σ μ ε ρ lim) (e : Error) : Prop :=
  s.ordinary m = .error e

theorem OrdinaryAt.failure (atRun : OrdinaryAt s m) (failed : s.run = .error e) : Failed s m e := by
  rw [atRun.calls] at failed
  exact failed

end Taking

/-! ## Runtime budgets after scheduler selection -/

namespace RuntimeBudget

open Installation

variable {s t : State σ μ ε ρ lim} {m next : Windows.Machine σ μ ε ρ lim}
  {out : Windows.Output μ ε} {e : Error}
  {b : Batch σ μ ε ρ lim} {r : ForInStep (Batch σ μ ε ρ lim)}

/-- Both sites where the scheduler actually runs an application budget.
A successful lookahead is transport work, even if it ends the turn. -/
def Site (s : State σ μ ε ρ lim) : Prop :=
  s.work = .runtime ∨ (s.work = .ahead ∧ ∃ err, s.read = .error err)

/-- The error from a budget, distinct from the failed read that may
have led to this call. -/
def BudgetFailure (s : State σ μ ε ρ lim) (e : Error) : Prop := s.run = .error e

/-- One additional disclosed report. The other accumulators survive. -/
def delivered (b : Batch σ μ ε ρ lim) (t : State σ μ ε ρ lim) (out : Windows.Output μ ε) :
    ForInStep (Batch σ μ ε ρ lim) :=
  .yield (t,b.2.1,b.2.2.1.push (disclosed out),b.2.2.2)

/-- Both sites use the original state. In particular no partial read
result becomes the source of a resumed or otherwise delivered budget. -/
theorem iteration_site (site : Site b.1) :
    iteration b = match b.1.run with
      | .ok (t,out) => .ok (delivered b t out)
      | .error e => .error e := by
  rcases site with direct | ⟨ahead,err,failed⟩
  · simp only [iteration,direct,bind,Except.bind,pure,Except.pure]
    cases b.1.run <;> rfl
  · simp only [iteration,ahead,failed,bind,Except.bind,pure,Except.pure]
    cases b.1.run <;> rfl

theorem budget_ok (site : Site b.1) (ok : iteration b = .ok r) :
    ∃ t out, Admission.Budget b.1 t out ∧ r = delivered b t out := by
  rw [iteration_site site] at ok
  split at ok <;> try contradiction
  rename_i call
  cases ok
  exact ⟨_,_,call,rfl⟩

theorem budget_failed (site : Site b.1) : iteration b = .error e ↔ BudgetFailure b.1 e := by
  rw [iteration_site site]
  unfold BudgetFailure
  cases b.1.run <;> simp

/-- The raw runtime operation cannot succeed with no installed machine. -/
theorem budget_runtime (ok : Admission.Budget s t out) : ∃ m, s.runtime = some m := by
  unfold Admission.Budget State.run at ok
  split at ok <;> try contradiction
  rename_i m live
  exact ⟨m,live⟩

theorem missing_runtime (empty : s.runtime = none) :
    BudgetFailure s (.protocol "X11" "missing application runtime") := by
  unfold BudgetFailure State.run
  rw [empty]
  rfl

/-- Lookahead occurs strictly after the busy, pending tick and input
method delivery checks. A read failure cannot turn into a second resume. -/
theorem ahead_idle (kind : s.work = .ahead) (live : s.runtime = some m) :
    m.busy = false ∧ s.tick = false ∧ s.ime.any (·.delivering) = false := by
  have choice (p : Prop) [Decidable p] (a b : Work) :
      ((if p then a else b) = Work.ahead) ↔
        (p ∧ a = .ahead) ∨ (¬p ∧ b = .ahead) := by
    by_cases h : p <;> simp [h]
  cases hs : s.session with
  | none => simp [State.work,hs,Id.run,pure,choice] at kind
  | some wire =>
    cases ha : s.actions
    case' cons job rest => cases job
    all_goals cases scope : m.scope
    all_goals simp [State.work,hs,ha,live,scope,Id.run,pure,choice] at kind
    all_goals
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,busy,_,pending⟩ := kind
      refine ⟨busy,?_⟩
      rcases pending with ⟨_,⟨_,_,idle,_⟩ | ⟨_,_,idle,_⟩⟩ | ⟨_,idle,_⟩ <;> exact idle

theorem Site.busy (site : Site s) (live : s.runtime = some m) (busy : m.busy = true) :
    s.work = .runtime := by
  rcases site with direct | ⟨ahead,_⟩
  · exact direct
  · exact absurd (ahead_idle ahead live).1 (by simp [busy])

theorem Site.priority (site : Site s) (live : s.runtime = some m)
    (idle : m.busy = false) (tick : s.tick = true) : Pacing.Priority s m := by
  rcases site with direct | ⟨ahead,_⟩
  · exact ⟨direct,live,idle,tick⟩
  · exact absurd (ahead_idle ahead live).2.1 (by simp [tick])

/-- The busy path is total up to installation. A refusal inside the raw
report is still part of a completed resume. No new input is consumed. -/
theorem busy_branch (live : s.runtime = some m) (busy : m.busy = true) :
    s.run = match s.commit (s.proceed m).1 (s.proceed m).2 with
      | .ok t => .ok (t,(s.proceed m).2)
      | .error e => .error e := by
  simp only [State.run,live,busy,↓reduceIte,State.proceed,bind,Except.bind,pure,Except.pure]
  cases s.commit (s.resume m).1 (s.resume m).2 <;> rfl

theorem resume_ok (live : s.runtime = some m) (busy : m.busy = true)
    (ok : Admission.Budget s t out) :
    ∃ next, s.proceed m = (next,out) ∧ Committed s next out t := by
  unfold Admission.Budget at ok
  rw [busy_branch live busy] at ok
  split at ok <;> try contradiction
  rename_i done
  cases ok
  exact ⟨_,rfl,done⟩

/-- Installation can fail for a limit of the program, and else only during live publication. There is then
no successful transition, and the host cannot receive the raw report. -/
structure Refused (s : State σ μ ε ρ lim) (next : Windows.Machine σ μ ε ρ lim)
    (out : Windows.Output μ ε) (e : Error) : Prop where
  error : s.commit next out = .error e
  active : s.stopped = true → next.allow out = .error e
  noExit : out.exit = none
  absent : ∀ t, ¬ Committed s next out t

theorem refused (failed : s.commit next out = .error e) : Refused s next out e := by
  obtain ⟨noExit,active,absent⟩ := commit_failure failed
  exact ⟨failed,active,noExit,absent⟩

theorem resume_failed (live : s.runtime = some m) (busy : m.busy = true)
    (failed : BudgetFailure s e) :
    ∃ next out, s.proceed m = (next,out) ∧ Refused s next out e := by
  unfold BudgetFailure at failed
  rw [busy_branch live busy] at failed
  split at failed <;> try contradiction
  rename_i err
  cases failed
  exact ⟨_,_,rfl,refused err⟩

/-- A commit never pops the next queued input or a deferred priority
sample. Exit drops the entire producer queue. On an already disconnected
host, the scheduler continues running until the returned code is present. -/
structure Continuation (s : State σ μ ε ρ lim) (out : Windows.Output μ ε)
    (t : State σ μ ε ρ lim) : Prop where
  inputs : t.inputs = if out.exit.isSome then [] else s.inputs
  queue : t.waiting = if out.exit.isSome then [] else s.waiting
  tick : t.tick = s.tick
  now : t.now = s.now
  epoch : t.epoch = s.epoch
  callbacks : t.bindings = s.bindings
  drain : s.stopped = true → t.work = if out.exit.isSome then .idle else .runtime

theorem continuation (done : Committed s next out t) : Continuation s out t := by
  have installed := commit done
  have drain (stopped : s.stopped = true) :
      t.work = if out.exit.isSome then .idle else .runtime := by
    simp only [State.work,installed.stopped,stopped,installed.status,↓reduceIte,Id.run,pure]
  replace done := (commit_split done).2
  simp only [State.install,bind,Except.bind,pure,Except.pure] at done
  split at done
  · rename_i exit
    cases done
    refine ⟨?_,?_,rfl,rfl,rfl,rfl,drain⟩
    · rw [ite_eq_left exit]
    · rw [ite_eq_left exit]; rfl
  rename_i live
  split at done
  · cases done
    refine ⟨?_,?_,rfl,rfl,rfl,rfl,drain⟩
    · rw [ite_eq_right live]
    · rw [ite_eq_right live]; rfl
  split at done <;> try contradiction
  rename_i armed
  split at done <;> try contradiction
  split at done <;> try contradiction
  have control := Pacing.arm armed
  cases done
  refine ⟨?_,?_,control.tick,control.now,control.epoch,control.bindings,drain⟩
  · rw [ite_eq_right live]; exact control.inputs
  · rw [ite_eq_right live]
    exact congrArg (List.flatMap Queued.inputs) control.inputs

/-- After disconnect a pending application with no exit code still has
a runtime budget. The wire remains disconnected during this drain. -/
def Draining (s : State σ μ ε ρ lim) : Prop := s.stopped = true ∧ s.exitCode = none

theorem draining_site (h : Draining s) : Site s := by
  left
  simp [State.work,h.1,h.2,Id.run,pure]

theorem resume_drain (drain : Draining b.1) (live : b.1.runtime = some m) (busy : m.busy = true)
    (within : ∀ next out, b.1.proceed m = (next,out) → out.exit = none → next.allow out = .ok ()) :
    ∃ r, iteration b = .ok r ∧ r.value.1.session = b.1.session := by
  have site := draining_site drain
  cases result : iteration b with
  | error e =>
    obtain ⟨_,_,call,failed⟩ := resume_failed live busy ((budget_failed site).mp result)
    exact absurd ((within _ _ call failed.noExit).symm.trans (failed.active drain.1)) (by simp)
  | ok r =>
    obtain ⟨t,out,ok,rfl⟩ := budget_ok site result
    obtain ⟨next,_,done⟩ := resume_ok live busy ok
    refine ⟨_,rfl,?_⟩
    replace done := (commit_split done).2
    simp only [State.install,drain.1,↓reduceIte,pure,Except.pure] at done
    split at done <;> cases done <;> rfl

end RuntimeBudget

/-! ## Delivery after the busy and priority clock branches -/

namespace RuntimeBudget

open Installation

variable {s t host : State σ μ ε ρ lim} {m next : Windows.Machine σ μ ε ρ lim}
  {event : Option (Windows.Input μ ρ)} {i : Windows.Input μ ρ} {report : Windows.Output μ ε}
  {e : Error} {b : Batch σ μ ε ρ lim} {r : ForInStep (Batch σ μ ε ρ lim)}

/-- The application is installed and no earlier continuation or deferred
tick has priority. -/
structure DeliveryReady (s : State σ μ ε ρ lim) (m : Windows.Machine σ μ ε ρ lim) : Prop where
  site : Site s
  live : s.runtime = some m
  idle : m.busy = false
  tick : s.tick = false

/-- A real budget can resume, apply the priority clock, or deliver.
This includes the failure of a speculative read. -/
theorem classify_budget (site : Site s) (live : s.runtime = some m) :
    m.busy = true ∨ Pacing.Priority s m ∨ DeliveryReady s m := by
  cases busy : m.busy
  · cases tick : s.tick
    · exact .inr (.inr ⟨site,live,busy,tick⟩)
    · exact .inr (.inl (site.priority live busy tick))
  · exact .inl rfl

/-- An IME drain can discard an item. A scale request is consumed even
if the original owner has retired. Both cases emit an empty placeholder
rather than an application report. -/
inductive DeliveryRoute (s : State σ μ ε ρ lim) (m : Windows.Machine σ μ ε ρ lim) :
    State σ μ ε ρ lim → Option (Windows.Input μ ρ) → Prop where
  | inputMethod {ime next event} (found : s.ime = some ime) (active : ime.delivering = true)
      (drained : ime.drain m.state = (next,event)) :
      DeliveryRoute s m {s with ime := some next} event
  | scale {wire o value} (quiet : s.ime.any (·.delivering) = false)
      (empty : s.inputs.isEmpty = true) (openWire : s.stopped = false)
      (taken : s.session.bind (·.takeScale) = some (wire,o,value)) :
      DeliveryRoute s m {s with session := some wire}
        (if m.state.roster.live o then some (.scale o value) else none)

/-- At the real delivery guards, all other work goes to the ordinary
queue. The scale case consults takeScale only on an empty input queue. -/
theorem DeliveryReady.route (ready : DeliveryReady s m) :
    Taking.OrdinaryAt s m ∨ ∃ host event, DeliveryRoute s m host event := by
  by_cases active : s.ime.any (·.delivering) = true
  · cases found : s.ime with
    | none => simp [found] at active
    | some ime =>
      rw [found,Option.any_some] at active
      exact .inr ⟨_,_,.inputMethod found active rfl⟩
  have quiet := Bool.eq_false_iff.mpr active
  by_cases check : (s.inputs.isEmpty && !s.stopped) = true
  · cases taken : s.session.bind (·.takeScale) with
    | none => exact .inl ⟨ready.site,ready.live,ready.idle,ready.tick,quiet,fun _ => taken⟩
    | some result =>
      obtain ⟨wire,o,value⟩ := result
      simp only [Bool.and_eq_true] at check
      obtain ⟨empty,openWire⟩ := check
      exact .inr ⟨_,_,.scale quiet empty (by simpa using openWire) taken⟩
  · exact .inl ⟨ready.site,ready.live,ready.idle,ready.tick,quiet,fun h => (check h).elim⟩

/-- Failed lookahead has a pending pointer move. There is no IME work,
priority tick, busy continuation or empty-queue rescale ahead of it. -/
theorem ahead_ordinary (ahead : s.work = .ahead) (err : s.read = .error e)
    (live : s.runtime = some m) : Taking.OrdinaryAt s m := by
  obtain ⟨idle,tick,quiet⟩ := ahead_idle ahead live
  refine ⟨.inr ⟨ahead,e,err⟩,live,idle,tick,quiet,?_⟩
  intro check
  simp only [Bool.and_eq_true] at check
  have empty := List.isEmpty_iff.mp check.1
  have front := Admission.ahead_selected ahead
  simp [State.ahead,empty] at front

theorem retry_ordinary (retry : Admission.Retry b r) (live : b.1.runtime = some m) :
    Taking.OrdinaryAt b.1 m := by
  obtain ⟨ahead,_,_,_,err,_⟩ := retry
  exact ahead_ordinary ahead err live

/-- The host edits preceding delivery affect neither the machine nor
the queue of already translated inputs. -/
theorem DeliveryRoute.keeps (path : DeliveryRoute s m host event) :
    host.runtime = s.runtime ∧ host.bindings = s.bindings ∧ host.waiting = s.waiting := by
  cases path <;> exact ⟨rfl,rfl,rfl⟩

/-- A live owner is required for an actual input. Stale scale requests
and empty IME drains are handled without such a call. -/
theorem DeliveryRoute.current (path : DeliveryRoute s m host (some i)) :
    ∃ o, Taking.recipient i = some o ∧ m.state.roster.live o = true ∧
      ((∃ value, i = .scale o value) ∨
        (m.state.stopping = false ∧ m.state.windows[o]?.isSome = true ∧
          ((∃ key, i = .native o (.key key)) ∨ ∃ text, i = .native o (.text text)))) := by
  generalize eq : some i = event at path
  cases path with
  | inputMethod _ _ drained =>
    cases eq
    obtain ⟨on,o,w,_,live,slot,kind⟩ := InputMethod.State.drain_current drained
    rcases kind with ⟨_,_,_,_,_,rfl⟩ | ⟨_,rfl⟩
    · exact ⟨o,rfl,live,.inr ⟨on,by simp [slot],.inl ⟨_,rfl⟩⟩⟩
    · exact ⟨o,rfl,live,.inr ⟨on,by simp [slot],.inr ⟨_,rfl⟩⟩⟩
  | scale =>
    split at eq <;> try contradiction
    rename_i live
    cases eq
    exact ⟨_,rfl,live,.inl ⟨_,rfl⟩⟩

private def routeResult (host : State σ μ ε ρ lim) (m : Windows.Machine σ μ ε ρ lim) :
    Option (Windows.Input μ ρ) → Result (State σ μ ε ρ lim × Windows.Output μ ε)
  | none => .ok (host,{})
  | some i => host.deliver m i

/-- Both adapter paths end in this exact production call, or return an
empty report with only the adapter state updated. -/
private theorem DeliveryRoute.calls (path : DeliveryRoute s m host event) (ready : DeliveryReady s m) :
    s.run = routeResult host m event := by
  cases path with
  | @inputMethod ime next event found active drained =>
    simp only [State.run,ready.live,ready.idle,ready.tick,Bool.false_eq_true,↓reduceIte,
      found,active,drained]
    cases event <;> rfl
  | @scale wire o value quiet empty openWire taken =>
    simp only [State.run,ready.live,ready.idle,ready.tick,Bool.false_eq_true,↓reduceIte]
    cases found : s.ime
    case' some =>
      rw [found,Option.any_some] at quiet
      simp only [quiet,Bool.false_eq_true,↓reduceIte]
    all_goals
      cases current : m.state.roster.live o <;>
        simp only [empty,openWire,Bool.not_false,Bool.not_true,Bool.and_true,Bool.false_eq_true,
          ↓reduceIte,taken,current,routeResult,pure,Except.pure]

theorem DeliveryRoute.success (path : DeliveryRoute s m host event) (ready : DeliveryReady s m)
    (ok : Admission.Budget s t report) :
    (event = none ∧ t = host ∧ report = {}) ∨ ∃ i next, event = some i ∧
      host.bindings.1 m i = .ok (next,report) ∧ Committed host next report t := by
  unfold Admission.Budget at ok
  rw [path.calls ready] at ok
  cases event with
  | none => cases ok; exact .inl ⟨rfl,rfl,rfl⟩
  | some i =>
    simp only [routeResult,State.deliver,bind,Except.bind,pure,Except.pure] at ok
    split at ok <;> try contradiction
    rename_i pair call
    obtain ⟨next,out⟩ := pair
    split at ok <;> try contradiction
    rename_i done
    cases ok
    exact .inr ⟨i,next,rfl,call,done⟩

theorem DeliveryRoute.failure (path : DeliveryRoute s m host event) (ready : DeliveryReady s m)
    (failed : BudgetFailure s e) :
    ∃ i, event = some i ∧ (host.bindings.1 m i = .error e ∨ ∃ next report,
      host.bindings.1 m i = .ok (next,report) ∧ Refused host next report e) := by
  unfold BudgetFailure at failed
  rw [path.calls ready] at failed
  cases event with
  | none => cases failed
  | some i =>
    refine ⟨i,rfl,?_⟩
    simp only [routeResult,State.deliver,bind,Except.bind,pure,Except.pure] at failed
    split at failed
    · rename_i err
      cases failed
      exact .inl err
    rename_i pair call
    obtain ⟨next,out⟩ := pair
    split at failed <;> try contradiction
    rename_i err
    cases failed
    exact .inr ⟨next,out,call,refused err⟩

/-- The selector chose to inspect another packet before the queued move. -/
def Lookahead (s : State σ μ ε ρ lim) : Prop := s.work = .ahead

/-- An error from lookahead is the error from the original budget.
The read error need not agree with this error. -/
theorem Lookahead.failed (ahead : Lookahead b.1) (failed : iteration b = .error e)
    (live : b.1.runtime = some m) :
    (∃ o p rest, b.1.waiting = .native o (.pointer p) :: rest ∧ p.action = .move) ∧
      Taking.OrdinaryAt b.1 m ∧ Taking.Failed b.1 m e := by
  unfold Lookahead at ahead
  have kind : Admission.InputWork b.1 := .inr (.inr (.inr (.inr ahead)))
  rcases Admission.input_failed kind failed with ⟨filter,_⟩ | ⟨read,_⟩ | ⟨_,⟨err,bad⟩,budget⟩
  · rw [ahead] at filter
    contradiction
  · rw [ahead] at read
    contradiction
  have ordinary := ahead_ordinary ahead bad live
  exact ⟨(ahead_front (Admission.ahead_selected ahead)).2.2,ordinary,ordinary.failure budget⟩

end RuntimeBudget

/-! ## Local XDND transitions -/

namespace DropGuard

variable {s t : State σ μ ε ρ lim} {m next : Windows.Machine σ μ ε ρ lim}
  {wire after : MultiSession.State lim} {o : Owner} {targets : Route.FileTargets μ lim}
  {d : FileDrop.Drop lim} {e : Error}
  {b : Batch σ μ ε ρ lim} {r : ForInStep (Batch σ μ ε ρ lim)}

/-- A presentation change requires one repair before any normal drive. -/
def Repairing (s : State σ μ ε ρ lim) : Prop := s.repairDrops = true

/-- A drive requires a wire and a settled application, before checking
the profile or looking up the current file handler. -/
theorem Driving.ready (kind : Driving s) :
    ∃ wire m, s.session = some wire ∧ s.runtime = some m ∧ m.busy = false := by
  have choice (p : Prop) [Decidable p] (a b : Work) :
      ((if p then a else b) = Work.dropDrive) ↔
        (p ∧ a = .dropDrive) ∨ (¬p ∧ b = .dropDrive) := by
    by_cases h : p <;> simp [h]
  unfold Driving at kind
  cases hs : s.session with
  | none => simp [State.work,hs,Id.run,pure,choice] at kind
  | some wire =>
    cases hr : s.runtime with
    | none => simp [State.work,hs,hr,Id.run,pure,choice] at kind
    | some m =>
      refine ⟨wire,m,rfl,rfl,?_⟩
      cases ha : s.actions
      case' cons job rest => cases job
      all_goals simp [State.work,hs,hr,ha,Id.run,pure,choice] at kind
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,busy,_⟩ := kind
      exact busy

/-- The same snapshot is used by the receiver and fileDrop. Delivery
already entails a handler at the foremost owner, so rechecking cannot
take the defensive stale-target error. -/
theorem drive_queued {repair : Bool} (live : m.fileTargets o = some targets)
    (call : wire.driveXdnd o targets repair = some (after,some d)) :
    ∃ next, m.fileDrop o d = some next := by
  obtain ⟨_,_,_,_,_,_,done,_⟩ := wire.driveXdnd_completed _ _ _ _ _ call
  obtain ⟨_,_,_,_,_,_,front,accepted,_⟩ := done
  change DragDrop.front targets.tree d.position = some d.target at front
  change targets.accepts d.target .files = true at accepted
  have present : (targets.handler d.target).isSome = true := by
    simpa [Route.FileTargets.accepts] using accepted
  obtain ⟨handler,registered⟩ := Option.isSome_iff_exists.mp present
  have hit : FileDrop.targetAt targets.tree targets.accepts d.position = some d.target := by
    simp [FileDrop.targetAt,DragDrop.targetAt,front,accepted]
  simp [Windows.Machine.fileDrop,live,Route.FileTargets.deliver,hit,registered]

/-- A complete delivery as observed in the actual scheduler. -/
structure Delivered (s t : State σ μ ε ρ lim) (m next : Windows.Machine σ μ ε ρ lim)
    (o : Owner) (d : FileDrop.Drop lim) : Prop where
  live : s.runtime = some m
  enabled : s.acceptsDrops = true
  normal : s.repairDrops = false
  call : ∃ wire after targets, s.session = some wire ∧ t.session = some after ∧
    m.fileTargets o = some targets ∧ wire.driveXdnd o targets false = some (after,some d)
  queued : m.fileDrop o d = some next
  installed : t.runtime = some next

/-- Withdrawal covers both policy denial and missing or stale targets.
A repair with no transition schedules the next, ordinary attempt. -/
def Untouched (s t : State σ μ ε ρ lim) : Prop :=
  t.runtime = s.runtime ∧ t.repairDrops = false ∧ ∃ wire m, s.session = some wire ∧
    s.runtime = some m ∧ ((wire.xdndOwner? = none ∧ t.session = some wire ∧ t.driveDrops = false) ∨
    ∃ o, wire.xdndOwner? = some o ∧
      (((s.acceptsDrops = false ∨ m.fileTargets o = none) ∧ ∃ after,
        wire.setXdnd o false = .ok after ∧ t.session = some after ∧ t.driveDrops = false) ∨
      (s.acceptsDrops = true ∧ ∃ targets, m.fileTargets o = some targets ∧
        ((wire.driveXdnd o targets s.repairDrops = none ∧ t.session = some wire ∧
            t.driveDrops = s.repairDrops) ∨
          ∃ after, wire.driveXdnd o targets s.repairDrops = some (after,none) ∧
            t.session = some after ∧ t.driveDrops = true))))

private theorem drive_success (ok : s.dropDrive = .ok t) :
    Untouched s t ∨ ∃ m next o d, Delivered s t m next o d := by
  simp only [State.dropDrive,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i wire session
  split at ok <;> try contradiction
  rename_i m live
  cases owner : wire.xdndOwner? with
  | none =>
    simp only [owner] at ok
    cases ok
    exact .inl ⟨rfl,rfl,wire,m,session,live,.inl ⟨owner,session,rfl⟩⟩
  | some o =>
    simp only [owner] at ok
    cases gate : (if s.acceptsDrops then m.fileTargets o else none) with
    | none =>
      simp only [gate] at ok
      split at ok <;> try contradiction
      rename_i after disabled
      cases ok
      refine .inl ⟨rfl,rfl,wire,m,session,live,.inr ⟨o,owner,
        .inl ⟨?_,after,disabled,rfl,rfl⟩⟩⟩
      split at gate
      · exact .inr gate
      · exact .inl (Bool.eq_false_iff.mpr (by assumption))
    | some targets =>
      simp only [gate] at ok
      split at gate <;> try contradiction
      rename_i enabled
      cases sent : wire.driveXdnd o targets s.repairDrops with
      | none =>
        simp only [sent] at ok
        cases ok
        exact .inl ⟨rfl,rfl,wire,m,session,live,.inr ⟨o,owner,
          .inr ⟨enabled,targets,gate,.inl ⟨sent,session,rfl⟩⟩⟩⟩
      | some pair =>
        obtain ⟨after,delivery⟩ := pair
        cases delivery with
        | none =>
          simp only [sent] at ok
          cases ok
          exact .inl ⟨rfl,rfl,wire,m,session,live,.inr ⟨o,owner,
            .inr ⟨enabled,targets,gate,.inr ⟨after,sent,rfl,rfl⟩⟩⟩⟩
        | some d =>
          simp only [sent] at ok
          split at ok <;> try contradiction
          rename_i next queued
          cases ok
          cases repair : s.repairDrops with
          | true =>
            rw [repair] at sent
            cases wire.driveXdnd_repair _ _ _ _ sent
          | false =>
            rw [repair] at sent
            exact .inr ⟨m,next,o,d,live,enabled,repair,⟨wire,after,targets,session,rfl,gate,sent⟩,
              queued,rfl⟩

theorem Driving.success (kind : Driving b.1) (ok : iteration b = .ok r) :
    r = .yield (r.value.1,b.2) ∧ (Untouched b.1 r.value.1 ∨
      ∃ m next o d, Delivered b.1 r.value.1 m next o d) := by
  unfold Driving at kind
  simp only [iteration,kind,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i call
  cases ok
  exact ⟨rfl,drive_success call⟩

/-- The only possible error while driving a drop is a failed
withdrawal. Missing wire and runtime are excluded by scheduler
selection. The target cannot change between completion and queueing. -/
theorem Driving.failed (kind : Driving b.1) (failed : iteration b = .error e) :
    ∃ wire m o, b.1.session = some wire ∧ b.1.runtime = some m ∧ wire.xdndOwner? = some o ∧
      (b.1.acceptsDrops = false ∨ m.fileTargets o = none) ∧ wire.setXdnd o false = .error e := by
  obtain ⟨wire,m,session,live,_⟩ := kind.ready
  unfold Driving at kind
  simp only [iteration,kind,State.dropDrive,session,live,bind,Except.bind,pure,Except.pure,
    throw,throwThe,MonadExceptOf.throw] at failed
  split at failed <;> try contradiction
  rename_i error call
  cases failed
  split at call <;> try contradiction
  rename_i o owner
  have failed := call
  cases gate : (if b.1.acceptsDrops then m.fileTargets o else none) with
  | none =>
    simp only [gate] at failed
    split at failed <;> try contradiction
    rename_i disabled
    cases failed
    refine ⟨wire,m,o,session,live,owner,?_,disabled⟩
    split at gate
    · exact .inr gate
    · exact .inl (Bool.eq_false_iff.mpr (by assumption))
  | some targets =>
    simp only [gate] at failed
    split at gate <;> try contradiction
    split at failed <;> try contradiction
    rename_i after delivery sent
    cases delivery with
    | none => contradiction
    | some d =>
      obtain ⟨next,queued⟩ := drive_queued gate sent
      simp [queued] at failed

theorem Delivered.allowed {cfg : Windows.Restricted.Profile}
    (h : Delivered s t m next o d) (fixed : s.profile? = some cfg) :
    Capability.dragDrop ∈ cfg.policy.grants :=
  Classical.byContradiction fun denied =>
    absurd h.enabled (by simp [disabled fixed denied])

theorem Delivered.not_repair (h : Delivered s t m next o d) : ¬ Repairing s := by
  simp [Repairing,h.normal]

/-- The exact mapped window, selection origin, current file handlers
and the clock used for the transfer deadline are from the same drive. -/
theorem Delivered.origin (h : Delivered s t m next o d) :
    ∃ wire targets slot before event ticket, s.session = some wire ∧
      m.fileTargets o = some targets ∧ wire.xdndOwner? = some o ∧ wire.lookup o = some slot ∧
      Xdnd.Delivered ⟨⟨o,slot.window⟩,targets.tree,targets.accepts,wire.drops.now,lim.activationWindow⟩
        before event d ticket ∧ XdndPeer.Origin lim ticket := by
  obtain ⟨wire,after,targets,session,_,found,sent⟩ := h.call
  obtain ⟨owner,slot,before,event,ticket,lookup,done,origin⟩ :=
    wire.driveXdnd_completed _ _ _ _ _ sent
  exact ⟨wire,targets,slot,before,event,ticket,session,found,owner,lookup,done,origin⟩

/-- The owner is live and open. Exactly one retry with the current
handler's message is installed. Its activation and task fields are empty.
The machine is now busy and its application state is unchanged. -/
theorem Delivered.current (h : Delivered s t m next o d) :
    m.busy = false ∧ m.state.stopping = false ∧ m.state.roster.live o = true ∧
      (∃ w, m.state.windows[o]? = some w ∧ w.closing = false) ∧
      next.state = m.state ∧ next.busy = true ∧
      ∃ targets handler, m.fileTargets o = some targets ∧
        DragDrop.front targets.tree d.position = some d.target ∧
        targets.handler d.target = some handler ∧
        next.todo = [(o,.retry [⟨handler ⟨d.target.id,d.position,d.payload.files⟩,none,none⟩])] := by
  obtain ⟨same,targets,msg,found,accepted,queue⟩ := m.fileDrop_queued _ _ _ h.queued
  obtain ⟨front,_,handler,registered,rfl⟩ := targets.deliver_some _ _ accepted
  have checked := found
  simp only [Windows.Machine.fileTargets,bind,Option.bind_eq_some_iff] at checked
  obtain ⟨_,active,w,slot,_,opened,_⟩ := checked
  simp [guard] at active opened
  exact ⟨active.1,active.2.1,active.2.2,⟨w,slot,opened⟩,same,by simp [Windows.Machine.busy,queue],
    targets,handler,found,front,registered,queue⟩

/-- The write phase, including a full display buffer, never invokes
fileDrop. A fitted packet can update the session and the byte stream. -/
theorem Writing.unchanged (kind : Writing b.1) (ok : iteration b = .ok r) :
    r.value.1.runtime = b.1.runtime ∧ r.value.2.2 = b.2.2 := by
  unfold Writing at kind
  simp only [iteration,kind,bind,Except.bind,pure,Except.pure,throw,throwThe,
    MonadExceptOf.throw] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; exact ⟨rfl,rfl⟩)

end DropGuard

/-! ## Selection handoff from the application slot -/

namespace SlotTransfer

open Windows.History

variable {s : State σ μ ε ρ lim} {m : Windows.Machine σ μ ε ρ lim}
  {wire w : MultiSession.State lim} {o : Owner} {r : Commands.Receipt μ ε}
  {tag now : Nat} {ledger : Activation.State} {e : Error}
  {b : Batch σ μ ε ρ lim} {result : ForInStep (Batch σ μ ε ρ lim)}

/-- The branch is selected only after the machine has settled, with
either an available wire or a response ready for collection. -/
structure Selected (s : State σ μ ε ρ lim) (wire : MultiSession.State lim)
    (m : Windows.Machine σ μ ε ρ lim) (o : Owner) (r : Commands.Receipt μ ε) : Prop where
  kind : s.handlingSlot
  session : s.session = some wire
  runtime : s.runtime = some m
  idle : m.busy = false
  slot : m.clipboard = some (o,r)
  ready : if s.awaiting then wire.selections.completion.isSome = true
    else wire.selections.available = true

theorem selected (kind : s.handlingSlot) : ∃ wire m o r, Selected s wire m o r := by
  have choice (p : Prop) [Decidable p] (a b : Work) :
      ((if p then a else b) = Work.clipboard) ↔
        (p ∧ a = .clipboard) ∨ (¬p ∧ b = .clipboard) := by
    by_cases h : p <;> simp [h]
  have work := kind
  unfold State.handlingSlot at work
  cases hs : s.session with
  | none => simp [State.work,hs,Id.run,pure,choice] at work
  | some wire =>
    cases hr : s.runtime with
    | none => simp [State.work,hs,hr,Id.run,pure,choice] at work
    | some m =>
      cases ha : s.actions
      case' cons job rest => cases job
      all_goals cases scope : m.scope
      all_goals simp [State.work,hs,hr,ha,scope,Id.run,pure,choice] at work
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,busy,_,slot,ready⟩ := work
      obtain ⟨⟨o,r⟩,stored⟩ := Option.isSome_iff_exists.mp slot
      refine ⟨wire,m,o,r,kind,hs,hr,busy,stored,?_⟩
      unfold State.awaiting
      rcases ready with ⟨wait,done⟩ | ⟨wait,free⟩ <;> simp [wait] <;> assumption

/-- And the class-only branch never sees a scoped machine. -/
theorem unscoped (kind : s.handlingSlot) : ∃ m, s.runtime = some m ∧ m.scope = none := by
  have choice (p : Prop) [Decidable p] (a b : Work) :
      ((if p then a else b) = Work.clipboard) ↔
        (p ∧ a = .clipboard) ∨ (¬p ∧ b = .clipboard) := by
    by_cases h : p <;> simp [h]
  have work := kind
  unfold State.handlingSlot at work
  cases hs : s.session with
  | none => simp [State.work,hs,Id.run,pure,choice] at work
  | some wire =>
    cases hr : s.runtime with
    | none => simp [State.work,hs,hr,Id.run,pure,choice] at work
    | some m =>
      refine ⟨m,rfl,?_⟩
      cases ha : s.actions
      case' cons job rest => cases job
      all_goals cases scope : m.scope
      all_goals first | rfl | simp [State.work,hs,hr,ha,scope,Id.run,pure,choice] at work

/-- Only a scoped machine with a full slot takes the scoped branch. -/
theorem granting (kind : s.granting) : ∃ wire m o r, s.session = some wire ∧ s.runtime = some m ∧
    m.busy = false ∧ m.clipboard = some (o,r) ∧ m.scope.isSome = true ∧
    (s.awaiting = true → wire.selections.completion.isSome = true) := by
  have choice (p : Prop) [Decidable p] (a b : Work) :
      ((if p then a else b) = Work.grant) ↔
        (p ∧ a = .grant) ∨ (¬p ∧ b = .grant) := by
    by_cases h : p <;> simp [h]
  unfold State.granting at kind
  cases hs : s.session with
  | none => simp [State.work,hs,Id.run,pure,choice] at kind
  | some wire =>
    cases hr : s.runtime with
    | none => simp [State.work,hs,hr,Id.run,pure,choice] at kind
    | some m =>
      cases ha : s.actions
      case' cons job rest => cases job
      all_goals cases scope : m.scope
      all_goals simp [State.work,hs,hr,ha,scope,Id.run,pure,choice] at kind
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,busy,_,slot,ready⟩ := kind
      obtain ⟨⟨o,r⟩,stored⟩ := Option.isSome_iff_exists.mp slot
      refine ⟨wire,m,o,r,rfl,rfl,busy,stored,by rw [scope]; rfl,fun wait => ?_⟩
      unfold State.awaiting at wait
      rcases ready with ⟨_,done⟩ | ⟨free,_⟩
      · exact done
      · rw [free] at wait; contradiction

/-- The selected branch installs the actual returned wire, leaves the
same slot and tag, and appends an empty output placeholder. -/
theorem Selected.install (h : Selected b.1 wire m o r) (fresh : b.1.awaiting = false)
    (call : b.1.submit wire m o r = .ok w) :
    ∃ t, iteration b = .ok (.yield (t,b.2.1,b.2.2.1.push (Installation.disclosed {}),b.2.2.2)) ∧
      t.session = some w ∧ t.runtime = some m ∧ t.selectionTag = b.1.selectionTag ∧
      t.awaiting = true := by
  unfold State.awaiting at fresh
  have kind := h.kind
  unfold State.handlingSlot at kind
  refine ⟨{b.1 with session := some w,submitted := true},?_,rfl,h.runtime,rfl,rfl⟩
  simp only [iteration,kind,State.clipboard,h.session,h.runtime,h.slot,bind,Except.bind,
    pure,Except.pure,fresh,Bool.false_eq_true,↓reduceIte,call]
  cases fixed : b.1.profile? <;> simp only [State.selectionOutput,fixed,Option.isNone_none,
    Option.isNone_some,Bool.false_eq_true,↓reduceIte,Array.map_empty] <;> rfl

/-- A copy must pass the live authorization and text checks. The two
legacy read paths use a common wire operation but carry distinct
decisions and capabilities. -/
inductive Operation (ledger : Activation.State) : Commands.Request μ ε → SelectionWire.Command lim → Prop where
  | write {act text payload} (check : Clipboard.write lim ledger act text = .ok payload) :
      Operation ledger (.privileged act (.clipboardWrite text)) (.claim payload)
  | read (k : String → μ) : Operation ledger (.clipboardRead k) (.read .utf8)
  | field (ticket : Nat) : Operation ledger (.fieldPaste ticket) (.read .utf8)

private def wireCommand : Clipboard.Request μ lim → SelectionWire.Command lim
  | .copy payload => .claim payload
  | .paste _ | .fieldPaste _ => .read .utf8

private theorem projected {req : Commands.Request μ ε} {action : Clipboard.Request μ lim}
    (ok : Clipboard.request lim ledger req = .ok (some action)) :
    Operation ledger req (wireCommand action) := by
  cases req <;> try (solve | cases ok)
  case privileged act op =>
    cases op <;> try (solve | cases ok)
    simp only [Clipboard.request,bind,Except.bind,pure,Except.pure] at ok
    split at ok <;> try contradiction
    rename_i check
    cases ok
    exact .write check
  case clipboardRead => cases ok; exact .read _
  case fieldPaste => cases ok; exact .field _

/-- The exact operation at the session boundary before considering its
outcome. A stored retired window cannot pass the live-owner check. -/
structure Checked (m : Windows.Machine σ μ ε ρ lim) (o : Owner) (r : Commands.Receipt μ ε)
    (now : Nat) (ledger : Activation.State) (command : SelectionWire.Command lim) : Prop where
  live : m.state.roster.live o = true
  stored : ledger? m o = some ledger
  operation : Operation (ledger.tick lim now) r.request command

theorem begin_iff :
    beginSelection wire m o r tag now = .ok w ↔
      ∃ ledger command, Checked m o r now ledger command ∧
        wire.submitSelection o tag .clipboard command = .ok w := by
  constructor
  · intro ok
    simp only [beginSelection,bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at ok
    split at ok <;> try contradiction
    rename_i win owner
    obtain ⟨stored,live⟩ := Option.filter_eq_some_iff.mp owner
    split at ok <;> try contradiction
    rename_i reply check
    cases reply with
    | none => contradiction
    | some action =>
      refine ⟨_,_,⟨live,Option.map_eq_some_iff.mpr ⟨win,stored,rfl⟩,projected check⟩,?_⟩
      cases action <;> exact ok
  · rintro ⟨ledger,cmd,⟨live,stored,operation⟩,call⟩
    obtain ⟨win,present,rfl⟩ := Option.map_eq_some_iff.mp stored
    obtain ⟨request,decision⟩ := r
    change Operation _ decision cmd at operation
    simp only [beginSelection,present,live,Option.filter_some,↓reduceIte,bind,Except.bind]
    cases operation with
    | write check => simpa only [Clipboard.request,check,bind,Except.bind,pure,Except.pure] using call
    | read | field => exact call

/-- Profile admission is independent of token freshness. Classification
uses the decision, including the ticket of a synthetic paste. -/
def Granted (s : State σ μ ε ρ lim) (r : Commands.Receipt μ ε) : Prop :=
  ∀ cfg, s.profile? = some cfg → ∃ cap, Capability.receipt r = some cap ∧ cap ∈ cfg.policy.grants

theorem Granted.call (allowed : Granted s r) :
    s.submit wire m o r = beginSelection wire m o r s.selectionTag (s.now-s.epoch) := by
  cases fixed : s.profile? with
  | none => simp only [State.submit,fixed]; rfl
  | some cfg =>
    obtain ⟨cap,found,permitted⟩ := allowed cfg fixed
    simp only [State.submit,fixed,found,Capability.Policy.check,permitted,↓reduceIte,
      State.selectionTag]

/-- Both directions retain the exact wire command and return value.
In particular, successfully checking a token is insufficient if the
transport cannot accept the transaction. -/
theorem submit_iff :
    s.submit wire m o r = .ok w ↔ Granted s r ∧ ∃ ledger command,
      Checked m o r (s.now-s.epoch) ledger command ∧
      wire.submitSelection o s.selectionTag .clipboard command = .ok w := by
  constructor
  · intro call
    exact ⟨fun _ fixed => (submit_checked fixed call).1,begin_iff.mp (submit_begin call)⟩
  · rintro ⟨allowed,checked⟩
    rw [allowed.call]
    exact begin_iff.mpr checked

/-- The inclusive deadline is measured against the larger of the stored
clock and the elapsed host sample. Tick is applied to a copy. -/
theorem Checked.write {payload : Clipboard.Payload lim}
    (h : Checked m o r now ledger (.claim payload)) :
    ∃ act text time, r.request = .privileged act (.clipboardWrite text) ∧
      Capability.receipt r = some .clipboardWrite ∧
      (ledger.tick lim now).accepts lim act = true ∧ ledger.Recorded act time ∧
      time ≤ max ledger.now now ∧ max ledger.now now ≤ time + lim.activationWindow ∧
      payload.text = text ∧ payload.bytes = Utf8.encode text := by
  obtain ⟨command,req⟩ := r
  obtain ⟨_,_,op⟩ := h
  change Operation _ req _ at op
  cases op with
  | write check =>
    obtain ⟨accepted,exactText⟩ := Clipboard.write_ok _ _ _ _ check
    obtain ⟨time,recorded,lo,hi⟩ := (Activation.State.accepts_iff ..).mp accepted
    refine ⟨_,_,time,rfl,rfl,accepted,ledger.tick_recorded _ _ recorded,lo,hi,exactText,?_⟩
    rw [← exactText,payload.exact]

/-- Program reads and field pastes have distinct authorizations. Neither
legacy request carries a user activation. -/
theorem Checked.read (h : Checked m o r now ledger (.read .utf8)) :
    ((∃ k, r.request = .clipboardRead k) ∧ Capability.receipt r = some .clipboardRead) ∨
    ((∃ ticket, r.request = .fieldPaste ticket) ∧ Capability.receipt r = some .fieldPaste) := by
  obtain ⟨command,req⟩ := r
  obtain ⟨_,_,op⟩ := h
  change Operation _ req _ at op
  cases op with
  | read => exact .inl ⟨⟨_,rfl⟩,rfl⟩
  | field => exact .inr ⟨⟨_,rfl⟩,rfl⟩

/-- Projection errors arise only for copies. They distinguish a denied
activation from an oversized UTF-8 payload. A backward sample cannot
extend the original record's deadline. -/
theorem request_failed {req : Commands.Request μ ε}
    (failed : Clipboard.request lim (ledger.tick lim now) req = .error e) :
    ∃ act text, req = .privileged act (.clipboardWrite text) ∧
      (((ledger.tick lim now).accepts lim act = false ∧ e = Cmd.denied) ∨
        ((ledger.tick lim now).accepts lim act = true ∧ lim.clipboard < text.utf8ByteSize ∧
          e = .limitExceeded .clipboard text.utf8ByteSize lim.clipboard)) := by
  cases req <;> try (solve | cases failed)
  rename_i act op
  cases op <;> try (solve | cases failed)
  rename_i text
  refine ⟨act,text,rfl,?_⟩
  cases allowed : (ledger.tick lim now).accepts lim act with
  | false =>
    simp only [Clipboard.request,Clipboard.write,allowed,Bool.not_false,↓reduceIte,
      bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at failed
    cases failed
    exact .inl ⟨rfl,rfl⟩
  | true =>
    by_cases fits : text.utf8ByteSize ≤ lim.clipboard
    · have size : (Utf8.encode text).size ≤ lim.clipboard := fits
      have valid : Utf8.validate (Utf8.encode text) = true :=
        (Utf8.validate_iff _).mpr (by rw [Utf8.decode_encode])
      simp [Clipboard.request,Clipboard.write,allowed,Limits.check,Limits.get,fits,Clipboard.decode,
        size,valid,bind,Except.bind,pure,Except.pure] at failed
    · simp [Clipboard.request,Clipboard.write,allowed,Limits.check,Limits.get,fits,bind,Except.bind] at failed
      exact .inr ⟨rfl,Nat.lt_of_not_le fits,failed.symm⟩

/-- Failure at the live window check, request projection or actual wire
submission. Even a local conversion is an operation at this boundary. -/
inductive BeginFailure (wire : MultiSession.State lim) (m : Windows.Machine σ μ ε ρ lim)
    (o : Owner) (r : Commands.Receipt μ ε) (tag now : Nat) : Error → Prop where
  | retired (gone : m.state.windows[o]? = none ∨ m.state.roster.live o = false) :
      BeginFailure wire m o r tag now (.notFound "retired clipboard window")
  | invalid {ledger e : _} (live : m.state.roster.live o = true) (stored : ledger? m o = some ledger)
      (check : Clipboard.request lim (ledger.tick lim now) r.request = .error e) :
      BeginFailure wire m o r tag now e
  | unexpected {ledger : _} (live : m.state.roster.live o = true) (stored : ledger? m o = some ledger)
      (check : Clipboard.request lim (ledger.tick lim now) r.request = .ok none) :
      BeginFailure wire m o r tag now (.invalidArgument "unexpected clipboard request")
  | transport {ledger command e : _} (checked : Checked m o r now ledger command)
      (wireError : wire.submitSelection o tag .clipboard command = .error e) :
      BeginFailure wire m o r tag now e

theorem begin_failed (failed : beginSelection wire m o r tag now = .error e) :
    BeginFailure wire m o r tag now e := by
  simp only [beginSelection,bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at failed
  split at failed
  · rename_i win owner
    obtain ⟨stored,live⟩ := Option.filter_eq_some_iff.mp owner
    have found : ledger? m o = some win.host.route.activation := Option.map_eq_some_iff.mpr ⟨win,stored,rfl⟩
    split at failed
    · rename_i check
      cases failed
      exact .invalid live found check
    rename_i reply check
    cases reply with
    | none =>
      cases failed
      exact .unexpected live found check
    | some action =>
      refine .transport ⟨live,found,projected check⟩ ?_
      cases action <;> exact failed
  · rename_i missing
    cases failed
    apply BeginFailure.retired
    cases stored : m.state.windows[o]? with
    | none => exact .inl rfl
    | some win =>
      exact .inr (Bool.eq_false_iff.mpr fun live =>
        missing win (Option.filter_eq_some_iff.mpr ⟨stored,live⟩))

/-- An immediate profile refusal precedes any access to the ledger or
selection adapter. Otherwise the error is from the ordinary live checks. -/
inductive Refusal (s : State σ μ ε ρ lim) (wire : MultiSession.State lim)
    (m : Windows.Machine σ μ ε ρ lim) (o : Owner) (r : Commands.Receipt μ ε) : Error → Prop where
  | denied {cfg} (fixed : s.profile? = some cfg) (absent : Capability.receipt r = none) :
      Refusal s wire m o r (.invalidArgument "denied clipboard request")
  | missing {cfg cap} (fixed : s.profile? = some cfg) (kind : Capability.receipt r = some cap)
      (off : cap ∉ cfg.policy.grants) : Refusal s wire m o r (Windows.Restricted.reason cap)
  | checked {e : _} (allowed : Granted s r)
      (failed : BeginFailure wire m o r s.selectionTag (s.now-s.epoch) e) :
      Refusal s wire m o r e

theorem submit_failed (failed : s.submit wire m o r = .error e) : Refusal s wire m o r e := by
  by_cases allowed : Granted s r
  · rw [allowed.call] at failed
    exact .checked allowed (begin_failed failed)
  cases fixed : s.profile? with
  | none => exact (allowed (by simp [Granted,fixed])).elim
  | some cfg =>
    cases kind : Capability.receipt r with
    | none =>
      simp [State.submit,fixed,kind,throw,throwThe,MonadExceptOf.throw,bind,Except.bind] at failed
      exact failed ▸ Refusal.denied fixed kind
    | some cap =>
      have off : cap ∉ cfg.policy.grants := fun grant =>
        allowed (by simp [Granted,fixed,kind,grant])
      simp [State.submit,fixed,kind,Capability.Policy.check,off,throw,throwThe,MonadExceptOf.throw,bind,Except.bind] at failed
      exact failed ▸ Refusal.missing fixed kind off

/-- No new submission can be selected while cleanup occupies the wire.
A previously submitted result may still be ready for collection. -/
theorem Selected.available (h : Selected s wire m o r) (fresh : s.awaiting = false) :
    wire.selections.available = true := by simpa [fresh] using h.ready

/-- The scheduler can fail after a fresh submission attempt only on the
refusal path. The later error need not be the initial refusal reason. -/
theorem Selected.failed (h : Selected b.1 wire m o r) (fresh : b.1.awaiting = false)
    (failed : iteration b = .error e) :
    ∃ reason, b.1.submit wire m o r = .error reason ∧ Refusal b.1 wire m o r reason := by
  cases sub : b.1.submit wire m o r with
  | error reason => exact ⟨_,rfl,submit_failed sub⟩
  | ok w =>
    obtain ⟨_,ok,_⟩ := h.install fresh sub
    rw [failed] at ok
    contradiction

/-- A checked operation always identifies the decision used for the
profile check, including the field ticket on the shared read wire. -/
theorem Checked.classified {command : SelectionWire.Command lim}
    (h : Checked m o r now ledger command) :
    (∃ payload, command = .claim payload ∧ Capability.receipt r = some .clipboardWrite) ∨
      (command = .read .utf8 ∧ (Capability.receipt r = some .clipboardRead ∨
        Capability.receipt r = some .fieldPaste)) := by
  obtain ⟨original,req⟩ := r
  obtain ⟨_,_,op⟩ := h
  change Operation _ req command at op
  cases op with
  | write => exact .inl ⟨_,rfl,rfl⟩
  | read => exact .inr ⟨rfl,.inl rfl⟩
  | field => exact .inr ⟨rfl,.inr rfl⟩

/-! ## Completion of a settled clipboard slot -/

variable {answer : Result (SelectionWire.Value lim)} {next : Windows.Machine σ μ ε ρ lim}
  {failure : Option Error} {edit : Change μ lim}

/-- Which result constructors belong to this decision. A paste ticket
is attached to the decision, never reconstructed from the command. -/
def Compatible (req : Commands.Request μ ε) (v : SelectionWire.Value lim) : Prop :=
  (∃ act text, req = .privileged act (.clipboardWrite text) ∧ v = .owned) ∨
  (∃ k payload, req = .clipboardRead k ∧ v = .text payload) ∨
  (∃ ticket payload, req = .fieldPaste ticket ∧ v = .text payload)

/-- Keep the original result even if retirement supersedes its error.
A cancellation, timeout or immediate refusal keeps its own reason on
a live generation. An incompatible successful value is a protocol error. -/
inductive Rejection (m : Windows.Machine σ μ ε ρ lim) (o : Owner) (r : Commands.Receipt μ ε) :
    Result (SelectionWire.Value lim) → Error → Prop where
  | retired {answer : _} (gone : m.state.roster.live o = false) :
      Rejection m o r answer (.notFound "retired clipboard owner")
  | refused {e : _} (live : m.state.roster.live o = true) : Rejection m o r (.error e) e
  | mismatch {value} (live : m.state.roster.live o = true)
      (wrong : ¬ Compatible r.request value) :
      Rejection m o r (.ok value) (.protocol "X11" "mismatched clipboard result")

/-- On failure a field request still uses the ticketed completion API. -/
def emptyEdit (o : Owner) (r : Commands.Receipt μ ε) : Change μ lim :=
  if r.request.ticket?.isSome then .paste o none else .clipboard o none

/-- A successful read during shutdown clears the slot without queueing
the continuation. A still running owner gets one ordinary input. -/
def afterRead (m : Windows.Machine σ μ ε ρ lim) (o : Owner) (i : HostInput μ ρ) :
    Windows.Machine σ μ ε ρ lim :=
  if m.state.stopping then {m with clipboard := none}
  else {m with clipboard := none,todo := [(o,i)]}

/-- The original slot and raw result determine the exact operation
recorded in the application history, before any subsequent resume. -/
inductive Completion (m : Windows.Machine σ μ ε ρ lim) (o : Owner) (r : Commands.Receipt μ ε) :
    Result (SelectionWire.Value lim) → Change μ lim → Windows.Machine σ μ ε ρ lim →
    Option Error → Prop where
  | rejected {answer e : _} (why : Rejection m o r answer e) :
      Completion m o r answer (emptyEdit o r) {m with clipboard := none} (some (Clipboard.told r.request e))
  | owned {act text} (live : m.state.roster.live o = true)
      (ask : r.request = .privileged act (.clipboardWrite text)) :
      Completion m o r (.ok .owned) (.clipboard o none) {m with clipboard := none} none
  | read {k payload} (live : m.state.roster.live o = true) (ask : r.request = .clipboardRead k) :
      Completion m o r (.ok (.text payload)) (.clipboard o (some (k payload.text)))
        (afterRead m o (.retry [⟨k payload.text,none,none⟩])) none
  | field {ticket payload} (live : m.state.roster.live o = true) (ask : r.request = .fieldPaste ticket) :
      Completion m o r (.ok (.text payload)) (.paste o (some payload.text))
        (afterRead m o (.pasted ticket payload.text)) none

theorem Completion.keeps (h : Completion m o r answer edit next failure) :
    next.state = m.state ∧ next.clipboard = none ∧ next.waiting = m.waiting ∧
      next.pastes = m.pastes ∧
      (m.state.stopping = true → next = {m with clipboard := none}) ∧
      (m.state.roster.live o = false → next = {m with clipboard := none}) := by
  cases h <;> cases st : m.state.stopping <;> simp_all [afterRead,Windows.Machine.waiting]

private theorem Rejection.check (why : Rejection m o r answer e) :
    let checked := if m.state.roster.live o then answer else .error (.notFound "retired clipboard owner")
    if r.request.ticket?.isSome then fieldText checked = .error e
    else delivery r.request checked = .error e := by
  cases why with
  | retired gone => simp only [gone,Bool.false_eq_true,↓reduceIte]; split <;> rfl
  | refused live => simp only [live,↓reduceIte]; split <;> rfl
  | @mismatch value live wrong =>
    simp only [live,↓reduceIte]
    generalize eq : r.request = req at wrong ⊢
    cases value <;> cases req
    all_goals first | rfl | (solve | simp [Compatible] at wrong) | (rename_i act op; cases op <;> first | rfl | simp [Compatible] at wrong)

private theorem Selected.clear (h : Selected s wire m o r) :
    m.completeClipboard o none = .ok {m with clipboard := none} := by
  simp [Windows.Machine.completeClipboard,h.slot,h.idle,pure,Except.pure]

private theorem Selected.release (h : Selected s wire m o r) {ticket : Nat}
    (ask : r.request.ticket? = some ticket) :
    m.completePaste o none = .ok {m with clipboard := none} := by
  simp [Windows.Machine.completePaste,h.slot,ask,h.clear,bind,Except.bind,pure,Except.pure]

private theorem Selected.read (h : Selected s wire m o r) (live : m.state.roster.live o = true)
    (msg : μ) :
    m.completeClipboard o (some msg) = .ok (afterRead m o (.retry [⟨msg,none,none⟩])) := by
  cases stopping : m.state.stopping <;>
    simp [Windows.Machine.completeClipboard,afterRead,h.slot,h.idle,live,stopping,pure,Except.pure]
  show (if m.state.roster.live o = true then Except.ok _ else Except.error _) = _
  rw [live]
  rfl

private theorem Selected.paste (h : Selected s wire m o r) (live : m.state.roster.live o = true)
    {ticket : Nat} (ask : r.request.ticket? = some ticket) (text : String) :
    m.completePaste o (some text) = .ok (afterRead m o (.pasted ticket text)) := by
  cases stopping : m.state.stopping <;>
    simp [Windows.Machine.completePaste,afterRead,h.slot,ask,h.clear,live,stopping,bind,Except.bind,
      pure,Except.pure]
  show (if m.state.roster.live o = true then Except.ok _ else Except.error _) = _
  rw [live]
  rfl

theorem resolve (m : Windows.Machine σ μ ε ρ lim) (o : Owner) (r : Commands.Receipt μ ε)
    (answer : Result (SelectionWire.Value lim)) :
    ∃ edit next failure, Completion m o r answer edit next failure := by
  cases live : m.state.roster.live o with
  | false => exact ⟨_,_,_,.rejected (.retired live)⟩
  | true =>
    cases answer with
    | error e => exact ⟨_,_,_,.rejected (.refused live)⟩
    | ok value =>
      by_cases matchKind : Compatible r.request value
      · rcases matchKind with ⟨_,_,ask,rfl⟩ | ⟨_,_,ask,rfl⟩ | ⟨_,_,ask,rfl⟩
        · exact ⟨_,_,_,.owned live ask⟩
        · exact ⟨_,_,_,.read live ask⟩
        · exact ⟨_,_,_,.field live ask⟩
      · exact ⟨_,_,_,.rejected (.mismatch live matchKind)⟩

/-- Every resolution gives the actual return value and the precise
history operation. The selected machine is idle with the same owner
and decision in its slot, excluding failure of the completion APIs. -/
theorem Completion.realize (h : Completion m o r answer edit next failure)
    (slot : Selected s wire m o r) :
    finishSelection m o r answer = .ok (next,failure) ∧ Between m edit next := by
  cases h with
  | rejected why =>
    have check := why.check
    cases ask : r.request.ticket? with
    | none =>
      simp only [ask,Option.isSome_none,Bool.false_eq_true,↓reduceIte] at check
      constructor
      · simp only [finishSelection,ask,Option.isSome_none,Bool.false_eq_true,↓reduceIte,
          check,Except.toOption,Option.join,Option.bind_none,slot.clear,bind,Except.bind,pure,Except.pure,reason,
          Clipboard.told_program ask]
      · simp only [emptyEdit,ask,Option.isSome_none,Bool.false_eq_true,↓reduceIte]
        exact .clipboard slot.clear
    | some ticket =>
      simp only [ask,Option.isSome_some,↓reduceIte] at check
      constructor
      · simp only [finishSelection,ask,Option.isSome_some,↓reduceIte,check,Except.toOption,
          slot.release ask,bind,Except.bind,pure,Except.pure,reason,Option.map_some]
      · simp only [emptyEdit,ask,Option.isSome_some,↓reduceIte]
        exact .paste (slot.release ask)
  | owned live ask =>
    refine ⟨?_,.clipboard slot.clear⟩
    simp [finishSelection,ask,Commands.Request.ticket?,live,delivery,reason,bind,Except.bind,
      pure,Except.pure,Except.toOption,slot.clear]
  | read live ask =>
    refine ⟨?_,.clipboard (slot.read live _)⟩
    simp [finishSelection,ask,Commands.Request.ticket?,live,delivery,reason,bind,Except.bind,
      pure,Except.pure,Except.toOption,slot.read live]
  | @field ticket payload live ask =>
    have found : r.request.ticket? = some ticket := by rw [ask]; rfl
    refine ⟨?_,.paste (slot.paste live found _)⟩
    simp [finishSelection,found,live,fieldText,reason,bind,Except.bind,pure,Except.pure,
      Except.toOption,slot.paste live found]

theorem Selected.finish (slot : Selected s wire m o r) (answer : Result (SelectionWire.Value lim)) :
    ∃ edit next failure, Completion m o r answer edit next failure ∧
      finishSelection m o r answer = .ok (next,failure) ∧ Between m edit next := by
  obtain ⟨edit,next,failure,h⟩ := resolve m o r answer
  exact ⟨_,_,_,h,h.realize slot⟩

/-- Only the response addressed to this owner, transaction and clipboard
channel can enter finishSelection. This includes an error response. -/
def Addressed (s : State σ μ ε ρ lim) (o : Owner) (c : SelectionWire.Completion lim) : Prop :=
  c.owner = o ∧ c.tag = s.selectionTag ∧ c.channel = .clipboard

/-- The two sources of completion. A failed submission uses the original
session. A collected response consumes its wire completion once. -/
inductive Response (s : State σ μ ε ρ lim) (wire : MultiSession.State lim)
    (m : Windows.Machine σ μ ε ρ lim) (o : Owner) (r : Commands.Receipt μ ε) :
    MultiSession.State lim → Result (SelectionWire.Value lim) → Prop where
  | immediate {e : _} (fresh : s.awaiting = false) (call : s.submit wire m o r = .error e)
      (why : Refusal s wire m o r e) : Response s wire m o r wire (.error e)
  | collected {c after} (pending : s.awaiting = true)
      (found : wire.selections.completion = some c) (take : wire.takeSelection = some (c,after))
      (cleared : after.selections.completion = none) (address : Addressed s o c) :
      Response s wire m o r after c.result

/-- A bad address terminates the iteration before even clearing the
application slot. There is no returned session with the result removed. -/
structure Misaddressed (s : State σ μ ε ρ lim) (wire : MultiSession.State lim) (o : Owner) : Prop where
  pending : s.awaiting = true
  wrong : ∃ c after, wire.selections.completion = some c ∧ wire.takeSelection = some (c,after) ∧
    ¬ Addressed s o c
  failure : s.clipboard = .error (.protocol "X11" "misaddressed selection response")

theorem Misaddressed.iteration_error (kind : b.1.handlingSlot)
    (bad : Misaddressed b.1 wire o) :
    iteration b = .error (.protocol "X11" "misaddressed selection response") := by
  unfold State.handlingSlot at kind
  simp only [iteration,kind,bad.failure,bind,Except.bind]

/-- A waiting slot chosen by the scheduler really has a completion.
A mismatched address and a mismatched value are different cases. The
former stops the iteration. The latter is a handled rejection. -/
theorem Selected.arrival (slot : Selected s wire m o r) (pending : s.awaiting = true) :
    Misaddressed s wire o ∨ ∃ after answer, Response s wire m o r after answer := by
  have ready : wire.selections.completion.isSome = true := by simpa [pending] using slot.ready
  obtain ⟨c,found⟩ := Option.isSome_iff_exists.mp ready
  let after := {wire with selections.completion := none}
  have take : wire.takeSelection = some (c,after) := by
    simp [MultiSession.State.takeSelection,found,after]
  by_cases address : Addressed s o c
  · exact .inr ⟨after,c.result,.collected pending found take rfl address⟩
  · refine .inl ⟨pending,⟨c,after,found,take,address⟩,?_⟩
    have wrong : (c.owner != o || c.tag != s.clipboardTag || c.channel != .clipboard) = true := by
      simp only [Addressed,State.selectionTag] at address
      simp only [Bool.or_eq_true,bne_iff_ne]
      by_cases own : c.owner = o
      · by_cases tag : c.tag = s.clipboardTag
        · exact .inr (fun channel => address ⟨own,tag,channel⟩)
        · exact .inl (.inr tag)
      · exact .inl (.inl own)
    unfold State.awaiting at pending
    simp only [State.clipboard,slot.session,slot.runtime,slot.slot,pending,take,wrong,↓reduceIte,
      throw,throwThe,MonadExceptOf.throw,bind,Except.bind]

/-- Expose the exact continuation for both sources of a response. The
raw application output will be annotated with the completion error,
which can differ from the input error after retirement. -/
theorem Response.clipboard_eq {after : MultiSession.State lim}
    (h : Response s wire m o r after answer) (slot : Selected s wire m o r) :
    s.clipboard = (do
      let (rt,failed) ← finishSelection m o r answer
      let (rt,out) := s.proceed rt
      let report := match failed with
        | none => out
        | some e => {out with records := #[(o,⟨r.command,.denied e⟩)] ++ out.records}
      let prepared := {s with session := some after,submitted := false,clipboardTag := s.selectionTag + 1}
      return (← prepared.commit rt report,report)) := by
  cases h with
  | immediate fresh call _ =>
    unfold State.awaiting at fresh
    simp only [State.clipboard,slot.session,slot.runtime,slot.slot,fresh,Bool.false_eq_true,↓reduceIte,
      call,bind,Except.bind,pure,Except.pure,State.proceed,State.selectionTag]
  | collected pending _ take _ address =>
    unfold State.awaiting at pending
    obtain ⟨own,tag,channel⟩ := address
    unfold State.selectionTag at tag
    simp only [State.clipboard,slot.session,slot.runtime,slot.slot,pending,↓reduceIte,take,
      own,tag,channel,bne_self_eq_false,Bool.or_self,Bool.false_eq_true,bind,Except.bind,
      pure,Except.pure,State.proceed,State.selectionTag]

/-! ## Installation of a resumed selection -/

open Installation

variable {after : MultiSession.State lim} {rt : Windows.Machine σ μ ε ρ lim}
  {raw : Windows.Output μ ε} {t : State σ μ ε ρ lim}
  {profile : Option Windows.Restricted.Profile}

/-- Before publishing the resume result, consume the answer, leave the
wire at its returned state and advance the transaction tag exactly once. -/
def released (s : State σ μ ε ρ lim) (after : MultiSession.State lim) : State σ μ ε ρ lim :=
  {s with session := some after,submitted := false,clipboardTag := s.selectionTag + 1}

/-- An optional host refusal precedes the raw callback's records. The
logical resume itself still has exactly its original output. -/
def augmented (o : Owner) (r : Commands.Receipt μ ε) (failure : Option Error)
    (raw : Windows.Output μ ε) : Windows.Output μ ε :=
  match failure with
  | none => raw
  | some e => {raw with records := #[(o,⟨r.command,.denied e⟩)] ++ raw.records}

theorem augmented_exit : (augmented o r failure raw).exit = raw.exit := by
  cases failure <;> rfl

/-- Only the restricted path replaces denied commands with placeholders.
The reason and window generation stay in the same position. -/
def publicReceipt (item : Owner × Commands.Receipt μ ε) : Owner × Commands.Receipt μ ε :=
  match item.2.request with
  | .denied err => (item.1,Windows.Restricted.denial err)
  | _ => item

/-- What is appended to the actual output array after both record
filtering and the ordinary frame, plan and exit projections. -/
def visible (profile : Option Windows.Restricted.Profile) (out : Windows.Output μ ε) :=
  disclosed {out with records := if profile.isNone then out.records else out.records.map publicReceipt}

theorem visible_ordinary (o : Owner) (r : Commands.Receipt μ ε) (failure : Option Error)
    (raw : Windows.Output μ ε) :
    (visible none (augmented o r failure raw)).records.toList =
      failure.toList.map (fun e => (o,⟨r.command,.denied e⟩)) ++ raw.records.toList := by
  cases failure <;> simp [visible,augmented,disclosed_eq]

theorem visible_restricted (cfg : Windows.Restricted.Profile) (o : Owner) (r : Commands.Receipt μ ε)
    (failure : Option Error) (raw : Windows.Output μ ε) :
    (visible (some cfg) (augmented o r failure raw)).records.toList =
      failure.toList.map (fun e => (o,Windows.Restricted.denial e)) ++
        raw.records.toList.map publicReceipt := by
  cases failure <;> simp [visible,augmented,disclosed_eq,publicReceipt]

/-- Both an immediate refusal and a matching reply run the same
continuation. Failures after that point come from the actual commit. -/
theorem Response.branch (response : Response b.1 wire m o r after answer)
    (slot : Selected b.1 wire m o r) (finish : finishSelection m o r answer = .ok (next,failure))
    (resume : b.1.proceed next = (rt,raw)) (fixed : b.1.profile? = profile) :
    iteration b =
      match (released b.1 after).commit rt (augmented o r failure raw) with
      | .ok t => .ok (.yield (t,b.2.1,b.2.2.1.push (visible profile (augmented o r failure raw)),b.2.2.2))
      | .error err => .error err := by
  have kind := slot.kind
  unfold State.handlingSlot at kind
  simp only [iteration,kind,response.clipboard_eq slot,finish,resume,bind,Except.bind,pure,
    Except.pure,State.selectionOutput,fixed]
  cases done : (released b.1 after).commit rt (augmented o r failure raw) <;>
    unfold released augmented at done <;> rw [done] <;> rfl

private theorem arm_keeps (ok : s.arm rt = .ok t) :
    t.selectionTag = s.selectionTag ∧
    t.session.map (·.selections) = s.session.map (·.selections) := by
  have keep : s.relink.selectionTag = s.selectionTag ∧ s.relink.session = s.session := by
    unfold State.relink
    dsimp only
    repeat' split
    all_goals exact ⟨rfl,rfl⟩
  simp only [State.arm,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · cases ok; exact ⟨rfl,rfl⟩
  iterate 3
    split at ok
    all_goals try (solve | cases ok; exact ⟨keep.1,congrArg _ keep.2⟩)
  rename_i wire present
  split at ok <;> try contradiction
  rename_i refreshed
  cases ok
  refine ⟨keep.1,?_⟩
  rw [← keep.2,present]
  exact congrArg some (MultiSession.State.requestRefresh_selections refreshed)

/-- A new transaction can use the incremented tag, even if frame
scheduling changed the session. The consumed completion stays cleared. -/
theorem released_commit (done : Committed (released s after) rt raw t) :
    t.selectionTag = s.selectionTag + 1 ∧ t.awaiting = false ∧
      ∃ wire, t.session = some wire ∧ wire.selections = after.selections := by
  have idle := (commit_runtime rfl done).1
  replace done := (commit_split done).2
  simp only [State.install,bind,Except.bind,pure,Except.pure] at done
  split at done
  · cases done; exact ⟨rfl,idle,after,rfl,rfl⟩
  split at done
  · cases done; exact ⟨rfl,idle,after,rfl,rfl⟩
  split at done <;> try contradiction
  rename_i armed
  split at done <;> try contradiction
  split at done <;> try contradiction
  cases done
  obtain ⟨tag,same⟩ := arm_keeps armed
  exact ⟨tag,idle,Option.map_eq_some_iff.mp same⟩

theorem Response.success (response : Response b.1 wire m o r after answer)
    (slot : Selected b.1 wire m o r) (finish : finishSelection m o r answer = .ok (next,failure))
    (resume : b.1.proceed next = (rt,raw)) (fixed : b.1.profile? = profile)
    (ok : iteration b = .ok result) :
    Committed (released b.1 after) rt (augmented o r failure raw) result.value.1 ∧
      result = .yield (result.value.1,b.2.1,
        b.2.2.1.push (visible profile (augmented o r failure raw)),b.2.2.2) := by
  rw [response.branch slot finish resume fixed] at ok
  split at ok <;> try contradiction
  rename_i done
  cases ok
  exact ⟨done,rfl⟩

theorem Response.commit_failed (response : Response b.1 wire m o r after answer)
    (slot : Selected b.1 wire m o r) (finish : finishSelection m o r answer = .ok (next,failure))
    (resume : b.1.proceed next = (rt,raw)) (failed : iteration b = .error e) :
    RuntimeBudget.Refused (released b.1 after) rt (augmented o r failure raw) e := by
  rw [response.branch slot finish resume rfl] at failed
  split at failed <;> try contradiction
  rename_i err
  cases failed
  exact RuntimeBudget.refused err

end SlotTransfer

/-! ## Exhaustive scheduler classification for application histories -/

namespace Iteration

open Installation

variable {s t : State σ μ ε ρ lim} {b : Batch σ μ ε ρ lim}
  {r : ForInStep (Batch σ μ ε ρ lim)} {wire : MultiSession.State lim} {e : Error}

/-- These sites only move display work or end the turn. In particular
selection writes are separate from the application-facing clipboard
slot, and XDND writes are separate from completed file drops. -/
inductive Transport (s : State σ μ ε ρ lim) : Prop where
  | idle (kind : s.work = .idle)
  | settings (kind : s.work = .settingsWrite)
  | fill (kind : s.work = .fill)
  | attach (kind : s.work = .attach)
  | pace (kind : s.work = .pace)
  | drop (kind : s.work = .dropWrite)
  | selection (kind : s.work = .selectionWrite)
  | display (kind : s.work = .write)
  | stage (kind : s.work = .stage)
  | cursor (kind : s.work = .cursorWrite)

/-- Classify before looking at success or failure. A failed speculative
read runs a real application budget and can have its own outcome. -/
inductive WorkSite (s : State σ μ ε ρ lim) : Prop where
  | transport (kind : Transport s)
  | launch (kind : Launching s)
  | budget (kind : RuntimeBudget.Site s)
  | slot (kind : s.handlingSlot)
  | grant (kind : s.granting)
  | drive (kind : DropGuard.Driving s)
  | input (kind : Admission.InputWork s) (noBudget : ¬ RuntimeBudget.Site s)
  | shutdown (kind : ShuttingDown s)

theorem classify (s : State σ μ ε ρ lim) : WorkSite s := by
  cases kind : s.work with
  | idle => exact .transport (.idle kind)
  | settingsWrite => exact .transport (.settings kind)
  | fill => exact .transport (.fill kind)
  | attach => exact .transport (.attach kind)
  | pace => exact .transport (.pace kind)
  | dropWrite => exact .transport (.drop kind)
  | selectionWrite => exact .transport (.selection kind)
  | write => exact .transport (.display kind)
  | stage => exact .transport (.stage kind)
  | cursorWrite => exact .transport (.cursor kind)
  | launch => exact .launch kind
  | runtime => exact .budget (.inl kind)
  | clipboard => exact .slot kind
  | grant => exact .grant kind
  | dropDrive => exact .drive kind
  | shutdown => exact .shutdown kind
  | waitInput | inputPump | filter | read =>
    exact .input (by simp [Admission.InputWork,kind]) (by simp [RuntimeBudget.Site,kind])
  | ahead =>
    cases call : s.read with
    | ok t => exact .input (by simp [Admission.InputWork,kind]) (by simp [RuntimeBudget.Site,kind,call])
    | error e => exact .budget (.inr ⟨kind,e,call⟩)

private theorem stage_runtime (ok : s.stage wire = .ok t) : t.runtime = s.runtime := by
  simp only [State.stage,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; rfl)

/-- Stage can configure a target and a write can stop on backpressure.
Neither can install an application machine or append a report. -/
theorem Transport.keeps (kind : Transport b.1) (ok : iteration b = .ok r) :
    r.value.1.runtime = b.1.runtime ∧ r.value.2.2.1 = b.2.2.1 := by
  cases kind
  all_goals
    rename_i work
    simp only [iteration,work,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
    repeat' split at ok
    all_goals first
      | contradiction
      | (cases ok; exact ⟨rfl,rfl⟩)
      | (rename_i staged; have kept := stage_runtime staged; cases ok; exact ⟨kept,rfl⟩)

/-- Errors before a history operation. An unsuccessful speculative
read never appears here. An unsuccessful withdrawal does not enqueue a
file-drop continuation. -/
inductive EarlyFailure (b : Batch σ μ ε ρ lim) (e : Error) : Prop where
  | transport (kind : Transport b.1) (failed : iteration b = .error e)
  | filter (kind : b.1.work = .filter) (failed : b.1.filter = .error e)
  | read (kind : b.1.work = .read) (failed : b.1.read = .error e)
  | withdraw {wire m o} (kind : DropGuard.Driving b.1) (session : b.1.session = some wire)
      (runtime : b.1.runtime = some m) (owner : wire.xdndOwner? = some o)
      (off : b.1.acceptsDrops = false ∨ m.fileTargets o = none)
      (failed : wire.setXdnd o false = .error e)
  | close {wire : _} (kind : ShuttingDown b.1) (session : b.1.session = some wire)
      (failed : wire.close = .error e)

theorem failure_site (failed : iteration b = .error e) :
    EarlyFailure b e ∨ Launching b.1 ∨ RuntimeBudget.Site b.1 ∨ b.1.handlingSlot ∨ b.1.granting := by
  cases classify b.1 with
  | launch kind => exact .inr (.inl kind)
  | budget kind => exact .inr (.inr (.inl kind))
  | slot kind => exact .inr (.inr (.inr (.inl kind)))
  | grant kind => exact .inr (.inr (.inr (.inr kind)))
  | transport kind => exact .inl (.transport kind failed)
  | input kind noBudget =>
    rcases Admission.input_failed kind failed with ⟨work,err⟩ | ⟨work,err⟩ | ⟨work,err,_⟩
    · exact .inl (.filter work err)
    · exact .inl (.read work err)
    · exact (noBudget (.inr ⟨work,err⟩)).elim
  | drive kind =>
    obtain ⟨_,_,_,session,runtime,owner,off,err⟩ := kind.failed failed
    exact .inl (.withdraw kind session runtime owner off err)
  | shutdown kind =>
    obtain ⟨_,_,free,wire,session,_⟩ := shutdown_ready kind
    rw [multi_shutdown_history b kind] at failed
    simp only [State.finish,free,session,Bool.not_true,Bool.false_eq_true,↓reduceIte,
      bind,Except.bind,pure,Except.pure] at failed
    cases call : wire.close <;> simp [call] at failed
    exact .inl (.close kind session (failed ▸ call))

/-! ## Bounded turn and outer checks -/

/-- The exact accumulator supplied to the production loop. -/
def initialBatch (a : State σ μ ε ρ lim) : Batch σ μ ε ρ lim :=
  (a,ByteArray.empty,#[],#[],[],#[])

/-- The final bookkeeping is total. It may relink pacing and release
transport buffers but cannot change the installed callbacks. -/
theorem complete_total (b : Batch σ μ ε ρ lim) :
    ∃ t out, completeBatch b = .ok (t,out) := by
  simp only [completeBatch,pure,Except.pure]
  repeat' split
  all_goals exact ⟨_,_,rfl⟩

theorem complete_bindings {out : Output μ ε} (ok : completeBatch b = .ok (t,out)) :
    t.bindings = b.1.bindings := by
  simp only [completeBatch,pure,Except.pure] at ok
  repeat' split at ok
  all_goals cases ok; exact (Pacing.relink _).1.bindings

/-- The end of a turn keeps the options of the host. -/
theorem complete_host {out : Output μ ε} (ok : completeBatch b = .ok (t,out)) :
    t.cfg.host = b.1.cfg.host := by
  simp only [completeBatch,pure,Except.pure] at ok
  repeat' split at ok
  all_goals cases ok; unfold State.relink; dsimp only; repeat' split
  all_goals rfl

/-- The end of a turn hears nothing. -/
theorem complete_monitor {out : Output μ ε} (ok : completeBatch b = .ok (t,out)) :
    t.monitor = b.1.monitor := by
  simp only [completeBatch,pure,Except.pure] at ok
  repeat' split at ok
  all_goals cases ok; exact relink_monitor _

/-- Even though Admitted alone omits the outer guards, a successful
step used exactly the same accepted state after passing all guards. -/
theorem entered_step {i : Input μ ρ} {a : State σ μ ε ρ lim} {out : Output μ ε}
    (ok : step s i = .ok (t,out)) (got : Admitted s i a) : Admission.enter s i = .ok a := by
  rw [Admission.step_enter] at ok
  cases entry : Admission.enter s i with
  | error e => simp [entry,bind,Except.bind] at ok
  | ok accepted =>
    have same := (Admission.entered entry).symm.trans got
    cases same
    rfl

/-- Exact failure sites of the outer step. In particular, no successful
batch can be lost to an error in completeBatch. -/
theorem step_error {i : Input μ ρ} :
    step s i = .error e ↔ Admission.enter s i = .error e ∨
      ∃ a, Admission.enter s i = .ok a ∧
        forIn [:min lim.eventQueue a.cfg.quantum] (initialBatch a) (fun _ => iteration) = .error e := by
  rw [Admission.step_enter]
  cases entry : Admission.enter s i with
  | error err => simp [bind,Except.bind]
  | ok a =>
    simp only [bind,Except.bind,Except.ok.injEq,reduceCtorEq,false_or,exists_eq_left']
    unfold State.turn
    cases loop : forIn [:min lim.eventQueue a.cfg.quantum] (initialBatch a) (fun _ => iteration) with
    | error err =>
      unfold initialBatch at loop
      simp [loop,bind,Except.bind]
    | ok last =>
      obtain ⟨t,out,done⟩ := complete_total last
      unfold initialBatch at loop
      simp [loop,done,bind,Except.bind]

end Iteration

/-! ## Connection effects of a production display read (review/PLAN.md §8a) -/

def State.incoming (s : State σ μ ε ρ lim) : Reader := s.reader

def State.halted (s : State σ μ ε ρ lim) : Bool := s.stopped

def State.inspecting (s : State σ μ ε ρ lim) : Bool := s.inspect

/-- The actual choices applied on completing setup, before the driver
stores the connection and processes any remaining input. -/
def State.linked (s : State σ μ ε ρ lim) (wire : MultiSession.State lim) : MultiSession.State lim :=
  let w := if s.shared then wire.allowSharing else wire
  let w := if s.vsync.isSome then w.allowPacing else w
  (w.selectionTick s.now).xdndTick s.now

theorem State.linked_choices (s : State σ μ ε ρ lim) (wire : MultiSession.State lim) :
    ∃ shared : Bool, s.linked wire =
      (let w := if shared then wire.allowSharing else wire
       let w := if s.vsync.isSome then w.allowPacing else w
       (w.selectionTick s.now).xdndTick s.now) := ⟨s.shared,rfl⟩

namespace Admission

variable {s t : State σ μ ε ρ lim} {wire : MultiSession.State lim} {rest : Reader}

/-- An exhausted reader is replaced by an empty buffer. Otherwise the
decoder's actual tail, including its bounds and position, survives. -/
structure Stored (s t : State σ μ ε ρ lim) (wire : MultiSession.State lim) (rest : Reader) : Prop where
  session : t.session = some wire
  reader : t.incoming = if rest.atEnd then Reader.ofBytes .empty "X11" else rest
  inspect : t.inspecting = !rest.atEnd
  halted : t.halted = s.halted

theorem Stored.remaining (h : Stored s t wire rest) : t.buffered = rest.remaining := by
  change t.incoming.remaining = _
  rw [h.reader]
  split
  · rename_i done
    simp [Reader.atEnd] at done
    exact (Nat.sub_eq_zero_of_le done).symm
  · rfl

private theorem stored_heard (s : State σ μ ε ρ lim) (wire msg rest answer) :
    Stored s (heard s wire msg rest answer) wire rest := by
  cases answer
  · exact ⟨rfl,rfl,rfl,rfl⟩
  simp only [heard,State.hear,State.relink]
  repeat' split
  all_goals exact ⟨rfl,rfl,rfl,rfl⟩

private theorem Stored.append (h : Stored s t wire rest) (xs) :
    Stored s (appended t xs) wire rest := by
  unfold appended
  split <;> exact ⟨h.session,h.reader,h.inspect,h.halted⟩

private theorem Stored.preferences (h : Stored s t wire rest) (old) :
    Stored s (Admission.preferences s t old wire) wire rest := by
  unfold Admission.preferences refreshed
  repeat' split
  all_goals first | exact h | exact h.append _

/-- A stop retains a closed connection record. It discards the reader,
clears the slot, and disables display input even while runtime shutdown
work remains. No live session invariant is asserted on that record. -/
structure Discarded (t : State σ μ ε ρ lim) (wire : MultiSession.State lim) : Prop where
  session : t.session = some {wire with client := wire.client.close,drops := {},selections := wire.selections.disconnect}
  halted : t.halted = true
  reader : t.incoming = Reader.ofBytes .empty "X11"
  inspect : t.inspecting = false
  slot : t.awaiting = false
  retired : t.inputRetired = true

theorem stopped_wire {lost} (h : Installation.Stopped s lost t) (session : s.session = some wire) :
    Discarded t wire := by
  unfold Installation.Stopped at h
  subst t
  exact ⟨by simp only [State.stop,session,Option.map],rfl,rfl,rfl,rfl,rfl⟩

theorem Discarded.closed (h : Discarded t wire) :
    ∃ u, t.session = some u ∧ u.client.closed = true ∧
      ∀ root log, ¬ u.MonitorConsistent root log := by
  refine ⟨_,h.session,rfl,?_⟩
  intro _ _ valid
  exact Bool.noConfusion (show true = false from valid.2.1)

theorem Discarded.no_input (h : Discarded t wire) (bytes : ByteArray) :
    ∀ next, ¬ Admitted t (.display bytes) next := by
  have stop : t.stopped = true := h.halted
  simp [Admitted,State.accept,stop,bind,Except.bind,throw,throwThe,MonadExceptOf.throw]



/-- The need branch only clears inspection, and only for a strictly
positive demand that still fits beside the retained bytes. -/
structure Waiting (s t : State σ μ ε ρ lim) (n : Nat) : Prop where
  positive : 0 < n
  room : s.buffered + n ≤ lim.displayReply
  session : t.session = s.session
  reader : t.incoming = s.incoming
  inspect : t.inspecting = false
  halted : t.halted = s.halted
  exactState : t = {s with inspect := false}

private theorem waited {n} (h : s.need n = .ok t) : Waiting s t n := by
  simp only [State.need,bind,Except.bind,pure,Except.pure] at h
  split at h <;> try contradiction
  rename_i positive
  split at h <;> try contradiction
  rename_i room
  cases h
  refine ⟨by simp only [beq_iff_eq] at positive; omega,?_,rfl,rfl,rfl,rfl,rfl⟩
  exact (Limits.check_eq_ok_iff _ _ _).mp room

/-- Observable inversion of the four successful branches of the actual
reader. A demand has a concrete source in setup or the packet receiver.
On a terminal packet the decoded connection is stopped after the read. -/
inductive Link (s t : State σ μ ε ρ lim) : Bool → Prop where
  | more {n} (wait : Waiting s t n)
      (source : (s.session = none ∧ MultiSession.connect lim s.cfg.startup s.incoming = .ok (.need n)) ∨
        ∃ old answer, s.session = some old ∧ s.receivePointed old s.incoming = .ok (.need n,answer)) :
      Link s t false
  | connected {raw rest} (absent : s.session = none)
      (setup : MultiSession.connect lim s.cfg.startup s.incoming = .ok (.ready raw rest))
      (stored : Stored s t (s.linked raw) rest) : Link s t false
  | events {old wire msg events rest answer} (session : s.session = some old)
      (packet : s.receivePointed old s.incoming = .ok (.ready wire msg events rest,answer))
      (live : wire.client.closed = false) (stored : Stored s t wire rest) : Link s t false
  | terminal {old wire msg events rest answer} (session : s.session = some old)
      (packet : s.receivePointed old s.incoming = .ok (.ready wire msg events rest,answer))
      (closed : wire.client.closed = true) (safe : old.critical = false)
      (discarded : Discarded t wire) : Link s t true

theorem Read.link {stopped} (read : Read s t stopped) : Link s t stopped := by
  cases read with
  | more ok source => exact .more (waited ok) source
  | connected absent setup => exact .connected absent setup ⟨rfl,rfl,rfl,rfl⟩
  | events session packet live =>
    exact .events session packet live (((stored_heard ..).append _).preferences _)
  | terminal session packet closed safe stop =>
    exact .terminal session packet closed safe (stopped_wire stop (stored_heard ..).session)



/-- A packet or speculative lookahead cannot be scheduled after stop.
The other input-only actions leave the reader and session intact. -/
theorem Deferred.link {stopped} (path : Deferred s t stopped) :
    (stopped = false ∧ t.session = s.session ∧ t.incoming = s.incoming ∧ t.halted = s.halted) ∨
    (s.halted = false ∧ Read s t stopped ∧ Link s t stopped) := by
  cases path with
  | wait | pump => exact .inl ⟨rfl,rfl,rfl,rfl⟩
  | filter _ _ path =>
    obtain ⟨_,_,_,_,_,update⟩ := path
    repeat' split at update
    all_goals cases update; exact .inl ⟨rfl,rfl,rfl,rfl⟩
  | packet kind _ read =>
    refine .inr ⟨?_,read,read.link⟩
    cases halted : s.stopped
    · exact halted
    simp only [State.work,halted,↓reduceIte,Id.run,pure] at kind
    split at kind <;> simp at kind

/-- Before setup or between packet reads a display admission appends
only to the actual retained reader. -/
theorem display_link {bytes} (ok : Admitted s (.display bytes) t) :
    s.halted = false ∧ t.session = s.session ∧ t.halted = false ∧
      (if bytes.isEmpty then t = s else
        Client.append lim s.incoming bytes = .ok t.incoming ∧ t.inspecting = true) := by
  simp only [Admitted,State.accept,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i live
  have running := Bool.eq_false_iff.mpr live
  split at ok
  · rename_i empty
    cases ok
    exact ⟨running,rfl,running,by rw [ite_eq_left empty]⟩
  rename_i full
  split at ok <;> try contradiction
  rename_i added
  cases ok
  rw [ite_eq_right full]
  exact ⟨running,rfl,running,added,rfl⟩

end Admission

namespace Admission

/-- An error of the production reader, before any possible runtime
fallback from lookahead. The relational postcondition Read alone does
not require that an error reply passed the terminal packet check. -/
def ReadError (s : State σ μ ε ρ lim) : Prop := ∃ e, s.read = .error e

variable {s : State σ μ ε ρ lim} {old wire : MultiSession.State lim}

theorem receive_error {err} (session : s.session = some old)
    (bad : s.receivePointed old s.incoming = .error err) : ReadError s := by
  unfold State.incoming at bad
  exact ⟨err,by simp [State.read,session,bad,bind,Except.bind]⟩

theorem terminal_error {d : Sequence.Delivery} {events rest answer err}
    (session : s.session = some old)
    (packet : s.receivePointed old s.incoming = .ok (.ready wire (.response d) events rest,answer))
    (closed : wire.client.closed = true) (failed : d.response = .error err) : ReadError s := by
  unfold State.incoming at packet
  cases critical : old.critical <;>
    simp [ReadError,State.read,session,packet,closed,critical,failed,bind,Except.bind,throw,throwThe,
      MonadExceptOf.throw]

theorem ReadError.no_commit (bad : ReadError s) :
    ∀ next, s.read ≠ .ok next := by
  obtain ⟨_,failure⟩ := bad
  rw [failure]
  intro _ impossible
  contradiction

end Admission


/-! ## Live packet provenance through the host scheduler (§8a) -/

/-- An active driver retains only initialized live connections. A stopped
driver may still hold a closed session for local shutdown callbacks.
Recording the earlier halt bit rules out reviving a stopped driver. -/
def State.Packets (s : State σ μ ε ρ lim) (prior : Bool) : Prop :=
  s.halted = false → prior = false ∧ ∀ wire, s.session = some wire → wire.LivePacket

/-- As `Packets`, for connections that also meet a further property of their steps. While there is no
session, what the property needs before one must hold. -/
def State.Guided (P : MultiSession.Ledger lim) (s : State σ μ ε ρ lim) (prior : Bool) : Prop :=
  s.halted = false → prior = false ∧ (s.session = none → P.blank) ∧
    ∀ wire, s.session = some wire → wire.LiveUnder P

theorem State.guided {s : State σ μ ε ρ lim} {prior : Bool} :
    s.Guided (.none lim) prior ↔ s.Packets prior :=
  ⟨fun h live => ⟨(h live).1,fun w found => ((h live).2.2 w found).1⟩,
    fun h live => ⟨(h live).1,fun _ => trivial,fun w found => ⟨(h live).2 w found,trivial⟩⟩⟩

namespace State.Guided

variable {P : MultiSession.Ledger lim} {prior : Bool} {s t : State σ μ ε ρ lim} {m : Windows.Machine σ μ ε ρ lim}
  {out : Windows.Output μ ε} {wire next : MultiSession.State lim}
  {b : Batch σ μ ε ρ lim} {r : ForInStep (Batch σ μ ε ρ lim)}

private theorem put (h : s.Guided P prior) (found : s.session = some wire)
    (move : wire.LiveUnder P → next.LiveUnder P) :
    s.halted = false → prior = false ∧ (some next = none → P.blank) ∧
      ∀ w, some next = some w → w.LiveUnder P := by
  intro live
  refine ⟨(h live).1,fun none => (nomatch none),?_⟩
  intro w eq
  cases eq
  exact move ((h live).2.2 wire found)

private theorem relink (h : s.Guided P prior) : s.relink.Guided P prior := by
  unfold State.relink
  dsimp only
  repeat' split
  all_goals exact h

private theorem timed (h : s.Guided P prior) (rt : Windows.Machine σ μ ε ρ lim) (time : Instant) :
    (s.timed rt time).1.Guided P prior := by
  unfold State.timed
  dsimp only
  split <;> exact h.relink

private theorem arm (h : s.Guided P prior) (ok : s.arm m = .ok t) : t.Guided P prior := by
  simp only [State.arm,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok
  all_goals first | exact h | exact h.relink | skip
  rename_i present _ _ sent
  exact h.relink.put present (fun a => a.localCall (.requestRefresh sent))

private theorem commit (h : s.Guided P prior) (ok : s.commit m out = .ok t) : t.Guided P prior := by
  replace ok := (commit_split ok).2
  simp only [State.install,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · cases ok; exact h
  split at ok
  · cases ok; exact h
  split at ok <;> try contradiction
  rename_i armed
  have good := arm (by exact h) armed
  repeat' split at ok <;> try contradiction
  all_goals cases ok; exact good

private theorem deliver {e} (h : s.Guided P prior) (ok : s.deliver m e = .ok (t,out)) : t.Guided P prior := by
  simp only [State.deliver,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok
  exact h.commit (by assumption)

private theorem observe (h : s.Guided P prior) (rt : Windows.Machine σ μ ε ρ lim)
    (e : Windows.Input μ ρ) : (s.observe rt e).1.Guided P prior := by
  cases e <;> first | exact h | exact h.timed _ _

private theorem ordinary (h : s.Guided P prior) (ok : s.ordinary m = .ok (t,out)) : t.Guided P prior := by
  simp only [State.ordinary,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i x _
  split at ok
  · cases ok; exact h
  exact (observe (s := {s with inputs := x.rest}) h (s.started x m) x.input).deliver ok

private theorem scale {o value} (h : s.Guided P prior)
    (found : s.session.bind (·.takeScale) = some (next,o,value)) :
    State.Guided P {s with session := some next} prior := by
  obtain ⟨wire,present,took⟩ := Option.bind_eq_some_iff.mp found
  exact h.put present (fun a => a.localCall (.takeScale took))

private theorem run (h : s.Guided P prior) (ok : s.run = .ok (t,out)) : t.Guided P prior := by
  unfold State.run at ok
  split at ok <;> try contradiction
  rename_i rt _
  by_cases busy : rt.busy
  · simp only [busy,↓reduceIte,bind,Except.bind,pure,Except.pure] at ok
    split at ok <;> try contradiction
    rename_i c
    cases ok
    exact h.commit c
  simp only [busy,Bool.false_eq_true,↓reduceIte] at ok
  by_cases clock : s.tick
  · simp only [clock,↓reduceIte] at ok
    exact deliver (by exact h.timed rt (s.now-s.epoch)) ok
  simp only [clock,Bool.false_eq_true,↓reduceIte,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; exact h)
    | (exact deliver (by exact h) ok)
    | exact h.ordinary ok
    | (rename_i found _; cases ok; exact h.scale found)
    | (rename_i found _; exact deliver (by exact h.scale found) ok)

private theorem stage (h : s.Guided P prior) (present : s.session = some wire)
    (ok : s.stage wire = .ok t) : t.Guided P prior := by
  simp only [State.stage,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok
  all_goals first
    | (rename_i call; exact h.put present (fun a => a.close call))
    | (rename_i call; exact h.put present (fun a => a.localCall (.openWindow call)))
    | (rename_i call; exact h.put present (fun a => a.localCall (.prepare call)))
    | exact h.put present (fun a =>
        (a.localCall (.installScale _ _)).localCall (.update (by assumption)))
    | exact h.put present (fun a =>
        ((a.localCall (.installScale _ _)).localCall (.update (by assumption))).configure
          (by assumption))

private theorem drive (h : s.Guided P prior) (ok : s.dropDrive = .ok t) : t.Guided P prior := by
  simp only [State.dropDrive,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i present
  repeat' split at ok <;> try contradiction
  all_goals cases ok
  all_goals first
    | exact h
    | (rename_i call; exact h.put present (fun a => a.configure call))
    | exact h.put present (fun a => a.drive (by assumption))

private theorem clipboard (h : s.Guided P prior) (ok : s.clipboard = .ok (t,out)) : t.Guided P prior := by
  simp only [State.clipboard,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i present
  repeat' split at ok <;> try contradiction
  all_goals cases ok
  all_goals first
    | (rename_i submitted
       obtain ⟨_,_,_,_,call⟩ := SlotTransfer.submit_iff.mp submitted
       exact h.put present (fun a => a.localCall (.submitSelection call)))
    | (refine commit ?_ (by assumption); first
         | exact h.put present id
         | exact h.put present (fun a => a.localCall (.takeSelection (by assumption))))

private theorem grant (h : s.Guided P prior) (ok : s.grant = .ok (t,out)) : t.Guided P prior := by
  obtain ⟨_,_,_,_,present,_,_,⟨_,_,_,_,call,_,rfl⟩ | ⟨_,_,_,_,rfl⟩ | ⟨_,_,_,from_,_,done⟩⟩ :=
    (State.grant_ok ok).outline
  · obtain ⟨_,_,_,_,sent⟩ := SlotTransfer.submit_iff.mp call
    exact h.put present (fun a => a.localCall (.submitSelection sent))
  · exact h
  · simp only [State.settle,bind,Except.bind,pure,Except.pure] at done
    split at done <;> try contradiction
    rename_i c
    cases done
    refine commit ?_ c
    rcases from_ with rfl | ⟨_,took⟩
    · exact h.put present id
    · exact h.put present (fun a => a.localCall (.takeSelection took))

private theorem finish (h : s.Guided P prior) (ok : s.finish = .ok t) : t.Guided P prior := by
  simp only [State.finish,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok
  exact h.put (by assumption) (fun a => a.finish (by assumption))

private theorem filter (h : s.Guided P prior) (ok : s.filter = .ok t) : t.Guided P prior := by
  simp only [State.filter,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok; exact h

private theorem tick (h : s.Guided P prior) (time : Instant) :
    s.halted = false → prior = false ∧
      (s.session.map (fun old => (old.selectionTick time).xdndTick time) = none → P.blank) ∧
      ∀ w, s.session.map (fun old => (old.selectionTick time).xdndTick time) = some w →
        w.LiveUnder P := by
  intro live
  refine ⟨(h live).1,fun none => (h live).2.1 (Option.map_eq_none_iff.mp none),?_⟩
  intro w eq
  obtain ⟨old,present,rfl⟩ := Option.map_eq_some_iff.mp eq
  exact ((h live).2.2 old present).tick time

private theorem enqueue {xs} (h : s.Guided P prior) (ok : s.enqueue xs = .ok t) : t.Guided P prior := by
  simp only [State.enqueue,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok; exact h

/-- Successful admission either keeps the session, performs a local
presentation or tick, or halts on disconnect. -/
theorem admitted {i} (h : s.Guided P prior) (ok : Admitted s i t) : t.Guided P prior := by
  unfold Admitted State.accept at ok
  cases i
  case disconnected =>
    cases ok
    intro live
    contradiction
  case clock time =>
    simp only [State.offer,pure,Except.pure] at ok
    repeat' split at ok
    all_goals first
      | (cases ok; exact h.tick (max s.now time))
      | exact enqueue (by exact h.tick (max s.now time)) ok
  case filled =>
    simp only [bind,Except.bind,pure,Except.pure] at ok
    repeat' split at ok <;> try contradiction
    all_goals cases ok
    exact h.put (by assumption) (fun a => a.localCall (.presentShared (by assumption)))
  case withdrawn serial =>
    cases ok
    intro live
    refine ⟨(h live).1,fun none => (h live).2.1 (Option.map_eq_none_iff.mp none),?_⟩
    intro w eq
    obtain ⟨old,present,rfl⟩ := Option.map_eq_some_iff.mp eq
    exact ((h live).2.2 old present).localCall (.withdrawClaim serial)
  all_goals
    simp only [State.refresh,State.offer,bind,Except.bind,pure,Except.pure] at ok
    repeat' split at ok
    all_goals first | contradiction | (cases ok; exact h) | exact enqueue (by exact h) ok

private theorem read {u : State σ μ ε ρ lim}
    (receive : ∀ {v stop}, Admission.Read s v stop → v.Guided P prior)
    (ok : s.read = .ok u) : u.Guided P prior := by
  obtain ⟨_,path⟩ := Admission.read ok
  exact receive path

/-- The reader's connection invariant suffices to cover all scheduler
branches. Early stops leave any refused output entirely uncommitted. -/
theorem advance (h : b.1.Guided P prior)
    (receive : ∀ {v stop}, Admission.Read b.1 v stop → v.Guided P prior)
    (ok : iteration b = .ok r) : r.value.1.Guided P prior := by
  simp only [iteration,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  all_goals
    repeat' split at ok <;> try contradiction
    all_goals cases ok
    all_goals first
      | exact h
      | exact h.filter (by assumption)
      | exact h.drive (by assumption)
      | exact h.finish (by assumption)
      | exact h.stage (by assumption) (by assumption)
      | exact h.run (by assumption)
      | exact h.clipboard (by assumption)
      | exact h.grant (by assumption)
      | exact read receive (by assumption)
      | (refine commit ?_ (by assumption)
         exact h.put (by assumption) (fun a => a.localCall (.size _)))
      | exact h.put (by assumption) (fun a => a.settings (by assumption))
      | exact h.put (by assumption) (fun a => a.attach _)
      | exact h.put (by assumption) (fun a => a.localCall (.startPacing (by assumption)))
      | exact h.put (by assumption) (fun a => a.xdnd (by assumption))
      | exact h.put (by assumption) (fun a => a.selection (by assumption))
      | exact h.put (by assumption) (fun a => a.poll (by assumption))
      | exact h.put (by assumption) (fun a => a.cursor (by assumption))

end State.Guided

namespace State.Packets

variable {prior : Bool} {s t : State σ μ ε ρ lim}
  {b : Batch σ μ ε ρ lim} {r : ForInStep (Batch σ μ ε ρ lim)}

/-- Successful admission either keeps the session, performs a local
presentation or tick, or halts on disconnect. -/
theorem admitted {i} (h : s.Packets prior) (ok : Admitted s i t) : t.Packets prior :=
  State.guided.mp ((State.guided.mpr h).admitted ok)

/-- The reader's connection invariant suffices to cover all scheduler
branches. Early stops leave any refused output entirely uncommitted. -/
theorem advance (h : b.1.Packets prior)
    (receive : ∀ {v stop}, Admission.Read b.1 v stop → v.Packets prior)
    (ok : iteration b = .ok r) : r.value.1.Packets prior :=
  State.guided.mp ((State.guided.mpr h).advance (fun path => State.guided.mpr (receive path)) ok)

private theorem relink (h : s.Packets prior) : s.relink.Packets prior := by
  unfold State.relink
  dsimp only
  repeat' split
  all_goals exact h

private theorem release (h : s.Packets prior) :
    s.halted = false → prior = false ∧ ∀ w, s.session.map (fun old => {old with released := []}) = some w →
      w.LivePacket := by
  intro live
  refine ⟨(h live).1,?_⟩
  intro w eq
  obtain ⟨old,present,rfl⟩ := Option.map_eq_some_iff.mp eq
  exact ((h live).2 old present).release

theorem complete {result} (h : b.1.Packets prior) (ok : completeBatch b = .ok (t,result)) :
    t.Packets prior := by
  simp only [completeBatch,pure,Except.pure] at ok
  split at ok <;> cases ok
  · exact relink (by exact h.release)
  exact relink (by exact h)

/-- The range fold may stop after any iteration, including a terminal
read. Completion can still drain the release list after that stop. -/
theorem turn {i result} (h : s.Packets prior)
    (receive : ∀ {u v : State σ μ ε ρ lim} {stop}, u.Packets prior → Admission.Read u v stop → v.Packets prior)
    (ok : step s i = .ok (t,result)) : t.Packets prior := by
  obtain ⟨a,got,last,loop,done⟩ := step_body ok
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at loop
  have kept := loop_keeps (fun b : Batch σ μ ε ρ lim => b.1.Packets prior)
    (fun _ => iteration) (fun _ _ _ prev call => advance prev (receive prev) call)
    _ _ _ (h.admitted got) loop
  exact complete kept done

end State.Packets

/-! ## The claim in progress and the clipboard slot (Plan.md §4.11 C-0)

From `beginSelection` to the result, the command on the wire is the one in the slot of the
application: the same window generation, tag and text. The slot also holds the token, so
`State.permitClaim` at the first byte asks about the very command that was submitted. -/

namespace ClaimSlot

open SelectionWire (Command)

/-- The command in progress on the wire is this receipt of this window, under this tag. -/
structure Names (o : Owner) (r : Commands.Receipt μ ε) (tag : Nat)
    (x : Owner × Nat × Clipboard.Channel × Option (Clipboard.Payload lim)) : Prop where
  owner : x.1 = o
  tag : x.2.1 = tag
  channel : x.2.2.1 = .clipboard
  claim : ∀ p, x.2.2.2 = some p → ∃ token text,
    r.request = .privileged token (.clipboardWrite text) ∧ p.text = text ∧ p.bytes = Utf8.encode text

private structure Matched (waiting : Bool) (tag : Nat) (mark : Option ClaimFrame)
    (session : Option (MultiSession.State lim)) (slot : Option (Owner × Commands.Receipt μ ε)) :
    Prop where
  clear : mark = none
  phased : ∀ w, session = some w → w.selections.Phased
  names : waiting = true → ∀ w x, session = some w → w.selections.occupant? = some x →
    ∃ o r, slot = some (o,r) ∧ Names o r tag x

/-- Between two steps no frame is marked, only a claim can set an owner, and a submitted command
that is still in progress names the slot. -/
def Slotted (s : State σ μ ε ρ lim) : Prop :=
  Matched s.submitted s.clipboardTag s.claimFrame s.session (s.runtime.bind (·.clipboard))

/-- A submitted command in progress is that of the slot. -/
theorem Slotted.names {s : State σ μ ε ρ lim} (h : Slotted s) (waiting : s.awaiting = true)
    {w : MultiSession.State lim} {x} (session : s.session = some w)
    (occupied : w.selections.occupant? = some x) :
    ∃ o r, s.runtime.bind (·.clipboard) = some (o,r) ∧ Names o r s.selectionTag x :=
  Matched.names h waiting w x session occupied

/-- The application never gives up an occupied slot by itself. -/
def Retaining (s : State σ μ ε ρ lim) : Prop :=
  (∀ m x, m.clipboard = some x → (s.bindings.2.2.2 m).1.clipboard = some x) ∧
  ∀ m i t out x, m.clipboard = some x → s.bindings.1 m i = .ok (t,out) → t.clipboard = some x

variable {s t : State σ μ ε ρ lim} {m : Windows.Machine σ μ ε ρ lim}
  {out : Windows.Output μ ε} {wire next : MultiSession.State lim}
  {b : Batch σ μ ε ρ lim} {r : ForInStep (Batch σ μ ε ρ lim)}
  {waiting : Bool} {tag : Nat} {mark : Option ClaimFrame}
  {session after : Option (MultiSession.State lim)}
  {slot kept : Option (Owner × Commands.Receipt μ ε)}

private theorem Matched.move (h : Matched waiting tag mark session slot)
    (follow : ∀ w, after = some w → ∃ old, session = some old ∧ old.selections.Follows w.selections)
    (keep : ∀ x, slot = some x → kept = some x) : Matched waiting tag mark after kept := by
  refine ⟨h.clear,?_,?_⟩
  · intro w eq
    obtain ⟨old,found,f⟩ := follow w eq
    exact f.2 (h.phased old found)
  · intro wait w x eq occupied
    obtain ⟨old,found,f⟩ := follow w eq
    obtain ⟨o,r,full,names⟩ := h.names wait old x found (f.1 x occupied)
    exact ⟨o,r,keep _ full,names⟩

private theorem Matched.keep (h : Matched waiting tag mark session slot)
    (keep : ∀ x, slot = some x → kept = some x) : Matched waiting tag mark session kept :=
  h.move (fun w eq => ⟨w,eq,.refl _⟩) keep

private theorem Matched.put (h : Matched waiting tag mark session slot) (found : session = some wire)
    (move : wire.selections.Follows next.selections) :
    Matched waiting tag mark (some next) slot :=
  h.move (fun _ eq => by cases eq; exact ⟨wire,found,move⟩) (fun _ => id)

private theorem Matched.map {f : MultiSession.State lim → MultiSession.State lim}
    (h : Matched waiting tag mark session slot)
    (move : ∀ w : MultiSession.State lim, w.selections.Follows (f w).selections) :
    Matched waiting tag mark (session.map f) slot := by
  refine h.move (fun w eq => ?_) (fun _ => id)
  obtain ⟨old,found,rfl⟩ := Option.map_eq_some_iff.mp eq
  exact ⟨old,found,move old⟩

private theorem Matched.idle (h : Matched waiting tag mark session slot) (n : Nat) :
    Matched false n mark session kept := ⟨h.clear,h.phased,fun h => nomatch h⟩

private theorem relink (h : Slotted s) : Slotted s.relink := by
  unfold State.relink
  dsimp only
  repeat' split
  all_goals exact h

private theorem arm (h : Slotted s) (ok : s.arm m = .ok t) : Slotted t := by
  simp only [State.arm,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok
  all_goals first | exact h | exact relink h | skip
  rename_i present _ _ sent
  exact (relink h).put present (MultiSession.Follows.requestRefresh sent)

/-- The state to commit, with the slot of the machine that takes its place. -/
private theorem commit (h : Matched s.submitted s.clipboardTag s.claimFrame s.session m.clipboard)
    (ok : s.commit m out = .ok t) : Slotted t := by
  replace ok := (commit_split ok).2
  simp only [State.install,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · cases ok; exact h.idle _
  split at ok
  · cases ok; exact h
  split at ok <;> try contradiction
  rename_i armed
  have good := arm (by exact h) armed
  repeat' split at ok <;> try contradiction
  all_goals cases ok; exact good

private theorem deliver {e} (keep : Retaining s)
    (h : Matched s.submitted s.clipboardTag s.claimFrame s.session m.clipboard)
    (ok : s.deliver m e = .ok (t,out)) : Slotted t := by
  simp only [State.deliver,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i call
  split at ok <;> try contradiction
  rename_i committed
  cases ok
  exact commit (h.keep fun x full => keep.2 _ _ _ _ x full call) committed

private theorem slot_timed (s : State σ μ ε ρ lim) (rt : Windows.Machine σ μ ε ρ lim) (time : Instant) :
    (s.timed rt time).2.clipboard = rt.clipboard := by
  unfold State.timed
  dsimp only
  split <;> rfl

private theorem timed (h : Matched s.submitted s.clipboardTag s.claimFrame s.session m.clipboard)
    (time : Instant) :
    Matched (s.timed m time).1.submitted (s.timed m time).1.clipboardTag (s.timed m time).1.claimFrame
      (s.timed m time).1.session (s.timed m time).2.clipboard := by
  rw [slot_timed]
  unfold State.timed State.relink
  dsimp only
  repeat' split
  all_goals exact h

private theorem observe (h : Matched s.submitted s.clipboardTag s.claimFrame s.session m.clipboard)
    (e : Windows.Input μ ρ) :
    Matched (s.observe m e).1.submitted (s.observe m e).1.clipboardTag (s.observe m e).1.claimFrame
      (s.observe m e).1.session (s.observe m e).2.clipboard := by
  cases e <;> first | exact h | exact timed h _

private theorem ordinary (keep : Retaining s)
    (h : Matched s.submitted s.clipboardTag s.claimFrame s.session m.clipboard) (old : Slotted s)
    (ok : s.ordinary m = .ok (t,out)) : Slotted t := by
  simp only [State.ordinary,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i x _
  split at ok
  · cases ok; exact old
  have start : (s.started x m).clipboard = m.clipboard := by
    rw [State.started,(Windows.Machine.restrain_rest ..).1]
    unfold Taken.start
    repeat' split
    all_goals rfl
  refine deliver ?_ (observe (s := {s with inputs := x.rest}) (by rw [start]; exact h) x.input) ok
  unfold Retaining
  rw [observe_bindings]
  exact keep

private theorem run (keep : Retaining s) (h : Slotted s) (ok : s.run = .ok (t,out)) : Slotted t := by
  unfold State.run at ok
  split at ok <;> try contradiction
  rename_i rt runtime
  have full : Matched s.submitted s.clipboardTag s.claimFrame s.session rt.clipboard := by
    simpa only [Slotted,runtime,Option.bind_some] using h
  by_cases busy : rt.busy
  · simp only [busy,↓reduceIte,bind,Except.bind,pure,Except.pure] at ok
    split at ok <;> try contradiction
    rename_i c
    cases ok
    exact commit (full.keep fun x h => keep.1 _ x h) c
  simp only [busy,Bool.false_eq_true,↓reduceIte] at ok
  by_cases clock : s.tick
  · simp only [clock,↓reduceIte] at ok
    refine deliver ?_ ?_ ok
    case refine_2 => exact timed full (s.now-s.epoch)
    have same : Retaining (s.timed rt (s.now-s.epoch)).1 := by
      unfold Retaining
      rw [timed_bindings]
      exact keep
    exact same
  simp only [clock,Bool.false_eq_true,↓reduceIte,pure,Except.pure] at ok
  have scale {w o value} (found : s.session.bind (·.takeScale) = some (w,o,value)) :
      Matched s.submitted s.clipboardTag s.claimFrame (some w) rt.clipboard := by
    obtain ⟨wire,present,took⟩ := Option.bind_eq_some_iff.mp found
    exact full.put present (MultiSession.Follows.takeScale took)
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; exact h)
    | exact ordinary keep full h ok
    | (rename_i found _; cases ok; have k := scale found
       simpa only [Slotted,runtime,Option.bind_some] using k)
    | (rename_i found _; refine deliver ?_ ?_ ok; exact keep; exact scale found)
    | (refine deliver ?_ ?_ ok; exact keep; exact full)

private theorem stage (h : Slotted s) (present : s.session = some wire)
    (ok : s.stage wire = .ok t) : Slotted t := by
  simp only [State.stage,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok
  all_goals first
    | (rename_i call; exact h.put present (MultiSession.Follows.closeWindow call))
    | (rename_i call; exact h.put present (MultiSession.Follows.openWindow call))
    | (rename_i call; exact h.put present (MultiSession.Follows.prepare call))
    | exact h.put present ((MultiSession.Follows.installScale ..).trans
        (MultiSession.Follows.update (by assumption)))
    | exact h.put present (((MultiSession.Follows.installScale ..).trans
        (MultiSession.Follows.update (by assumption))).trans
          (MultiSession.Follows.configure (by assumption)))

private theorem drive (h : Slotted s) (ok : s.dropDrive = .ok t) : Slotted t := by
  simp only [State.dropDrive,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i present
  split at ok <;> try contradiction
  rename_i rt runtime
  have full : Matched s.submitted s.clipboardTag s.claimFrame s.session rt.clipboard := by
    simpa only [Slotted,runtime,Option.bind_some] using h
  repeat' split at ok <;> try contradiction
  all_goals cases ok
  all_goals first
    | exact h
    | (rename_i call; exact h.put present (MultiSession.Follows.configure call))
    | (rename_i got
       simp only [Windows.Machine.fileDrop,bind,Option.bind_eq_some_iff,pure] at got
       obtain ⟨_,_,_,_,eq⟩ := got
       cases eq
       exact full.put present (MultiSession.Follows.drive (by assumption)))
    | exact h.put present (MultiSession.Follows.drive (by assumption))

/-- An accepted submission opens the slot's own transaction. -/
theorem submitted {w : MultiSession.State lim} {o : Owner} {r : Commands.Receipt μ ε}
    (sub : s.submit wire m o r = .ok w) :
    w.selections.Phased ∧ ∀ x, w.selections.occupant? = some x → Names o r s.selectionTag x := by
  obtain ⟨_,_,_,checked,call⟩ := SlotTransfer.submit_iff.mp sub
  obtain ⟨phased,own⟩ := MultiSession.State.submit_occupant call
  refine ⟨phased,fun x occupied => ?_⟩
  cases own x occupied
  refine ⟨rfl,rfl,rfl,?_⟩
  intro p claim
  rcases checked.classified with ⟨q,rfl,_⟩ | ⟨rfl,_⟩
  · cases claim
    obtain ⟨token,text,_,request,_,_,_,_,_,exactText,bytes⟩ := checked.write
    exact ⟨token,text,request,exactText,bytes⟩
  · contradiction

private theorem clipboard (h : Slotted s) (ok : s.clipboard = .ok (t,out)) : Slotted t := by
  simp only [State.clipboard,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i present
  split at ok <;> try contradiction
  rename_i rt runtime
  split at ok <;> try contradiction
  rename_i o r slot
  repeat' split at ok <;> try contradiction
  all_goals cases ok
  all_goals first
    | (refine commit ?_ (by assumption); first
         | exact (h.put present (.refl _)).idle _
         | exact (h.put present (MultiSession.Follows.takeSelection (by assumption))).idle _)
    | (rename_i sub
       obtain ⟨phased,names⟩ := submitted sub
       refine ⟨h.clear,fun w eq => by cases eq; exact phased,?_⟩
       intro _ w x eq occupied
       cases eq
       exact ⟨o,r,by rw [runtime]; exact slot,names x occupied⟩)

private theorem grant (h : Slotted s) (ok : s.grant = .ok (t,out)) : Slotted t := by
  obtain ⟨_,_,o,r,present,_,slot,⟨_,_,_,same,call,_,rfl⟩ | ⟨_,same,fresh,_,rfl⟩ | ⟨_,_,_,from_,_,done⟩⟩ :=
    (State.grant_ok ok).outline
  · obtain ⟨phased,names⟩ := submitted call
    refine ⟨h.clear,fun w eq => by cases eq; exact phased,?_⟩
    intro _ w x eq occupied
    cases eq
    exact ⟨o,r,same.trans slot,names x occupied⟩
  · refine ⟨h.clear,h.phased,fun wait => ?_⟩
    rw [show s.submitted = true from wait] at fresh
    contradiction
  · simp only [State.settle,bind,Except.bind,pure,Except.pure] at done
    split at done <;> try contradiction
    rename_i c
    cases done
    refine commit ?_ c
    rcases from_ with rfl | ⟨_,took⟩
    · exact (h.put present (.refl _)).idle _
    · exact (h.put present (MultiSession.Follows.takeSelection took)).idle _

private theorem finish (h : Slotted s) (ok : s.finish = .ok t) : Slotted t := by
  simp only [State.finish,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok
  exact h.put (by assumption) (MultiSession.Follows.close (by assumption))

private theorem filter (h : Slotted s) (ok : s.filter = .ok t) : Slotted t := by
  simp only [State.filter,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok; exact h

private theorem enqueue {xs} (h : Slotted s) (ok : s.enqueue xs = .ok t) : Slotted t := by
  simp only [State.enqueue,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok; exact h

private theorem refresh {old} (h : Slotted s) (ok : s.refresh old = .ok t) : Slotted t := by
  unfold State.refresh at ok
  dsimp only at ok
  split at ok
  · cases ok; exact h
  · exact enqueue h ok

/-- Losing the connection drops the command, the slot and the offer together. -/
private theorem stop (h : Slotted s) (lost : Bool) : Slotted (s.stop lost) := by
  refine ⟨h.clear,?_,fun h => nomatch h⟩
  intro w eq
  obtain ⟨old,found,rfl⟩ := Option.map_eq_some_iff.mp eq
  exact SelectionWire.State.follows_disconnect.2 (h.phased old found)

theorem admitted {i} (h : Slotted s) (ok : Admitted s i t) : Slotted t := by
  unfold Admitted State.accept at ok
  cases i
  case disconnected => cases ok; exact stop h true
  case clock time =>
    simp only [State.offer,pure,Except.pure] at ok
    have good := h.map fun w => MultiSession.Follows.tick w (max s.now time)
    repeat' split at ok
    all_goals first | (cases ok; exact good) | exact enqueue (by exact good) ok
  case filled =>
    simp only [bind,Except.bind,pure,Except.pure] at ok
    repeat' split at ok <;> try contradiction
    all_goals cases ok
    exact h.put (by assumption) (MultiSession.Follows.presentShared (by assumption))
  case withdrawn serial =>
    cases ok
    exact h.map fun w => SelectionWire.State.follows_withdraw serial
  all_goals
    simp only [State.offer,bind,Except.bind,pure,Except.pure] at ok
    repeat' split at ok
    all_goals first
      | contradiction
      | (cases ok; exact h)
      | exact enqueue (by exact h) ok
      | exact refresh (by exact h) ok

private theorem need {n : Nat} (h : Slotted s) (ok : s.need n = .ok t) : Slotted t := by
  simp only [State.need,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok; exact h

private theorem heard (h : Slotted s) (n : Option Vsync.Notice) : Slotted (s.hear n) := by
  cases n
  · exact h
  · exact relink (by exact h)

private theorem pointed {rd msg events rest answer}
    (ok : s.receivePointed wire rd = .ok (.ready next msg events rest,answer)) :
    wire.selections.Follows next.selections := by
  have base {w ms es rs an} (ok : s.receive wire rd = .ok (.ready w ms es rs,an)) :
      wire.selections.Follows w.selections := by
    unfold State.receive at ok
    split at ok
    · exact MultiSession.Follows.paced ok
    · cases read : wire.receiveBatches rd with
      | error => rw [read] at ok; cases ok
      | ok v =>
        rw [read] at ok
        cases ok
        exact MultiSession.Follows.batch read
  simp only [State.receivePointed,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i got
  split at ok
  · split at ok
    · cases ok; exact .refl _
    · cases ok; exact base got
  · cases ok; exact base got

private theorem read (h : Slotted s) (ok : s.read = .ok t) : Slotted t := by
  simp only [State.read,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · rename_i old present
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    · exact need h ok
    · rename_i wire msg events rest answer got
      have kept : Slotted (State.hear {s.tail wire rest with
          driveDrops := wire.xdndOwner?.isSome,pointer := s.pointer.hear msg} answer) :=
        heard (by exact h.put present (pointed got)) answer
      revert ok kept
      generalize State.hear _ answer = u
      intro ok kept
      repeat' split at ok
      all_goals first
        | contradiction
        | (cases ok; exact stop kept _)
        | exact enqueue kept ok
        | (rename_i e _; cases ok; exact enqueue kept e)
        | (rename_i e _ _; exact enqueue (enqueue kept e) ok)
        | (rename_i e _ _; exact refresh (enqueue kept e) ok)
  · rename_i absent
    split at ok <;> try contradiction
    rename_i got
    split at ok
    · exact need h ok
    · rename_i raw rest
      cases ok
      have free : (s.linked raw).selections.Phased ∧
          ∀ x, (s.linked raw).selections.occupant? ≠ some x := by
        have start : raw.selections = {} := MultiSession.connect_free got
        have f : raw.selections.Follows (s.linked raw).selections := by
          unfold State.linked
          refine SelectionWire.State.Follows.trans ?_ (MultiSession.Follows.tick _ _)
          repeat' split
          all_goals exact .refl _
        rw [start] at f
        exact ⟨f.2 SelectionWire.State.phased_empty,fun x h => nomatch f.1 x h⟩
      refine ⟨h.clear,?_,?_⟩
      · intro w eq; cases eq; exact free.1
      · intro _ w x eq occupied; cases eq; exact (free.2 x occupied).elim

end ClaimSlot

/-! ## The grant behind the slot

A run of the driver submits scoped transfers one after another. Its log has the wire tag and the
grant of each, in order. It is a ghost: no state stores it. -/

namespace ScopedSlot

open Windows.Restricted.Scoped (TransferId Session Stored Submitted unpack? identity)
open Clipboard.Permissions (Candidate)

variable {σ μ ε ρ : Type} {lim : Limits}

/-- The submitted transfers: the wire tag and the grant of each, oldest first. -/
abbrev Log := List (Nat × Candidate)

/-- This grant is for text that comes in. -/
def reading (c : Candidate) : Bool := identity c matches .read _

/-- The submitted reads. -/
def Log.reads (log : Log) : List Candidate := (log.map (·.2)).filter reading

/-- The submitted writes. -/
def Log.writes (log : Log) : List Candidate := (log.map (·.2)).filter (!reading ·)

/-- What the host fixes before it connects. -/
structure Launch (σ μ ε ρ : Type) where
  profile : Windows.Restricted.Profile
  program : Program σ μ ε ρ
  config : Windows.Restricted.Scoped.Config μ
  mode : Runtime.Mode μ

variable {k : Launch σ μ ε ρ}

/-- All callbacks of this connection use the scoped session. -/
def Bound (k : Launch σ μ ε ρ) (s : State σ μ ε ρ lim) : Prop :=
  s.bindings = (fun m e => Windows.Restricted.Scoped.stepMachine k.profile k.program m e k.mode,
    some k.profile,
    fun settings => Windows.Restricted.Scoped.startMachine k.profile k.program settings k.config k.mode,
    fun m => Windows.Restricted.Scoped.resumeMachine k.profile k.program m k.mode)

/-- The log is exact for this machine, tag and stored ID. -/
structure Tracks (k : Launch σ μ ε ρ) (waiting : Bool) (tag : Nat) (id : Option TransferId)
    (m : Windows.Machine σ μ ε ρ lim) (log : Log) : Prop where
  /-- The machine is in a run of the scoped session from its real start, and the submissions of that
  run are those of the log. -/
  run : ∃ rc, Stored k.profile k.program rc k.config k.mode m log.reads log.writes
  /-- No tag is used again. -/
  tags : (log.map (·.1)).Pairwise (· < ·)
  bound : ∀ x ∈ log, x.1 ≤ tag ∧ (waiting = false → x.1 < tag)
  idle : waiting = false → id = none
  /-- The transfer in progress has the current tag, and its typed ID is stored. -/
  busy : waiting = true → ∃ c, id = some (identity c) ∧ (tag,c) ∈ log ∧ Submitted k.profile m c

/-- Between two steps, the log is exactly the submissions of the session, no tag repeats, and a
transfer in progress is the entry with the current tag, whose typed ID is stored. -/
structure Tied (k : Launch σ μ ε ρ) (s : State σ μ ε ρ lim) (log : Log) : Prop where
  bindings : Bound k s
  before : s.runtime = none → log = [] ∧ s.awaiting = false ∧ s.transfer? = none
  tracks : ∀ m, s.runtime = some m → Tracks k s.awaiting s.selectionTag s.transfer? m log

variable {s t : State σ μ ε ρ lim} {m n : Windows.Machine σ μ ε ρ lim} {log : Log}
  {out : Windows.Output μ ε} {wire : MultiSession.State lim}
  {b : Batch σ μ ε ρ lim} {r : ForInStep (Batch σ μ ε ρ lim)}
  {waiting : Bool} {tag : Nat} {id : Option TransferId}

private theorem Tracks.outside (h : Tracks k waiting tag id m log) (scope : n.scope = m.scope)
    (slot : n.clipboard = m.clipboard) : Tracks k waiting tag id n log := by
  obtain ⟨rc,run⟩ := h.run
  refine ⟨⟨rc,run.outside scope (.inl slot)⟩,h.tags,h.bound,h.idle,fun wait => ?_⟩
  obtain ⟨c,same,entry,held⟩ := h.busy wait
  exact ⟨c,same,entry,held.outside scope slot⟩

/-- The slot was given up, and its tag with it. -/
private theorem Tracks.clear (h : Tracks k waiting tag id m log) (scope : n.scope = m.scope)
    (slot : n.clipboard = none) : Tracks k false (tag+1) none n log := by
  obtain ⟨rc,run⟩ := h.run
  exact ⟨⟨rc,run.outside scope (.inr slot)⟩,h.tags,
    fun x mem => ⟨Nat.le_succ_of_le (h.bound x mem).1,fun _ => Nat.lt_succ_of_le (h.bound x mem).1⟩,
    fun _ => rfl,fun h => nomatch h⟩

variable {q : Prop}

/-- The callbacks, and what is known (`q`) while a transfer is in progress. With `s.awaiting` of an
earlier state for `q`, no transfer began since then. -/
private def Fits (q : Prop) (k : Launch σ μ ε ρ) (s : State σ μ ε ρ lim) : Prop :=
  Bound k s ∧ (s.awaiting = true → q)

private structure TiedIf (q : Prop) (k : Launch σ μ ε ρ) (s : State σ μ ε ρ lim) (log : Log) : Prop where
  bindings : Fits q k s
  before : s.runtime = none → log = [] ∧ s.awaiting = false ∧ s.transfer? = none
  tracks : ∀ m, s.runtime = some m → Tracks k s.awaiting s.selectionTag s.transfer? m log

private theorem TiedIf.tied (h : TiedIf q k s log) : Tied k s log := ⟨h.bindings.1,h.before,h.tracks⟩

private theorem Tied.since (h : Tied k s log) : TiedIf (s.awaiting = true) k s log :=
  ⟨⟨h.bindings,id⟩,h.before,h.tracks⟩

private theorem Fits.move (h : Fits q k s) (same : t.bindings = s.bindings)
    (waiting : t.awaiting = s.awaiting) : Fits q k t :=
  ⟨same.trans h.1,by rw [waiting]; exact h.2⟩

/-- The state after one more step, where a machine takes the place of the old one. -/
private structure Next (q : Prop) (k : Launch σ μ ε ρ) (s : State σ μ ε ρ lim) (m : Windows.Machine σ μ ε ρ lim)
    (log : Log) : Prop where
  bindings : Fits q k s
  tracks : Tracks k s.awaiting s.selectionTag s.transfer? m log

private theorem Next.tied (h : Next q k s m log) (now : t.runtime = some m)
    (same : t.bindings = s.bindings) (waiting : t.awaiting = s.awaiting)
    (tag : t.selectionTag = s.selectionTag) (id : t.transfer? = s.transfer?) : TiedIf q k t log := by
  refine ⟨h.bindings.move same waiting,fun none => by rw [now] at none; contradiction,fun n eq => ?_⟩
  cases Option.some.inj (now.symm.trans eq)
  rw [waiting,tag,id]
  exact h.tracks

private theorem TiedIf.next (h : TiedIf q k s log) (now : s.runtime = some m) : Next q k s m log :=
  ⟨h.bindings,h.tracks m now⟩

private theorem Next.outside (h : Next q k s m log) (scope : n.scope = m.scope)
    (slot : n.clipboard = m.clipboard) : Next q k s n log :=
  ⟨h.bindings,h.tracks.outside scope slot⟩

/-- Parts of the state that no transfer depends on. -/
private structure Still (s t : State σ μ ε ρ lim) : Prop where
  bindings : t.bindings = s.bindings
  runtime : t.runtime = s.runtime
  waiting : t.awaiting = s.awaiting
  tag : t.selectionTag = s.selectionTag
  id : t.transfer? = s.transfer?
  monitor : t.monitor = s.monitor

private theorem Still.trans {u : State σ μ ε ρ lim} (h : Still s t) (g : Still t u) : Still s u :=
  ⟨g.bindings.trans h.bindings,g.runtime.trans h.runtime,g.waiting.trans h.waiting,g.tag.trans h.tag,
    g.id.trans h.id,g.monitor.trans h.monitor⟩

private theorem Still.tied (g : Still s t) (h : TiedIf q k s log) : TiedIf q k t log := by
  obtain ⟨bindings,runtime,waiting,tag,id,_⟩ := g
  refine ⟨h.bindings.move bindings waiting,?_,?_⟩
  · rw [runtime,waiting,id]; exact h.before
  · rw [runtime,waiting,tag,id]; exact h.tracks

private theorem Still.next (g : Still s t) (h : Next q k s m log) : Next q k t m log := by
  obtain ⟨bindings,_,waiting,tag,id,_⟩ := g
  refine ⟨h.bindings.move bindings waiting,?_⟩
  rw [waiting,tag,id]
  exact h.tracks

private theorem relink (s : State σ μ ε ρ lim) : Still s s.relink := by
  unfold State.relink
  dsimp only
  repeat' split
  all_goals exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem arm (ok : s.arm m = .ok t) : Still s t := by
  simp only [State.arm,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok
  all_goals first
    | exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    | exact relink s
    | exact (relink s).trans ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem commit (h : Next q k s m log) (ok : s.commit m out = .ok t) : TiedIf q k t log := by
  replace ok := (commit_split ok).2
  simp only [State.install,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · cases ok
    refine ⟨⟨h.bindings.1,(fun h => nomatch h)⟩,(fun none => nomatch none),fun n eq => ?_⟩
    cases eq
    have track : Tracks k s.submitted s.clipboardTag s.transferId m log := h.tracks
    by_cases wait : s.submitted
    · simp only [wait,↓reduceIte] at track ⊢
      exact track.clear rfl rfl
    · simp only [wait,Bool.false_eq_true,↓reduceIte] at track ⊢
      obtain ⟨rc,run⟩ := track.run
      exact ⟨⟨rc,run.outside rfl (.inr rfl)⟩,track.tags,track.bound,fun _ => rfl,fun h => nomatch h⟩
  split at ok
  · cases ok; exact h.tied rfl rfl rfl rfl rfl
  split at ok <;> try contradiction
  rename_i armed
  have still := arm armed
  repeat' split at ok <;> try contradiction
  all_goals
    cases ok
    exact h.tied still.runtime still.bindings still.waiting still.tag still.id

/-- The callbacks of a bound state are those of the scoped session. -/
private theorem Bound.calls (h : Bound k s) :
    (∀ m e, s.give m e = Windows.Restricted.Scoped.stepMachine k.profile k.program m e k.mode) ∧
    s.profile? = some k.profile ∧
    (∀ settings, s.launch settings =
      Windows.Restricted.Scoped.startMachine k.profile k.program settings k.config k.mode) ∧
    ∀ m, s.proceed m = Windows.Restricted.Scoped.resumeMachine k.profile k.program m k.mode := by
  unfold Bound State.bindings at h
  simp only [Prod.mk.injEq] at h
  exact ⟨fun m e => congrFun (congrFun h.1 m) e,h.2.1,congrFun h.2.2.1,congrFun h.2.2.2⟩

private theorem Next.resume (h : Next q k s m log) : Next q k s (s.proceed m).1 log := by
  rw [h.bindings.1.calls.2.2.2 m]
  obtain ⟨rc,run⟩ := h.tracks.run
  refine ⟨h.bindings,⟨rc,run.resume⟩,h.tracks.tags,h.tracks.bound,h.tracks.idle,fun wait => ?_⟩
  obtain ⟨c,same,entry,held⟩ := h.tracks.busy wait
  exact ⟨c,same,entry,held.resume⟩

private theorem Next.step {e} (h : Next q k s m log) (ok : s.give m e = .ok (n,out)) : Next q k s n log := by
  rw [h.bindings.1.calls.1 m e] at ok
  obtain ⟨rc,run⟩ := h.tracks.run
  refine ⟨h.bindings,⟨rc,run.step ok⟩,h.tracks.tags,h.tracks.bound,h.tracks.idle,fun wait => ?_⟩
  obtain ⟨c,same,entry,held⟩ := h.tracks.busy wait
  exact ⟨c,same,entry,held.step ok⟩

private theorem deliver {e} (h : Next q k s m log) (ok : s.deliver m e = .ok (t,out)) : TiedIf q k t log := by
  simp only [State.deliver,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i call
  split at ok <;> try contradiction
  rename_i committed
  cases ok
  exact commit (h.step call) committed

private theorem timed (h : Next q k s m log) (time : Instant) :
    Next q k (s.timed m time).1 (s.timed m time).2 log := by
  have g := (relink s).next h
  unfold State.timed
  dsimp only
  split
  · exact g
  · exact ⟨g.bindings,g.tracks.outside rfl rfl⟩

private theorem observe (h : Next q k s m log) (e : Windows.Input μ ρ) :
    Next q k (s.observe m e).1 (s.observe m e).2 log := by
  cases e <;> first | exact h | exact ⟨h.bindings,h.tracks⟩ | exact timed h _

private theorem ordinary (h : Next q k s m log) (old : TiedIf q k s log)
    (ok : s.ordinary m = .ok (t,out)) : TiedIf q k t log := by
  simp only [State.ordinary,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i x _
  split at ok
  · cases ok; exact ⟨old.bindings,old.before,old.tracks⟩
  refine deliver (observe (s := {s with inputs := x.rest}) ?_ x.input) ok
  obtain ⟨slot,scope,_⟩ := Windows.Machine.restrain_rest (x.start m) s.monitor x.input
  refine ⟨h.bindings,h.tracks.outside ?_ ?_⟩
  all_goals
    unfold State.started
    first | rw [slot] | rw [scope]
    unfold Taken.start
    repeat' split
    all_goals rfl

private theorem run (h : TiedIf q k s log) (ok : s.run = .ok (t,out)) : TiedIf q k t log := by
  unfold State.run at ok
  split at ok <;> try contradiction
  rename_i rt runtime
  have full := h.next runtime
  by_cases busy : rt.busy
  · simp only [busy,↓reduceIte,bind,Except.bind,pure,Except.pure] at ok
    split at ok <;> try contradiction
    rename_i c
    cases ok
    exact commit full.resume c
  simp only [busy,Bool.false_eq_true,↓reduceIte] at ok
  by_cases clock : s.tick
  · simp only [clock,↓reduceIte] at ok
    have g := timed full (s.now-s.epoch)
    refine deliver ?_ ok
    exact ⟨g.bindings,g.tracks⟩
  simp only [clock,Bool.false_eq_true,↓reduceIte,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; exact ⟨h.bindings,h.before,h.tracks⟩)
    | exact ordinary full h ok
    | (refine deliver ?_ ok; exact ⟨full.bindings,full.tracks⟩)

private theorem stage (ok : s.stage wire = .ok t) : Still s t := by
  simp only [State.stage,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok
  all_goals exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem drive (h : TiedIf q k s log) (ok : s.dropDrive = .ok t) : TiedIf q k t log := by
  simp only [State.dropDrive,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i rt runtime
  repeat' split at ok <;> try contradiction
  all_goals cases ok
  all_goals first
    | exact ⟨h.bindings,h.before,h.tracks⟩
    | (rename_i got
       simp only [Windows.Machine.fileDrop,bind,Option.bind_eq_some_iff,pure] at got
       obtain ⟨_,_,_,_,eq⟩ := got
       cases eq
       refine Next.tied (s := s) ?_ rfl rfl rfl rfl rfl
       exact (h.next runtime).outside rfl rfl)

private theorem finish (ok : s.finish = .ok t) : Still s t := by
  simp only [State.finish,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem filter (ok : s.filter = .ok t) : Still s t := by
  simp only [State.filter,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem enqueue {xs} (ok : s.enqueue xs = .ok t) : Still s t := by
  simp only [State.enqueue,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem refresh {old} (ok : s.refresh old = .ok t) : Still s t := by
  unfold State.refresh at ok
  dsimp only at ok
  split at ok
  · cases ok; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact enqueue ok

private theorem stop (h : TiedIf q k s log) (lost : Bool) : TiedIf q k (s.stop lost) log := by
  refine ⟨⟨h.bindings.1,(fun h => nomatch h)⟩,fun none => ⟨(h.before (Option.map_eq_none_iff.mp none)).1,rfl,rfl⟩,
    fun n eq => ?_⟩
  obtain ⟨old,found,rfl⟩ := Option.map_eq_some_iff.mp eq
  exact (h.tracks old found).clear rfl rfl

private theorem admits {i} (h : TiedIf q k s log) (ok : Admitted s i t) : TiedIf q k t log := by
  unfold Admitted State.accept at ok
  cases i
  case disconnected => cases ok; exact stop h true
  all_goals
    simp only [State.offer,bind,Except.bind,pure,Except.pure] at ok
    repeat' split at ok
    all_goals first
      | contradiction
      | (cases ok; exact ⟨h.bindings,h.before,h.tracks⟩)
      | (refine (enqueue ok).tied ?_; exact ⟨h.bindings,h.before,h.tracks⟩)
      | (refine (refresh ok).tied ?_; exact ⟨h.bindings,h.before,h.tracks⟩)

private theorem need {n : Nat} (ok : s.need n = .ok t) : Still s t := by
  simp only [State.need,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem heard (s : State σ μ ε ρ lim) (n : Option Vsync.Notice) : Still s (s.hear n) := by
  cases n
  · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact (relink s).trans ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem read (h : TiedIf q k s log) (ok : s.read = .ok t) : TiedIf q k t log := by
  simp only [State.read,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · rename_i old present
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    · exact (need ok).tied h
    · rename_i wire msg events rest answer got
      have kept : TiedIf q k (State.hear {s.tail wire rest with
          driveDrops := wire.xdndOwner?.isSome,pointer := s.pointer.hear msg} answer) log :=
        (heard _ answer).tied ⟨h.bindings,h.before,h.tracks⟩
      revert ok kept
      generalize State.hear _ answer = u
      intro ok kept
      repeat' split at ok
      all_goals first
        | contradiction
        | (cases ok; exact stop kept _)
        | exact (enqueue ok).tied kept
        | (rename_i e _; cases ok; exact (enqueue e).tied kept)
        | (rename_i e _ _; exact ((enqueue e).trans (enqueue ok)).tied kept)
        | (rename_i e _ _; exact ((enqueue e).trans (refresh ok)).tied kept)
  · split at ok <;> try contradiction
    split at ok
    · exact (need ok).tied h
    · cases ok
      exact ⟨h.bindings,h.before,h.tracks⟩

/-- Taking an input starts no transfer. -/
theorem admitted {i} (h : Tied k s log) (ok : Admitted s i t) : Tied k t log := (admits h.since ok).tied

/-! ### The log -/

@[simp] private theorem reads_snoc (log : Log) (n : Nat) (c : Candidate) :
    Log.reads (log ++ [(n,c)]) =
      Windows.Restricted.Scoped.recordRead c (.submit c) log.reads := by
  unfold Log.reads Windows.Restricted.Scoped.recordRead reading
  cases kind : identity c <;> simp [kind,Clipboard.Permissions.Action.record,List.filter_append]

@[simp] private theorem writes_snoc (log : Log) (n : Nat) (c : Candidate) :
    Log.writes (log ++ [(n,c)]) =
      Windows.Restricted.Scoped.recordWrite c (.submit c) log.writes := by
  unfold Log.writes Windows.Restricted.Scoped.recordWrite reading
  cases kind : identity c <;> simp [kind,Clipboard.Permissions.Action.record,List.filter_append]

/-- No typed ID is submitted twice. -/
private theorem Tracks.once (h : Tracks k waiting tag id m log) :
    (log.map fun x => identity x.2).Nodup := by
  obtain ⟨_,s,_,run⟩ := h.run
  have all := run.traces.once
  have perm := (List.filter_append_perm reading (log.map (·.2))).map identity
  rw [List.map_append,List.map_map] at perm
  refine perm.nodup_iff.mp ?_
  have reads : (List.filter reading (log.map (·.2))).map identity =
      log.reads.map fun c => TransferId.read c.serial := by
    refine List.map_congr_left fun c mem => ?_
    have kind := (List.mem_filter.mp mem).2
    unfold reading identity at kind
    unfold identity
    split <;> simp_all
  have writes : (List.filter (!reading ·) (log.map (·.2))).map identity =
      log.writes.map fun c => TransferId.write c.serial := by
    refine List.map_congr_left fun c mem => ?_
    have kind := (List.mem_filter.mp mem).2
    unfold reading identity at kind
    unfold identity
    split <;> simp_all
  rw [reads,writes]
  exact all

private theorem same_entry {α β : Type} {f : α → β} {l : List α} (once : (l.map f).Nodup) {x y : α}
    (hx : x ∈ l) (hy : y ∈ l) (eq : f x = f y) : x = y := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rw [List.map_cons,List.nodup_cons] at once
    rcases List.mem_cons.mp hx with first | later <;> rcases List.mem_cons.mp hy with head | tail
    · exact first.trans head.symm
    · exact absurd (List.mem_map.mpr ⟨y,tail,by rw [← eq,first]⟩) once.1
    · exact absurd (List.mem_map.mpr ⟨x,later,by rw [eq,head]⟩) once.1
    · exact ih once.2 later tail

/-- No typed ID is handed to the wire twice. -/
theorem Tied.once (h : Tied k s log) : (log.map fun x => identity x.2).Nodup := by
  cases now : s.runtime with
  | none => rw [(h.before now).1]; exact List.nodup_nil
  | some m => exact (h.tracks m now).once

/-- A wire tag names one grant, and a grant crosses under one wire tag. So a result, which carries
the tag, can only be for that grant, however often the slot was used. -/
theorem Tied.exact (h : Tied k s log) {x y : Nat × Candidate} (hx : x ∈ log) (hy : y ∈ log) :
    (x.1 = y.1 → x = y) ∧ (identity x.2 = identity y.2 → x = y) := by
  cases now : s.runtime with
  | none => rw [(h.before now).1] at hx; contradiction
  | some m =>
    have track := h.tracks m now
    refine ⟨same_entry (f := (·.1)) ?_ hx hy,same_entry (f := fun x => identity x.2) track.once hx hy⟩
    exact track.tags.imp fun lt eq => Nat.ne_of_lt lt eq

/-! ### What a step for a scoped transfer does -/

open Windows.Restricted.Scoped (Reply matchesSlot recordRead recordWrite)

/-- After a transfer ended, the application goes on from exactly this machine, with one budget of the
scoped session. The last machine of an application that ends is not kept. -/
def Onward (k : Launch σ μ ε ρ) (m : Windows.Machine σ μ ε ρ lim) (t : State σ μ ε ρ lim) : Prop :=
  ∃ n raw, Windows.Restricted.Scoped.resumeMachine k.profile k.program m k.mode = (n,raw) ∧
    (raw.exit = none → t.runtime = some n)

/-- The answer of one step, in terms of the log. -/
inductive Crossed (k : Launch σ μ ε ρ) (s : State σ μ ε ρ lim) (log : Log) (t : State σ μ ε ρ lim) :
    Log → Prop where
  /-- The grant in the slot was good at this moment, the wire was free, and the wire got the command
  under the current tag. If it refused, both the tag and the grant are used up. -/
  | handed {wire rt r c} {held bound : Session k.profile σ μ ε ρ lim}
      (fresh : s.awaiting = false) (session : s.session = some wire) (runtime : s.runtime = some rt)
      (slot : rt.clipboard = some (c.target.window,r)) (fits : matchesSlot c r = true)
      (opened : unpack? k.profile rt = some held)
      (prepared : held.prepare (s.now-s.epoch) = (bound,.selected c))
      (allowed : bound.Authorized (s.now-s.epoch) c) (free : wire.selections.available = true)
      (sent : (t.awaiting = true ∧ t.selectionTag = s.selectionTag ∧ t.transfer? = some (identity c) ∧
          ∃ m w, t.runtime = some m ∧ t.session = some w ∧ Submitted k.profile m c ∧
            s.submit wire m c.target.window r = .ok w) ∨
        (t.awaiting = false ∧ t.selectionTag = s.selectionTag+1)) :
      Crossed k s log t (log ++ [(s.selectionTag,c)])
  /-- The wire is occupied. The grant was checked again and keeps its place. -/
  | stalled {wire rt c} {held bound : Session k.profile σ μ ε ρ lim}
      (fresh : s.awaiting = false) (session : s.session = some wire) (runtime : s.runtime = some rt)
      (opened : unpack? k.profile rt = some held)
      (prepared : held.prepare (s.now-s.epoch) = (bound,.selected c))
      (allowed : bound.Authorized (s.now-s.epoch) c) (full : wire.selections.available = false)
      (kept : t.awaiting = false ∧ t.selectionTag = s.selectionTag ∧ t.session = s.session ∧
        t.runtime = some bound.pack ∧ bound.pack.clipboard = rt.clipboard)
      (waits : ∃ again, unpack? k.profile bound.pack = some again ∧ again.current = some c) :
      Crossed k s log t log
  /-- There was no grant, or it lapsed. The tag is used up. -/
  | refused {wire rt} (fresh : s.awaiting = false) (session : s.session = some wire)
      (runtime : s.runtime = some rt)
      (ended : t.awaiting = false ∧ t.selectionTag = s.selectionTag+1) : Crossed k s log t log
  /-- The wire reports a result. Its tag names the entry of the log whose grant ends. -/
  | answered {wire rt answer w c reply} {held next : Session k.profile σ μ ε ρ lim}
      (waiting : s.awaiting = true) (session : s.session = some wire) (runtime : s.runtime = some rt)
      (took : wire.takeSelection = some (answer,w)) (tag : answer.tag = s.selectionTag)
      (owner : answer.owner = c.target.window) (entry : (answer.tag,c) ∈ log)
      (opened : unpack? k.profile rt = some held) (inSlot : held.Holds c)
      (ended : held.complete (s.now-s.epoch) (identity c) (terminal answer.result) = (next,reply))
      (reply : reply = .delivered ∨ reply = .written ∨ reply = .refused)
      (onward : Onward k next.pack t)
      (after : t.awaiting = false ∧ t.selectionTag = s.selectionTag+1) : Crossed k s log t log

private theorem commit_tag (idle : s.submitted = false) (ok : s.commit m out = .ok t) :
    t.clipboardTag = s.clipboardTag := by
  replace ok := (commit_split ok).2
  simp only [State.install,bind,Except.bind,pure,Except.pure,idle] at ok
  split at ok
  · cases ok; rfl
  split at ok
  · cases ok; rfl
  split at ok <;> try contradiction
  rename_i armed
  have same := (arm armed).tag
  repeat' split at ok <;> try contradiction
  all_goals cases ok; exact same

/-- The end of a transfer uses up its tag. -/
private theorem settled {failed} {o : Owner} (ok : s.settle wire m o failed = .ok (t,out))
    (bindings : Bound k s) (run : ∃ rc, Stored k.profile k.program rc k.config k.mode m log.reads log.writes)
    (tags : (log.map (·.1)).Pairwise (· < ·)) (bound : ∀ x ∈ log, x.1 ≤ s.clipboardTag) :
    Tied k t log ∧ (t.awaiting = false ∧ t.selectionTag = s.selectionTag+1) ∧ Onward k m t := by
  simp only [State.settle,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i c
  cases ok
  obtain ⟨rc,run⟩ := run
  have track : Tracks k false (s.clipboardTag+1) none m log :=
    ⟨⟨rc,run⟩,tags,fun x mem => ⟨Nat.le_succ_of_le (bound x mem),fun _ => Nat.lt_succ_of_le (bound x mem)⟩,
      fun _ => rfl,fun h => nomatch h⟩
  have next := (Next.resume (q := True) (s := s.stop false) (k := k) (m := m) (log := log)
    ⟨⟨bindings,fun _ => trivial⟩,track⟩).tracks
  refine ⟨(commit (q := True) ?_ c).tied,⟨(commit_runtime rfl c).1,commit_tag rfl c⟩,?_⟩
  · exact ⟨⟨bindings,fun _ => trivial⟩,next⟩
  · have go := bindings.calls.2.2.2 m
    refine ⟨(s.proceed m).1,(s.proceed m).2,go.symm,fun stays => ?_⟩
    refine (commit_runtime rfl c).2 ?_
    cases failed <;> exact stays

/-- A step that leaves a transfer in progress gave a command to the wire. The application kept
everything that a gesture or a route depends on, and its slot or none. -/
theorem submitted (g : Grant s t out) (fresh : s.awaiting = false) (began : t.awaiting = true) :
    ∃ wire rt o r next w, s.session = some wire ∧ s.runtime = some rt ∧ rt.clipboard = some (o,r) ∧
      Windows.Restricted.Scoped.Keeps rt next ∧ Windows.Restricted.Scoped.Narrows rt next ∧
      (next.clipboard = rt.clipboard ∨ next.clipboard = none) ∧
      s.submit wire next o r = .ok w ∧ t.session = some w ∧ t.runtime = some next ∧
      t.selectionTag = s.selectionTag := by
  have over {wire : MultiSession.State lim} {m : Windows.Machine σ μ ε ρ lim} {o : Owner} {failed}
      (ok : s.settle wire m o failed = .ok (t,out)) : False := by
    simp only [State.settle,bind,Except.bind,pure,Except.pure] at ok
    split at ok <;> try contradiction
    rename_i c
    cases ok
    rw [(commit_runtime rfl c).1] at began
    contradiction
  cases g with
  | submit profile session runtime slot opened _ prepared passed call =>
    rename_i held _ next _ _ _
    have first := held.prepare_keeps (s.now-s.epoch)
    rw [prepared] at first
    have second := Session.handoff_keeps passed
    obtain ⟨same,packed⟩ := Windows.Restricted.Scoped.pack_unpack opened
    have less := held.prepare_narrows (s.now-s.epoch)
    rw [prepared,packed] at less
    rw [same] at first
    refine ⟨_,_,_,_,next.pack,_,session,runtime,slot,
      (first.1.trans second.1).trans (.of_state rfl),less.trans (Session.handoff_narrows passed),
      ?_,call,rfl,rfl,rfl⟩
    rcases second.2 with eq | none
    · rcases first.2 with eq' | none
      · exact .inl (eq.trans eq')
      · exact .inr (eq.trans none)
    · exact .inr none
  | stall _ _ _ _ _ no => rw [show s.submitted = true from began] at no; contradiction
  | refuse _ _ _ _ _ _ _ done | lapse _ _ _ _ _ _ _ _ done | reject _ _ _ _ _ _ _ _ _ done => exact (over done).elim
  | reply _ _ _ _ _ sent => rw [show s.submitted = false from fresh] at sent; contradiction

/-- A step for a scoped transfer keeps the log exact and adds at most the transfer that it hands
to the wire. -/
theorem crossed (h : Tied k s log) (g : Grant s t out) :
    ∃ log', Tied k t log' ∧ Crossed k s log t log' := by
  have fixed {cfg} (profile : s.profile? = some cfg) : k.profile = cfg :=
    Option.some.inj (h.bindings.calls.2.1.symm.trans profile)
  have reached {rt} {held : Session k.profile σ μ ε ρ lim} (now : s.runtime = some rt)
      (opened : unpack? k.profile rt = some held) :
      ∃ rc, Session.Reached k.profile k.program rc k.config k.mode held log.reads log.writes := by
    obtain ⟨rc,a,found,run⟩ := (h.tracks rt now).run
    cases Option.some.inj (opened.symm.trans found)
    exact ⟨rc,run⟩
  have quiet {c : Candidate} {action : Clipboard.Permissions.Action}
      (none : ∀ l, action.record l = l) :
      recordRead c action log.reads = log.reads ∧ recordWrite c action log.writes = log.writes := by
    unfold recordRead recordWrite
    split <;> exact ⟨by first | exact none _ | rfl,by first | exact none _ | rfl⟩
  cases g with
  | @submit cfg wire rt o r w held bound next c sent profile session runtime slot opened fresh prepared passed call =>
    cases fixed profile
    have track := h.tracks rt runtime
    obtain ⟨rc,run⟩ := reached runtime opened
    obtain ⟨same,ready,allowed,machine,_⟩ := Session.submitted passed
    cases same
    have run := (run.prepare (s.now-s.epoch))
    rw [prepared] at run
    have run := (run.handoff passed).pack
    rw [← reads_snoc log s.clipboardTag,← writes_snoc log s.clipboardTag] at run
    obtain ⟨_,_,⟨r',full,fits⟩,_⟩ := id allowed
    have where_ : bound.machine = rt := (Session.prepared prepared).1.trans (Windows.Restricted.Scoped.pack_unpack opened).1
    rw [where_] at full
    cases Option.some.inj (slot.symm.trans full)
    have held' := Submitted.handoff passed
    refine ⟨_,⟨h.bindings,(fun none => nomatch none),fun n eq => ?_⟩,
      .handed fresh session runtime slot fits opened prepared allowed
        (by simpa using ready) (.inl ⟨rfl,rfl,rfl,_,_,rfl,rfl,held',call⟩)⟩
    cases eq
    refine ⟨⟨rc,run⟩,?_,?_,(fun h => nomatch h),fun _ =>
      ⟨c,rfl,List.mem_append_right _ (List.mem_singleton.mpr rfl),held'⟩⟩
    · rw [List.map_append,List.pairwise_append]
      refine ⟨track.tags,by simp,fun a mem b last => ?_⟩
      obtain ⟨x,at_,rfl⟩ := List.mem_map.mp mem
      simp only [List.map_cons,List.map_nil,List.mem_singleton] at last
      subst last
      exact (track.bound x at_).2 fresh
    · intro x mem
      rcases List.mem_append.mp mem with mem | mem
      · exact ⟨(track.bound x mem).1,fun h => nomatch h⟩
      · cases List.mem_singleton.mp mem
        exact ⟨Nat.le_refl _,fun h => nomatch h⟩
  | @stall cfg wire rt o r held bound next c profile session runtime slot opened fresh prepared passed =>
    cases fixed profile
    have track := h.tracks rt runtime
    obtain ⟨rc,run⟩ := reached runtime opened
    obtain ⟨allowed,rfl,full,_⟩ := Session.stalled passed
    have run := (run.prepare (s.now-s.epoch))
    rw [prepared] at run
    have where_ : next.machine = rt := (Session.prepared prepared).1.trans (Windows.Restricted.Scoped.pack_unpack opened).1
    refine ⟨log,⟨h.bindings,(fun none => nomatch none),fun n eq => ?_⟩,
      .stalled fresh session runtime opened prepared allowed (by simpa using full)
        ⟨fresh,rfl,rfl,rfl,by rw [← where_]; rfl⟩
        ⟨_,Windows.Restricted.Scoped.unpack_pack _,(Session.prepared prepared).2.1⟩⟩
    cases eq
    refine ⟨⟨rc,run.pack⟩,track.tags,track.bound,track.idle,fun wait => ?_⟩
    rw [show s.submitted = true from wait] at fresh
    contradiction
  | @refuse cfg wire rt o r t out e held bound profile session runtime slot opened fresh prepared done =>
    cases fixed profile
    have track := h.tracks rt runtime
    obtain ⟨rc,run⟩ := reached runtime opened
    have run := (run.prepare (s.now-s.epoch))
    rw [prepared] at run
    obtain ⟨tied,after,onward⟩ := settled done h.bindings ⟨rc,run.pack⟩ track.tags fun x mem => (track.bound x mem).1
    exact ⟨log,tied,.refused fresh session runtime after⟩
  | @lapse cfg wire rt o r t out e held bound next c profile session runtime slot opened fresh prepared passed done =>
    cases fixed profile
    have track := h.tracks rt runtime
    obtain ⟨rc,run⟩ := reached runtime opened
    have run := (run.prepare (s.now-s.epoch))
    rw [prepared] at run
    have run := (run.handoff passed).pack
    rw [(quiet fun _ => rfl).1,(quiet fun _ => rfl).2] at run
    obtain ⟨tied,after,onward⟩ := settled done h.bindings ⟨rc,run⟩ track.tags fun x mem => (track.bound x mem).1
    exact ⟨log,tied,.refused fresh session runtime after⟩
  | @reject cfg wire rt o r t out e held bound next c sent profile session runtime slot opened fresh prepared passed call done =>
    cases fixed profile
    have track := h.tracks rt runtime
    obtain ⟨rc,run⟩ := reached runtime opened
    obtain ⟨same,ready,allowed,machine,_⟩ := Session.submitted passed
    cases same
    have run := (run.prepare (s.now-s.epoch))
    rw [prepared] at run
    have run := ((run.handoff passed).retire (identity c)).pack
    rw [← reads_snoc log s.clipboardTag,← writes_snoc log s.clipboardTag] at run
    obtain ⟨_,_,⟨r',full,fits⟩,_⟩ := id allowed
    have where_ : bound.machine = rt := (Session.prepared prepared).1.trans (Windows.Restricted.Scoped.pack_unpack opened).1
    rw [where_] at full
    cases Option.some.inj (slot.symm.trans full)
    obtain ⟨tied,after,onward⟩ := settled done h.bindings ⟨rc,run⟩ (by
      rw [List.map_append,List.pairwise_append]
      refine ⟨track.tags,by simp,fun a mem b last => ?_⟩
      obtain ⟨x,at_,rfl⟩ := List.mem_map.mp mem
      simp only [List.map_cons,List.map_nil,List.mem_singleton] at last
      subst last
      exact (track.bound x at_).2 fresh) (fun x mem => by
      rcases List.mem_append.mp mem with mem | mem
      · exact (track.bound x mem).1
      · cases List.mem_singleton.mp mem
        exact Nat.le_refl _)
    exact ⟨_,tied,.handed fresh session runtime slot fits opened prepared allowed
      (by simpa using ready) (.inr after)⟩
  | @reply cfg wire rt o r t out w answer id reply failed held next profile session runtime slot opened sent took owner tag channel stored ended known told done =>
    cases fixed profile
    have track := h.tracks rt runtime
    obtain ⟨rc,run⟩ := reached runtime opened
    obtain ⟨c,same,entry,held',found,holds,_⟩ := track.busy sent
    cases Option.some.inj (opened.symm.trans found)
    cases Option.some.inj (stored.symm.trans same)
    have run := (run.complete (s.now-s.epoch) (identity c) (terminal answer.result))
    rw [ended] at run
    obtain ⟨tied,after,onward⟩ := settled done h.bindings ⟨rc,run.pack⟩ track.tags fun x mem => (track.bound x mem).1
    obtain ⟨_,r',full,_⟩ := id holds
    rw [(Windows.Restricted.Scoped.pack_unpack opened).1] at full
    cases Option.some.inj (slot.symm.trans full)
    refine ⟨log,tied,.answered sent session runtime took tag owner (by rw [tag]; exact entry) opened holds
      ended ?_ onward after⟩
    cases reply <;> simp at known ⊢

/-- A good grant goes to a free wire in this very step, with its command. -/
theorem sends {wire : MultiSession.State lim} {rt : Windows.Machine σ μ ε ρ lim}
    {held bound : Session k.profile σ μ ε ρ lim} {c : Candidate} (h : Tied k s log)
    (session : s.session = some wire) (runtime : s.runtime = some rt) (fresh : s.awaiting = false)
    (opened : unpack? k.profile rt = some held)
    (prepared : held.prepare (s.now-s.epoch) = (bound,.selected c))
    (allowed : bound.Authorized (s.now-s.epoch) c) (first : bound.position c = some 0)
    (free : wire.selections.available = true)
    (accepts : ∀ (m : Windows.Machine σ μ ε ρ lim) r, m.clipboard = some (c.target.window,r) → m.state = rt.state →
      rt.clipboard = some (c.target.window,r) → ∃ w, s.submit wire m c.target.window r = .ok w) :
    ∃ t, s.grant = .ok (t,{}) ∧ t.awaiting = true ∧ t.transfer? = some (identity c) ∧
      t.selectionTag = s.selectionTag := by
  obtain ⟨_,next,go⟩ := Session.handoff_ready allowed first
  obtain ⟨_,_,⟨r,full,_⟩,_⟩ := id allowed
  have where_ : bound.machine = rt :=
    (Session.prepared prepared).1.trans (Windows.Restricted.Scoped.pack_unpack opened).1
  have same := (Session.submitted go).2.2.2.1
  obtain ⟨w,call⟩ := accepts next.pack r (by
      show next.machine.clipboard = _
      rw [same,full]) (by
      show next.machine.state = _
      rw [same,where_]) (by rw [← where_]; exact full)
  change s.submitted = false at fresh
  rw [where_] at full
  simp only [State.grant,session,runtime,full,h.bindings.calls.2.1,opened,fresh,prepared,free,go,call,
    Bool.false_eq_true,↓reduceIte,pure,Except.pure]
  exact ⟨_,rfl,rfl,rfl,rfl⟩

/-- The application starts with an empty log. -/
private theorem launched {settings} (h : TiedIf q k s log) (work : s.work = .launch)
    (call : s.launch settings = .ok (m,out)) {w : MultiSession.State lim}
    (ok : ({s with epoch := s.now,session := some w} : State σ μ ε ρ lim).commit m out = .ok t) :
    TiedIf q k t log := by
  obtain ⟨rfl,idle,none⟩ := h.before (Installation.launch_ready work).1
  rw [h.bindings.1.calls.2.2.1] at call
  change s.submitted = false at idle
  refine commit ?_ ok
  refine ⟨h.bindings,⟨⟨settings,.start call⟩,.nil,(fun _ mem => nomatch mem),fun _ => none,?_⟩⟩
  intro wait
  rw [show s.submitted = true from wait] at idle
  contradiction

/-- Every other branch of the scheduler keeps the log, and starts no transfer. -/
theorem iterated_other (h : Tied k b.1 log) (kind : ¬ b.1.granting) (ok : iteration b = .ok r) :
    Tied k r.value.1 log ∧ (r.value.1.awaiting = true → b.1.awaiting = true) := by
  suffices all : TiedIf (b.1.awaiting = true) k r.value.1 log from ⟨all.tied,all.bindings.2⟩
  have whole := h
  replace h := h.since
  have other : ¬ b.1.handlingSlot := by
    intro slot
    obtain ⟨m,now,none⟩ := SlotTransfer.unscoped slot
    obtain ⟨_,a,found,_⟩ := (whole.tracks m now).run
    simp [unpack?,none] at found
  unfold State.granting at kind
  unfold State.handlingSlot at other
  simp only [iteration,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  all_goals
    first | contradiction | skip
    repeat' split at ok <;> try contradiction
    all_goals cases ok
    all_goals first
      | exact h
      | exact ⟨h.bindings,h.before,h.tracks⟩
      | exact (filter (by assumption)).tied h
      | exact drive h (by assumption)
      | exact (finish (by assumption)).tied h
      | exact (stage (by assumption)).tied h
      | exact run h (by assumption)
      | exact read h (by assumption)
      | exact launched h (by assumption) (by assumption) (by assumption)

end ScopedSlot

/-! ## The start of a transfer, for every launch -/

namespace SlotStart

variable {s t u : State σ μ ε ρ lim} {m : Windows.Machine σ μ ε ρ lim} {out : Windows.Output μ ε}
  {wire : MultiSession.State lim} {b : Batch σ μ ε ρ lim} {r : ForInStep (Batch σ μ ε ρ lim)}

/-- No transfer started from the first state to the second. -/
private def Later (s t : State σ μ ε ρ lim) : Prop := t.awaiting = true → s.awaiting = true

private theorem still (h : ScopedSlot.Still s t) : Later s t := fun wait => h.waiting.symm.trans wait

private theorem commit (ok : s.commit m out = .ok t) : Later s t := by
  replace ok := (commit_split ok).2
  simp only [State.install,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · cases ok; exact fun h => nomatch h
  split at ok
  · cases ok; exact id
  split at ok <;> try contradiction
  rename_i armed
  have same := still (ScopedSlot.arm armed)
  repeat' split at ok <;> try contradiction
  all_goals
    cases ok
    exact same

private theorem deliver {e} (ok : s.deliver m e = .ok (t,out)) : Later s t := by
  simp only [State.deliver,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i committed
  cases ok
  exact commit committed

private theorem timed (m : Windows.Machine σ μ ε ρ lim) (time : Instant) :
    Later s (s.timed m time).1 := by
  have same := still (ScopedSlot.relink s)
  unfold State.timed
  dsimp only
  split <;> exact same

private theorem observe (m : Windows.Machine σ μ ε ρ lim) (e : Windows.Input μ ρ) :
    Later s (s.observe m e).1 := by
  cases e <;> first | exact id | exact timed m _

private theorem ordinary (ok : s.ordinary m = .ok (t,out)) : Later s t := by
  simp only [State.ordinary,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i x _
  split at ok
  · cases ok; exact id
  exact fun wait => observe (s := {s with inputs := x.rest}) _ x.input (deliver ok wait)

private theorem run (ok : s.run = .ok (t,out)) : Later s t := by
  unfold State.run at ok
  split at ok <;> try contradiction
  rename_i rt runtime
  by_cases busy : rt.busy
  · simp only [busy,↓reduceIte,bind,Except.bind,pure,Except.pure] at ok
    split at ok <;> try contradiction
    rename_i c
    cases ok
    exact commit c
  simp only [busy,Bool.false_eq_true,↓reduceIte] at ok
  by_cases clock : s.tick
  · simp only [clock,↓reduceIte] at ok
    have done := deliver ok
    exact fun wait => timed rt (s.now-s.epoch) (done wait)
  simp only [clock,Bool.false_eq_true,↓reduceIte,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; exact id)
    | exact ordinary ok
    | (have done := deliver ok; exact fun wait => done wait)

private theorem drive (ok : s.dropDrive = .ok t) : Later s t := by
  simp only [State.dropDrive,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok
  all_goals exact id

private theorem read (ok : s.read = .ok t) : Later s t := by
  simp only [State.read,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · rename_i old present
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    · exact still (ScopedSlot.need ok)
    · rename_i wire msg events rest answer got
      have kept : Later s (State.hear {s.tail wire rest with
          driveDrops := wire.xdndOwner?.isSome,pointer := s.pointer.hear msg} answer) := by
        have same := (ScopedSlot.heard {s.tail wire rest with
          driveDrops := wire.xdndOwner?.isSome,pointer := s.pointer.hear msg} answer).waiting
        exact fun wait => same.symm.trans wait
      revert ok kept
      generalize State.hear _ answer = u
      intro ok kept
      repeat' split at ok
      all_goals first
        | contradiction
        | (cases ok; exact fun h : false = true => nomatch h)
        | exact fun wait => kept (still (ScopedSlot.enqueue ok) wait)
        | (rename_i e _; cases ok; exact fun wait => kept (still (ScopedSlot.enqueue e) wait))
        | (rename_i e _ _
           exact fun wait => kept (still ((ScopedSlot.enqueue e).trans (ScopedSlot.enqueue ok)) wait))
        | (rename_i e _ _
           exact fun wait => kept (still ((ScopedSlot.enqueue e).trans (ScopedSlot.refresh ok)) wait))
  · split at ok <;> try contradiction
    split at ok
    · exact still (ScopedSlot.need ok)
    · cases ok
      exact id

/-- Taking an input starts no transfer. -/
theorem admitted {i} (ok : Admitted s i t) : t.awaiting = true → s.awaiting = true := by
  unfold Admitted State.accept at ok
  cases i
  case disconnected => cases ok; exact fun h => nomatch h
  all_goals
    simp only [State.offer,bind,Except.bind,pure,Except.pure] at ok
    repeat' split at ok
    all_goals first
      | contradiction
      | (cases ok; exact id)
      | (have k := still (ScopedSlot.enqueue ok); exact fun wait => k wait)
      | (have k := still (ScopedSlot.refresh ok); exact fun wait => k wait)

/-- Only the two clipboard branches of the scheduler can start a transfer. -/
theorem branch (ok : iteration b = .ok r) (idle : b.1.awaiting = false) (began : r.value.1.awaiting = true) :
    b.1.handlingSlot ∨ b.1.granting := by
  by_cases slot : b.1.handlingSlot
  · exact .inl slot
  by_cases grant : b.1.granting
  · exact .inr grant
  suffices all : Later b.1 r.value.1 from absurd (idle.symm.trans (all began)) (by decide)
  unfold State.granting at grant
  unfold State.handlingSlot at slot
  simp only [iteration,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  all_goals
    first | contradiction | skip
    repeat' split at ok <;> try contradiction
    all_goals cases ok
    all_goals first
      | exact id
      | exact still (ScopedSlot.filter (by assumption))
      | exact drive (by assumption)
      | exact still (ScopedSlot.finish (by assumption))
      | exact still (ScopedSlot.stage (by assumption))
      | exact run (by assumption)
      | exact read (by assumption)
      | (rename_i done; have k := commit done; exact fun wait => k wait)

/-- The branch that starts a transfer hands the command in
the slot to the wire, through the one function that checks the profile. -/
theorem iterated (ok : iteration b = .ok r) (idle : b.1.awaiting = false)
    (began : r.value.1.awaiting = true) :
    ∃ wire rt m o c w, b.1.session = some wire ∧ b.1.runtime = some rt ∧
      rt.clipboard = some (o,c) ∧ m.clipboard = rt.clipboard ∧ b.1.submit wire m o c = .ok w ∧
      r.value.1.session = some w ∧ r.value.1.runtime = some m := by
  rcases branch ok idle began with slot | grant
  · obtain ⟨_,call⟩ := iteration_slot slot ok
    obtain ⟨wire,rt,o,c,w,session,runtime,full,_,sub,after⟩ := clipboard_submitted call began
    exact ⟨wire,rt,rt,o,c,w,session,runtime,full,rfl,sub,after,
      (clipboard_waits began call).1.trans runtime⟩
  · obtain ⟨_,call,_⟩ := iteration_grant grant ok
    obtain ⟨wire,rt,o,c,session,runtime,full,⟨w,m,_,same,sub,_,eq⟩ | ⟨_,_,fresh,_,eq⟩ |
      ⟨_,_,_,_,_,done⟩⟩ := (State.grant_ok call).outline
    · exact ⟨wire,rt,m,o,c,w,session,runtime,full,same,sub,by rw [eq],by rw [eq]⟩
    · rw [eq] at began
      exact absurd (fresh.symm.trans began) (by decide)
    · simp only [State.settle,bind,Except.bind,pure,Except.pure] at done
      split at done <;> try contradiction
      rename_i c
      cases done
      exact nomatch commit c began

end SlotStart

/-! ## The protected suffix of a display batch -/

/-- The selection branch of the actual transport scheduler. -/
def State.writingSelection (s : State σ μ ε ρ lim) : Prop := s.work = .selectionWrite

namespace ClaimFrame

variable {b : Batch σ μ ε ρ lim} {r : ForInStep (Batch σ μ ε ρ lim)}
  {t : State σ μ ε ρ lim} {out : Output μ ε} {wire : MultiSession.State lim}
  {write : MultiSession.SelectionWrite wire}

/-- A typed claim that fits this iteration is the last packet. A barrier,
a peer reply or a verification request follows the normal append path. -/
theorem selection_end (work : b.1.writingSelection) (session : b.1.session = some wire)
    (poll : wire.pollSelection = .ok (some write))
    (fits : b.2.1.size + write.sent.bytes.size ≤ lim.displayReply)
    (ok : iteration b = .ok r) :
    r.value.2.1 = b.2.1 ++ write.sent.bytes ∧ r.value.1.runtime = b.1.runtime ∧
    r.value.1.session = some write.state ∧ r.value.1.selectionTag = b.1.selectionTag ∧
    r.value.1.awaiting = b.1.awaiting ∧
    (r = .done r.value ↔ SelectionWire.Ownership wire.client write.state.client write.sent) ∧
    (r = .done r.value → r.value.1.claimFrame = some ⟨b.2.1.size,write.sent.serial⟩) := by
  unfold State.writingSelection at work
  simp only [iteration,work,session,poll,bind,Except.bind,pure,Except.pure,
    show ¬ b.2.1.size + write.sent.bytes.size > lim.displayReply from Nat.not_lt.mpr fits,
    ↓reduceIte] at ok
  split at ok <;> try contradiction
  rw [← write.sets_iff]
  cases marked : SelectionWire.setsOwner write.sent <;>
    simp only [marked,Bool.false_eq_true,↓reduceIte] at ok <;>
    cases ok <;> simp [ForInStep.value,State.selectionTag,State.awaiting]

/-- A batch marker is consumed once. Finalization does not advance the
wire transaction, consume a slot or change its tag. -/
theorem complete (done : completeBatch b = .ok (t,out)) :
    out.display = b.2.1 ∧ out.claim = b.1.claimFrame ∧ t.claimFrame = none ∧
    t.runtime = b.1.runtime ∧ t.selectionTag = b.1.selectionTag ∧ t.awaiting = b.1.awaiting ∧
    t.session.map (·.selections) = b.1.session.map (·.selections) := by
  simp only [completeBatch,pure,Except.pure] at done
  split at done <;> cases done
  all_goals
    unfold State.relink
    dsimp only
    repeat' split
    all_goals simp [State.output,State.selectionTag,State.awaiting,State.tell,Option.map_map,
      Function.comp_def]

/-- Even with a nonempty prefix, the marker isolates exactly the decodable
SetSelectionOwner request. Finalization keeps the slot and wire transaction
available for the driver's check, then clears the marker for the next batch. -/
theorem protected_suffix (work : b.1.writingSelection) (session : b.1.session = some wire)
    (poll : wire.pollSelection = .ok (some write))
    (fits : b.2.1.size + write.sent.bytes.size ≤ lim.displayReply)
    (ok : iteration b = .ok r)
    (claim : SelectionWire.Ownership wire.client write.state.client write.sent)
    (done : completeBatch r.value = .ok (t,out)) :
    r = .done r.value ∧ out.claim = some ⟨b.2.1.size,write.sent.serial⟩ ∧
    out.display = b.2.1 ++ write.sent.bytes ∧
    out.display.extract 0 b.2.1.size = b.2.1 ∧
    out.display.extract b.2.1.size out.display.size = write.sent.bytes ∧
    b.2.1.size < out.display.size ∧
    (∃ window selection time, Wire.WindowRequest.decode lim wire.client.caps write.sent.bytes =
      .ok (.setSelectionOwner window selection time)) ∧
    t.runtime = b.1.runtime ∧ t.selectionTag = b.1.selectionTag ∧ t.awaiting = b.1.awaiting ∧
    t.session.map (·.selections) = some write.state.selections := by
  obtain ⟨bytes,rt,connection,tag,waiting,last,mark⟩ := selection_end work session poll fits ok
  obtain ⟨display,frame,_,runtime,kept,awaiting,wireEq⟩ := complete done
  have stop := last.mpr claim
  rw [connection] at wireEq
  refine ⟨stop,frame.trans (mark stop),display.trans bytes,?_,?_,?_,?_,
    runtime.trans rt,kept.trans tag,awaiting.trans waiting,wireEq⟩
  · rw [display,bytes]
    exact ByteArray.extract_append_eq_left rfl
  · rw [display,bytes]
    exact ByteArray.extract_append_eq_right rfl ByteArray.size_append
  · obtain ⟨_,_,_,_,_,_,_,_,_,enc⟩ := claim
    obtain ⟨_,_,first,_⟩ := (Wire.WindowRequest.wire _ _ _ _ enc).2
    rw [display,bytes,ByteArray.size_append]
    exact Nat.lt_add_of_pos_right (getElem?_eq_some_iff.mp first).choose
  · obtain ⟨_,_,_,_,_,_,_,_,_,enc⟩ := claim
    exact ⟨_,_,_,Wire.WindowRequest.decode_encode _ _ _ _ enc⟩

end ClaimFrame

/-! ## The claim that the host receives -/

namespace ClaimSlot

variable {s t : State σ μ ε ρ lim} {out : Output μ ε} {b : Batch σ μ ε ρ lim}
  {r : ForInStep (Batch σ μ ε ρ lim)} {f : ClaimFrame}

/-- This iteration queued the request that sets an owner. -/
def Claiming (b : Batch σ μ ε ρ lim) : Prop :=
  ∃ wire, ∃ write : MultiSession.SelectionWrite wire, b.1.writingSelection ∧
    b.1.session = some wire ∧ wire.pollSelection = .ok (some write) ∧
    b.2.1.size + write.sent.bytes.size ≤ lim.displayReply ∧
    SelectionWire.setsOwner write.sent = true

/-- The application starts with an empty slot. -/
private theorem launched {u : State σ μ ε ρ lim} {wire last : MultiSession.State lim}
    {m : Windows.Machine σ μ ε ρ lim} {o : Windows.Output μ ε} (h : Slotted s)
    (work : s.work = .launch) (present : s.session = some wire)
    (waiting : u.submitted = s.submitted) (tag : u.clipboardTag = s.clipboardTag)
    (mark : u.claimFrame = s.claimFrame) (move : wire.selections.Follows last.selections)
    (ok : ({u with session := some last}).commit m o = .ok t) : Slotted t := by
  have empty := (Installation.launch_ready work).1
  have base := h.put present move
  rw [empty,← waiting,← tag,← mark] at base
  exact commit (base.keep fun _ full => nomatch full) ok

/-- Every branch of the scheduler keeps the slot and the command on the wire together. Only the
write of a claim marks a frame. -/
theorem iterated (keep : Retaining b.1) (h : Slotted b.1) (ok : iteration b = .ok r) :
    Slotted {r.value.1 with claimFrame := none} ∧
      (r.value.1.claimFrame = none ∨ Claiming b ∧ r = .done r.value) := by
  have good {t : State σ μ ε ρ lim} (h : Slotted t) :
      Slotted {t with claimFrame := none} ∧ t.claimFrame = none :=
    ⟨⟨rfl,h.phased,h.names⟩,h.clear⟩
  by_cases mark : Claiming b
  · have whole := mark
    obtain ⟨wire,write,work,session,poll,fits,sets⟩ := mark
    unfold State.writingSelection at work
    have follow := MultiSession.Follows.selection poll
    simp only [iteration,work,session,poll,bind,Except.bind,pure,Except.pure,
      show ¬ b.2.1.size + write.sent.bytes.size > lim.displayReply from Nat.not_lt.mpr fits,
      ↓reduceIte,sets] at ok
    split at ok <;> try contradiction
    cases ok
    exact ⟨⟨rfl,(h.put session follow).phased,(h.put session follow).names⟩,.inr ⟨whole,rfl⟩⟩
  suffices plain : Slotted r.value.1 from ⟨(good plain).1,.inl (good plain).2⟩
  have start := ok
  simp only [iteration,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  all_goals
    repeat' split at ok <;> try contradiction
    all_goals cases ok
    all_goals first
      | exact h
      | exact filter h (by assumption)
      | exact drive h (by assumption)
      | exact finish h (by assumption)
      | exact stage h (by assumption) (by assumption)
      | exact run keep h (by assumption)
      | exact clipboard h (by assumption)
      | exact grant h (by assumption)
      | exact read h (by assumption)
      | exact h.put (by assumption) (MultiSession.Follows.settings (by assumption))
      | exact h.put (by assumption) (MultiSession.Follows.attach _ _)
      | exact h.put (by assumption) (MultiSession.Follows.startPacing (by assumption))
      | exact h.put (by assumption) (MultiSession.Follows.xdnd (by assumption))
      | exact h.put (by assumption) (MultiSession.Follows.selection (by assumption))
      | exact h.put (by assumption) (MultiSession.Follows.write (by assumption))
      | (refine Matched.put h (by assumption) ?_; exact SelectionWire.State.Follows.refl _)
      | (rename_i wire present _ _ _ _ _ _ _ _ committed
         refine launched (u := {b.1 with epoch := b.1.now}) (wire := wire) h (by assumption)
           present rfl rfl rfl ?_ committed
         exact SelectionWire.State.Follows.refl _)
      | (exfalso; exact mark ⟨_,_,by assumption,by assumption,by assumption,
          Nat.not_lt.mp (by assumption),by assumption⟩)

/-- Without a marked frame the result of an iteration keeps the slot as it is. -/
theorem Slotted.unmarked (h : Slotted {s with claimFrame := none}) (clear : s.claimFrame = none) :
    Slotted s := ⟨clear,h.phased,h.names⟩

/-- What the host may rely on when a batch carries a claim. The frame is the end of the batch and
exactly one encoded SetSelectionOwner request. While the submission still waits, its serial names the
transaction of the slot, with the window generation, tag and text that were submitted. -/
structure Claimed (t : State σ μ ε ρ lim) (out : Output μ ε) (f : ClaimFrame) : Prop where
  inside : f.offset < out.display.size
  request : ∃ caps window selection time,
    (Wire.WindowRequest.setSelectionOwner window selection time).encode lim caps =
      .ok (out.display.extract f.offset out.display.size)
  pending : t.awaiting = true → ∃ wire rt o r token text p, t.session = some wire ∧
    t.runtime = some rt ∧ rt.clipboard = some (o,r) ∧
    r.request = .privileged token (.clipboardWrite text) ∧
    p.text = text ∧ p.bytes = Utf8.encode text ∧
    wire.selections.claim? f.serial = some (o,t.selectionTag,p)

private theorem relinked (s : State σ μ ε ρ lim) : s.relink.claimFrame = s.claimFrame ∧
    s.relink.submitted = s.submitted ∧ s.relink.clipboardTag = s.clipboardTag ∧
    s.relink.session = s.session ∧ s.relink.runtime = s.runtime := by
  unfold State.relink
  dsimp only
  repeat' split
  all_goals exact ⟨rfl,rfl,rfl,rfl,rfl⟩

private theorem completed (h : Slotted {b.1 with claimFrame := none})
    (ok : completeBatch b = .ok (t,out)) : Slotted t := by
  simp only [completeBatch,pure,Except.pure] at ok
  split at ok <;> cases ok
  · exact relink ⟨rfl,(h.map (f := fun w => {w with released := []}) fun _ => .refl _).phased,
      (h.map (f := fun w => {w with released := []}) fun _ => .refl _).names⟩
  · exact relink ⟨rfl,h.phased,h.names⟩

private theorem looped (xs : List Nat) (keep : Retaining b.1) (h : Slotted b.1)
    {last : Batch σ μ ε ρ lim} (ok : forIn xs b (fun _ => iteration) = .ok last) :
    Slotted {last.1 with claimFrame := none} ∧ (last.1.claimFrame = none ∨
      ∃ before, Slotted before.1 ∧ Claiming before ∧ iteration before = .ok (.done last)) := by
  induction xs generalizing b with
  | nil =>
    simp only [List.forIn_nil,pure,Except.pure] at ok
    cases ok
    exact ⟨⟨rfl,h.phased,h.names⟩,.inl h.clear⟩
  | cons x xs ih =>
    simp only [List.forIn_cons,bind,Except.bind,pure,Except.pure] at ok
    split at ok <;> try contradiction
    rename_i r e
    obtain ⟨good,mark⟩ := iterated keep h e
    cases r with
    | done c =>
      cases ok
      exact ⟨good,mark.imp_right fun m => ⟨b,h,m.1,e⟩⟩
    | yield c =>
      rcases mark with clear | ⟨_,stop⟩
      · refine ih (b := c) ?_ ⟨clear,good.phased,good.names⟩ ok
        unfold Retaining
        rw [show c.1.bindings = b.1.bindings from iteration_bindings e]
        exact keep
      · cases stop

/-- One turn of the connection, from any slot state that the driver can reach. -/
theorem stepped {i : Input μ ρ} (keep : Retaining s) (h : Slotted s)
    (ok : step s i = .ok (t,out)) :
    Retaining t ∧ Slotted t ∧ ∀ f, out.claim = some f → Claimed t out f := by
  obtain ⟨a,got,last,loop,done⟩ := step_body ok
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at loop
  have start : Retaining a := by
    unfold Retaining
    rw [admitted_bindings got]
    exact keep
  have kept : t.bindings = s.bindings := by
    rw [Iteration.complete_bindings done]
    have same := loop_keeps (fun b : Batch σ μ ε ρ lim => b.1.bindings = a.bindings)
      (fun _ => iteration) (fun _ _ _ eq call => (iteration_bindings call).trans eq) _ _ _ rfl loop
    exact same.trans (admitted_bindings got)
  obtain ⟨good,mark⟩ := looped _ start (admitted h got) loop
  refine ⟨by unfold Retaining; rw [kept]; exact keep,completed good done,?_⟩
  intro f claim
  obtain ⟨_,frame,_⟩ := ClaimFrame.complete done
  rcases mark with clear | ⟨before,slotted,⟨wire,write,work,session,poll,fits,sets⟩,call⟩
  · rw [frame,clear] at claim; contradiction
  have own := write.sets_iff.mp sets
  obtain ⟨window,selection,time,_,_,_,_,_,_,encoded⟩ := id own
  obtain ⟨_,mark,display,_,packet,inside,_,runtime,tag,waiting,
    selections⟩ := ClaimFrame.protected_suffix work session poll fits call own done
  cases Option.some.inj (claim.symm.trans mark)
  refine ⟨inside,⟨_,window,selection,time,by rw [packet]; exact encoded⟩,?_⟩
  intro wait
  rw [waiting] at wait
  obtain ⟨o,g,ch,p,occupied,claimed⟩ :=
    MultiSession.SelectionWrite.claim poll sets (slotted.phased wire session)
  obtain ⟨owner,r,slot,names⟩ := slotted.names wait session occupied
  obtain ⟨token,text,request,exactText,bytes⟩ := names.claim p rfl
  obtain ⟨rt,present,full⟩ := Option.bind_eq_some_iff.mp slot
  obtain ⟨final,linked,same⟩ := Option.map_eq_some_iff.mp selections
  cases names.owner
  refine ⟨final,rt,_,r,token,text,p,linked,runtime.trans present,full,request,exactText,bytes,?_⟩
  rw [same,tag,claimed names.channel]
  exact congrArg (fun n => some (_,n,p)) names.tag

/-- At the first byte of a claim, the answer of the host is that of the activation ledger of the
window that asked, at the time of the sample: nothing else can refuse a claim that still waits. -/
theorem Claimed.permit_iff (c : Claimed t out f) (sample : Instant) :
    t.permitClaim f sample = true ↔ t.awaiting = true ∧
      ∃ rt o r token text w, t.runtime = some rt ∧ rt.clipboard = some (o,r) ∧
        r.request = .privileged token (.clipboardWrite text) ∧ rt.state.roster.live o = true ∧
        rt.state.windows[o]? = some w ∧
        (w.host.route.activation.tick lim (max t.now sample - t.epoch)).accepts lim token = true := by
  constructor
  · intro ok
    obtain ⟨_,rt,o,r,_,token,text,w,_,runtime,waiting,_,slot,request,_,live,stored,allowed⟩ :=
      State.permitClaim_checked ok
    exact ⟨waiting,rt,o,r,token,text,w,runtime,slot,request,live,stored,allowed⟩
  · rintro ⟨waiting,rt,o,r,token,text,w,runtime,slot,request,live,stored,allowed⟩
    obtain ⟨wire,rt',o',r',token',text',p,session,runtime',slot',request',_,bytes,claim⟩ :=
      c.pending waiting
    cases Option.some.inj (runtime.symm.trans runtime')
    cases Option.some.inj (slot.symm.trans slot')
    have same := request.symm.trans request'
    cases same
    rw [State.permitClaim_of_slot session runtime waiting claim slot request bytes live stored]
    exact allowed

/-- No turn answers a withdrawal: only the host sets this field. -/
theorem step_withdrawn {i : Input μ ρ} (ok : step s i = .ok (t,out)) : out.withdrawn = none := by
  obtain ⟨_,_,_,_,done⟩ := step_body ok
  simp only [completeBatch,pure,Except.pure] at done
  split at done <;> cases done <;> rfl

/-- No claim is marked, sent or withdrawn. -/
structure Unclaimed (s : State σ μ ε ρ lim) (out : Output μ ε) : Prop where
  claim : out.claim = none
  withdrawn : out.withdrawn = none
  mark : s.claimFrame = none

theorem Unclaimed.switches (h : Unclaimed s out) (shared paced latched : Bool) :
    Unclaimed (((s.share shared).pace paced).latch latched) out := ⟨h.claim,h.withdrawn,h.mark⟩

section Start
variable {p : Program σ μ ε ρ} {cfg : Backend.Config μ lim} {name data : ByteArray}
  {mode : Runtime.Mode μ} {now : Instant}

theorem start_unclaimed (ok : start p cfg name data mode now = .ok (s,out)) : Unclaimed s out := by
  simp only [start,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; exact ⟨rfl,rfl,rfl⟩)

theorem start_ime_unclaimed {address uid timeout}
    (ok : startWithInputMethod p cfg address uid name data mode now timeout = .ok (s,out)) :
    Unclaimed s out := by
  simp only [startWithInputMethod,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  rename_i launched
  cases ok
  exact ⟨rfl,rfl,(start_unclaimed launched).mark⟩

theorem start_restricted_unclaimed {policy}
    (ok : startRestricted policy p cfg name data mode now = .ok (s,out)) : Unclaimed s out := by
  simp only [startRestricted,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i launched
  cases ok
  have h := start_unclaimed launched
  exact ⟨h.claim,h.withdrawn,h.mark⟩

end Start

/-- A connection without a session has no command in progress. -/
theorem slotted_start (wire : s.session = none) (idle : s.awaiting = false)
    (quiet : Unclaimed s out) : Slotted s := by
  refine ⟨quiet.mark,fun w eq => ?_,fun h => ?_⟩
  · rw [wire] at eq; contradiction
  · rw [show s.submitted = false from idle] at h; contradiction

/-- The answer to `.withdrawn` ends the transaction with a refusal, before any later packet is
read. The owner of the selection stays as it was. -/
theorem Claimed.denied (c : Claimed t out f) (waiting : t.awaiting = true)
    {a : State σ μ ε ρ lim} (ok : Admitted t (.withdrawn f.serial) a) :
    ∃ wire next rt o r token text, t.session = some wire ∧ a.session = some next ∧
      a.runtime = some rt ∧ t.runtime = some rt ∧ rt.clipboard = some (o,r) ∧
      r.request = .privileged token (.clipboardWrite text) ∧
      next.selections.occupant? = none ∧
      next.selections.completion = some ⟨o,t.selectionTag,.clipboard,.error Cmd.denied⟩ ∧
      ∀ ch, next.selections.owner? ch = wire.selections.owner? ch := by
  obtain ⟨wire,rt,o,r,token,text,_,session,runtime,slot,request,_,_,claim⟩ := c.pending waiting
  obtain ⟨free,answer,kept⟩ := SelectionWire.State.withdraw_claim claim
  cases ok
  exact ⟨wire,wire.withdrawClaim f.serial,rt,o,r,token,text,session,
    by rw [session]; rfl,runtime,runtime,slot,request,free,answer,kept⟩

/-! ### A claim that may not start -/

/-- The replacement has the size of the batch it replaces. Bytes before the frame stay, the frame
becomes one NoOperation of the same length, and the next input ends the transaction. -/
theorem withdrawn_batch (out : Output μ ε) (f : ClaimFrame) (inside : f.offset ≤ out.display.size) :
    (out.withdraw f).display.size = out.display.size ∧
    (out.withdraw f).display.extract 0 f.offset = out.display.extract 0 f.offset ∧
    (out.withdraw f).display.extract f.offset out.display.size =
      SelectionWire.blank (out.display.extract f.offset out.display.size) ∧
    (out.withdraw f).claim = none ∧ (out.withdraw f).withdrawn = some f.serial ∧
    (out.withdraw f).outputs = out.outputs := by
  have front : (out.display.extract 0 f.offset).size = f.offset := by
    rw [ByteArray.size_extract]; omega
  have size : (SelectionWire.blank (out.display.extract f.offset out.display.size)).size =
      out.display.size - f.offset := by
    rw [SelectionWire.blank_size,ByteArray.size_extract]; omega
  refine ⟨?_,?_,?_,rfl,rfl,rfl⟩
  · simp only [Output.withdraw,ByteArray.size_append,front,size]; omega
  · simp only [Output.withdraw]
    rw [ByteArray.extract_append_eq_left front.symm]
  · simp only [Output.withdraw]
    rw [ByteArray.extract_append_eq_right front.symm (by rw [front,size]; omega)]

/-- The server reads the replacement as one request of the same bytes: NoOperation, which has no
answer. So every later sequence number still names the request that the backend gave it to. -/
theorem Claimed.in_step (c : Claimed t out f) :
    ∃ l caps, Wire.Request.readHeader (out.display.extract f.offset out.display.size) = .ok ⟨22,0,l⟩ ∧
      Wire.Request.readHeader ((out.withdraw f).display.extract f.offset out.display.size) =
        .ok ⟨127,0,l⟩ ∧ l.Fits caps ∧ out.display.size = f.offset + 4*l.units := by
  obtain ⟨caps,_,_,_,encoded⟩ := c.request
  obtain ⟨l,original,replaced,fits,size,_⟩ := SelectionWire.blank_framed encoded
  refine ⟨l,caps,original,?_,fits,?_⟩
  · rw [(withdrawn_batch out f (Nat.le_of_lt c.inside)).2.2.1]
    exact replaced
  · have inside := c.inside
    rw [ByteArray.size_extract] at size
    omega

end ClaimSlot

namespace ScopedSlot

open Windows.Restricted.Scoped (TransferId Session unpack? identity)
open Clipboard.Permissions (Candidate Terminal)

variable {σ μ ε ρ : Type} {lim : Limits} {k : Launch σ μ ε ρ} {s t : State σ μ ε ρ lim} {log : Log}
  {out : Output μ ε} {b : Batch σ μ ε ρ lim} {r : ForInStep (Batch σ μ ε ρ lim)}

/-- A transfer in progress is the submitted grant of the slot, and the entry with the current tag. -/
theorem Tied.current (h : Tied k s log) (waiting : s.awaiting = true)
    {rt : Windows.Machine σ μ ε ρ lim} (runtime : s.runtime = some rt) :
    ∃ c, s.transfer? = some (identity c) ∧ (s.selectionTag,c) ∈ log ∧
      Windows.Restricted.Scoped.Submitted k.profile rt c :=
  (h.tracks rt runtime).busy waiting

/-- The profile that the backend checks is that of the launch. -/
theorem Bound.profile (h : Bound k s) : s.profile? = some k.profile := h.calls.2.1

/-- A result in the slot always finds its grant: with the ID that was stored at submission, it is
neither stale nor early. So a late result cannot be taken for a newer transfer. -/
theorem Tied.known (h : Tied k s log) (waiting : s.awaiting = true)
    {rt : Windows.Machine σ μ ε ρ lim} (runtime : s.runtime = some rt) (idle : rt.busy = false) :
    ∃ (c : Candidate) (held : Session k.profile σ μ ε ρ lim), (s.selectionTag,c) ∈ log ∧
      s.transfer? = some (identity c) ∧ unpack? k.profile rt = some held ∧ held.Holds c ∧
      ∀ now event next reply, held.complete now (identity c) event = (next,reply) →
        reply = .delivered ∨ reply = .written ∨ reply = .refused := by
  obtain ⟨c,same,entry,held,opened,holds,_⟩ := (h.tracks rt runtime).busy waiting
  refine ⟨c,held,entry,same,opened,holds,fun now event next reply done => ?_⟩
  have quiet : held.machine.busy = false := by
    rw [(Windows.Restricted.Scoped.pack_unpack opened).1]; exact idle
  rcases (Session.complete_clears quiet holds.1 done).2.2.2.2.1 with h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr h.1)

/-- The end of a turn keeps the log. -/
theorem completed (h : Tied k b.1 log) (ok : completeBatch b = .ok (t,out)) : Tied k t log := by
  simp only [completeBatch,pure,Except.pure] at ok
  split at ok <;> cases ok
  · refine (Still.tied (q := True) (relink _) ?_).tied
    exact ⟨⟨h.bindings,fun _ => trivial⟩,h.before,h.tracks⟩
  · refine (Still.tied (q := True) (relink _) ?_).tied
    exact ⟨⟨h.bindings,fun _ => trivial⟩,h.before,h.tracks⟩

/-- Nor does it start or end a transfer. -/
theorem completed_awaiting (ok : completeBatch b = .ok (t,out)) : t.awaiting = b.1.awaiting := by
  simp only [completeBatch,pure,Except.pure] at ok
  split at ok <;> cases ok
  · exact (relink _).waiting
  · exact (relink _).waiting

/-- Every branch of the scheduler keeps the log exact. Only the scoped branch can add to it, and
there the slot, the grant and the wire move together. No other branch starts a transfer. -/
theorem iterated (h : Tied k b.1 log) (ok : iteration b = .ok r) :
    ∃ log', Tied k r.value.1 log' ∧
      ((¬ b.1.granting ∧ log' = log ∧ (r.value.1.awaiting = true → b.1.awaiting = true)) ∨ Crossed k b.1 log r.value.1 log') := by
  by_cases kind : b.1.granting
  · obtain ⟨out,call,_⟩ := iteration_grant kind ok
    obtain ⟨log',tied,moved⟩ := crossed h (State.grant_ok call)
    exact ⟨log',tied,.inr moved⟩
  · obtain ⟨tied,still⟩ := iterated_other h kind ok
    exact ⟨log,tied,.inl ⟨kind,rfl,still⟩⟩

/-- One iteration only appends to the log. -/
theorem grows (h : Tied k b.1 log) (ok : iteration b = .ok r) :
    ∃ log', Tied k r.value.1 log' ∧ log <+: log' := by
  obtain ⟨log',tied,⟨_,rfl,_⟩ | moved⟩ := iterated h ok
  · exact ⟨_,tied,List.prefix_rfl⟩
  · refine ⟨log',tied,?_⟩
    cases moved <;> first | exact List.prefix_append .. | exact List.prefix_rfl

/-- A whole turn of the connection only appends to the log. -/
theorem stepped {i : Input μ ρ} (h : Tied k s log) (ok : step s i = .ok (t,out)) :
    ∃ log', Tied k t log' ∧ log <+: log' := by
  obtain ⟨a,got,last,loop,done⟩ := step_body ok
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at loop
  obtain ⟨log',tied,more⟩ := loop_keeps
    (fun b : Batch σ μ ε ρ lim => ∃ log', Tied k b.1 log' ∧ log <+: log') (fun _ => iteration)
    (fun _ _ _ prior call => by
      obtain ⟨_,tied,more⟩ := prior
      obtain ⟨log'',tied,again⟩ := grows tied call
      exact ⟨log'',tied,more.trans again⟩)
    _ _ _ ⟨log,admitted h got,List.prefix_rfl⟩ loop
  exact ⟨log',completed tied done,more⟩

/-- The scoped callbacks never give up an occupied slot. -/
theorem Bound.retaining (h : Bound k s) : ClaimSlot.Retaining s := by
  constructor
  · intro m x full
    have eq : s.bindings.2.2.2 m = _ := h.calls.2.2.2 m
    rw [eq]
    exact (Windows.Restricted.Scoped.machine_slot full).1
  · intro m i t out x full call
    have eq : s.bindings.1 m i = _ := h.calls.1 m i
    rw [eq] at call
    exact (Windows.Restricted.Scoped.machine_slot full).2 i t out call

/-- What a scoped start gives, whatever switches the host sets: an empty log, no application, no
wire and no claim. -/
theorem started {cfg : Backend.Config μ lim} {name data : ByteArray} {now : Instant}
    (ok : startScoped k.profile k.config k.program cfg name data k.mode now = .ok (s,out))
    (shared paced latched : Bool) :
    let x := ((s.share shared).pace paced).latch latched
    Tied k x [] ∧ ClaimSlot.Unclaimed x out ∧ x.session = none ∧ x.awaiting = false ∧
      x.runtime = none := by
  simp only [startScoped,start,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  repeat' split at ok
  all_goals first | contradiction | skip
  rename_i got
  repeat' split at got
  all_goals first | contradiction | skip
  cases got
  cases ok
  exact ⟨⟨rfl,fun _ => ⟨rfl,rfl,rfl⟩,fun _ eq => nomatch eq⟩,⟨rfl,rfl,rfl⟩,rfl,rfl,rfl⟩

/-- Nor did the loop hear anything of the clock of the display. -/
theorem started_deaf {cfg : Backend.Config μ lim} {name data : ByteArray} {now : Instant}
    (ok : startScoped k.profile k.config k.program cfg name data k.mode now = .ok (s,out))
    (shared paced latched : Bool) : (((s.share shared).pace paced).latch latched).monitor = none := by
  simp only [startScoped,start,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  repeat' split at ok
  all_goals first | contradiction | skip
  rename_i got
  repeat' split at got
  all_goals first | contradiction | skip
  cases got
  cases ok
  rfl

end ScopedSlot

/-! ## The budgets behind a scoped application

The history of `Windows.Restricted.Scoped.Trail`, for the machine of the connection. The driver adds
an entry only where it runs a budget, and the host gets the events of just these budgets. -/

/-! ## What the loop hears of the clock of the display

Only the ordinary queue tells it something. -/

namespace Hearing

variable {σ μ ε ρ : Type} {lim : Limits} {s t : State σ μ ε ρ lim} {m : Windows.Machine σ μ ε ρ lim}
  {out : Windows.Output μ ε} {b : Batch σ μ ε ρ lim} {r : ForInStep (Batch σ μ ε ρ lim)}

/-- Installing a budget hears nothing. -/
theorem commit (ok : s.commit m out = .ok t) : t.monitor = s.monitor := by
  replace ok := (commit_split ok).2
  simp only [State.install,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · cases ok; rfl
  split at ok
  · cases ok; rfl
  split at ok <;> try contradiction
  rename_i armed
  have still := ScopedSlot.arm armed
  repeat' split at ok <;> try contradiction
  all_goals cases ok; exact still.monitor

/-- Nor does the choice of a drive. -/
theorem timed (time : Instant) : (s.timed m time).1.monitor = s.monitor := timed_monitor ..

/-- The loop hears exactly the input that it hands to the application. -/
theorem observe (i : Windows.Input μ ρ) : (Pacing.observed s m i).1.monitor = m.hear i s.monitor := by
  cases i <;> first | rfl | exact timed_monitor ..

private theorem read (ok : s.read = .ok t) : t.monitor = s.monitor := by
  simp only [State.read,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · rename_i old present
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    · exact (ScopedSlot.need ok).monitor
    · rename_i wire msg events rest answer got
      have kept : (State.hear {s.tail wire rest with
          driveDrops := wire.xdndOwner?.isSome,pointer := s.pointer.hear msg} answer).monitor = s.monitor :=
        (ScopedSlot.heard _ answer).monitor
      revert ok kept
      generalize State.hear _ answer = u
      intro ok kept
      repeat' split at ok
      all_goals first
        | contradiction
        | (cases ok; exact kept)
        | exact (ScopedSlot.enqueue ok).monitor.trans kept
        | (rename_i e _; cases ok; exact (ScopedSlot.enqueue e).monitor.trans kept)
        | (rename_i e _ _; exact ((ScopedSlot.enqueue e).trans (ScopedSlot.enqueue ok)).monitor.trans kept)
        | (rename_i e _ _; exact ((ScopedSlot.enqueue e).trans (ScopedSlot.refresh ok)).monitor.trans kept)
  · split at ok <;> try contradiction
    split at ok
    · exact (ScopedSlot.need ok).monitor
    · cases ok; rfl

private theorem drive (ok : s.dropDrive = .ok t) : t.monitor = s.monitor := by
  simp only [State.dropDrive,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; rfl)

/-- Admission of an input to the queue hears nothing yet. -/
theorem admitted {i : Input μ ρ} (ok : Admitted s i t) : t.monitor = s.monitor := by
  unfold Admitted State.accept at ok
  cases i
  case disconnected => cases ok; rfl
  all_goals
    simp only [State.offer,bind,Except.bind,pure,Except.pure] at ok
    repeat' split at ok
    all_goals first
      | contradiction
      | (cases ok; rfl)
      | exact (ScopedSlot.enqueue ok).monitor
      | exact (ScopedSlot.refresh ok).monitor

private theorem settle {wire : MultiSession.State lim} {o : Owner} {failed}
    (ok : s.settle wire m o failed = .ok (t,out)) : t.monitor = s.monitor := by
  simp only [State.settle,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i c
  cases ok
  have k := commit c
  exact k

private theorem clipboard (ok : s.clipboard = .ok (t,out)) : t.monitor = s.monitor := by
  simp only [State.clipboard,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; rfl)
    | exact settle ok
    | (rename_i c; cases ok; have k := commit c; exact k)
    | (rename_i c _ _; cases ok; have k := commit c; exact k)
    | (rename_i c _ _ _; cases ok; have k := commit c; exact k)

private theorem elsewhere {w : Work} (kind : s.work = w) (other : w ≠ .runtime ∧ w ≠ .ahead ∧ w ≠ .grant) :
    ¬ RuntimeBudget.Site s ∧ ¬ s.granting := by
  unfold RuntimeBudget.Site State.granting
  rw [kind]
  exact ⟨fun h => h.elim other.1 fun h => other.2.1 h.1,other.2.2⟩

/-- These steps run no budget of the queue. -/
theorem others (kind : Iteration.Transport s ∨ Installation.Launching s ∨ Installation.ShuttingDown s ∨
DropGuard.Driving s ∨ s.handlingSlot) :
    ¬ RuntimeBudget.Site s ∧ ¬ s.granting := by
  rcases kind with kind | kind | kind | kind | kind
  · cases kind <;> exact elsewhere (by assumption) (by decide)
  all_goals exact elsewhere kind (by decide)

/-- Nor does work on input before it is delivered. -/
theorem deferred {stopped : Bool} (path : Admission.Deferred s t stopped) : t.monitor = s.monitor := by
  cases path with
  | wait | pump => rfl
  | filter _ ok _ => exact (ScopedSlot.filter ok).monitor
  | packet _ ok _ => exact read ok

/-- A step of the scheduler that runs no budget of the queue hears nothing. -/
theorem iteration (site : ¬ RuntimeBudget.Site b.1) (grant : ¬ b.1.granting)
    (ok : Multi.iteration b = .ok r) : r.value.1.monitor = b.1.monitor := by
  unfold State.granting at grant
  simp only [Multi.iteration,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  all_goals
    first | contradiction | skip
    repeat' split at ok <;> try contradiction
    all_goals cases ok
    all_goals first
      | rfl
      | exact (ScopedSlot.filter (by assumption)).monitor
      | exact drive (by assumption)
      | exact (ScopedSlot.finish (by assumption)).monitor
      | exact (ScopedSlot.stage (by assumption)).monitor
      | exact (site (.inl (by assumption))).elim
      | exact (site (.inr ⟨by assumption,_,by assumption⟩)).elim
      | exact read (by assumption)
      | exact clipboard (by assumption)
      | (rename_i c; have k := commit c; exact k)

/-- After the check, the loop hears the input, and the history gets it with the same machine. -/
theorem input {entries : List (Windows.History.Entry σ μ ε ρ lim)} (known : Windows.History.Attended
s.monitor entries) (i : Windows.Input μ ρ) :
    let r := Pacing.observed s (m.restrain s.monitor i) i
    ∀ out n, Windows.History.Attended r.1.monitor (entries ++ [⟨some r.2,.step i out,n⟩]) := by
  intro r out n
  cases i with
  | native o raw =>
    exact known.input (m := m.restrain s.monitor (.native o raw)) (next := n) (out := out)
      fun b now => m.restrain_punctual _ _ now
  | clock time =>
    have same : r.1.monitor = s.monitor := timed_monitor ..
    rw [same]
    obtain ⟨deaf,quiet⟩ := Windows.Machine.mute (m := r.2) (a := s.monitor) (i := (.clock time : Windows.Input μ ρ))
      fun _ _ no => nomatch no
    have next := known.input (m := r.2) (next := n) (out := out) quiet
    rwa [deaf] at next
  | _ =>
    exact known.quiet fun e mem => by cases List.mem_singleton.mp mem; rfl

end Hearing

namespace ScopedTrail

open Windows.Restricted.Scoped (Session Trail budgetEvents unpack? pack_unpack)
open ScopedSlot (Launch Bound)

variable {σ μ ε ρ : Type} {lim : Limits} {k : Launch σ μ ε ρ} {s t : State σ μ ε ρ lim}
  {m n : Windows.Machine σ μ ε ρ lim} {out : Windows.Output μ ε}
  {b : Batch σ μ ε ρ lim} {r : ForInStep (Batch σ μ ε ρ lim)}
  {entries : List (Windows.History.Entry σ μ ε ρ lim)}

/-- Budgets of the scoped session from its real start, which end at this machine. No event of the display waited
between two of them. -/
def Ran (k : Launch σ μ ε ρ) (m : Windows.Machine σ μ ε ρ lim)
    (entries : List (Windows.History.Entry σ μ ε ρ lim)) : Prop :=
  ∃ rc, Trail k.profile k.program rc k.config k.mode m entries ∧ Windows.History.Calm m ∧
    Windows.History.Direct entries

/-- The history belongs to the application of this connection. Before the launch it is empty. -/
structure Kept (k : Launch σ μ ε ρ) (s : State σ μ ε ρ lim)
    (entries : List (Windows.History.Entry σ μ ε ρ lim)) : Prop where
  bindings : Bound k s
  before : s.runtime = none → entries = []
  ran : ∀ m, s.runtime = some m → Ran k m entries
  attended : Windows.History.Attended s.monitor entries

/-- A connection without an application has the empty history. -/
theorem Kept.fresh (bound : Bound k s) (empty : s.runtime = none) (deaf : s.monitor = none) : Kept k s [] :=
  ⟨bound,fun _ => rfl,fun _ eq => (nomatch empty.symm.trans eq),by rw [deaf]; exact .nil⟩

/-- After some work the history has more entries, and these reported exactly these events. -/
def Grew (k : Launch σ μ ε ρ) (t : State σ μ ε ρ lim)
    (entries : List (Windows.History.Entry σ μ ε ρ lim))
    (events : List (Owner × Event)) : Prop :=
  ∃ more, Kept k t (entries ++ more) ∧ budgetEvents more = events

private theorem Kept.grew (h : Kept k s entries) : Grew k s entries [] :=
  ⟨[],by rw [List.append_nil]; exact h,rfl⟩

private theorem Ran.outside (h : Ran k m entries) (same : Windows.Restricted.Scoped.Keeps m n)
    (scope : n.scope = m.scope) (slot : n.clipboard = m.clipboard ∨ n.clipboard = none)
    (calm : Windows.History.Calm m → Windows.History.Calm n := by exact id) : Ran k n entries :=
  let ⟨rc,run,old,direct⟩ := h
  ⟨rc,run.trans same scope slot,calm old,direct⟩

/-- What the host does with a session between two budgets: it keeps what a gesture depends on, grants
no read, and leaves or empties the slot. -/
private theorem Ran.host {x y : Session k.profile σ μ ε ρ lim} (h : Ran k x.pack entries)
    (same : Windows.Restricted.Scoped.Keeps x.machine y.machine ∧
      (y.machine.clipboard = x.machine.clipboard ∨ y.machine.clipboard = none))
    (less : Windows.Restricted.Scoped.Narrows x.pack y.pack)
    (calm : Windows.History.Calm x.machine → Windows.History.Calm y.machine) : Ran k y.pack entries :=
  let ⟨rc,run,old,direct⟩ := h
  ⟨rc,run.host ⟨same.1.serial,same.1.global,same.1.roster,same.1.windows,same.1.host,same.1.model,same.1.declared,
    same.1.scale,same.1.waiting,same.1.changed,same.1.kept,same.1.busy⟩ less same.2,calm old,direct⟩

private theorem Ran.resume (h : Ran k m entries) {n : Windows.Machine σ μ ε ρ lim} {out}
    (turn : Windows.Restricted.Scoped.resumeMachine k.profile k.program m k.mode = (n,out)) :
    Ran k n (entries ++ [⟨some m,.resume out,n⟩]) := by
  obtain ⟨rc,run,calm,direct⟩ := h
  have next := Windows.Restricted.Scoped.resumeMachine_calm k.profile k.program m k.mode calm.tail
  rw [turn] at next
  exact ⟨rc,run.resume turn,next,direct.snoc fun _ eq => by cases eq; exact calm⟩

private theorem Ran.interrupt (h : Ran k m entries) {n : Windows.Machine σ μ ε ρ lim} {o : Owner}
    (change : Windows.History.Between m (.interrupt o) n) :
    Ran k n (entries ++ [⟨some m,.host (.interrupt o),n⟩]) := by
  obtain ⟨rc,run,calm,direct⟩ := h
  refine ⟨rc,run.interrupt change,?_,direct.snoc fun _ eq => by cases eq; exact calm⟩
  cases change
  exact calm

private theorem Kept.still (h : Kept k s entries) (g : ScopedSlot.Still s t) : Kept k t entries :=
  ⟨g.bindings.trans h.bindings,by rw [g.runtime]; exact h.before,by rw [g.runtime]; exact h.ran,
    by rw [g.monitor]; exact h.attended⟩

/-- The program of the connection, and what its loop knows about the clock of the display. -/
private structure Bound' (k : Launch σ μ ε ρ) (s : State σ μ ε ρ lim)
    (entries : List (Windows.History.Entry σ μ ε ρ lim)) : Prop where
  bound : Bound k s
  attended : Windows.History.Attended s.monitor entries

private theorem Kept.linked (h : Kept k s entries) : Bound' k s entries := ⟨h.bindings,h.attended⟩

private theorem Bound'.resumed (h : Bound' k s entries) {n : Windows.Machine σ μ ε ρ lim} {out} :
    Bound' k s (entries ++ [⟨some m,.resume out,n⟩]) :=
  ⟨h.bound,h.attended.quiet fun e mem => by cases List.mem_singleton.mp mem; rfl⟩

private theorem installed (bound : Bound' k s entries) (h : Ran k m entries) (now : t.runtime = some m)
    (same : t.bindings = s.bindings) (heard : t.monitor = s.monitor := by rfl) : Kept k t entries :=
  ⟨same.trans bound.bound,fun none => by rw [now] at none; contradiction,
    fun n eq => by cases Option.some.inj (now.symm.trans eq); exact h,by rw [heard]; exact bound.attended⟩

private theorem commit (bound : Bound' k s entries) (h : Ran k m entries) (ok : s.commit m out = .ok t) :
    Kept k t entries := by
  replace ok := (commit_split ok).2
  simp only [State.install,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · cases ok
    exact installed (s := s) bound (h.outside (n := {m with clipboard := none}) (.of_state rfl) rfl (.inr rfl)) rfl rfl
  split at ok
  · cases ok; exact installed (s := s) bound h rfl rfl
  split at ok <;> try contradiction
  rename_i armed
  have still := ScopedSlot.arm armed
  repeat' split at ok <;> try contradiction
  all_goals
    cases ok
    exact installed (s := s) bound h still.runtime still.bindings still.monitor

private theorem resume (bound : Bound' k s entries) (h : Ran k m entries) :
    ∃ e, Ran k (s.proceed m).1 (entries ++ [e]) ∧ Bound' k s (entries ++ [e]) ∧ budgetEvents [e] = (s.proceed m).2.events := by
  rw [bound.bound.calls.2.2.2 m]
  exact ⟨_,h.resume rfl,bound.resumed,List.append_nil _⟩

/-- An input that says nothing about the display. -/
private theorem Bound'.mute (h : Bound' k s entries) {e : Windows.Input μ ρ}
    (mute : ∀ o raw, e = .native o raw → ∀ now, SecureAction.reading now raw = none) :
    ∀ out n, Windows.History.Attended s.monitor (entries ++ [⟨some m,.step e out,n⟩]) := by
  intro out n
  obtain ⟨same,quiet⟩ := Windows.Machine.mute (m := m) (a := s.monitor) mute
  have next := h.attended.input (m := m) (next := n) (i := e) (out := out) quiet
  rwa [same] at next

private theorem deliver {e} (bound : Bound k s)
    (heard : ∀ out n, Windows.History.Attended s.monitor (entries ++ [⟨some m,.step e out,n⟩])) (h : Ran k m entries)
    (ok : s.deliver m e = .ok (t,out)) : Grew k t entries out.events := by
  simp only [State.deliver,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i call
  split at ok <;> try contradiction
  rename_i committed
  cases ok
  replace call := (bound.calls.1 m e).symm.trans call
  obtain ⟨rc,run,calm,direct⟩ := h
  obtain ⟨_,u,_,got,next,_⟩ := Windows.Restricted.Scoped.stepMachine_budget call
  have after := Windows.Restricted.Scoped.resumeMachine_calm k.profile k.program u k.mode
    (Windows.History.accept_calm got calm)
  rw [next] at after
  exact ⟨_,commit ⟨bound,heard _ _⟩ ⟨rc,run.step call,after,
    direct.snoc fun _ eq => by cases eq; exact calm⟩ committed,by simp [budgetEvents,Windows.History.Entry.report?]⟩

private theorem timed (bound : Bound k s) (h : Ran k m entries) (time : Instant) :
    Bound k (s.timed m time).1 ∧ Ran k (s.timed m time).2 entries := by
  have g := (ScopedSlot.relink s).bindings.trans bound
  unfold State.timed
  dsimp only
  split
  · exact ⟨g,h⟩
  · exact ⟨g,h.outside (.of_state rfl) rfl (.inl rfl)⟩

private theorem observe (bound : Bound k s) (h : Ran k m entries) (e : Windows.Input μ ρ) :
    Bound k (s.observe m e).1 ∧ Ran k (s.observe m e).2 entries := by
  cases e <;> first | exact ⟨bound,h⟩ | exact timed bound h _

private theorem started (h : Ran k m entries) (x : Taken μ ρ) :
    ∃ more, Ran k (x.start m) (entries ++ more) ∧ budgetEvents more = [] ∧ ∀ e ∈ more, e.arrived = none := by
  have same : ∃ more, Ran k m (entries ++ more) ∧ budgetEvents more = [] ∧ ∀ e ∈ more, e.arrived = none :=
    ⟨[],by rw [List.append_nil]; exact h,rfl,by simp⟩
  unfold Taken.start
  repeat' split
  · exact same
  · rename_i o _ _
    exact ⟨_,h.interrupt (.interrupt o),rfl,fun e mem => by cases List.mem_singleton.mp mem; rfl⟩
  · exact same

/-- A late press starts the rest anew. That is one more change between two budgets. -/
private theorem restrained (h : Ran k m entries) (a : Option SecureAction.Arrival) (i : Windows.Input μ ρ) :
    ∃ more, Ran k (m.restrain a i) (entries ++ more) ∧ budgetEvents more = [] ∧
      ∀ e ∈ more, e.arrived = none := by
  cases late : m.late a i with
  | none =>
    refine ⟨[],?_,rfl,by simp⟩
    rw [List.append_nil]
    unfold Windows.Machine.restrain
    rw [late]
    exact h
  | some o =>
    refine ⟨[⟨some m,.host (.interrupt o),_⟩],h.interrupt (Windows.Machine.restrain_between late),rfl,?_⟩
    intro e mem
    cases List.mem_singleton.mp mem
    rfl

private theorem ordinary (h : Kept k s entries) (now : s.runtime = some m)
    (ok : s.ordinary m = .ok (t,out)) : Grew k t entries out.events := by
  simp only [State.ordinary,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i x _
  split at ok
  · cases ok; exact Kept.grew ⟨h.bindings,h.before,h.ran,h.attended⟩
  obtain ⟨first,ran,quiet,deaf⟩ := started (h.ran m now) x
  obtain ⟨second,ran,quiet',deaf'⟩ := restrained ran s.monitor x.input
  obtain ⟨bound,ran⟩ := observe (s := {s with inputs := x.rest}) h.bindings ran x.input
  have known := (h.attended.quiet deaf).quiet deaf'
  obtain ⟨more,kept,events⟩ := deliver bound (Hearing.input (s := {s with inputs := x.rest}) known x.input) ran ok
  exact ⟨first ++ (second ++ more),by rw [← List.append_assoc,← List.append_assoc]; exact kept,by
    rw [Windows.Restricted.Scoped.budgetEvents_append,Windows.Restricted.Scoped.budgetEvents_append,quiet,
      quiet',events]; rfl⟩

private theorem run (h : Kept k s entries) (ok : s.run = .ok (t,out)) : Grew k t entries out.events := by
  unfold State.run at ok
  split at ok <;> try contradiction
  rename_i rt runtime
  have full := h.ran rt runtime
  by_cases busy : rt.busy
  · simp only [busy,↓reduceIte,bind,Except.bind,pure,Except.pure] at ok
    split at ok <;> try contradiction
    rename_i c
    cases ok
    obtain ⟨e,ran,bound,events⟩ := resume h.linked full
    exact ⟨[e],commit bound ran c,events⟩
  simp only [busy,Bool.false_eq_true,↓reduceIte] at ok
  by_cases clock : s.tick
  · simp only [clock,↓reduceIte] at ok
    obtain ⟨bound,ran⟩ := timed h.bindings full (s.now-s.epoch)
    refine deliver ?_ (fun out n => ?_) ran ok
    · exact bound
    · have same : (s.timed rt (s.now-s.epoch)).1.monitor = s.monitor := timed_monitor ..
      refine (same ▸ h.linked.mute (m := (s.timed rt (s.now-s.epoch)).2) ?_ out n)
      exact fun _ _ no => nomatch no
  simp only [clock,Bool.false_eq_true,↓reduceIte,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; exact Kept.grew ⟨h.bindings,h.before,h.ran,h.attended⟩)
    | exact ordinary h runtime ok
    | (refine deliver ?_ (fun out n => ?_) full ok
       · exact h.bindings
       · refine h.linked.mute (fun _ _ no => ?_) out n
         cases no; done)
    | (rename_i drained
       refine deliver ?_ (fun out n => ?_) full ok
       · exact h.bindings
       refine h.linked.mute (fun _ _ eq now => ?_) out n
       obtain ⟨_,_,_,_,_,_,kind⟩ := InputMethod.State.drain_current (Prod.ext rfl drained)
       rcases kind with ⟨_,_,_,_,_,key⟩ | ⟨_,text⟩
       · cases eq.symm.trans key; rfl
       · cases eq.symm.trans text; rfl)

private theorem drive (h : Kept k s entries) (ok : s.dropDrive = .ok t) : Kept k t entries := by
  simp only [State.dropDrive,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i rt runtime
  repeat' split at ok <;> try contradiction
  all_goals cases ok
  all_goals first
    | exact ⟨h.bindings,h.before,h.ran,h.attended⟩
    | (rename_i got
       refine installed (s := s) h.linked ((h.ran _ runtime).outside ?_ ?_ ?_ fun _ => ?_) rfl rfl
       · obtain ⟨idle,waiting,changed⟩ := Windows.Machine.fileDrop_quiet got
         exact .of_idle idle (Windows.Machine.fileDrop_queued _ _ _ _ got).1 waiting changed
       · exact Windows.History.host_scope.2.2.1 _ _ got
       · simp only [Windows.Machine.fileDrop,bind,Option.bind_eq_some_iff,pure] at got
         obtain ⟨_,_,_,_,eq⟩ := got
         cases eq
         exact .inl rfl
       · obtain ⟨_,_,_,_,_,one⟩ := Windows.Machine.fileDrop_queued _ _ _ _ got
         intro x mem
         rw [one] at mem; cases List.mem_singleton.mp mem; exact fun _ no => nomatch no)

private theorem stop (h : Kept k s entries) (lost : Bool) : Kept k (s.stop lost) entries := by
  refine ⟨h.bindings,fun none => h.before (Option.map_eq_none_iff.mp none),fun n eq => ?_,h.attended⟩
  obtain ⟨old,found,rfl⟩ := Option.map_eq_some_iff.mp eq
  exact (h.ran old found).outside (.of_state rfl) rfl (.inr rfl)

/-- Taking an input runs no budget. -/
theorem admitted {i} (h : Kept k s entries) (ok : Admitted s i t) : Kept k t entries := by
  unfold Admitted State.accept at ok
  cases i
  case disconnected => cases ok; exact stop h true
  all_goals
    simp only [State.offer,bind,Except.bind,pure,Except.pure] at ok
    repeat' split at ok
    all_goals first
      | contradiction
      | (cases ok; exact ⟨h.bindings,h.before,h.ran,h.attended⟩)
      | (refine Kept.still ?_ (ScopedSlot.enqueue ok); exact ⟨h.bindings,h.before,h.ran,h.attended⟩)
      | (refine Kept.still ?_ (ScopedSlot.refresh ok); exact ⟨h.bindings,h.before,h.ran,h.attended⟩)

private theorem read (h : Kept k s entries) (ok : s.read = .ok t) : Kept k t entries := by
  simp only [State.read,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · rename_i old present
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    · exact h.still (ScopedSlot.need ok)
    · rename_i wire msg events rest answer got
      have kept : Kept k (State.hear {s.tail wire rest with
          driveDrops := wire.xdndOwner?.isSome,pointer := s.pointer.hear msg} answer) entries :=
        Kept.still (s := {s.tail wire rest with
          driveDrops := wire.xdndOwner?.isSome,pointer := s.pointer.hear msg})
          ⟨h.bindings,h.before,h.ran,h.attended⟩ (ScopedSlot.heard _ answer)
      revert ok kept
      generalize State.hear _ answer = u
      intro ok kept
      repeat' split at ok
      all_goals first
        | contradiction
        | (cases ok; exact stop kept _)
        | exact kept.still (ScopedSlot.enqueue ok)
        | (rename_i e _; cases ok; exact kept.still (ScopedSlot.enqueue e))
        | (rename_i e _ _; exact kept.still ((ScopedSlot.enqueue e).trans (ScopedSlot.enqueue ok)))
        | (rename_i e _ _; exact kept.still ((ScopedSlot.enqueue e).trans (ScopedSlot.refresh ok)))
  · split at ok <;> try contradiction
    split at ok
    · exact h.still (ScopedSlot.need ok)
    · cases ok
      exact ⟨h.bindings,h.before,h.ran,h.attended⟩

private theorem settled {wire : MultiSession.State lim} {failed} {o : Owner} (bound : Bound' k s entries)
    (h : Ran k m entries) (ok : s.settle wire m o failed = .ok (t,out)) :
    Grew k t entries out.events := by
  simp only [State.settle,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i c
  cases ok
  obtain ⟨e,ran,bound,events⟩ := resume bound h
  refine ⟨[e],commit ?_ ran c,events.trans ?_⟩
  · exact ⟨bound.bound,bound.attended⟩
  · cases failed <;> rfl

private theorem crossed (h : Kept k s entries) (g : Grant s t out) : Grew k t entries out.events := by
  have fixed {cfg} (profile : s.profile? = some cfg) : k.profile = cfg :=
    Option.some.inj (h.bindings.calls.2.1.symm.trans profile)
  have opened_ {rt} {held : Session k.profile σ μ ε ρ lim} (now : s.runtime = some rt)
      (opened : unpack? k.profile rt = some held) : Ran k held.pack entries := by
    rw [(pack_unpack opened).2]; exact h.ran rt now
  have checked {held bound : Session k.profile σ μ ε ρ lim} {choice}
      (ran : Ran k held.pack entries) (prepared : held.prepare (s.now-s.epoch) = (bound,choice)) :
      Ran k bound.pack entries := by
    have same := held.prepare_keeps (s.now-s.epoch)
    have less := held.prepare_narrows (s.now-s.epoch)
    have calm := held.prepare_calm (s.now-s.epoch)
    rw [prepared] at same less calm
    exact ran.host same less calm
  have quiet {n : Windows.Machine σ μ ε ρ lim} (ran : Ran k n entries) (now : t.runtime = some n)
      (same : t.bindings = s.bindings) (heard : t.monitor = s.monitor := by rfl) : Grew k t entries [] :=
    (installed h.linked ran now same heard).grew
  cases g with
  | submit profile session runtime slot opened fresh prepared passed call =>
    cases fixed profile
    exact quiet ((checked (opened_ runtime opened) prepared).host (Session.handoff_keeps passed)
      (Session.handoff_narrows passed) (Session.handoff_calm passed)) rfl rfl
  | stall profile session runtime slot opened fresh prepared passed =>
    cases fixed profile
    exact quiet ((checked (opened_ runtime opened) prepared).host (Session.handoff_keeps passed)
      (Session.handoff_narrows passed) (Session.handoff_calm passed)) rfl rfl
  | refuse profile session runtime slot opened fresh prepared done =>
    cases fixed profile
    exact settled h.linked (checked (opened_ runtime opened) prepared) done
  | lapse profile session runtime slot opened fresh prepared passed done =>
    cases fixed profile
    exact settled h.linked ((checked (opened_ runtime opened) prepared).host
      (Session.handoff_keeps passed) (Session.handoff_narrows passed) (Session.handoff_calm passed)) done
  | @reject _ _ _ _ _ _ _ _ _ _ next _ sent profile session runtime slot opened fresh prepared passed call done =>
    cases fixed profile
    exact settled h.linked (((checked (opened_ runtime opened) prepared).host
      (Session.handoff_keeps passed) (Session.handoff_narrows passed) (Session.handoff_calm passed)).host
        (next.retire_keeps (Windows.Restricted.Scoped.identity sent)) (next.retire_narrows _) (next.retire_calm _)) done
  | @reply _ _ _ _ _ _ _ _ answer id _ _ held next profile session runtime slot opened sent took owner tag channel stored ended known told done =>
    cases fixed profile
    have same := held.complete_keeps (s.now-s.epoch) id (terminal answer.result)
    have less := held.complete_narrows (s.now-s.epoch) id (terminal answer.result)
    have calm := held.complete_calm (s.now-s.epoch) id (terminal answer.result)
    rw [ended] at same less calm
    exact settled h.linked ((opened_ runtime opened).host same less calm) done

open Windows.Restricted.Scoped (identity) in
/-- A grant that no longer authorizes ends in the next step of the scoped branch, whether it waits for
the wire or for its result. No transfer is in progress after it. The application goes on from the
machine without the grant, which has no input, and this budget is the next entry of the history. -/
theorem denied {rt : Windows.Machine σ μ ε ρ lim} {held : Session k.profile σ μ ε ρ lim}
    {c : Clipboard.Permissions.Candidate} (h : Kept k s entries) (g : Grant s t out)
    (runtime : s.runtime = some rt) (opened : unpack? k.profile rt = some held)
    (now : held.current = some c) (no : ¬ held.Authorized (s.now-s.epoch) c) :
    t.awaiting = false ∧ (held.retire (identity c)).machine.todo = [] ∧
    ScopedSlot.Onward k (held.retire (identity c)).pack t ∧
    ∃ e, Kept k t (entries ++ [e]) ∧ e.prior = some (held.retire (identity c)).pack := by
  have fixed {cfg} (profile : s.profile? = some cfg) : k.profile = cfg :=
    Option.some.inj (h.bindings.calls.2.1.symm.trans profile)
  have ran : Ran k held.pack entries := by rw [(pack_unpack opened).2]; exact h.ran rt runtime
  have ends {wire : MultiSession.State lim} {o : Owner} {failed} (idle : held.machine.busy = false)
      (done : s.settle wire (held.retire (identity c)).pack o failed = .ok (t,out)) :
      t.awaiting = false ∧ (held.retire (identity c)).machine.todo = [] ∧
      ScopedSlot.Onward k (held.retire (identity c)).pack t ∧
      ∃ e, Kept k t (entries ++ [e]) ∧ e.prior = some (held.retire (identity c)).pack := by
    have after := ran.host (held.retire_keeps (identity c)) (held.retire_narrows (identity c))
      (held.retire_calm (identity c))
    simp only [State.settle,bind,Except.bind,pure,Except.pure] at done
    split at done <;> try contradiction
    rename_i commits
    cases done
    have go := h.bindings.calls.2.2.2 (held.retire (identity c)).pack
    refine ⟨(commit_runtime rfl commits).1,held.retire_todo idle _,
      ⟨_,_,go.symm,fun stays => (commit_runtime rfl commits).2 ?_⟩,_,
      commit ?_ (after.resume go.symm) commits,rfl⟩
    · cases failed <;> exact stays
    · exact ⟨h.bindings,h.linked.resumed.attended⟩
  -- The command in the slot has this grant, so the check of the slot selects it.
  have picked {bound : Session k.profile σ μ ε ρ lim} {choice}
      (prepared : held.prepare (s.now-s.epoch) = (bound,choice)) (going : choice ≠ .idle) :=
    Session.prepare_held now prepared going
  cases g with
  | submit profile _ runtime' _ opened' _ prepared passed =>
    cases fixed profile
    cases Option.some.inj (runtime.symm.trans runtime')
    cases Option.some.inj (opened.symm.trans opened')
    obtain ⟨rfl,eq,_⟩ := picked prepared (by simp)
    cases eq
    exact absurd (Session.submitted passed).2.2.1 no
  | stall profile _ runtime' _ opened' _ prepared passed =>
    cases fixed profile
    cases Option.some.inj (runtime.symm.trans runtime')
    cases Option.some.inj (opened.symm.trans opened')
    obtain ⟨rfl,eq,_⟩ := picked prepared (by simp)
    cases eq
    exact absurd (Session.stalled passed).1 no
  | refuse profile _ runtime' _ opened' _ prepared =>
    cases fixed profile
    cases Option.some.inj (runtime.symm.trans runtime')
    cases Option.some.inj (opened.symm.trans opened')
    exact nomatch (picked prepared (by simp)).2.1
  | lapse profile _ runtime' _ opened' _ prepared passed done =>
    cases fixed profile
    cases Option.some.inj (runtime.symm.trans runtime')
    cases Option.some.inj (opened.symm.trans opened')
    obtain ⟨rfl,eq,idle⟩ := picked prepared (by simp)
    cases eq
    obtain ⟨_,rfl⟩ := Session.handoff_retired passed
    exact ends idle done
  | reject profile _ runtime' _ opened' _ prepared passed =>
    cases fixed profile
    cases Option.some.inj (runtime.symm.trans runtime')
    cases Option.some.inj (opened.symm.trans opened')
    obtain ⟨rfl,eq,_⟩ := picked prepared (by simp)
    cases eq
    exact absurd (Session.submitted passed).2.2.1 no
  | @reply _ _ _ _ _ _ _ _ _ id _ _ _ _ profile _ runtime' _ opened' _ _ _ _ _ _ ended known _ done =>
    cases fixed profile
    cases Option.some.inj (runtime.symm.trans runtime')
    cases Option.some.inj (opened.symm.trans opened')
    have idle : held.machine.busy = false := by
      cases busy : held.machine.busy with
      | false => rfl
      | true => rw [Session.complete_busy busy] at ended; cases ended; simp at known
    have same : identity c = id := by
      by_cases same : identity c = id
      · exact same
      · rw [Session.complete_stale idle (by rw [now]; simpa using same)] at ended
        cases ended; simp at known
    subst same
    rw [Session.complete_revoked idle now no] at ended
    cases ended
    exact ends idle done

private theorem launched {settings} (h : Kept k s entries) (work : s.work = .launch)
    (call : s.launch settings = .ok (m,out)) {w : MultiSession.State lim}
    (ok : ({s with epoch := s.now,session := some w} : State σ μ ε ρ lim).commit m out = .ok t) :
    Grew k t entries out.events := by
  cases h.before (Installation.launch_ready work).1
  replace call := (h.bindings.calls.2.2.1 settings).symm.trans call
  refine ⟨_,commit ?_ ⟨settings,.start call,Windows.Restricted.Scoped.startMachine_calm call,
    .snoc .nil fun _ no => nomatch no⟩ ok,by simp [budgetEvents,Windows.History.Entry.report?]⟩
  exact ⟨h.bindings,h.attended.quiet (more := [⟨none,.start out,m⟩]) fun e mem => by
    cases List.mem_singleton.mp mem; rfl⟩

/-- The events that the host got in these reports. -/
def told (outs : Array (Windows.Output μ ε)) : List (Owner × Event) :=
  outs.toList.flatMap (·.events)

private theorem told_push (outs : Array (Windows.Output μ ε)) (out : Windows.Output μ ε) :
    told (outs.push out) = told outs ++ out.events := by simp [told]

/-- Every branch of the scheduler runs at most one budget, on the machine of the connection, and
reports the events of that budget to the host. -/
theorem iterated {log : ScopedSlot.Log} (tied : ScopedSlot.Tied k b.1 log) (h : Kept k b.1 entries) (ok :
iteration b = .ok r) :
    ∃ more, Kept k r.value.1 (entries ++ more) ∧
      told r.value.2.2.1 = told b.2.2.1 ++ budgetEvents more := by
  have tell {t : State σ μ ε ρ lim} {out shown : Windows.Output μ ε} (grew : Grew k t entries out.events)
      (same : shown.events = out.events) :
      ∃ more, Kept k t (entries ++ more) ∧ told (b.2.2.1.push shown) = told b.2.2.1 ++ budgetEvents more := by
    obtain ⟨more,kept,events⟩ := grew
    exact ⟨more,kept,by rw [told_push,same,events]⟩
  have quiet {t : State σ μ ε ρ lim} (kept : Kept k t entries) :
      ∃ more, Kept k t (entries ++ more) ∧ told b.2.2.1 = told b.2.2.1 ++ budgetEvents more :=
    ⟨[],by rw [List.append_nil]; exact kept,by simp [budgetEvents]⟩
  by_cases grant : b.1.granting
  · obtain ⟨out,call,eq⟩ := iteration_grant grant ok
    rw [eq]
    exact tell (crossed h (State.grant_ok call)) rfl
  have other : ¬ b.1.handlingSlot := by
    intro slot
    obtain ⟨m,now,none⟩ := SlotTransfer.unscoped slot
    obtain ⟨_,a,found,_⟩ := (tied.tracks m now).run
    simp [unpack?,none] at found
  unfold State.granting at grant
  unfold State.handlingSlot at other
  simp only [iteration,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  all_goals
    first | contradiction | skip
    repeat' split at ok <;> try contradiction
    all_goals cases ok
    all_goals first
      | exact quiet h
      | exact quiet ⟨h.bindings,h.before,h.ran,h.attended⟩
      | exact quiet (h.still (ScopedSlot.filter (by assumption)))
      | exact quiet (drive h (by assumption))
      | exact quiet (h.still (ScopedSlot.finish (by assumption)))
      | exact quiet (h.still (ScopedSlot.stage (by assumption)))
      | (rename_i call; have grew := run h call; exact tell grew rfl)
      | exact quiet (read h (by assumption))
      | (rename_i call
         have grew := launched h (by assumption) (by assumption) call
         exact tell grew rfl)

/-- So does a whole turn of the connection. -/
theorem stepped {i : Input μ ρ} {out : Output μ ε} {log : ScopedSlot.Log}
    (tied : ScopedSlot.Tied k s log) (h : Kept k s entries) (ok : step s i = .ok (t,out)) :
    ∃ more, Kept k t (entries ++ more) ∧ told out.outputs = budgetEvents more := by
  obtain ⟨a,got,last,loop,done⟩ := step_body ok
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at loop
  obtain ⟨_,more,kept,events⟩ := loop_keeps
    (fun b : Batch σ μ ε ρ lim => (∃ log, ScopedSlot.Tied k b.1 log) ∧
      ∃ more, Kept k b.1 (entries ++ more) ∧ told b.2.2.1 = budgetEvents more)
    (fun _ => iteration)
    (fun _ _ _ prior call => by
      obtain ⟨⟨_,tied⟩,more,kept,events⟩ := prior
      obtain ⟨next,kept,again⟩ := iterated tied kept call
      obtain ⟨log,tied,_⟩ := ScopedSlot.grows tied call
      exact ⟨⟨log,tied⟩,more ++ next,by rw [← List.append_assoc]; exact kept,by
        rw [again,events,Windows.Restricted.Scoped.budgetEvents_append]⟩)
    _ _ _ ⟨⟨log,ScopedSlot.admitted tied got⟩,[],by rw [List.append_nil]; exact admitted h got,rfl⟩ loop
  obtain ⟨runtime,outputs⟩ := Installation.complete_presence done
  exact ⟨more,⟨(Iteration.complete_bindings done).trans kept.bindings,by rw [runtime]; exact kept.before,
    by rw [runtime]; exact kept.ran,by rw [Iteration.complete_monitor done]; exact kept.attended⟩,
    by rw [outputs]; exact events⟩

end ScopedTrail

/-! ## What the host offers, and what a batch asks for (review/PLAN.md §3c) -/

/-- What a writer without a check gets from `offset` on: some bytes, and where to start in them. A
batch without a handover and without a claim is given whole, so that nothing is copied. Otherwise
the bytes are a copy of the next piece only, and the writer cannot see what follows it. -/
def Output.offer (o : Output μ ε) (offset : Nat) : ByteArray × Nat :=
  if o.attach.isEmpty && o.claim.isNone then (o.display,offset)
  else (o.display.extract offset (o.piece offset).1,0)

/-- Before a claim the piece ends at the first byte of the claim, or earlier. -/
theorem Output.piece_before {o : Output μ ε} {f : ClaimFrame} {offset : Nat}
    (mark : o.claim = some f) (outside : offset < f.offset) : (o.piece offset).1 ≤ f.offset := by
  simp only [Output.piece,mark,outside,↓reduceIte]
  exact Nat.min_le_right _ _

/-- A piece is never empty. -/
theorem Output.piece_after {o : Output μ ε} {f : ClaimFrame} {offset : Nat}
    (mark : o.claim = some f) (outside : offset < f.offset) (inside : offset < o.display.size) :
    offset < (o.piece offset).1 := by
  simp only [Output.piece,mark,outside,↓reduceIte]
  refine Nat.lt_min.mpr ⟨?_,outside⟩
  cases found : o.attach.find? (·.offset > offset) with
  | none => exact inside
  | some a => simpa using List.find?_some found

/-- Before a claim the writer gets a copy of bytes before the claim, and nothing of the claim. -/
theorem Output.offer_before {o : Output μ ε} {f : ClaimFrame} {offset : Nat}
    (mark : o.claim = some f) (outside : offset < f.offset) (inside : offset < o.display.size) :
    ∃ stop, offset < stop ∧ stop ≤ f.offset ∧ o.offer offset = (o.display.extract offset stop,0) :=
  ⟨_,piece_after mark outside inside,piece_before mark outside,by simp [offer,mark]⟩

/-- Outside the marked frame the batch is whole requests, and none of them is SetSelectionOwner. In a
batch without a mark that is the whole batch. -/
def Output.OnlyClaim (o : Output μ ε) : Prop :=
  Sequence.Unclaiming (o.display.extract 0 (o.claim.elim o.display.size (·.offset)))

namespace ClaimSlot

variable {s t : State σ μ ε ρ lim} {out : Output μ ε} {b : Batch σ μ ε ρ lim}
  {r : ForInStep (Batch σ μ ε ρ lim)} {f : ClaimFrame}

private theorem cursor_unclaiming {p : Pointer.State} {c : Client.State lim} {ending live}
    {w : Pointer.Write lim} (ok : p.poll c ending live = .ok (some w)) :
    Sequence.Unclaiming w.bytes := by
  have other (r : Pointer.Request) : r.operation.claims = false := by cases r <;> rfl
  unfold Pointer.State.poll at ok
  repeat' split at ok
  all_goals first
    | (cases ok; done)
    | (cases ok; exact .none)
    | (cases ok; exact (Client.State.issue_plain (by assumption) (other _)).alone)

/-- The branches of the loop that write to the display. -/
private def Writes (s : State σ μ ε ρ lim) : Prop :=
  s.work = .settingsWrite ∨ s.work = .attach ∨ s.work = .dropWrite ∨ s.work = .selectionWrite ∨
    s.work = .write ∨ s.work = .cursorWrite

private theorem iteration_same (none_ : ¬ Writes b.1) (ok : iteration b = .ok r) :
    r.value.2.1 = b.2.1 := by
  simp only [iteration,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  all_goals first
    | (refine absurd ?_ none_; unfold Writes; simp_all; done)
    | (repeat' split at ok <;> try contradiction
       all_goals cases ok; rfl)

/-- What one step of the loop adds to a batch is not SetSelectionOwner, unless it is the write of a
claim. -/
private theorem iteration_bytes (plain : ¬ Claiming b) (front : Sequence.Unclaiming b.2.1)
    (ok : iteration b = .ok r) : Sequence.Unclaiming r.value.2.1 := by
  by_cases writes : Writes b.1
  case neg => rw [iteration_same writes ok]; exact front
  have start := ok
  rcases writes with work | work | work | work | work | work
  all_goals
    simp only [iteration,work,bind,Except.bind,pure,Except.pure] at ok
    repeat' split at ok <;> try contradiction
    all_goals cases ok
    all_goals dsimp only [ForInStep.value]
  all_goals first
    | with_reducible exact front
    | with_reducible exact MultiSession.State.pollSettings_unclaiming (by assumption)
    | with_reducible exact MultiSession.State.attach_unclaiming _ _
    | with_reducible exact front.more (MultiSession.State.pollXdnd_plain (by assumption))
    | with_reducible exact front.more (MultiSession.State.poll_plain (by assumption))
    | with_reducible exact front.append (cursor_unclaiming (by assumption))
    | (refine front.more (MultiSession.SelectionWrite.plain _ ?_)
       exact Bool.eq_false_iff.mpr (by assumption))
    | (exfalso; exact plain ⟨_,_,by assumption,by assumption,by assumption,
        Nat.not_lt.mp (by assumption),by assumption⟩)

private theorem looped_bytes (xs : List Nat) (keep : Retaining b.1) (h : Slotted b.1)
    (front : Sequence.Unclaiming b.2.1) {last : Batch σ μ ε ρ lim}
    (ok : forIn xs b (fun _ => iteration) = .ok last) :
    last.1.claimFrame = none ∧ Sequence.Unclaiming last.2.1 ∨
      ∃ f, last.1.claimFrame = some f ∧ Sequence.Unclaiming (last.2.1.extract 0 f.offset) := by
  induction xs generalizing b with
  | nil =>
    simp only [List.forIn_nil,pure,Except.pure] at ok
    cases ok
    exact .inl ⟨h.clear,front⟩
  | cons x xs ih =>
    simp only [List.forIn_cons,bind,Except.bind,pure,Except.pure] at ok
    split at ok <;> try contradiction
    rename_i r e
    obtain ⟨good,mark⟩ := iterated keep h e
    by_cases claiming : Claiming b
    · obtain ⟨_,write,work,session,poll,fits,sets⟩ := claiming
      obtain ⟨bytes,_,_,_,_,last_,marked⟩ := ClaimFrame.selection_end work session poll fits e
      have stop := last_.mpr (write.sets_iff.mp sets)
      have marked := marked stop
      rw [stop] at ok
      cases ok
      refine .inr ⟨_,marked,?_⟩
      rw [bytes,ByteArray.extract_append_eq_left rfl]
      exact front
    · have bytes := iteration_bytes claiming front e
      have clear := mark.resolve_right fun m => claiming m.1
      cases r with
      | done c => cases ok; exact .inl ⟨clear,bytes⟩
      | yield c =>
        refine ih (b := c) ?_ ⟨clear,good.phased,good.names⟩ bytes ok
        unfold Retaining
        rw [show c.1.bindings = b.1.bindings from iteration_bindings e]
        exact keep

/-- Every turn of the backend keeps to that: a request for a selection is at the mark or nowhere. -/
theorem step_only {i : Input μ ρ} (keep : Retaining s) (h : Slotted s)
    (ok : step s i = .ok (t,out)) : out.OnlyClaim := by
  obtain ⟨a,got,last,loop,done⟩ := step_body ok
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at loop
  have start : Retaining a := by
    unfold Retaining
    rw [admitted_bindings got]
    exact keep
  obtain ⟨display,claim,_⟩ := ClaimFrame.complete done
  unfold Output.OnlyClaim
  rw [display,claim]
  rcases looped_bytes _ start (admitted h got) .none loop with ⟨clear,bytes⟩ | ⟨f,mark,bytes⟩
  · rw [clear]; simpa using bytes
  · rw [mark]; exact bytes

/-- After a denial nothing in the batch asks for a selection. -/
theorem Claimed.withdrawn_only (c : Claimed t out f) (mark : out.claim = some f)
    (only : out.OnlyClaim) : (out.withdraw f).claim = none ∧ (out.withdraw f).OnlyClaim := by
  obtain ⟨l,_,_,blank,_,size⟩ := c.in_step
  obtain ⟨whole,front,_⟩ := withdrawn_batch out f (Nat.le_of_lt c.inside)
  refine ⟨rfl,?_⟩
  have before : Sequence.Unclaiming ((out.withdraw f).display.extract 0 f.offset) := by
    rw [front]
    unfold Output.OnlyClaim at only
    rw [mark] at only
    exact only
  have last : Sequence.Plain ((out.withdraw f).display.extract f.offset out.display.size) :=
    ⟨127,0,l,blank,by rw [ByteArray.size_extract,whole]; omega,by decide⟩
  have all := before.more last
  rw [ByteArray.extract_append_extract,Nat.min_eq_left (Nat.zero_le _),
    Nat.max_eq_right (Nat.le_of_lt c.inside)] at all
  unfold Output.OnlyClaim
  rw [show (out.withdraw f).claim = none from rfl,Option.elim_none,whole]
  exact all

end ClaimSlot

/-! ## How a scoped command leaves its slot (review/PLAN.md §3c) -/

namespace ScopedSlot

open Windows.Restricted.Scoped (unpack? matchesSlot)

variable {k : Launch σ μ ε ρ} {s t : State σ μ ε ρ lim} {log : Log} {out : Windows.Output μ ε}
  {b : Batch σ μ ε ρ lim} {r : ForInStep (Batch σ μ ε ρ lim)}

/-- The command left the slot with one result. The application went on from a machine with an empty
slot, in exactly one budget. A refusal is the first record of the report, without the command. The
number is used up. A command that waited for the wire ends with the answer that has its number, its
window and its channel, and it ends without a refusal only if the server confirmed the owner. -/
def Released (k : Launch σ μ ε ρ) (s : State σ μ ε ρ lim) (o : Owner) (t : State σ μ ε ρ lim)
    (out : Windows.Output μ ε) : Prop :=
  ∃ m n raw failure, m.clipboard = none ∧
    Windows.Restricted.Scoped.resumeMachine k.profile k.program m k.mode = (n,raw) ∧
    (raw.exit = none → t.runtime = some n) ∧ t.awaiting = false ∧
    t.selectionTag = s.selectionTag+1 ∧
    out.records = (failure.toList.map fun e => (o,Windows.Restricted.denial e)).toArray ++ raw.records ∧
    ((s.awaiting = false ∧ failure.isSome = true) ∨
     (s.awaiting = true ∧ ∃ wire c, s.session = some wire ∧ wire.selections.completion = some c ∧
      c.owner = o ∧ c.tag = s.selectionTag ∧ c.channel = .clipboard ∧
      (failure = none → c.result = .ok .owned)))

private theorem settled_release {wire : MultiSession.State lim} {m : Windows.Machine σ μ ε ρ lim}
    {o : Owner} {failed : Option Error} (bindings : Bound k s) (empty : m.clipboard = none)
    (ok : s.settle wire m o failed = .ok (t,out))
    (ending : (s.awaiting = false ∧ failed.isSome = true) ∨
     (s.awaiting = true ∧ ∃ wire c, s.session = some wire ∧ wire.selections.completion = some c ∧
      c.owner = o ∧ c.tag = s.selectionTag ∧ c.channel = .clipboard ∧
      (failed = none → c.result = .ok .owned))) : Released k s o t out := by
  simp only [State.settle,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i c
  cases ok
  have go := bindings.calls.2.2.2 m
  refine ⟨m,(s.resume m).1,(s.resume m).2,failed,empty,go.symm,fun stays => ?_,
    (commit_runtime rfl c).1,commit_tag rfl c,?_,ending⟩
  · refine (commit_runtime rfl c).2 ?_
    cases failed <;> exact stays
  · cases failed <;> simp

private theorem not_read {c : Clipboard.Permissions.Candidate} {r : Commands.Receipt μ ε}
    {token : UserActivation} {op : Privileged} (fits : matchesSlot c r = true)
    (ask : r.request = .privileged token op)
    (reads : (∃ q, c.operation = .field q) ∨ ∃ id, c.operation = .application id) : False := by
  rcases reads with ⟨_,op⟩ | ⟨_,op⟩
  all_goals
    simp only [matchesSlot,op] at fits
    split at fits <;> simp_all

/-- Every step for a write in the slot gives it to the wire under its number, waits because the wire
is occupied, or ends it. -/
theorem write_step {rt : Windows.Machine σ μ ε ρ lim} {o : Owner} {r : Commands.Receipt μ ε}
    {token : UserActivation} {op : Privileged} (h : Tied k s log) (g : Grant s t out)
    (runtime : s.runtime = some rt) (slot : rt.clipboard = some (o,r))
    (ask : r.request = .privileged token op) :
    (s.awaiting = false ∧ t.awaiting = true ∧ t.selectionTag = s.selectionTag) ∨
    (s.awaiting = false ∧ t.awaiting = false ∧ t.selectionTag = s.selectionTag ∧ out = {} ∧
      t.session = s.session ∧ (∃ wire, s.session = some wire ∧ wire.selections.available = false) ∧
      ∃ m, t.runtime = some m ∧ m.clipboard = some (o,r)) ∨
    Released k s o t out := by
  open Windows.Restricted.Scoped in
  have fixed {cfg} (profile : s.profile? = some cfg) : k.profile = cfg :=
    Option.some.inj (h.bindings.calls.2.1.symm.trans profile)
  have same {m : Windows.Machine σ μ ε ρ lim} {o' r'} (now : s.runtime = some m)
      (full : m.clipboard = some (o',r')) : o' = o ∧ r' = r := by
    cases Option.some.inj (runtime.symm.trans now)
    have eq := Option.some.inj (slot.symm.trans full)
    simp only [Prod.mk.injEq] at eq
    exact ⟨eq.1.symm,eq.2.symm⟩
  cases g with
  | submit _ _ _ _ _ fresh => exact .inl ⟨fresh,rfl,rfl⟩
  | stall _ session now full opened fresh prepared passed =>
    obtain ⟨rfl,rfl⟩ := same now full
    obtain ⟨_,rfl,busy,_⟩ := Session.stalled passed
    refine .inr (.inl ⟨fresh,fresh,rfl,rfl,rfl,⟨_,session,by simpa using busy⟩,_,rfl,?_⟩)
    rw [← full,← (pack_unpack opened).1,← (Session.prepared prepared).1]
    rfl
  | refuse profile _ now full _ fresh prepared done =>
    obtain ⟨rfl,rfl⟩ := same now full
    cases fixed profile
    refine .inr (.inr (settled_release h.bindings ?_ done (.inl ⟨fresh,rfl⟩)))
    cases (Session.prepare_refused prepared).1
    rfl
  | lapse profile _ now full _ fresh _ passed done =>
    obtain ⟨rfl,rfl⟩ := same now full
    cases fixed profile
    refine .inr (.inr (settled_release h.bindings ?_ done (.inl ⟨fresh,rfl⟩)))
    obtain ⟨here,rfl⟩ := Session.handoff_retired passed
    exact (Session.retired here).2.1
  | reject profile _ now full _ fresh _ passed _ done =>
    obtain ⟨rfl,rfl⟩ := same now full
    cases fixed profile
    refine .inr (.inr (settled_release h.bindings ?_ done (.inl ⟨fresh,rfl⟩)))
    exact (Session.retired (Session.submitted_current passed)).2.1
  | @reply cfg wire rt' o' r' _ _ w answer id reply failed held next profile session now full opened sent took owner tag channel stored ended known told done =>
    obtain ⟨rfl,rfl⟩ := same now full
    cases fixed profile
    have track := h.tracks rt' now
    obtain ⟨rc,a,found,run⟩ := track.run
    cases Option.some.inj (opened.symm.trans found)
    obtain ⟨c,named,_,held',found,holds,_⟩ := track.busy sent
    cases Option.some.inj (opened.symm.trans found)
    cases Option.some.inj (stored.symm.trans named)
    obtain ⟨current,r'',filled,fits⟩ := id holds
    rw [(pack_unpack opened).1] at filled
    have eq := Option.some.inj (full.symm.trans filled)
    simp only [Prod.mk.injEq] at eq
    obtain ⟨_,rfl⟩ := eq
    have idle : held.machine.busy = false := by
      cases busy : held.machine.busy with
      | false => rfl
      | true => rw [Session.complete_busy busy] at ended; cases ended; exact absurd rfl known.1
    have complete : wire.selections.completion = some answer := by
      simp only [MultiSession.State.takeSelection,bind,Option.bind_eq_some_iff,pure,Option.some.injEq,
        Prod.mk.injEq] at took
      obtain ⟨_,found,rfl,_⟩ := took
      exact found
    have empty : next.pack.clipboard = none := (Session.complete_clears idle current ended).2.1
    refine .inr (.inr (settled_release h.bindings empty done
      (.inr ⟨sent,wire,answer,session,complete,owner,tag,channel,fun none_ => ?_⟩)))
    have owned : terminal answer.result = .written := by
      rcases told.mp none_ with rfl | rfl
      · exfalso
        obtain ⟨c',_,_,current',_,_,_,_,shape⟩ := run.traces.delivered ended
        cases Option.some.inj (current.symm.trans current')
        rcases shape with ⟨_,op,_⟩ | ⟨_,_,_,op,_⟩
        · exact not_read fits ask (.inl ⟨_,op⟩)
        · exact not_read fits ask (.inr ⟨_,op⟩)
      · obtain ⟨_,_,_,_,_,_,_,_,term,_⟩ := run.traces.acknowledged ended
        exact term
    unfold terminal at owned
    split at owned <;> first | contradiction | assumption

/-- The same for the iteration of the loop, with the report that the host gets. -/
theorem write_iteration {rt : Windows.Machine σ μ ε ρ lim} {o : Owner}
    {receipt : Commands.Receipt μ ε} {token : UserActivation} {op : Privileged} (h : Tied k b.1 log)
    (kind : b.1.granting) (ok : iteration b = .ok r) (runtime : b.1.runtime = some rt)
    (slot : rt.clipboard = some (o,receipt)) (ask : receipt.request = .privileged token op) :
    ∃ out shown, r.value.2.2.1 = b.2.2.1.push shown ∧ shown.events = out.events ∧
      shown.records = out.records.map (fun x => match x.2.request with
        | .denied e => (x.1,Windows.Restricted.denial e)
        | _ => x) ∧
      ((b.1.awaiting = false ∧ r.value.1.awaiting = true ∧
          r.value.1.selectionTag = b.1.selectionTag) ∨
       (b.1.awaiting = false ∧ r.value.1.awaiting = false ∧
          r.value.1.selectionTag = b.1.selectionTag ∧ out = {} ∧ r.value.1.session = b.1.session ∧
          (∃ wire, b.1.session = some wire ∧ wire.selections.available = false) ∧
          ∃ m, r.value.1.runtime = some m ∧ m.clipboard = some (o,receipt)) ∨
       Released k b.1 o r.value.1 out) := by
  obtain ⟨out,call,same⟩ := iteration_grant kind ok
  refine ⟨out,external (b.1.selectionOutput out),by rw [same]; rfl,rfl,?_,
    write_step h (State.grant_ok call) runtime slot ask⟩
  simp [external,State.selectionOutput,h.bindings.calls.2.1]

end ScopedSlot

/-! ## What a program can make a connection keep (review/PLAN.md §7b) -/

namespace Kept

variable {σ μ ε ρ : Type} {lim : Limits} {s t : State σ μ ε ρ lim}

/-- The window machine of a running program is within the limits, also after the connection is lost. The last
output is not refused, because the end must not fail for a limit. -/
def Within (s : State σ μ ε ρ lim) : Prop :=
  s.exitCode = none → ∀ m, s.runtime = some m → m.Fits

/-- The same with the public name of the condition. -/
theorem Within.fits (h : Within s) (live : s.running = true) {m} (runtime : s.runtime = some m) :
    m.Fits := by
  simp only [State.running,Option.isNone_iff_eq_none] at live
  exact h live m runtime

private theorem stopped (h : Within s) (lost : Bool) : Within (s.stop lost) := by
  intro stays m hm
  cases none : s.runtime with
  | none => simp [State.stop,none] at stays
  | some rt =>
    simp only [State.stop,none,Option.isNone_some,Bool.false_eq_true,↓reduceIte,Option.map_some,
      Option.some.injEq] at stays hm
    cases hm
    have old := h stays rt none
    exact ⟨old.count,old.bytes,old.activations,old.messages,old.subscriptions⟩

private theorem enqueued {xs : List (Queued μ ρ)} (h : Within s) (ok : s.enqueue xs = .ok t) :
    Within t := by
  simp only [State.enqueue,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; exact h)

private theorem refreshed {old : State σ μ ε ρ lim} (h : Within s) (ok : s.refresh old = .ok t) :
    Within t := by
  unfold State.refresh at ok
  dsimp only at ok
  split at ok
  · cases ok; exact h
  · exact enqueued h ok

/-- Input from outside installs no machine. -/
theorem admitted {i : Input μ ρ} (h : Within s) (ok : Admitted s i t) : Within t := by
  unfold Admitted State.accept at ok
  cases i <;> simp only [State.offer,bind,Except.bind,pure,Except.pure] at ok <;>
    repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; exact h)
    | (cases ok; exact stopped h _)
    | (refine enqueued ?_ ok; exact h)
    | (refine refreshed ?_ ok; exact h)

private theorem relink (h : Within s) : Within s.relink := by
  unfold State.relink
  dsimp only
  repeat' split
  all_goals exact h

private theorem heard (n : Option Vsync.Notice) (h : Within s) : Within (s.hear n) := by
  cases n
  · exact h
  · exact relink h

private theorem need {n : Nat} (h : Within s) (ok : s.need n = .ok t) : Within t := by
  simp only [State.need,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; exact h)

private theorem read (h : Within s) (ok : s.read = .ok t) : Within t := by
  simp only [State.read,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · split at ok <;> try contradiction
    split at ok <;> try contradiction
    · exact need h ok
    · rename_i wire msg events rest answer _
      have kept : Within (State.hear {s.tail wire rest with
          driveDrops := wire.xdndOwner?.isSome,pointer := s.pointer.hear msg} answer) :=
        heard answer h
      revert ok kept
      generalize State.hear _ answer = u
      intro ok kept
      repeat' split at ok
      all_goals first
        | contradiction
        | (cases ok; exact stopped kept _)
        | exact enqueued kept ok
        | (rename_i e _; cases ok; exact enqueued kept e)
        | (rename_i e _ _; exact enqueued (enqueued kept e) ok)
        | (rename_i e _ _; exact refreshed (enqueued kept e) ok)
  · repeat' split at ok
    all_goals first | contradiction | exact need h ok | (cases ok; exact h)

private theorem stage {wire : MultiSession.State lim} (h : Within s) (ok : s.stage wire = .ok t) :
    Within t := by
  simp only [State.stage,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; exact h)

private theorem filter (h : Within s) (ok : s.filter = .ok t) : Within t := by
  simp only [State.filter,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; exact h)

private theorem finish (h : Within s) (ok : s.finish = .ok t) : Within t := by
  simp only [State.finish,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; exact h) | (cases ok; exact fun gone => nomatch gone)

private theorem drop (h : Within s) (ok : s.dropDrive = .ok t) : Within t := by
  simp only [State.dropDrive,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i rt rtEq
  repeat' split at ok
  all_goals try first | contradiction | (cases ok; exact h)
  rename_i got
  simp only [Windows.Machine.fileDrop,bind,Option.bind_eq_some_iff,pure] at got
  obtain ⟨_,_,_,_,eq⟩ := got
  cases eq
  cases ok
  intro stays m hm
  cases hm
  have old := h stays rt rtEq
  exact ⟨old.count,old.bytes,old.activations,Nat.le_max_left ..,old.subscriptions⟩

/-- Every turn of the application establishes the bound anew. Nothing is assumed about its machine or
about the state before. -/
theorem commit {rt : Windows.Machine σ μ ε ρ lim} {out : Windows.Output μ ε}
    (ok : s.commit rt out = .ok t) : Within t := by
  have h := Installation.commit ok
  intro stays m hm
  rw [h.status] at stays
  rw [h.runtime,stays] at hm
  cases hm
  exact Windows.Machine.allow_fits ((commit_split ok).1 stays)

private theorem deliver {rt : Windows.Machine σ μ ε ρ lim} {e : Windows.Input μ ρ}
    {out : Windows.Output μ ε} (ok : s.deliver rt e = .ok (t,out)) : Within t := by
  simp only [State.deliver,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i committed
  cases ok
  exact commit committed

private theorem ordinary {rt : Windows.Machine σ μ ε ρ lim} {out : Windows.Output μ ε}
    (h : Within s) (ok : s.ordinary rt = .ok (t,out)) : Within t := by
  simp only [State.ordinary,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok
  · cases ok; exact h
  · exact deliver ok

private theorem run {out : Windows.Output μ ε} (h : Within s) (ok : s.run = .ok (t,out)) :
    Within t := by
  unfold State.run at ok
  split at ok <;> try contradiction
  rename_i rt runtime
  by_cases busy : rt.busy
  · simp only [busy,↓reduceIte,bind,Except.bind,pure,Except.pure] at ok
    split at ok <;> try contradiction
    rename_i committed
    cases ok
    exact commit committed
  simp only [busy,Bool.false_eq_true,↓reduceIte] at ok
  by_cases tick : s.tick
  · simp only [tick,↓reduceIte] at ok
    exact deliver ok
  simp only [tick,Bool.false_eq_true,↓reduceIte,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; exact h)
    | exact ordinary h ok
    | exact deliver ok

private theorem clipboard {out : Windows.Output μ ε} (h : Within s) (ok : s.clipboard = .ok (t,out)) :
    Within t := by
  simp only [State.clipboard,bind,Except.bind,pure,Except.pure] at ok
  repeat' first
    | contradiction
    | (cases ok; exact h)
    | (rename_i done _ _ c; have k := commit c; cases ok; exact k)
    | split at ok

open Windows.Restricted.Scoped in
-- A grant changes the permission scope of the machine and nothing else.
private theorem packed {cfg : Windows.Restricted.Profile} {rt : Windows.Machine σ μ ε ρ lim}
    {held next : Session cfg σ μ ε ρ lim} (opened : unpack? cfg rt = some held)
    (same : next.machine = held.machine) (h : rt.Fits) : next.pack.Fits := by
  have eq : next.machine = rt := same.trans (pack_unpack opened).1
  cases eq
  exact ⟨h.count,h.bytes,h.activations,h.messages,h.subscriptions⟩

private theorem settled {wire : MultiSession.State lim} {rt : Windows.Machine σ μ ε ρ lim} {o : Owner}
    {failed : Option Error} {out : Windows.Output μ ε}
    (ok : s.settle wire rt o failed = .ok (t,out)) : Within t := by
  simp only [State.settle,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i c
  cases ok
  exact commit c

open Windows.Restricted.Scoped in
private theorem grant {out : Windows.Output μ ε} (h : Within s) (ok : s.grant = .ok (t,out)) :
    Within t := by
  cases State.grant_ok ok with
  | submit _ _ runtime _ opened _ prepared passed _ =>
    intro stays m hm
    cases hm
    exact packed opened ((Session.submitted passed).2.2.2.1.trans (Session.prepared prepared).1)
      (h stays _ runtime)
  | stall _ _ runtime _ opened _ prepared passed =>
    intro stays m hm
    cases hm
    cases (Session.stalled passed).2.1
    exact packed opened (Session.prepared prepared).1 (h stays _ runtime)
  | refuse _ _ _ _ _ _ _ done => exact settled done
  | lapse _ _ _ _ _ _ _ _ done => exact settled done
  | reject _ _ _ _ _ _ _ _ _ done => exact settled done
  | reply _ _ _ _ _ _ _ _ _ _ _ _ _ _ done => exact settled done

/-- One iteration of the loop. So the bound holds between the turns inside a step too. -/
theorem iteration_within {b : Batch σ μ ε ρ lim} {r : ForInStep (Batch σ μ ε ρ lim)}
    (h : Within b.1) (ok : iteration b = .ok r) : Within r.value.1 := by
  simp only [iteration,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  all_goals
    repeat' split at ok
    all_goals first
      | contradiction
      | (cases ok; exact h)
      | (rename_i e; have k := filter h e; cases ok; exact k)
      | (rename_i e; have k := drop h e; cases ok; exact k)
      | (rename_i e; have k := finish h e; cases ok; exact k)
      | (rename_i e; have k := stage h e; cases ok; exact k)
      | (rename_i e; have k := run h e; cases ok; exact k)
      | (rename_i e; have k := clipboard h e; cases ok; exact k)
      | (rename_i e; have k := grant h e; cases ok; exact k)
      | (rename_i call _ _ c; have k := commit c; cases ok; exact k)
      | (rename_i e; have k := read h e; cases ok; exact k)
      | (rename_i e _; have k := read h e; cases ok; exact k)

/-- One step of a connection. -/
theorem step_within {i : Input μ ρ} {out : Output μ ε} (h : Within s) (ok : step s i = .ok (t,out)) :
    Within t := by
  obtain ⟨a,got,last,loop,done⟩ := step_body ok
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at loop
  have k := loop_keeps (fun b : Batch σ μ ε ρ lim => Within b.1) (fun _ => iteration)
    (fun _ _ _ inv call => iteration_within inv call) _ _ _ (admitted h got) loop
  simp only [completeBatch,pure,Except.pure] at done
  repeat' split at done
  all_goals
    cases done
    exact relink k

/-! ### After the last output -/

/-- What the loop can do after the last output: it finishes the connection. -/
private theorem ended_work (e : s.exitCode.isSome = true) :
    s.work ∈ [Work.idle,.fill,.read,.settingsWrite,.write,.shutdown,.cursorWrite] := by
  have closing : s.closing = true := by simp [State.closing,e]
  simp only [State.work,Id.run,pure,closing,Bool.not_true,Bool.false_and,e,↓reduceIte]
  have none : s.exitCode.isNone = false := by cases h : s.exitCode <;> simp_all
  simp only [none,Bool.and_false,Bool.false_eq_true,↓reduceIte]
  repeat' split
  all_goals simp

private theorem ended_enqueued {xs : List (Queued μ ρ)} (e : s.exitCode.isSome = true)
    (ok : s.enqueue xs = .ok t) : t.exitCode.isSome = true := by
  have closing : s.closing = true := by simp [State.closing,e]
  simp only [State.enqueue,closing,Bool.or_true,↓reduceIte,pure,Except.pure] at ok
  cases ok; exact e

private theorem ended_stop (lost : Bool) (e : s.exitCode.isSome = true) : (s.stop lost).exitCode.isSome = true := by
  unfold State.stop
  dsimp only
  split
  · rfl
  · exact e

private theorem ended_refreshed {old : State σ μ ε ρ lim} (e : s.exitCode.isSome = true)
    (ok : s.refresh old = .ok t) : t.exitCode.isSome = true := by
  unfold State.refresh at ok
  dsimp only at ok
  split at ok
  · cases ok; exact e
  · exact ended_enqueued e ok

private theorem ended_admitted {i : Input μ ρ} (e : s.exitCode.isSome = true) (ok : Admitted s i t) :
    t.exitCode.isSome = true := by
  unfold Admitted State.accept at ok
  cases i <;> simp only [State.offer,bind,Except.bind,pure,Except.pure] at ok <;>
    repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; exact e)
    | (cases ok; exact ended_stop _ e)
    | (refine ended_enqueued ?_ ok; exact e)
    | (refine ended_refreshed ?_ ok; exact e)

private theorem ended_need {n : Nat} (e : s.exitCode.isSome = true) (ok : s.need n = .ok t) :
    t.exitCode.isSome = true := by
  simp only [State.need,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; exact e)

private theorem ended_relink (s : State σ μ ε ρ lim) : s.relink.exitCode = s.exitCode := by
  unfold State.relink
  dsimp only
  repeat' split
  all_goals rfl

private theorem ended_heard (n : Option Vsync.Notice) (e : s.exitCode.isSome = true) :
    (s.hear n).exitCode.isSome = true := by
  cases n
  · exact e
  · exact (congrArg Option.isSome (ended_relink s)).trans e

private theorem ended_read (e : s.exitCode.isSome = true) (ok : s.read = .ok t) : t.exitCode.isSome = true := by
  simp only [State.read,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · split at ok <;> try contradiction
    split at ok <;> try contradiction
    · exact ended_need e ok
    · rename_i wire msg events rest answer _
      have kept : (State.hear {s.tail wire rest with
          driveDrops := wire.xdndOwner?.isSome,pointer := s.pointer.hear msg} answer).exitCode.isSome = true :=
        ended_heard answer e
      revert ok kept
      generalize State.hear _ answer = u
      intro ok kept
      repeat' split at ok
      all_goals first
        | contradiction
        | (cases ok; exact ended_stop _ kept)
        | exact ended_enqueued kept ok
        | (rename_i e _; cases ok; exact ended_enqueued kept e)
        | (rename_i e _ _; exact ended_enqueued (ended_enqueued kept e) ok)
        | (rename_i e _ _; exact ended_refreshed (ended_enqueued kept e) ok)
  · repeat' split at ok
    all_goals first | contradiction | exact ended_need e ok | (cases ok; exact e)

private theorem ended_finish (ok : s.finish = .ok t) : t.exitCode = s.exitCode := by
  simp only [State.finish,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; rfl)

private theorem ended_iteration {b : Batch σ μ ε ρ lim} {r : ForInStep (Batch σ μ ε ρ lim)}
    (h : b.1.exitCode.isSome = true ∧ b.2.2.1 = #[]) (ok : iteration b = .ok r) :
    r.value.1.exitCode.isSome = true ∧ r.value.2.2.1 = #[] := by
  have some := ended_work h.1
  simp only [iteration,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  all_goals rename_i work; rw [work] at some
  all_goals first
    | (simp at some; done)
    | (repeat' split at ok
       all_goals first
        | contradiction
        | (cases ok; exact h)
        | (rename_i e; have k := (congrArg Option.isSome (ended_finish e)).trans h.1; cases ok; exact ⟨k,h.2⟩)
        | (rename_i e; have k := ended_read h.1 e; cases ok; exact ⟨k,h.2⟩)
        | (rename_i e _; have k := ended_read h.1 e; cases ok; exact ⟨k,h.2⟩))

/-- Every step hands all released segments of shared memory to the host, and the connection keeps none. -/
theorem step_released {i : Input μ ρ} {out : Output μ ε} (ok : step s i = .ok (t,out)) :
    ∀ wire, t.session = some wire → wire.released = [] := by
  obtain ⟨_,_,batch,_,done⟩ := step_body ok
  have linked (s : State σ μ ε ρ lim) : s.relink.session = s.session := by
    unfold State.relink
    dsimp only
    repeat' split
    all_goals rfl
  intro wire found
  simp only [completeBatch,pure,Except.pure] at done
  split at done <;> cases done <;> rw [linked] at found
  · obtain ⟨w,_,rfl⟩ := Option.map_eq_some_iff.mp found
    rfl
  · rename_i empty
    simp only at found
    simpa [found] using empty

/-- After the last output the program gets no turn: every step only finishes the connection. -/
theorem step_ended {i : Input μ ρ} {out : Output μ ε} (e : s.running = false) (ok : step s i = .ok (t,out)) :
    t.running = false ∧ out.outputs = #[] := by
  have e : s.exitCode.isSome = true := by unfold State.running at e; cases h : s.exitCode <;> simp_all
  obtain ⟨a,got,last,loop,done⟩ := step_body ok
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at loop
  have k := loop_keeps (fun b : Batch σ μ ε ρ lim => b.1.exitCode.isSome = true ∧ b.2.2.1 = #[])
    (fun _ => iteration) (fun _ _ _ inv call => ended_iteration inv call) _ _ _ ⟨ended_admitted e got,rfl⟩ loop
  simp only [completeBatch,pure,Except.pure] at done
  repeat' split at done
  all_goals
    cases done
    refine ⟨?_,k.2⟩
    unfold State.running
    rw [ended_relink]
    have some := k.1
    revert some
    generalize last.1.exitCode = code
    cases code <;> simp

/-- The actual end of a turn with this result of the application, also when it fails. -/
def Turned (s : State σ μ ε ρ lim) (rt : Windows.Machine σ μ ε ρ lim) (out : Windows.Output μ ε)
    (result : Result (State σ μ ε ρ lim)) : Prop := s.commit rt out = result

/-- What a turn does with its result when no limit is in the way. -/
def Settled (s : State σ μ ε ρ lim) (rt : Windows.Machine σ μ ε ρ lim) (out : Windows.Output μ ε)
    (result : Result (State σ μ ε ρ lim)) : Prop := s.install rt out = result

/-- The check of the limits comes first in every turn, also after the connection is lost. It is left out for the
last output only. A turn over a limit is an error with nothing kept. Any other turn is what it would be without the
check. -/
theorem turn_checked (s : State σ μ ε ρ lim) (rt : Windows.Machine σ μ ε ρ lim) (out : Windows.Output μ ε)
    (result : Result (State σ μ ε ρ lim)) :
    Turned s rt out result ↔
      if out.exit = none then
        (∃ why, rt.allow out = .error why ∧ result = .error why) ∨ rt.allow out = .ok () ∧ Settled s rt out result
      else Settled s rt out result := by
  unfold Turned Settled
  simp only [State.commit,bind,Except.bind]
  cases last : out.exit <;> simp
  cases rt.allow out <;> simp [eq_comm]

/-- Every way to open a connection for a program. -/
inductive Opened : State σ μ ε ρ lim → Prop where
  | ordinary {p : Program σ μ ε ρ} {cfg name data mode now s out}
      (ok : start p cfg name data mode now = .ok (s,out)) : Opened s
  | inputMethod {p : Program σ μ ε ρ} {cfg address uid name data mode now timeout s out}
      (ok : startWithInputMethod p cfg address uid name data mode now timeout = .ok (s,out)) : Opened s
  | profile {profile access} {p : Program σ μ ε ρ} {cfg name data mode now s out}
      (ok : startProfile profile access p cfg name data mode now = .ok (s,out)) : Opened s
  /-- The switches that the driver sets before the first step. -/
  | switches {s : State σ μ ε ρ lim} (h : Opened s) (shared paced latched : Bool) :
      Opened (((s.share shared).pace paced).latch latched)

private theorem start_empty {p : Program σ μ ε ρ} {cfg name data mode now} {out : Output μ ε}
    (ok : start p cfg name data mode now = .ok (s,out)) : s.runtime = none := by
  simp only [start,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; rfl)

private theorem start_pointer {p : Program σ μ ε ρ} {cfg name data mode now} {out : Output μ ε}
    (ok : start p cfg name data mode now = .ok (s,out)) : s.pointer = {} := by
  simp only [start,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; rfl)

/-- It has no cursor either. -/
theorem Opened.pointer (h : Opened s) : s.pointer = {} := by
  induction h with
  | ordinary ok => exact start_pointer ok
  | inputMethod ok =>
    simp only [startWithInputMethod,bind,Except.bind,pure,Except.pure] at ok
    repeat' split at ok <;> try contradiction
    rename_i launched
    have empty := start_pointer launched
    cases ok
    exact empty
  | profile ok =>
    unfold startProfile startScoped startRestricted at ok
    simp only [bind,Except.bind,pure,Except.pure] at ok
    repeat' split at ok
    all_goals first
      | contradiction
      | (rename_i launched; have empty := start_pointer launched; cases ok; exact empty)
  | switches _ _ _ _ ih => exact ih

/-- A connection has no window machine before the display server has answered. -/
theorem Opened.empty (h : Opened s) : s.runtime = none := by
  induction h with
  | ordinary ok => exact start_empty ok
  | inputMethod ok =>
    simp only [startWithInputMethod,bind,Except.bind,pure,Except.pure] at ok
    repeat' split at ok <;> try contradiction
    rename_i launched
    have empty := start_empty launched
    cases ok
    exact empty
  | profile ok =>
    unfold startProfile startScoped startRestricted at ok
    simp only [bind,Except.bind,pure,Except.pure] at ok
    repeat' split at ok
    all_goals first
      | contradiction
      | (rename_i launched; have empty := start_empty launched; cases ok; exact empty)
  | switches _ _ _ _ ih => exact ih

/-- Every run of successful steps, from every start. -/
theorem run_within {outs : List (Windows.Output μ ε)} (opened : Opened s) (run : Turns s outs t) :
    Within t := by
  induction run with
  | refl => intro _ m hm; rw [opened.empty] at hm; contradiction
  | step _ ok ih => exact step_within ih ok

end Kept

/-! ## What a connection keeps for its windows (Plan.md §4.1 S-7, review/PLAN.md §7b) -/

namespace Neat

variable {σ μ ε ρ : Type} {lim : Limits} {s t : State σ μ ε ρ lim}

/-- The window machine of a connection keeps its bounds, also after the end. -/
def Whole (s : State σ μ ε ρ lim) : Prop := ∀ m, s.runtime = some m → m.Tidy

/-- The functions that the start of the application chose keep the bounds. -/
def TimedEntries (s : State σ μ ε ρ lim) : Prop :=
  (∀ settings m out, s.bindings.2.2.1 settings = .ok (m,out) → m.Tidy) ∧
  (∀ m : Windows.Machine σ μ ε ρ lim, m.Tidy → (s.bindings.2.2.2 m).1.Tidy) ∧
  (∀ (m : Windows.Machine σ μ ε ρ lim) i t out, m.Tidy → s.bindings.1 m i = .ok (t,out) → t.Tidy)

private theorem stopped (h : Whole s) (lost : Bool) : Whole (s.stop lost) := by
  intro m hm
  simp only [State.stop,Option.map_eq_some_iff] at hm
  obtain ⟨_,held,rfl⟩ := hm
  exact (h _ held).freed

private theorem enqueued {xs : List (Queued μ ρ)} (h : Whole s) (ok : s.enqueue xs = .ok t) : Whole t := by
  simp only [State.enqueue,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; exact h)

private theorem refreshed {old : State σ μ ε ρ lim} (h : Whole s) (ok : s.refresh old = .ok t) : Whole t := by
  unfold State.refresh at ok
  dsimp only at ok
  split at ok
  · cases ok; exact h
  · exact enqueued h ok

/-- Input from outside. -/
theorem admitted {i : Input μ ρ} (h : Whole s) (ok : Admitted s i t) : Whole t := by
  unfold Admitted State.accept at ok
  cases i <;> simp only [State.offer,bind,Except.bind,pure,Except.pure] at ok <;>
    repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; exact h)
    | (cases ok; exact stopped h _)
    | (refine enqueued ?_ ok; exact h)
    | (refine refreshed ?_ ok; exact h)

private theorem relink (h : Whole s) : Whole s.relink := by
  unfold State.relink
  dsimp only
  repeat' split
  all_goals exact h

private theorem heard (n : Option Vsync.Notice) (h : Whole s) : Whole (s.hear n) := by
  cases n
  · exact h
  · exact relink h

private theorem need {n : Nat} (h : Whole s) (ok : s.need n = .ok t) : Whole t := by
  simp only [State.need,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; exact h)

private theorem read (h : Whole s) (ok : s.read = .ok t) : Whole t := by
  simp only [State.read,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · split at ok <;> try contradiction
    split at ok <;> try contradiction
    · exact need h ok
    · rename_i wire msg events rest answer _
      have kept : Whole (State.hear {s.tail wire rest with
          driveDrops := wire.xdndOwner?.isSome,pointer := s.pointer.hear msg} answer) :=
        heard answer h
      revert ok kept
      generalize State.hear _ answer = u
      intro ok kept
      repeat' split at ok
      all_goals first
        | contradiction
        | (cases ok; exact stopped kept _)
        | exact enqueued kept ok
        | (rename_i e _; cases ok; exact enqueued kept e)
        | (rename_i e _ _; exact enqueued (enqueued kept e) ok)
        | (rename_i e _ _; exact refreshed (enqueued kept e) ok)
  · repeat' split at ok
    all_goals first | contradiction | exact need h ok | (cases ok; exact h)

private theorem stage {wire : MultiSession.State lim} (h : Whole s) (ok : s.stage wire = .ok t) : Whole t := by
  simp only [State.stage,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; exact h)

private theorem filter (h : Whole s) (ok : s.filter = .ok t) : Whole t := by
  simp only [State.filter,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; exact h)

private theorem finish (h : Whole s) (ok : s.finish = .ok t) : Whole t := by
  simp only [State.finish,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; exact h)

private theorem drop (h : Whole s) (ok : s.dropDrive = .ok t) : Whole t := by
  simp only [State.dropDrive,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i rt rtEq
  repeat' split at ok
  all_goals try first | contradiction | (cases ok; exact h)
  rename_i got
  cases ok
  intro m hm
  cases hm
  exact (h rt rtEq).dropped got

private theorem commit {rt : Windows.Machine σ μ ε ρ lim} {out : Windows.Output μ ε} (h : rt.Tidy)
    (ok : s.commit rt out = .ok t) : Whole t := by
  replace ok := (commit_split ok).2
  simp only [State.install,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · cases ok
    intro m hm
    cases hm
    exact h.freed
  split at ok
  · cases ok
    intro m hm
    cases hm
    exact h
  split at ok <;> try contradiction
  rename_i armed
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  cases ok
  intro m hm
  have same : some rt = some m := (arm_runtime armed).1.symm.trans hm
  cases same
  exact h

private theorem deliver {rt : Windows.Machine σ μ ε ρ lim} {e : Windows.Input μ ρ} {out : Windows.Output μ ε}
    (entry : TimedEntries s) (h : rt.Tidy) (ok : s.deliver rt e = .ok (t,out)) : Whole t := by
  simp only [State.deliver,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i call
  split at ok <;> try contradiction
  rename_i committed
  cases ok
  exact commit (entry.2.2 rt e _ _ h call) committed

private theorem timed (s : State σ μ ε ρ lim) {rt : Windows.Machine σ μ ε ρ lim} (h : rt.Tidy) (time : Instant) :
    (s.timed rt time).2.Tidy := by
  unfold State.timed
  dsimp only
  split
  · exact h
  · exact h.driven _

private theorem observe (s : State σ μ ε ρ lim) {rt : Windows.Machine σ μ ε ρ lim} (h : rt.Tidy)
    (e : Windows.Input μ ρ) : (s.observe rt e).2.Tidy := by
  cases e <;> first | exact h | exact timed _ h _

private theorem ordinary {rt : Windows.Machine σ μ ε ρ lim} {out : Windows.Output μ ε} (entry : TimedEntries s)
    (h : Whole s) (own : rt.Tidy) (ok : s.ordinary rt = .ok (t,out)) : Whole t := by
  simp only [State.ordinary,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok
  · cases ok; exact h
  · refine deliver ?_ (observe _ ?_ _) ok
    · unfold TimedEntries
      rw [observe_bindings]
      exact entry
    · refine Windows.Machine.Tidy.restrained ?_ _ _
      unfold Taken.start
      repeat' split
      all_goals first | exact own | exact own.interrupted _

private theorem run {out : Windows.Output μ ε} (entry : TimedEntries s) (h : Whole s) (ok : s.run = .ok (t,out)) :
    Whole t := by
  unfold State.run at ok
  split at ok <;> try contradiction
  rename_i rt runtime
  have own := h rt runtime
  by_cases busy : rt.busy
  · simp only [busy,↓reduceIte,bind,Except.bind,pure,Except.pure] at ok
    split at ok <;> try contradiction
    rename_i committed
    cases ok
    exact commit (entry.2.1 rt own) committed
  simp only [busy,Bool.false_eq_true,↓reduceIte] at ok
  by_cases tick : s.tick
  · simp only [tick,↓reduceIte] at ok
    refine deliver ?_ (timed s own _) ok
    have same : TimedEntries (s.timed rt (s.now-s.epoch)).1 := by
      unfold TimedEntries
      rw [timed_bindings]
      exact entry
    exact same
  simp only [tick,Bool.false_eq_true,↓reduceIte,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; exact h)
    | exact ordinary entry h own ok
    | (refine deliver ?_ own ok; exact entry)

private theorem finished {rt next : Windows.Machine σ μ ε ρ lim} {o : Owner} {r : Commands.Receipt μ ε}
    {result : Result (SelectionWire.Value lim)} {err : Option Error} (h : rt.Tidy)
    (ok : finishSelection rt o r result = .ok (next,err)) : next.Tidy := by
  simp only [finishSelection,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> split at ok <;> try contradiction
  · rename_i e
    cases ok
    exact h.pasted e
  · rename_i e
    cases ok
    exact h.answered e

private theorem clipboard {out : Windows.Output μ ε} (entry : TimedEntries s) (h : Whole s)
    (ok : s.clipboard = .ok (t,out)) : Whole t := by
  simp only [State.clipboard,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i rt runtime
  have own := h rt runtime
  repeat' first
    | contradiction
    | (cases ok; exact h)
    | (rename_i done _ _ c; have k := commit (entry.2.1 _ (finished own done)) c; cases ok; exact k)
    | split at ok

private theorem settled {wire : MultiSession.State lim} {rt : Windows.Machine σ μ ε ρ lim} {o : Owner}
    {failed : Option Error} {out : Windows.Output μ ε} (entry : TimedEntries s) (h : rt.Tidy)
    (ok : s.settle wire rt o failed = .ok (t,out)) : Whole t := by
  simp only [State.settle,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i c
  cases ok
  exact commit (entry.2.1 _ h) c

open Windows.Restricted.Scoped in
private theorem grant {out : Windows.Output μ ε} (entry : TimedEntries s) (h : Whole s) (ok : s.grant = .ok (t,out)) :
    Whole t := by
  cases State.grant_ok ok with
  | submit _ _ runtime _ got _ prepared passed _ =>
    have first := Session.prepare_tidy (Session.unpack_tidy got (h _ runtime)) (s.now-s.epoch)
    rw [prepared] at first
    intro m hm
    cases hm
    exact Session.pack_tidy (Session.handoff_tidy passed first)
  | stall _ _ runtime _ got _ prepared passed =>
    have first := Session.prepare_tidy (Session.unpack_tidy got (h _ runtime)) (s.now-s.epoch)
    rw [prepared] at first
    intro m hm
    cases hm
    exact Session.pack_tidy (Session.handoff_tidy passed first)
  | refuse _ _ runtime _ got _ prepared done =>
    have first := Session.prepare_tidy (Session.unpack_tidy got (h _ runtime)) (s.now-s.epoch)
    rw [prepared] at first
    exact settled entry (Session.pack_tidy first) done
  | lapse _ _ runtime _ got _ prepared passed done =>
    have first := Session.prepare_tidy (Session.unpack_tidy got (h _ runtime)) (s.now-s.epoch)
    rw [prepared] at first
    exact settled entry (Session.pack_tidy (Session.handoff_tidy passed first)) done
  | reject _ _ runtime _ got _ prepared passed _ done =>
    have first := Session.prepare_tidy (Session.unpack_tidy got (h _ runtime)) (s.now-s.epoch)
    rw [prepared] at first
    exact settled entry (Session.pack_tidy (Session.retire_tidy (Session.handoff_tidy passed first) _)) done
  | reply _ _ runtime _ got _ _ _ _ _ _ ended _ _ done =>
    exact settled entry (Session.pack_tidy (Session.complete_tidy ended (Session.unpack_tidy got (h _ runtime)))) done

/-- One iteration of the loop. -/
theorem iteration_whole {b : Batch σ μ ε ρ lim} {r : ForInStep (Batch σ μ ε ρ lim)}
    (entry : TimedEntries b.1) (h : Whole b.1) (ok : iteration b = .ok r) : Whole r.value.1 := by
  simp only [iteration,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  all_goals
    repeat' split at ok
    all_goals first
      | contradiction
      | (cases ok; exact h)
      | (rename_i e; have k := filter h e; cases ok; exact k)
      | (rename_i e; have k := drop h e; cases ok; exact k)
      | (rename_i e; have k := finish h e; cases ok; exact k)
      | (rename_i e; have k := stage h e; cases ok; exact k)
      | (rename_i e; have k := run entry h e; cases ok; exact k)
      | (rename_i e; have k := clipboard entry h e; cases ok; exact k)
      | (rename_i e; have k := grant entry h e; cases ok; exact k)
      | (rename_i call _ _ c; have k := commit (entry.1 _ _ _ call) c; cases ok; exact k)
      | (rename_i e; have k := read h e; cases ok; exact k)
      | (rename_i e _; have k := read h e; cases ok; exact k)

/-- One step of a connection. -/
theorem step_whole {i : Input μ ρ} {out : Output μ ε} (entry : TimedEntries s) (h : Whole s)
    (ok : step s i = .ok (t,out)) : Whole t := by
  obtain ⟨a,got,last,loop,done⟩ := step_body ok
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at loop
  have first : TimedEntries a := by
    unfold TimedEntries
    rw [admitted_bindings got]
    exact entry
  have k := (loop_keeps (fun b : Batch σ μ ε ρ lim => TimedEntries b.1 ∧ Whole b.1) (fun _ => iteration)
    (fun _ b r inv call => ⟨by unfold TimedEntries; rw [iteration_bindings call]; exact inv.1,
      iteration_whole inv.1 inv.2 call⟩) _ _ _ ⟨first,admitted h got⟩ loop).2
  simp only [completeBatch,pure,Except.pure] at done
  repeat' split at done
  all_goals
    cases done
    exact relink k

private theorem start_entries {p : Program σ μ ε ρ} {cfg name data mode now} {out : Output μ ε}
    (ok : start p cfg name data mode now = .ok (s,out)) : TimedEntries s := by
  simp only [start,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok
       exact ⟨fun _ _ _ call => Windows.History.launch_tidy (profile := none) call,
         fun _ h => Windows.History.proceed_tidy none p mode h,
         fun _ _ _ _ h call => Windows.History.advance_tidy (profile := none) call h⟩)

/-- Every start chooses such functions: without a profile, with one, and with a grant for each read. -/
theorem _root_.LeanGtk.X11.Multi.Kept.Opened.entries (h : Kept.Opened s) : TimedEntries s := by
  induction h with
  | ordinary ok => exact start_entries ok
  | inputMethod ok =>
    simp only [startWithInputMethod,bind,Except.bind,pure,Except.pure] at ok
    repeat' split at ok <;> try contradiction
    rename_i launched
    have k := start_entries launched
    cases ok
    exact k
  | @profile profile access p cfg name data mode now s out ok =>
    unfold startProfile at ok
    split at ok
    · simp only [startScoped,bind,Except.bind,pure,Except.pure] at ok
      split at ok <;> try contradiction
      cases ok
      exact ⟨fun _ _ _ call => Windows.Restricted.Scoped.startMachine_tidy call,
        fun m h => Windows.Restricted.Scoped.resumeMachine_tidy profile p m mode h,
        fun _ _ _ _ h call => Windows.Restricted.Scoped.stepMachine_tidy call h⟩
    · simp only [startRestricted,bind,Except.bind,pure,Except.pure] at ok
      split at ok <;> try contradiction
      cases ok
      exact ⟨fun _ _ _ call => Windows.History.launch_tidy (profile := some profile) call,
        fun _ h => Windows.History.proceed_tidy (some profile) p mode h,
        fun _ _ _ _ h call => Windows.History.advance_tidy (profile := some profile) call h⟩
  | switches _ _ _ _ ih => exact ih

/-- Every run of successful steps, from every start. -/
theorem run_whole {outs : List (Windows.Output μ ε)} (opened : Kept.Opened s) (run : Turns s outs t) :
    Whole t := by
  have both : TimedEntries t ∧ Whole t := by
    induction run with
    | refl => exact ⟨opened.entries,fun m hm => by rw [opened.empty] at hm; contradiction⟩
    | step _ ok ih =>
      exact ⟨by unfold TimedEntries; rw [step_bindings ok]; exact ih.1,step_whole ih.1 ih.2 ok⟩
  exact both.2

end Neat

/-! ## Changes of the windows that wait for the display (Plan.md §4.1 S-7, review/PLAN.md §7b) -/

/-- The next iteration carries out a waiting change. -/
def State.staging (s : State σ μ ε ρ lim) : Bool := s.work == .stage

namespace Staging

variable {σ μ ε ρ : Type} {lim : Limits} {s t : State σ μ ε ρ lim}

-- The waiting changes stay, some first ones leave, or a connection in use got new ones.
private def Shifts (s t : State σ μ ε ρ lim) : Prop :=
  (t.runtime = none → s.runtime = none) ∧
    (t.actions <:+ s.actions ∨
      (s.stopped = false ∧ t.runtime.isSome = true ∧ t.actions.length ≤ 2*lim.eventQueue))

private theorem Shifts.refl (s : State σ μ ε ρ lim) : Shifts s s := ⟨id,.inl (List.suffix_refl _)⟩

-- Only the application gets new changes accepted. All else keeps them or drops them.
private def Rests (s t : State σ μ ε ρ lim) : Prop :=
  (t.runtime = none → s.runtime = none) ∧ t.actions <:+ s.actions

private theorem Rests.moves (h : Rests s t) : Shifts s t := ⟨h.1,.inl h.2⟩

private theorem Rests.refl (s : State σ μ ε ρ lim) : Rests s s := ⟨id,List.suffix_refl _⟩

private theorem stopped (s : State σ μ ε ρ lim) (lost : Bool) : Rests s (s.stop lost) :=
  ⟨by simp [State.stop],List.nil_suffix⟩

private theorem Rests.trans {u : State σ μ ε ρ lim} (a : Rests s u) (b : Rests u t) : Rests s t :=
  ⟨a.1 ∘ b.1,b.2.trans a.2⟩

private theorem relink (s : State σ μ ε ρ lim) : Rests s s.relink := by
  unfold State.relink
  dsimp only
  repeat' split
  all_goals exact .refl _

private theorem hear (s : State σ μ ε ρ lim) (n : Option Vsync.Notice) : Rests s (s.hear n) := by
  cases n
  · exact .refl _
  · exact relink _

private theorem timed (s : State σ μ ε ρ lim) (rt : Windows.Machine σ μ ε ρ lim) (time : Instant) :
    Rests s (s.timed rt time).1 := by
  unfold State.timed
  dsimp only
  split <;> exact relink s

private theorem enqueued {xs : List (Queued μ ρ)} (ok : s.enqueue xs = .ok t) : Rests s t := by
  simp only [State.enqueue,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; exact .refl _)

private theorem refreshed {old : State σ μ ε ρ lim} (ok : s.refresh old = .ok t) : Rests s t := by
  unfold State.refresh at ok
  dsimp only at ok
  split at ok
  · cases ok; exact .refl _
  · exact enqueued ok

private theorem timed_stopped (s : State σ μ ε ρ lim) (rt : Windows.Machine σ μ ε ρ lim) (time : Instant) :
    (s.timed rt time).1.stopped = s.stopped := by
  unfold State.timed
  dsimp only
  split <;> (unfold State.relink; dsimp only; repeat' split) <;> rfl

private theorem Rests.next {u : State σ μ ε ρ lim} (k : Rests s u) (same : u.stopped = s.stopped)
    (m : Shifts u t) : Shifts s t :=
  ⟨k.1 ∘ m.1,m.2.imp (fun h => h.trans k.2) fun h => ⟨same ▸ h.1,h.2⟩⟩

-- Input from outside adds no change of a window.
private theorem accepted {i : Input μ ρ} (ok : Admitted s i t) : Rests s t := by
  unfold Admitted State.accept at ok
  cases i <;> simp only [State.offer,bind,Except.bind,pure,Except.pure] at ok <;>
    repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; exact .refl _)
    | (cases ok; exact stopped _ _)
    | (have k := enqueued ok; exact k)
    | (have k := refreshed ok; exact k)

private theorem need {n : Nat} (ok : s.need n = .ok t) : Rests s t := by
  simp only [State.need,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; exact .refl _)

private theorem read (ok : s.read = .ok t) : Rests s t := by
  simp only [State.read,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · split at ok <;> try contradiction
    split at ok <;> try contradiction
    · exact need ok
    · rename_i wire msg events rest answer _
      have kept : Rests s (State.hear {s.tail wire rest with
          driveDrops := wire.xdndOwner?.isSome,pointer := s.pointer.hear msg} answer) :=
        hear _ answer
      revert ok kept
      generalize State.hear _ answer = u
      intro ok kept
      repeat' split at ok
      all_goals first
        | contradiction
        | (cases ok; exact kept.trans (stopped _ _))
        | exact kept.trans (enqueued ok)
        | (rename_i e _; cases ok; exact kept.trans (enqueued e))
        | (rename_i e _ _; exact (kept.trans (enqueued e)).trans (enqueued ok))
        | (rename_i e _ _; exact (kept.trans (enqueued e)).trans (refreshed ok))
  · repeat' split at ok
    all_goals first | contradiction | exact need ok | (cases ok; exact .refl _)

private theorem filter (ok : s.filter = .ok t) : Rests s t := by
  simp only [State.filter,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; exact .refl _)

private theorem finish (ok : s.finish = .ok t) : Rests s t := by
  simp only [State.finish,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; exact .refl _)

private theorem drop (ok : s.dropDrive = .ok t) : Rests s t := by
  simp only [State.dropDrive,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; exact .refl _)
    | (cases ok; exact ⟨(nomatch ·),List.suffix_refl _⟩)

private theorem arm {rt : Windows.Machine σ μ ε ρ lim} (ok : s.arm rt = .ok t) : Rests s t := by
  simp only [State.arm,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok
  all_goals first | exact .refl _ | exact relink _

private theorem commit {rt : Windows.Machine σ μ ε ρ lim} {out : Windows.Output μ ε}
    (ok : s.commit rt out = .ok t) : Shifts s t := by
  replace ok := (commit_split ok).2
  simp only [State.install,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · cases ok; exact ⟨(nomatch ·),.inl List.nil_suffix⟩
  split at ok
  · cases ok; exact ⟨(nomatch ·),.inl (List.suffix_refl _)⟩
  rename_i lives
  split at ok <;> try contradiction
  rename_i armed
  have k := arm armed
  split at ok <;> try contradiction
  rename_i first
  split at ok <;> try contradiction
  rename_i second
  cases ok
  refine ⟨fun h => (nomatch k.1 h),.inr ⟨by simpa using lives,
    Option.isSome_iff_ne_none.mpr fun h => (nomatch k.1 h),?_⟩⟩
  have a := (Limits.check_eq_ok_iff ..).mp first
  have b := (framesFit_ok second).1
  simp only [Limits.get] at a
  simp only [List.length_append,List.length_map,Array.length_toList]
  omega

private theorem deliver {rt : Windows.Machine σ μ ε ρ lim} {e : Windows.Input μ ρ}
    {out : Windows.Output μ ε} (ok : s.deliver rt e = .ok (t,out)) : Shifts s t := by
  simp only [State.deliver,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i committed
  cases ok
  exact commit committed

private theorem ordinary {rt : Windows.Machine σ μ ε ρ lim} {out : Windows.Output μ ε}
    (ok : s.ordinary rt = .ok (t,out)) : Shifts s t := by
  simp only [State.ordinary,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i x _
  split at ok
  · cases ok; exact .refl _
  have k : Rests s (State.observe {s with inputs := x.rest} (s.started x rt) x.input).1 := by
    cases x.input <;> first | exact .refl _ | exact timed _ _ _
  refine k.next ?_ (deliver ok)
  cases x.input <;> first | rfl | exact timed_stopped _ _ _

private theorem run {out : Windows.Output μ ε} (ok : s.run = .ok (t,out)) : Shifts s t := by
  unfold State.run at ok
  split at ok <;> try contradiction
  rename_i rt runtime
  by_cases busy : rt.busy
  · simp only [busy,↓reduceIte,bind,Except.bind,pure,Except.pure] at ok
    split at ok <;> try contradiction
    rename_i committed
    cases ok
    exact commit committed
  simp only [busy,Bool.false_eq_true,↓reduceIte] at ok
  by_cases tick : s.tick
  · simp only [tick,↓reduceIte] at ok
    refine Rests.next (u := {(s.timed rt (s.now-s.epoch)).1 with tick := false}) ?_
      (timed_stopped s rt (s.now-s.epoch)) (deliver ok)
    exact timed s rt (s.now-s.epoch)
  simp only [tick,Bool.false_eq_true,↓reduceIte,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; exact .refl _)
    | (have k := ordinary ok; exact k)
    | (have k := deliver ok; exact k)

private theorem clipboard {out : Windows.Output μ ε} (ok : s.clipboard = .ok (t,out)) : Shifts s t := by
  simp only [State.clipboard,bind,Except.bind,pure,Except.pure] at ok
  repeat' first
    | contradiction
    | (cases ok; exact .refl _)
    | (rename_i done _ _ c; have k := commit c; cases ok; exact k)
    | split at ok

private theorem settled {wire : MultiSession.State lim} {rt : Windows.Machine σ μ ε ρ lim} {o : Owner}
    {failed : Option Error} {out : Windows.Output μ ε}
    (ok : s.settle wire rt o failed = .ok (t,out)) : Shifts s t := by
  simp only [State.settle,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i c
  cases ok
  have m := commit c
  exact m

private theorem grant {out : Windows.Output μ ε} (ok : s.grant = .ok (t,out)) : Shifts s t := by
  cases State.grant_ok ok with
  | submit | stall => exact ⟨(nomatch ·),.inl (List.suffix_refl _)⟩
  | refuse _ _ _ _ _ _ _ done => exact settled done
  | lapse _ _ _ _ _ _ _ _ done => exact settled done
  | reject _ _ _ _ _ _ _ _ _ done => exact settled done
  | reply _ _ _ _ _ _ _ _ _ _ _ _ _ _ done => exact settled done

-- The first change is carried out, or half of it.
private theorem stage {wire : MultiSession.State lim} (ok : s.stage wire = .ok t) :
    t.runtime = s.runtime ∧ t.staged <:+ s.staged ∧ t.due < s.due := by
  simp only [State.stage,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  case h_2 => contradiction
  rename_i a rest actions
  split at ok
  all_goals
    repeat' split at ok
    all_goals first
      | contradiction
      | (cases ok
         refine ⟨rfl,?_,?_⟩
         · simp only [State.staged,actions,List.map_cons,Action.change]
           first | exact List.suffix_refl _ | exact List.suffix_cons _ _
         · simp only [State.due,actions,List.map_cons,List.sum_cons,Action.due]
           omega)

private theorem branch_eq (w : Work) (p : Prop) [Decidable p] (a b : Work) :
    ((if p then a else b) = w) ↔ (p ∧ a = w) ∨ (¬p ∧ b = w) := by
  by_cases h : p <;> simp [h]

-- The application has a turn only when nothing of its last one waits.
private theorem idle_work {m : Windows.Machine σ μ ε ρ lim} (live : s.stopped = false)
    (runtime : s.runtime = some m)
    (kind : s.work = .runtime ∨ s.work = .ahead ∨ s.work = .clipboard ∨ s.work = .grant) :
    s.actions = [] := by
  cases actions : s.actions with
  | nil => rfl
  | cons a rest =>
    exfalso
    cases session : s.session <;> cases a <;> rcases kind with kind | kind | kind | kind <;>
      simp [State.work,live,runtime,actions,session,Id.run,pure,branch_eq .runtime,
        branch_eq .ahead,branch_eq .clipboard,branch_eq .grant] at kind

private theorem launching (kind : s.work = .launch) : s.runtime = none := by
  cases runtime : s.runtime with
  | none => rfl
  | some m =>
    exfalso
    cases session : s.session <;> cases actions : s.actions
    case' some.cons a rest => cases a
    all_goals simp [State.work,runtime,actions,session,Id.run,pure,branch_eq .launch] at kind

/-- The next changes of the windows are taken only after the last ones were all carried out, and then
at most twice the event limit. Otherwise some first changes leave the queue and the rest waits in the
same order. -/
theorem iteration_staged {b : Batch σ μ ε ρ lim} {r : ForInStep (Batch σ μ ε ρ lim)}
    (ok : iteration b = .ok r) :
    (r.value.1.runtime = none → b.1.runtime = none) ∧
    (r.value.1.staged <:+ b.1.staged ∨
      ((b.1.runtime = none ∨ b.1.staged = []) ∧ r.value.1.runtime.isSome = true ∧
        r.value.1.staged.length ≤ 2*lim.eventQueue)) := by
  have keep {t : State σ μ ε ρ lim} (k : Rests b.1 t) : (t.runtime = none → b.1.runtime = none) ∧
      (t.staged <:+ b.1.staged ∨
        ((b.1.runtime = none ∨ b.1.staged = []) ∧ t.runtime.isSome = true ∧ t.staged.length ≤ 2*lim.eventQueue)) :=
    ⟨k.1,.inl (k.2.map _)⟩
  have turn {t : State σ μ ε ρ lim} (m : Shifts b.1 t)
      (kind : b.1.work = .runtime ∨ b.1.work = .ahead ∨ b.1.work = .clipboard ∨ b.1.work = .grant ∨
        b.1.runtime = none) :
      (t.runtime = none → b.1.runtime = none) ∧ (t.staged <:+ b.1.staged ∨
        ((b.1.runtime = none ∨ b.1.staged = []) ∧ t.runtime.isSome = true ∧ t.staged.length ≤ 2*lim.eventQueue)) := by
    refine ⟨m.1,m.2.imp (fun h => h.map _) fun h => ⟨?_,h.2.1,by simpa [State.staged] using h.2.2⟩⟩
    cases live : b.1.runtime with
    | none => exact .inl rfl
    | some rt =>
      refine .inr ?_
      have k : b.1.actions = [] := idle_work h.1 live (by simpa [live] using kind)
      simp [State.staged,k]
  simp only [iteration,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  all_goals
    rename_i kind
    repeat' split at ok
    all_goals first
      | contradiction
      | (cases ok; exact keep (.refl _))
      | (rename_i e; have k := filter e; cases ok; exact keep k)
      | (rename_i e; have k := drop e; cases ok; exact keep k)
      | (rename_i e; have k := finish e; cases ok; exact keep k)
      | (rename_i e; have k := stage e; cases ok; exact ⟨fun h => k.1.symm.trans h,.inl k.2.1⟩)
      | (rename_i e; have k := run e; cases ok; exact turn k (by simp [kind]))
      | (rename_i e; have k := clipboard e; cases ok; exact turn k (by simp [kind]))
      | (rename_i e; have k := grant e; cases ok; exact turn k (by simp [kind]))
      | (rename_i call _ _ c; have k := commit c; cases ok; exact turn k (by simp [launching kind]))
      | (rename_i e; have k := read e; cases ok; exact keep k)
      | (rename_i e _; have k := read e; cases ok; exact keep k)

/-- Every iteration that carries out a change brings the end nearer. -/
theorem iteration_due {b : Batch σ μ ε ρ lim} {r : ForInStep (Batch σ μ ε ρ lim)}
    (now : b.1.staging = true) (ok : iteration b = .ok r) : r.value.1.due < b.1.due := by
  have kind : b.1.work = .stage := eq_of_beq now
  simp only [iteration,kind,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  rename_i e
  cases ok
  exact (stage e).2.2

/-- A change needs at most two iterations. -/
theorem due_le (s : State σ μ ε ρ lim) : s.due ≤ 2*s.staged.length := by
  unfold State.due State.staged
  rw [List.length_map]
  induction s.actions with
  | nil => exact Nat.zero_le _
  | cons a rest ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons]
    have : a.due ≤ 2 := by cases a <;> simp [Action.due]
    omega

/-- At most twice the event limit, and none before the application has started. -/
def Limited (s : State σ μ ε ρ lim) : Prop :=
  s.staged.length ≤ 2*lim.eventQueue ∧ (s.runtime = none → s.staged = [])

theorem iteration_within {b : Batch σ μ ε ρ lim} {r : ForInStep (Batch σ μ ε ρ lim)}
    (h : Limited b.1) (ok : iteration b = .ok r) : Limited r.value.1 := by
  have k := iteration_staged ok
  refine ⟨?_,fun none => ?_⟩
  · rcases k.2 with sub | ⟨_,_,few⟩
    · exact Nat.le_trans sub.length_le h.1
    · exact few
  · have old := k.1 none
    rcases k.2 with sub | ⟨_,some,_⟩
    · rw [h.2 old] at sub
      exact List.suffix_nil.mp sub
    · rw [none] at some; contradiction

private theorem Rests.within (k : Rests s t) (h : Limited s) : Limited t := by
  have sub : t.staged <:+ s.staged := k.2.map _
  refine ⟨Nat.le_trans sub.length_le h.1,fun none => ?_⟩
  rw [h.2 (k.1 none)] at sub
  exact List.suffix_nil.mp sub

/-- One step of a connection. -/
theorem step_within {i : Input μ ρ} {out : Output μ ε} (h : Limited s) (ok : step s i = .ok (t,out)) :
    Limited t := by
  obtain ⟨a,got,last,loop,done⟩ := step_body ok
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at loop
  have k := loop_keeps (fun b : Batch σ μ ε ρ lim => Limited b.1) (fun _ => iteration)
    (fun _ _ _ inv call => iteration_within inv call) _ _ _ ((accepted got).within h) loop
  simp only [completeBatch,pure,Except.pure] at done
  repeat' split at done
  all_goals
    cases done
    exact (relink _).within k

private theorem start_blank {p : Program σ μ ε ρ} {cfg name data mode now} {out : Output μ ε}
    (ok : start p cfg name data mode now = .ok (s,out)) : s.staged = [] ∧ s.session = none := by
  simp only [start,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; exact ⟨rfl,rfl⟩)

/-- Before the display server has answered there is no session and nothing to carry out. -/
theorem blank (h : Kept.Opened s) : s.staged = [] ∧ s.session = none := by
  induction h with
  | ordinary ok => exact start_blank ok
  | inputMethod ok =>
    simp only [startWithInputMethod,bind,Except.bind,pure,Except.pure] at ok
    repeat' split at ok <;> try contradiction
    rename_i launched
    have empty := start_blank launched
    cases ok
    exact empty
  | profile ok =>
    unfold startProfile startScoped startRestricted at ok
    simp only [bind,Except.bind,pure,Except.pure] at ok
    repeat' split at ok
    all_goals first
      | contradiction
      | (rename_i launched; have empty := start_blank launched; cases ok; exact empty)
  | switches _ _ _ _ ih => exact ih

/-- Every run of successful steps, from every start. -/
theorem run_within {outs : List (Windows.Output μ ε)} (opened : Kept.Opened s) (run : Turns s outs t) :
    Limited t := by
  induction run with
  | refl => rw [Limited,(blank opened).1]; exact ⟨Nat.zero_le _,fun _ => rfl⟩
  | step _ ok ih => exact step_within ih ok

end Staging

/-! ## Bytes that wait: unread input and pixels (Plan.md §4.1 S-7, review/PLAN.md §7b) -/

namespace Waits

variable {σ μ ε ρ : Type} {lim : Limits} {s t : State σ μ ε ρ lim} {k : Nat}

-- The invariant. At most `k` bytes are unread. No frame has more pixels than the largest surface.
private structure Held (k : Nat) (s : State σ μ ε ρ lim) : Prop where
  unread : s.reader.bytes.size ≤ lim.displayReply ∧ s.reader.remaining ≤ k
  each : ∀ a ∈ s.actions, a.pixels ≤ 4*(lim.side*lim.side)
  all : (s.actions.map Action.pixels).sum ≤ lim.eventQueue*(4*(lim.side*lim.side))
  copying : s.copyingPixels ≤ 2*(4*(lim.side*lim.side))
  ended : s.stopped = true → s.transfer = none

private theorem stopped (s : State σ μ ε ρ lim) (lost : Bool) : Held k (s.stop lost) :=
  ⟨⟨Nat.zero_le _,Nat.zero_le _⟩,fun _ no => (nomatch no),Nat.zero_le _,Nat.zero_le _,fun _ => rfl⟩

private theorem enqueued {xs : List (Queued μ ρ)} (h : Held k s) (ok : s.enqueue xs = .ok t) : Held k t := by
  simp only [State.enqueue,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; exact ⟨h.unread,h.each,h.all,h.copying,h.ended⟩)

private theorem refreshed {old : State σ μ ε ρ lim} (h : Held k s) (ok : s.refresh old = .ok t) : Held k t := by
  unfold State.refresh at ok
  dsimp only at ok
  split at ok
  · cases ok; exact h
  · exact enqueued h ok

private theorem appended {r u : Reader} {bytes : ByteArray} (ok : Client.append lim r bytes = .ok u) :
    u.bytes.size ≤ lim.displayReply ∧ u.remaining = r.remaining + bytes.size := by
  unfold Client.append at ok
  split at ok
  · contradiction
  rename_i fits
  cases ok
  have part : (r.bytes.extract r.pos r.stop).size = r.remaining := by
    rw [ByteArray.size_extract,Nat.min_eq_left r.stop_le_size]; rfl
  have whole : (r.bytes.extract r.pos r.stop ++ bytes).size = r.remaining + bytes.size := by
    rw [ByteArray.size_append,part]
  exact ⟨by simp only [Reader.ofBytes,whole]; omega,by simp only [Reader.ofBytes]; exact whole⟩

private theorem accepted {i : Input μ ρ} (h : Held k s) (ok : Admitted s i t) : Held (k + i.arrived) t := by
  unfold Admitted State.accept at ok
  cases i <;> simp only [State.offer,bind,Except.bind,pure,Except.pure] at ok <;>
    repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; exact h)
    | (cases ok; exact ⟨⟨h.unread.1,Nat.le_trans h.unread.2 (Nat.le_add_right ..)⟩,h.each,h.all,h.copying,h.ended⟩)
    | (cases ok; exact ⟨h.unread,h.each,h.all,h.copying,h.ended⟩)
    | (cases ok; exact ⟨h.unread,h.each,h.all,Nat.zero_le _,fun _ => rfl⟩)
    | (cases ok; exact stopped _ _)
    | (rename_i added; cases ok; exact ⟨⟨(appended added).1,by
        rw [(appended added).2]; exact Nat.add_le_add_right h.unread.2 _⟩,h.each,h.all,h.copying,h.ended⟩)
    | (refine enqueued ?_ ok; exact ⟨h.unread,h.each,h.all,h.copying,h.ended⟩)
    | (refine refreshed ?_ ok; exact ⟨h.unread,h.each,h.all,h.copying,h.ended⟩)

private theorem relink (h : Held k s) : Held k s.relink := by
  unfold State.relink
  dsimp only
  repeat' split
  all_goals exact ⟨h.unread,h.each,h.all,h.copying,h.ended⟩

private theorem heard (n : Option Vsync.Notice) (h : Held k s) : Held k (s.hear n) := by
  cases n
  · exact h
  · have m := relink h
    exact ⟨m.unread,m.each,m.all,m.copying,m.ended⟩

private theorem need {n : Nat} (h : Held k s) (ok : s.need n = .ok t) : Held k t := by
  simp only [State.need,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; exact ⟨h.unread,h.each,h.all,h.copying,h.ended⟩)

-- Reading a packet leaves the rest of the same array.
private theorem received {wire u : MultiSession.State lim} {r rest : Reader} {msg events answer}
    (ok : s.receivePointed wire r = .ok (.ready u msg events rest,answer)) :
    rest.bytes = r.bytes ∧ rest.remaining ≤ r.remaining := by
  have plain {u msg events rest answer} (ok : s.receive wire r = .ok (.ready u msg events rest,answer)) :
      rest.bytes = r.bytes ∧ rest.remaining ≤ r.remaining := by
    unfold State.receive at ok
    split at ok
    · exact (MultiSession.State.receivePaced_shrinks ok).imp_right Nat.le_of_lt
    · cases got : wire.receiveBatches r with
      | error e => rw [got] at ok; contradiction
      | ok p =>
        rw [got] at ok
        cases ok
        exact (MultiSession.State.receiveBatches_shrinks got).imp_right Nat.le_of_lt
  simp only [State.receivePointed,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i got
  split at ok
  · split at ok <;> cases ok <;> exact plain got
  · cases ok; exact plain got

private theorem tail (h : Held k s) (wire : MultiSession.State lim) {rest : Reader}
    (same : rest.bytes = s.reader.bytes ∧ rest.remaining ≤ s.reader.remaining) : Held k (s.tail wire rest) := by
  refine ⟨?_,h.each,h.all,h.copying,h.ended⟩
  simp only [State.tail]
  split
  · exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  · exact ⟨by rw [same.1]; exact h.unread.1,Nat.le_trans same.2 h.unread.2⟩

private theorem read (h : Held k s) (ok : s.read = .ok t) : Held k t := by
  simp only [State.read,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · split at ok <;> try contradiction
    split at ok <;> try contradiction
    · exact need h ok
    · rename_i wire msg events rest answer _
      have base := tail h wire (received ‹s.receivePointed _ _ = .ok (.ready wire msg events rest,answer)›)
      have kept : Held k (State.hear {s.tail wire rest with
          driveDrops := wire.xdndOwner?.isSome,pointer := s.pointer.hear msg} answer) :=
        heard answer ⟨base.unread,base.each,base.all,base.copying,base.ended⟩
      revert ok kept
      generalize State.hear _ answer = u
      intro ok kept
      repeat' split at ok
      all_goals first
        | contradiction
        | (cases ok; exact stopped _ _)
        | exact enqueued kept ok
        | (rename_i e _; cases ok; exact enqueued kept e)
        | (rename_i e _ _; exact enqueued (enqueued kept e) ok)
        | (rename_i e _ _; exact refreshed (enqueued kept e) ok)
  · split at ok <;> try contradiction
    rename_i got
    split at ok
    · exact need h ok
    · cases ok
      exact tail h _ (MultiSession.connect_shrinks got)

private theorem stage {wire : MultiSession.State lim} (h : Held k s) (live : s.stopped = false) (ok : s.stage
wire = .ok t) : Held k t := by
  simp only [State.stage,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  case h_2 => contradiction
  rename_i a rest actions
  have each := h.each
  have all := h.all
  simp only [actions,List.forall_mem_cons,List.map_cons,List.sum_cons] at each all
  have less := Nat.le_trans (Nat.le_add_left ..) all
  split at ok
  case h_4 =>
    split at ok <;> try contradiction
    rename_i v done
    obtain ⟨_,transfer⟩ := v
    cases ok
    refine ⟨h.unread,each.2,less,?_,fun stop => nomatch live.symm.trans stop⟩
    cases transfer with
    | none => exact Nat.zero_le _
    | some f =>
      have same := (MultiSession.State.prepare_frame _ _ _ _ _ done).2.1
      have plan := MultiSession.State.prepare_pixels done
      have own := each.1
      simp only [Action.pixels] at own
      simp only [State.copyingPixels,Option.map_some,Option.getD_some,same]
      omega
  all_goals
    repeat' split at ok
    all_goals first
      | contradiction
      | (cases ok; exact ⟨h.unread,each.2,less,h.copying,h.ended⟩)
      | (cases ok; exact ⟨h.unread,List.forall_mem_cons.mpr each,all,h.copying,h.ended⟩)

private theorem filter (h : Held k s) (ok : s.filter = .ok t) : Held k t := by
  simp only [State.filter,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; exact ⟨h.unread,h.each,h.all,h.copying,h.ended⟩)

private theorem finish (h : Held k s) (ok : s.finish = .ok t) : Held k t := by
  simp only [State.finish,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; exact ⟨h.unread,h.each,h.all,h.copying,h.ended⟩)

private theorem drop (h : Held k s) (ok : s.dropDrive = .ok t) : Held k t := by
  simp only [State.dropDrive,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; exact ⟨h.unread,h.each,h.all,h.copying,h.ended⟩)

private theorem arm {rt : Windows.Machine σ μ ε ρ lim} (h : Held k s) (ok : s.arm rt = .ok t) : Held k t := by
  simp only [State.arm,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  all_goals cases ok
  all_goals first
    | exact h
    | exact ⟨h.unread,h.each,h.all,h.copying,h.ended⟩
    | exact relink h
    | (have m := relink h; exact ⟨m.unread,m.each,m.all,m.copying,m.ended⟩)

private theorem commit {rt : Windows.Machine σ μ ε ρ lim} {out : Windows.Output μ ε} (h : Held k s)
    (ok : s.commit rt out = .ok t) : Held k t := by
  replace ok := (commit_split ok).2
  simp only [State.install,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · cases ok; exact ⟨h.unread,fun _ no => (nomatch no),Nat.zero_le _,h.copying,h.ended⟩
  split at ok
  · cases ok; exact ⟨h.unread,h.each,h.all,h.copying,h.ended⟩
  split at ok <;> try contradiction
  rename_i armed
  have m := arm (by exact ⟨h.unread,h.each,h.all,h.copying,h.ended⟩) armed
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i fits
  cases ok
  have fits := framesFit_ok fits
  refine ⟨m.unread,?_,?_,m.copying,m.ended⟩
  · intro a mem
    simp only [List.mem_append,List.mem_map] at mem
    rcases mem with (⟨_,_,rfl⟩ | ⟨_,_,rfl⟩) | ⟨f,hf,rfl⟩
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact fits.2 f hf
  · have none (l : List Owner) (g : Owner → Action) (zero : ∀ o, (g o).pixels = 0) :
        ((l.map g).map Action.pixels).sum = 0 := by
      induction l with
      | nil => rfl
      | cons _ _ ih => simp only [List.map_cons,List.sum_cons,zero,ih]
    have some : ∀ l : List Windows.Frame, (∀ f ∈ l, framePixels f.present ≤ 4*(lim.side*lim.side)) →
        ((l.map Action.metadata).map Action.pixels).sum ≤ l.length*(4*(lim.side*lim.side)) := by
      intro l
      induction l with
      | nil => exact fun _ => Nat.zero_le _
      | cons f l ih =>
        intro small
        have here := small f (.head _)
        have rest := ih fun g mem => small g (.tail _ mem)
        simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Action.pixels] at rest ⊢
        omega
    simp only [List.map_append,List.sum_append]
    rw [none _ _ fun _ => rfl,none _ _ fun _ => rfl,Nat.zero_add]
    exact Nat.le_trans (some _ fits.2) (Nat.mul_le_mul_right _ (by simpa using fits.1))

private theorem deliver {rt : Windows.Machine σ μ ε ρ lim} {e : Windows.Input μ ρ} {out : Windows.Output μ ε}
    (h : Held k s) (ok : s.deliver rt e = .ok (t,out)) : Held k t := by
  simp only [State.deliver,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i committed
  cases ok
  exact commit h committed

private theorem timed (h : Held k s) (rt : Windows.Machine σ μ ε ρ lim) (time : Instant) :
    Held k (s.timed rt time).1 := by
  unfold State.timed
  have m := relink h
  dsimp only
  split <;> exact ⟨m.unread,m.each,m.all,m.copying,m.ended⟩

private theorem ordinary {rt : Windows.Machine σ μ ε ρ lim} {out : Windows.Output μ ε} (h : Held k s)
    (ok : s.ordinary rt = .ok (t,out)) : Held k t := by
  simp only [State.ordinary,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i x _
  split at ok
  · cases ok; exact ⟨h.unread,h.each,h.all,h.copying,h.ended⟩
  refine deliver ?_ ok
  have base : Held k {s with inputs := x.rest} := ⟨h.unread,h.each,h.all,h.copying,h.ended⟩
  cases x.input <;> first
    | exact timed base _ _
    | exact ⟨base.unread,base.each,base.all,base.copying,base.ended⟩

private theorem run {out : Windows.Output μ ε} (h : Held k s) (ok : s.run = .ok (t,out)) : Held k t := by
  unfold State.run at ok
  split at ok <;> try contradiction
  rename_i rt runtime
  by_cases busy : rt.busy
  · simp only [busy,↓reduceIte,bind,Except.bind,pure,Except.pure] at ok
    split at ok <;> try contradiction
    rename_i committed
    cases ok
    exact commit h committed
  simp only [busy,Bool.false_eq_true,↓reduceIte] at ok
  by_cases tick : s.tick
  · simp only [tick,↓reduceIte] at ok
    have m := timed h rt (s.now-s.epoch)
    refine deliver ?_ ok
    exact ⟨m.unread,m.each,m.all,m.copying,m.ended⟩
  simp only [tick,Bool.false_eq_true,↓reduceIte,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; exact ⟨h.unread,h.each,h.all,h.copying,h.ended⟩)
    | (refine ordinary ?_ ok; exact ⟨h.unread,h.each,h.all,h.copying,h.ended⟩)
    | (refine deliver ?_ ok; exact ⟨h.unread,h.each,h.all,h.copying,h.ended⟩)

private theorem clipboard {out : Windows.Output μ ε} (h : Held k s) (ok : s.clipboard = .ok (t,out)) : Held k t := by
  simp only [State.clipboard,bind,Except.bind,pure,Except.pure] at ok
  repeat' first
    | contradiction
    | (cases ok; exact ⟨h.unread,h.each,h.all,h.copying,h.ended⟩)
    | (rename_i done _ _ c; cases ok; refine commit ?_ c; exact ⟨h.unread,h.each,h.all,h.copying,h.ended⟩)
    | split at ok

private theorem settled {wire : MultiSession.State lim} {rt : Windows.Machine σ μ ε ρ lim} {o : Owner}
    {failed : Option Error} {out : Windows.Output μ ε} (h : Held k s)
    (ok : s.settle wire rt o failed = .ok (t,out)) : Held k t := by
  simp only [State.settle,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i c
  cases ok
  refine commit ?_ c
  exact ⟨h.unread,h.each,h.all,h.copying,h.ended⟩

private theorem grant {out : Windows.Output μ ε} (h : Held k s) (ok : s.grant = .ok (t,out)) : Held k t := by
  cases State.grant_ok ok with
  | submit | stall => exact ⟨h.unread,h.each,h.all,h.copying,h.ended⟩
  | refuse _ _ _ _ _ _ _ done => exact settled h done
  | lapse _ _ _ _ _ _ _ _ done => exact settled h done
  | reject _ _ _ _ _ _ _ _ _ done => exact settled h done
  | reply _ _ _ _ _ _ _ _ _ _ _ _ _ _ done => exact settled h done

private theorem iteration_held {b : Batch σ μ ε ρ lim} {r : ForInStep (Batch σ μ ε ρ lim)}
    (h : Held k b.1) (ok : iteration b = .ok r) : Held k r.value.1 := by
  have live : b.1.work = .stage → b.1.stopped = false := by
    intro kind
    cases live : b.1.stopped with
    | false => rfl
    | true =>
      simp only [State.work,live,↓reduceIte,Id.run,pure] at kind
      split at kind <;> contradiction
  simp only [iteration,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  all_goals
    rename_i kind
    repeat' split at ok
    all_goals first
      | contradiction
      | (cases ok; exact ⟨h.unread,h.each,h.all,h.copying,h.ended⟩)
      | (rename_i e; have m := filter h e; cases ok; exact ⟨m.unread,m.each,m.all,m.copying,m.ended⟩)
      | (rename_i e; have m := drop h e; cases ok; exact ⟨m.unread,m.each,m.all,m.copying,m.ended⟩)
      | (rename_i e; have m := finish h e; cases ok; exact ⟨m.unread,m.each,m.all,m.copying,m.ended⟩)
      | (rename_i e; have m := stage h (live kind) e; cases ok; exact ⟨m.unread,m.each,m.all,m.copying,m.ended⟩)
      | (rename_i e; have m := run h e; cases ok; exact ⟨m.unread,m.each,m.all,m.copying,m.ended⟩)
      | (rename_i e; have m := clipboard h e; cases ok; exact ⟨m.unread,m.each,m.all,m.copying,m.ended⟩)
      | (rename_i e; have m := grant h e; cases ok; exact ⟨m.unread,m.each,m.all,m.copying,m.ended⟩)
      | (rename_i c; have m := commit (by exact ⟨h.unread,h.each,h.all,h.copying,h.ended⟩) c; cases ok
         exact ⟨m.unread,m.each,m.all,m.copying,m.ended⟩)
      | (rename_i e; have m := read h e; cases ok; exact ⟨m.unread,m.each,m.all,m.copying,m.ended⟩)
      | (rename_i e _; have m := read h e; cases ok; exact ⟨m.unread,m.each,m.all,m.copying,m.ended⟩)

private theorem step_held {i : Input μ ρ} {out : Output μ ε} (h : Held k s) (ok : step s i = .ok (t,out)) :
    Held (k + i.arrived) t := by
  obtain ⟨a,got,last,loop,done⟩ := step_body ok
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at loop
  have m := loop_keeps (fun b : Batch σ μ ε ρ lim => Held (k + i.arrived) b.1) (fun _ => iteration)
    (fun _ _ _ inv call => iteration_held inv call) _ _ _ (accepted h got) loop
  simp only [completeBatch,pure,Except.pure] at done
  repeat' split at done
  all_goals
    cases done
    refine relink ?_
    exact ⟨m.unread,m.each,m.all,m.copying,m.ended⟩

private theorem start_held {p : Program σ μ ε ρ} {cfg name data mode now} {out : Output μ ε}
    (ok : start p cfg name data mode now = .ok (s,out)) : Held k s := by
  simp only [start,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; exact ⟨⟨Nat.zero_le _,Nat.zero_le _⟩,fun _ no => (nomatch no),Nat.zero_le _,Nat.zero_le _,fun _ => rfl⟩)

private theorem opened_held (h : Kept.Opened s) : Held k s := by
  induction h with
  | ordinary ok => exact start_held ok
  | inputMethod ok =>
    simp only [startWithInputMethod,bind,Except.bind,pure,Except.pure] at ok
    repeat' split at ok <;> try contradiction
    rename_i launched
    have m := start_held (k := k) launched
    cases ok
    exact ⟨m.unread,m.each,m.all,m.copying,m.ended⟩
  | profile ok =>
    unfold startProfile startScoped startRestricted at ok
    simp only [bind,Except.bind,pure,Except.pure] at ok
    repeat' split at ok
    all_goals first
      | contradiction
      | (rename_i launched; have m := start_held (k := k) launched; cases ok; exact ⟨m.unread,m.each,m.all,m.copying,m.ended⟩)
  | switches _ _ _ _ ih => exact ⟨ih.unread,ih.each,ih.all,ih.copying,ih.ended⟩

private theorem run_all {outs : List (Windows.Output μ ε)} (opened : Kept.Opened s) (run : Turns s outs t) :
    Held lim.displayReply t := by
  induction run with
  | refl => exact opened_held opened
  | step _ ok ih =>
    have m := step_held ih ok
    exact ⟨⟨m.unread.1,Nat.le_trans (Nat.sub_le ..) (Nat.le_trans (Reader.stop_le_size _) m.unread.1)⟩,
      m.each,m.all,m.copying,m.ended⟩

/-- After every run of successful steps, from every start: the input that is held fits `displayReply`, at most
`eventQueue` frames wait with the pixels of at most one surface each, and the frame that is copied into shared
memory now is counted twice. -/
theorem run_held {outs : List (Windows.Output μ ε)} (opened : Kept.Opened s) (run : Turns s outs t) :
    t.retained ≤ lim.displayReply ∧ t.stagedPixels ≤ lim.eventQueue*(4*(lim.side*lim.side)) ∧
      t.copyingPixels ≤ 2*(4*(lim.side*lim.side)) ∧ (t.halted = true → t.copyingPixels = 0) := by
  have m := run_all opened run
  refine ⟨m.unread.1,m.all,m.copying,fun stop => ?_⟩
  rw [State.copyingPixels,m.ended stop]
  rfl

/-- A turn leaves no more unread than there was with the bytes that it got, after every run from every start. -/
theorem step_unread {outs : List (Windows.Output μ ε)} {u : State σ μ ε ρ lim} {i : Input μ ρ} {out : Output μ ε}
    (opened : Kept.Opened s) (run : Turns s outs t) (ok : step t i = .ok (u,out)) :
    u.buffered ≤ t.buffered + i.arrived := by
  have m := run_all opened run
  exact (step_held (k := t.buffered) ⟨⟨m.unread.1,Nat.le_refl _⟩,m.each,m.all,m.copying,m.ended⟩ ok).unread.2

end Waits

/-! ## The session after the connection was lost

It is kept for the last turns of the application, but nothing is added to it any more. -/

namespace Afterwards

variable {σ μ ε ρ : Type} {lim : Limits} {s t : State σ μ ε ρ lim}

-- After the end the application does not touch the session, and before it does not end the connection.
private def Steady (s t : State σ μ ε ρ lim) : Prop :=
  (s.stopped = true → t.session = s.session) ∧ t.stopped = s.stopped

private theorem relink (s : State σ μ ε ρ lim) : Steady s s.relink := by
  unfold State.relink
  dsimp only
  repeat' split
  all_goals exact ⟨fun _ => rfl,rfl⟩

private theorem timed (s : State σ μ ε ρ lim) (rt : Windows.Machine σ μ ε ρ lim) (time : Instant) :
    Steady s (s.timed rt time).1 := by
  unfold State.timed
  dsimp only
  split <;> exact relink s

private theorem commit {rt : Windows.Machine σ μ ε ρ lim} {out : Windows.Output μ ε}
    (ok : s.commit rt out = .ok t) : Steady s t := by
  replace ok := (commit_split ok).2
  simp only [State.install,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · cases ok; exact ⟨fun _ => rfl,rfl⟩
  split at ok
  · cases ok; exact ⟨fun _ => rfl,rfl⟩
  rename_i lives
  split at ok <;> try contradiction
  rename_i armed
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  cases ok
  refine ⟨fun stop => absurd stop lives,?_⟩
  simp only [State.arm,bind,Except.bind,pure,Except.pure] at armed
  repeat' split at armed <;> try contradiction
  all_goals cases armed
  all_goals first | rfl | exact (relink _).2

private theorem deliver {rt : Windows.Machine σ μ ε ρ lim} {e : Windows.Input μ ρ}
    {out : Windows.Output μ ε} (ok : s.deliver rt e = .ok (t,out)) : Steady s t := by
  simp only [State.deliver,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i committed
  cases ok
  exact commit committed

private theorem Steady.trans {u : State σ μ ε ρ lim} (a : Steady s u) (b : Steady u t) : Steady s t :=
  ⟨fun stop => (b.1 (a.2.trans stop)).trans (a.1 stop),b.2.trans a.2⟩

private theorem ordinary {rt : Windows.Machine σ μ ε ρ lim} {out : Windows.Output μ ε}
    (ok : s.ordinary rt = .ok (t,out)) : Steady s t := by
  simp only [State.ordinary,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i x _
  split at ok
  · cases ok; exact ⟨fun _ => rfl,rfl⟩
  refine Steady.trans ?_ (deliver ok)
  have base : Steady s {s with inputs := x.rest} := ⟨fun _ => rfl,rfl⟩
  cases x.input <;> first | exact base.trans (timed _ _ _) | exact ⟨fun _ => rfl,rfl⟩

private theorem run {out : Windows.Output μ ε} (ok : s.run = .ok (t,out)) : Steady s t := by
  unfold State.run at ok
  split at ok <;> try contradiction
  rename_i rt runtime
  by_cases busy : rt.busy
  · simp only [busy,↓reduceIte,bind,Except.bind,pure,Except.pure] at ok
    split at ok <;> try contradiction
    rename_i committed
    cases ok
    exact commit committed
  simp only [busy,Bool.false_eq_true,↓reduceIte] at ok
  by_cases tick : s.tick
  · simp only [tick,↓reduceIte] at ok
    have k := deliver ok
    exact (timed s rt (s.now-s.epoch)).trans k
  simp only [tick,Bool.false_eq_true,↓reduceIte,pure,Except.pure] at ok
  cases live : s.stopped with
  | true =>
    simp only [live,Bool.not_true,Bool.and_false,Bool.false_eq_true,↓reduceIte] at ok
    refine ⟨fun _ => ?_,?_⟩
    all_goals
      repeat' split at ok
      all_goals first
        | contradiction
        | (cases ok; first | rfl | exact live.symm)
        | (have k := (ordinary ok).1 live; exact k)
        | (have k := (deliver ok).1 rfl; exact k)
        | (have k := (ordinary ok).2; exact k)
        | (have k := (deliver ok).2; exact k.trans live.symm)
  | false =>
    refine ⟨fun stop => (nomatch live.symm.trans stop),?_⟩
    repeat' split at ok
    all_goals first
      | contradiction
      | (cases ok; rfl)
      | (have k := (ordinary ok).2; exact k)
      | (have k := (deliver ok).2; exact k)

private theorem settled {wire : MultiSession.State lim} {rt : Windows.Machine σ μ ε ρ lim} {o : Owner}
    {failed : Option Error} {out : Windows.Output μ ε}
    (ok : s.settle wire rt o failed = .ok (t,out)) : t.stopped = s.stopped := by
  simp only [State.settle,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i c
  cases ok
  exact (commit c).2

private theorem grant {out : Windows.Output μ ε} (ok : s.grant = .ok (t,out)) : t.stopped = s.stopped := by
  cases State.grant_ok ok with
  | submit | stall => rfl
  | refuse _ _ _ _ _ _ _ done => exact settled done
  | lapse _ _ _ _ _ _ _ _ done => exact settled done
  | reject _ _ _ _ _ _ _ _ _ done => exact settled done
  | reply _ _ _ _ _ _ _ _ _ _ _ _ _ _ done => exact settled done

private theorem clipboard {out : Windows.Output μ ε} (ok : s.clipboard = .ok (t,out)) :
    t.stopped = s.stopped := by
  simp only [State.clipboard,bind,Except.bind,pure,Except.pure] at ok
  repeat' first
    | contradiction
    | (cases ok; rfl)
    | (rename_i done _ _ c; have k := (commit c).2; cases ok; exact k)
    | split at ok

private theorem stage {wire : MultiSession.State lim} (ok : s.stage wire = .ok t) : t.stopped = s.stopped := by
  simp only [State.stage,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; rfl)

private theorem filter (ok : s.filter = .ok t) : t.stopped = s.stopped := by
  simp only [State.filter,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; rfl)

private theorem finish (ok : s.finish = .ok t) : t.stopped = s.stopped := by
  simp only [State.finish,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; rfl)

private theorem drop (ok : s.dropDrive = .ok t) : t.stopped = s.stopped := by
  simp only [State.dropDrive,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; rfl)

/-- An iteration that ends without a connection either began without one, and then the session is as before, or
it read the packet that ended the connection. -/
theorem iteration_ended {b : Batch σ μ ε ρ lim} {r : ForInStep (Batch σ μ ε ρ lim)}
    (ok : iteration b = .ok r) (stop : r.value.1.halted = true) :
    (b.1.halted = true ∧ r.value.1.session = b.1.session) ∨
      (b.1.halted = false ∧ Admission.Read b.1 r.value.1 true) := by
  change r.value.1.stopped = true at stop
  have dead : b.1.stopped = true → b.1.work = .idle ∨ b.1.work = .runtime := by
    intro stop
    simp only [State.work,stop,↓reduceIte,Id.run,pure]
    split <;> simp
  have reading {t : State σ μ ε ρ lim} (live : b.1.stopped = false) (e : b.1.read = .ok t)
      (stop : t.stopped = true) : Admission.Read b.1 t true := by
    obtain ⟨stopped,path⟩ := Admission.read e
    cases stopped with
    | true => exact path
    | false =>
      have same : t.halted = b.1.halted := by
        cases path.link with
        | more wait => exact wait.halted
        | connected _ _ kept | events _ _ _ kept => exact kept.halted
      exact nomatch (same.trans live).symm.trans stop
  cases live : b.1.stopped with
  | true =>
    refine .inl ⟨live,?_⟩
    rcases dead live with kind | kind <;>
      simp only [iteration,kind,bind,Except.bind,pure,Except.pure] at ok <;>
      repeat' split at ok
    all_goals first
      | contradiction
      | (cases ok; rfl)
      | (rename_i e; have k := (run e).1 live; cases ok; exact k)
  | false =>
    refine .inr ⟨live,?_⟩
    have no {t : State σ μ ε ρ lim} (k : t.stopped = b.1.stopped) (stop : t.stopped = true) : False :=
      nomatch (k.trans live).symm.trans stop
    simp only [iteration,bind,Except.bind,pure,Except.pure] at ok
    split at ok
    all_goals
      repeat' split at ok
      all_goals first
        | contradiction
        | (cases ok; exact (no rfl stop).elim)
        | (rename_i e; have k := filter e; cases ok; exact (no k stop).elim)
        | (rename_i e; have k := drop e; cases ok; exact (no k stop).elim)
        | (rename_i e; have k := finish e; cases ok; exact (no k stop).elim)
        | (rename_i e; have k := stage e; cases ok; exact (no k stop).elim)
        | (rename_i e; have k := (run e).2; cases ok; exact (no k stop).elim)
        | (rename_i e; have k := clipboard e; cases ok; exact (no k stop).elim)
        | (rename_i e; have k := grant e; cases ok; exact (no k stop).elim)
        | (rename_i c; have k := (commit c).2; cases ok; exact (no k stop).elim)
        | (rename_i e; cases ok; exact reading live e stop)
        | (rename_i e _; cases ok; exact reading live e stop)

/-- Input after the connection was lost, or the end itself, changes only the selections, the drags and the
client of the session, which was there before. -/
theorem admitted_ended {i : Input μ ρ} {outs : List (Windows.Output μ ε)} {first : State σ μ ε ρ lim}
    (opened : Kept.Opened first) (earlier : Turns first outs s) (ok : Admitted s i t) (stop : t.halted = true) :
    ∀ v, t.session = some v → ∃ w client selections drops, s.session = some w ∧
      v = {w with client,selections,drops} := by
  intro v found
  have none := (Waits.run_all opened earlier).ended
  have queue {u : State σ μ ε ρ lim} {xs} (ok : u.enqueue xs = .ok t) : t.session = u.session := by
    simp only [State.enqueue,bind,Except.bind,pure,Except.pure] at ok
    repeat' split at ok
    all_goals first | contradiction | (cases ok; rfl)
  have fresh {u old : State σ μ ε ρ lim} (ok : u.refresh old = .ok t) : t.session = u.session := by
    unfold State.refresh at ok
    dsimp only at ok
    split at ok
    · cases ok; rfl
    · exact queue ok
  have mapped {f : MultiSession.State lim → MultiSession.State lim} (same : t.session = s.session.map f)
      (g : ∀ w, ∃ client selections drops, f w = {w with client,selections,drops}) :
      ∃ w client selections drops, s.session = some w ∧ v = {w with client,selections,drops} := by
    obtain ⟨w,here,rfl⟩ := Option.map_eq_some_iff.mp (same.symm.trans found)
    obtain ⟨c,a,d,e⟩ := g w
    exact ⟨w,c,a,d,here,e⟩
  have kept (same : t.session = s.session) :
      ∃ w client selections drops, s.session = some w ∧ v = {w with client,selections,drops} :=
    ⟨v,_,_,_,same.symm.trans found,rfl⟩
  change t.stopped = true at stop
  unfold Admitted State.accept at ok
  cases i <;> simp only [State.offer,bind,Except.bind,pure,Except.pure] at ok <;>
    repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; exact kept rfl)
    | (have k := queue ok; exact kept k)
    | (have k := fresh ok; exact kept k)
    | (cases ok; exact mapped rfl fun _ => ⟨_,_,_,rfl⟩)
    | (have k := queue ok; exact mapped k fun _ => ⟨_,_,_,rfl⟩)
    | (cases ok; exact nomatch (none stop).symm.trans ‹s.transfer = some _›)

end Afterwards

/-! ## The output of one step

Every packet is checked against `displayReply` with what the step has collected before it is added. The
packets that hand over shared memory go alone. They need ten words, less than any setup reply. -/

namespace Sending

variable {σ μ ε ρ : Type} {lim : Limits} {s t : State σ μ ε ρ lim}

/-- What one step may collect after `n` iterations. -/
structure Gathered (n : Nat) (b : Batch σ μ ε ρ lim) : Prop where
  bytes : b.2.1.size ≤ max lim.displayReply 40
  outputs : b.2.2.1.size ≤ n
  uploaded : b.2.2.2.1.size ≤ n
  attach : b.2.2.2.2.1.length ≤ Shm.segments ∧
    (b.2.2.2.2.1.map (·.size)).sum ≤ 4*lim.side*lim.side

theorem Gathered.succ {n : Nat} {b : Batch σ μ ε ρ lim} (h : Gathered n b) : Gathered (n+1) b :=
  ⟨h.bytes,Nat.le_succ_of_le h.outputs,Nat.le_succ_of_le h.uploaded,h.attach⟩

theorem iteration_within {n : Nat} {b : Batch σ μ ε ρ lim} {r : ForInStep (Batch σ μ ε ρ lim)}
    (h : Gathered n b) (ok : iteration b = .ok r) : Gathered (n+1) r.value := by
  have old := h.succ
  have output (x : Windows.Output μ ε) : (b.2.2.1.push x).size ≤ n+1 := by
    rw [Array.size_push]; exact Nat.succ_le_succ h.outputs
  have owner (x : Owner) : (b.2.2.2.1.push x).size ≤ n+1 := by
    rw [Array.size_push]; exact Nat.succ_le_succ h.uploaded
  have add {p : ByteArray} (fits : ¬ b.2.1.size + p.size > lim.displayReply) :
      (b.2.1 ++ p).size ≤ max lim.displayReply 40 := by
    rw [ByteArray.size_append]; omega
  simp only [iteration,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  all_goals
    repeat' split at ok
    all_goals first
      | contradiction
      | (cases ok; exact ⟨old.bytes,old.outputs,old.uploaded,old.attach⟩)
      | (cases ok; exact ⟨old.bytes,output _,old.uploaded,old.attach⟩)
      | (cases ok; exact ⟨add (by assumption),old.outputs,old.uploaded,old.attach⟩)
      | (cases ok; exact ⟨add (by assumption),old.outputs,owner _,old.attach⟩)
      | (cases ok
         have k := MultiSession.Keeping.settings_size (by assumption)
         exact ⟨Nat.le_trans k (Nat.le_max_left ..),old.outputs,old.uploaded,old.attach⟩)
      | (cases ok
         exact ⟨Nat.le_trans (MultiSession.Keeping.attach_size _ _).1 (Nat.le_max_right ..),old.outputs,
           old.uploaded,(MultiSession.Keeping.attach_size _ _).2,MultiSession.Keeping.attach_memory _ _⟩)

private theorem loop_within (xs : List Nat) {n : Nat} {b c : Batch σ μ ε ρ lim} (h : Gathered n b)
    (ok : forIn xs b (fun _ => iteration) = .ok c) : Gathered (n+xs.length) c := by
  induction xs generalizing n b with
  | nil => cases ok; exact h
  | cons x xs ih =>
    simp only [List.forIn_cons,bind,Except.bind,pure,Except.pure] at ok
    split at ok <;> try contradiction
    rename_i r e
    have k := iteration_within h e
    cases r with
    | done b =>
      cases ok
      exact ⟨k.bytes,Nat.le_trans k.outputs (by simp),Nat.le_trans k.uploaded (by simp),k.attach⟩
    | yield b =>
      have := ih k ok
      rwa [Nat.add_assoc,Nat.add_comm 1] at this

/-- The whole output of one successful step, from any state. -/
theorem step_output {i : Input μ ρ} {out : Output μ ε} (ok : step s i = .ok (t,out)) :
    out.display.size ≤ max lim.displayReply 40 ∧ out.outputs.size ≤ lim.eventQueue ∧
    out.uploadedOwners.size ≤ lim.eventQueue ∧ out.attach.length ≤ Shm.segments ∧
    (out.attach.map (·.size)).sum ≤ 4*lim.side*lim.side := by
  obtain ⟨a,got,last,loop,done⟩ := step_body ok
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at loop
  have k := loop_within _ (n := 0) ⟨Nat.zero_le _,Nat.le_refl _,Nat.le_refl _,Nat.zero_le _,Nat.zero_le _⟩ loop
  have few : min lim.eventQueue a.cfg.quantum ≤ lim.eventQueue := Nat.min_le_left ..
  have o := k.outputs
  have u := k.uploaded
  simp only [List.length_range',Std.Legacy.Range.size,Nat.zero_add,Nat.sub_zero,Nat.add_sub_cancel,
    Nat.div_one] at o u
  replace o := Nat.le_trans o few
  replace u := Nat.le_trans u few
  simp only [completeBatch,pure,Except.pure] at done
  repeat' split at done
  all_goals
    cases done
    exact ⟨k.bytes,o,u,k.attach⟩

-- The branches that ask the application.
private theorem turn_work (live : s.stopped = false)
    (kind : s.work = .runtime ∨ s.work = .ahead ∨ s.work = .clipboard ∨ s.work = .launch) :
    ∃ wire, s.session = some wire ∧ wire.pending = 0 := by
  cases session : s.session with
  | none =>
    exfalso
    rcases kind with kind | kind | kind | kind <;>
      simp [State.work,live,session,Id.run,pure,Staging.branch_eq .runtime,
        Staging.branch_eq .ahead,Staging.branch_eq .clipboard,Staging.branch_eq .launch] at kind
  | some wire =>
    refine ⟨wire,rfl,?_⟩
    by_cases zero : wire.pending = 0
    · exact zero
    exfalso
    rcases kind with kind | kind | kind | kind <;>
      simp [State.work,live,session,zero,Id.run,pure,Staging.branch_eq .runtime,
        Staging.branch_eq .ahead,Staging.branch_eq .clipboard,Staging.branch_eq .launch] at kind

/-- While the connection lives, only a scoped transfer and the end of the run can give an output of the
application although a request still waits to be sent. -/
theorem iteration_waits {b : Batch σ μ ε ρ lim} {r : ForInStep (Batch σ μ ε ρ lim)}
    (live : b.1.stopped = false) (ordinary : ¬ b.1.granting) (ok : iteration b = .ok r) :
    r.value.2.2.1 = b.2.2.1 ∨ ∃ wire, b.1.session = some wire ∧ wire.pending = 0 := by
  simp only [iteration,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  all_goals
    rename_i kind
    repeat' split at ok
    all_goals first
      | contradiction
      | (cases ok; exact .inl rfl)
      | exact .inr (turn_work live (by simp [kind]))
      | exact absurd kind ordinary

private theorem setup_size {name data b : ByteArray} (ok : Wire.Setup.request lim name data = .ok b) :
    b.size ≤ lim.displayReply := by
  have put (w : Bytes.Writer) (x : ByteArray) :
      (Wire.putPadded w x).size = w.size + Wire.Setup.paddedSize x.size := by
    unfold Wire.putPadded Wire.Setup.paddedSize
    rw [(Bytes.Writer.zeros_spec ..).1,(Bytes.Writer.append_spec ..).1,Nat.add_assoc]
  unfold Wire.Setup.request at ok
  dsimp only at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i fits
  cases ok
  change (Wire.putPadded _ _).size ≤ _
  simp only [put,Bytes.Writer.size_u8,Bytes.Writer.size_u16le]
  have none (n : Nat) : (Bytes.Writer.empty n).size = 0 := rfl
  rw [none]
  omega

/-- The first output is the setup request, which is checked before it is made. -/
theorem start_output {p : Program σ μ ε ρ} {cfg name data mode now} {out : Output μ ε}
    (ok : start p cfg name data mode now = .ok (s,out)) : out.display.size ≤ lim.displayReply := by
  simp only [start,Startup.begin,bind,Except.bind,pure,Except.pure,throw,throwThe,
    MonadExceptOf.throw] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; exact setup_size (by assumption))

/-- The same with an input method. -/
theorem start_input_output {p : Program σ μ ε ρ} {cfg address uid name data mode now timeout}
    {out : Output μ ε}
    (ok : startWithInputMethod p cfg address uid name data mode now timeout = .ok (s,out)) :
    out.display.size ≤ lim.displayReply := by
  simp only [startWithInputMethod,bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok <;> try contradiction
  rename_i launched
  have k := start_output launched
  cases ok
  exact k

/-- The same under a restricted or scoped profile. -/
theorem start_profile_output {profile access} {p : Program σ μ ε ρ} {cfg name data mode now}
    {out : Output μ ε} (ok : startProfile profile access p cfg name data mode now = .ok (s,out)) :
    out.display.size ≤ lim.displayReply := by
  unfold startProfile startScoped startRestricted at ok
  simp only [bind,Except.bind,pure,Except.pure] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (rename_i launched; have k := start_output launched; cases ok; exact k)

end Sending

end LeanGtk.X11.Multi
