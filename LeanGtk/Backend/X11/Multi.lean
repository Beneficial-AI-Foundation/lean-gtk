import LeanGtk.App.Windows
import LeanGtk.Backend.X11.Backend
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
paste callback. The native driver ignores these nonfatal receipts. Explicit
selection work shares the ordinary connection's sequence fences and budget.

With `State.pace` the clock of `App/Fast/Vsync` decides when animations draw. It hears every
clock reading, every completion for the one window that is asked, and every publication, and it
sets `Windows.Machine.drive`. The driver sees only other values of `wakeAt`.

Advertise file drops lazily for handler-bearing mapped windows. The wire
receiver serializes one drag on this connection and checks the latest
presentation both on publication and on delivery. The application gets
only validated paths, without activation or filesystem access. External
sources are untrusted. Only copy of local text/uri-list is supported.

With `share` the backend draws through MIT-SHM segments once the server allows it. The host
then handles `attach`, `fills` and `released` of each output, and answers a nonempty `fills`
with `.filled`. No request that reads those bytes exists before that answer.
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

/-- A bounded transport turn and its ordered application transcript.
Only the outer wake and exit govern the driver. Frame pixels go exclusively
to display bytes. The upload list counts final packets, including on retry. -/
structure Output (μ ε : Type) where
  display : ByteArray := {}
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

/-- The next bytes to send from `offset`: the end of the piece, and the segment whose
descriptor goes with its first byte. A piece never runs over the start of another handover. -/
def Output.piece (o : Output μ ε) (offset : Nat) : Nat × Option Shm.Block :=
  let stop := (o.attach.find? (·.offset > offset)).elim o.display.size (·.offset)
  (stop,o.attach.find? (·.offset == offset))

/-- Number of nonempty frames whose final packet is in this batch. -/
def Output.uploaded (o : Output μ ε) : Nat := o.uploadedOwners.size

private inductive Action where
  | remove (o : Owner)
  | create (o : Owner)
  | metadata (frame : Windows.Frame)
  | upload (o : Owner) (ops : Array PresentOp)

-- Keep key and printable companion together until the filter decision.
-- All other inputs retain their place in the ordinary runtime stream.
private inductive Queued (μ ρ : Type) where
  | ordinary (e : Windows.Input μ ρ)
  | key (batch : MultiSession.Batch)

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

/-- Grant shared memory, before the first step. The host must be able to make segments. -/
def State.share (s : State σ μ ε ρ lim) (shared : Bool) : State σ μ ε ρ lim := {s with shared}

/-- Let the display pace the frames, before the first step. Until the server has agreed, and
whenever its answers fail, the timer does. -/
def State.pace (s : State σ μ ε ρ lim) (vsync : Bool) : State σ μ ε ρ lim :=
  let cfg : Vsync.Config := {interval := s.cfg.host.interval,cap := s.cfg.host.frameCap}
  {s with vsync := if vsync then some {cfg} else none}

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

/-- Bytes retained by the stream parser, excluded from the driver's read budget. -/
def State.buffered (s : State σ μ ε ρ lim) : Nat := s.reader.remaining

/-- True for application-wide shutdown, never for an individual window close. -/
def State.closing (s : State σ μ ε ρ lim) : Bool :=
  s.stopped || s.exitCode.isSome || s.runtime.any (·.state.stopping)

private def State.stop (s : State σ μ ε ρ lim) (lost : Bool) : State σ μ ε ρ lim :=
  {s with
    inputs := if s.ime.isSome then [] else s.inputs,ime := none,tick := false
    stopped := true,lost := s.lost || lost,inspect := false,reader := Reader.ofBytes .empty "X11"
    actions := [],remaining := 0,submitted := false,transfer := none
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
  match ← s.receive wire s.reader with
  | (.need n,_) => s.need n
  | (.ready t msg events rest,answer) =>
    let next := {s.tail t rest with driveDrops := t.xdndOwner?.isSome}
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

private def State.commit (s : State σ μ ε ρ lim) (rt : Windows.Machine σ μ ε ρ lim)
    (out : Windows.Output μ ε) : Result (State σ μ ε ρ lim) := do
  let ime := if rt.state.stopping || out.exit.isSome then none
    else s.ime.map (·.sync rt.state)
  let next := {s with runtime := some rt,exitCode := out.exit,ime}
  if out.exit.isSome then
    return {next with inputs := [],actions := [],submitted := false,runtime := some {rt with clipboard := none}}
  if s.stopped then return next
  let next ← next.arm rt
  lim.check .eventQueue (out.removed.length + out.added.length)
  lim.check .eventQueue out.frames.size
  let actions := out.removed.map Action.remove ++ out.added.map Action.create ++
    out.frames.toList.map Action.metadata
  return {next with actions}

-- All typed actions are submitted behind older packets. Opening must wait
-- for the retirement reply, even if the previous DestroyWindow was written.
private def State.stage (s : State σ μ ε ρ lim) (wire : MultiSession.State lim) :
    Result (State σ μ ε ρ lim) := do
  let action :: rest := s.actions | throw (.protocol "X11" "missing window action")
  let next := {s with actions := rest}
  match action with
  | .remove o => return {next with session := some (← wire.closeWindow o)}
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
    let registered := root.any fun t =>
      (HitTarget.frontToBack t).any (fun hit => hit.handlers.onFileDrop.isSome)
    let wire ← if wire.drops.enabled slot.window == registered then pure wire
      else wire.setXdnd f.owner registered
    let repairDrops := s.repairDrops || wire.xdndOwner? == some f.owner
    let actions := if f.present.isEmpty then rest else .upload f.owner f.present :: rest
    return {next with session := some wire,actions,repairDrops}
  | .upload o ops =>
    let (wire,transfer) ← wire.prepare o ops
    return {next with session := some wire,remaining := wire.pending,transfer}

private inductive Work where
  | filter | inputPump | waitInput
  | fill | attach | pace | settingsWrite | write | selectionWrite | dropWrite | dropDrive | clipboard | read | launch | runtime | stage | shutdown | idle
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
  if s.exitCode.isSome then return .shutdown
  if wire.settingsWritable then return .settingsWrite
  if wire.attachable?.isSome then return .attach
  if s.vsync.isSome && wire.pacable?.isSome then return .pace
  let some rt := s.runtime | return .launch
  if let job :: _ := s.actions then
    if let .create _ := job then
      if !wire.canOpen then return receiveNext
    return .stage
  -- Repair before a deferred Status is sent. A complete file message
  -- enters the same ordered retry queue used for ordinary owner input.
  if !s.repairDrops && wire.xdndWritable then return .dropWrite
  if rt.busy then return .runtime
  if s.repairDrops || s.driveDrops then return .dropDrive
  if rt.clipboard.isSome then
    if s.submitted then
      if wire.selections.completion.isSome then return .clipboard
    else if wire.selections.available then return .clipboard
  if s.tick || s.ime.any (·.delivering) then return .runtime
  if s.queuedKeyWait then return .waitInput
  if s.inputs matches .key _ :: _ then return .filter
  if !s.inputs.isEmpty || wire.scaleChange?.isSome then return .runtime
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
  let some targets := rt.fileTargets owner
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
    ({s with ime := s.ime.map (fun ime => InputMethod.State.observe ime o raw)},rt)
  | .clock time => s.timed rt time
  | _ => (s,rt)

-- Take the next ordinary input. Without one, the connection was lost.
private def State.take (s : State σ μ ε ρ lim) (rt : Windows.Machine σ μ ε ρ lim) :
    Result (List (Queued μ ρ) × Windows.Input μ ρ) :=
  match s.inputs with
  | .ordinary e :: tail => .ok (tail,e)
  | .key _ :: _ => .error (.protocol "X11" "unfiltered key")
  | [] => match rt.state.roster.owners.head? with
    | none => .error (.protocol "X11" "missing disconnect owner")
    | some o => .ok ([],Windows.Input.native o (.window .disconnected))

private def State.ordinary (s : State σ μ ε ρ lim) (rt : Windows.Machine σ μ ε ρ lim) :
    Result (State σ μ ε ρ lim × Windows.Output μ ε) := do
  let (rest,e) ← s.take rt
  let next := {s with inputs := rest}
  if (addressed e).any (fun o => !rt.state.roster.live o) then return (next,{})
  let (next,rt) := next.observe rt e
  next.deliver rt e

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

-- Recheck the submitting generation and its activation ledger at handoff,
-- including any time spent waiting for a previous conversion's cleanup.
private def beginSelection (wire : MultiSession.State lim) (rt : Windows.Machine σ μ ε ρ lim)
    (owner : Owner) (receipt : Commands.Receipt μ ε) (tag now : Nat) :
    Result (MultiSession.State lim) := do
  let some w := rt.state.windows[owner]?.filter (fun _ => rt.state.roster.live owner)
    | throw (.notFound "retired clipboard window")
  let ledger := w.host.route.activation.tick lim now
  match ← Clipboard.request lim ledger receipt.request with
  | some (.copy p) => wire.submitSelection owner tag .clipboard (.claim p)
  | some (.paste _) => wire.submitSelection owner tag .clipboard (.read .utf8)
  | none => throw (.invalidArgument "unexpected clipboard request")

private def delivery (request : Commands.Request μ ε) (result : Result (SelectionWire.Value lim)) :
    Result (Option μ) := do
  match request,← result with
  | .privileged _ (.clipboardWrite _),.owned => return none
  | .clipboardRead k,.text payload => return some (k payload.text)
  | _,_ => throw (.protocol "X11" "mismatched clipboard result")

private def State.clipboard (s : State σ μ ε ρ lim) :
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
      match beginSelection wire rt o r s.clipboardTag (s.now-s.epoch) with
      | .ok w => return ({s with session := some w,submitted := true},{})
      | .error e => pure (wire,.error e)
  let delivered := if rt.state.roster.live o then delivery r.request result
    else .error (.notFound "retired clipboard owner")
  let rt ← rt.completeClipboard o (delivered.toOption.join)
  let (rt,out) := s.resume rt
  let out := match delivered with
    | .ok _ => out
    | .error e => {out with records := #[(o,⟨r.command,.denied e⟩)] ++ out.records}
  let next := {s with session := some wire,submitted := false,clipboardTag := s.clipboardTag + 1}
  return (← next.commit rt out,out)

-- Preserve the logical transcript, never handing pixel buffers or an early
-- runtime exit back to the host for a second interpretation.
private def external (out : Windows.Output μ ε) : Windows.Output μ ε :=
  {out with frames := out.frames.map fun f => {f with present := #[]}
            plan := ⟨false,none⟩,exit := none}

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

/-- Current immutable buffer and first unsent byte for the dedicated peer. -/
def State.inputWrite? (s : State σ μ ε ρ lim) : Option (ByteArray × Nat) := do
  guard (!s.critical && !s.closing && !s.work.runnable)
  (← s.ime).write?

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

-- The transitions of one turn, after its input was accepted.
private def State.turn (accepted : State σ μ ε ρ lim) :
    Result (State σ μ ε ρ lim × Output μ ε) := do
  let mut s := accepted
  let mut bytes := ByteArray.empty
  let mut outputs := #[]
  let mut uploaded := #[]
  let mut attach := []
  let mut fills := #[]
  for _ in [:min lim.eventQueue accepted.cfg.quantum] do
    match s.work with
    | .idle | .waitInput => break
    | .filter => s ← s.filter
    | .inputPump => s := {s with ime := s.ime.map (·.step s.now .pump)}
    | .read =>
      s ← s.read
      -- Recheck the transport deadline after each packet under a grab.
      if s.critical then break
    | .settingsWrite =>
      -- Flush older bytes and receipts before starting an exclusive batch.
      if !bytes.isEmpty || !outputs.isEmpty then break
      let some wire := s.session | throw (.protocol "X11" "missing settings session")
      let some (w,payload) ← wire.pollSettings | throw (.protocol "X11" "inconsistent settings readiness")
      bytes := payload
      s := {s with session := some w}
      break
    | .fill =>
      fills := (s.transfer.map (·.uploads.toArray.map (·.fill))).getD #[]
      break
    | .attach =>
      -- The host sends this batch in pieces, so nothing else goes with it.
      if !bytes.isEmpty || !outputs.isEmpty then break
      let some wire := s.session | throw (.protocol "X11" "missing presentation session")
      let some owner := wire.attachable? | throw (.protocol "X11" "inconsistent attach readiness")
      let a := wire.attach owner
      bytes := a.bytes
      attach := a.blocks
      s := {s with session := some a.state}
      if !bytes.isEmpty then break
    | .pace =>
      let some wire := s.session | throw (.protocol "X11" "missing pacing session")
      s := {s with session := some (← wire.startPacing)}
    | .dropDrive => s ← s.dropDrive
    | .dropWrite =>
      let some wire := s.session | throw (.protocol "X11" "missing XDND session")
      let some w ← wire.pollXdnd | throw (.protocol "X11" "inconsistent XDND readiness")
      lim.check .displayReply w.sent.bytes.size
      if bytes.size + w.sent.bytes.size > lim.displayReply then break
      bytes := bytes ++ w.sent.bytes
      s := {s with session := some w.state}
    | .selectionWrite =>
      let some wire := s.session | throw (.protocol "X11" "missing selection session")
      let some w ← wire.pollSelection | throw (.protocol "X11" "inconsistent selection readiness")
      lim.check .displayReply w.sent.bytes.size
      if bytes.size + w.sent.bytes.size > lim.displayReply then break
      bytes := bytes ++ w.sent.bytes
      s := {s with session := some w.state}
    | .clipboard =>
      let (next,out) ← s.clipboard
      s := next
      outputs := outputs.push (external out)
    | .write =>
      let some wire := s.session | throw (.protocol "X11" "missing write session")
      let some w ← wire.poll | throw (.protocol "X11" "inconsistent write readiness")
      lim.check .displayReply w.bytes.size
      if bytes.size + w.bytes.size > lim.displayReply then break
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
    | .shutdown =>
      let some wire := s.session | throw (.protocol "X11" "missing closing session")
      s := {s with session := some (← wire.close)}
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
  let released := (s.session.map (·.released)).getD []
  if !released.isEmpty then
    s := {s with session := s.session.map fun wire => {wire with released := []}}
  s := s.relink
  return (s,{s.output bytes outputs uploaded with attach,fills,released})

/-- One bounded turn. Consume at most the configured quantum of protocol,
publication or message-budget transitions. A packet that will not fit is
left wholly uncommitted for the next turn. -/
def step (state : State σ μ ε ρ lim) (input : Input μ ρ) :
    Result (State σ μ ε ρ lim × Output μ ε) := do
  if state.critical && (input matches .disconnected) then
    throw (.protocol "X11" "disconnected during settings grab")
  match input with
  | .pump | .disconnected | .filled _ => pure ()
  | _ =>
    if state.work.runnable then throw (.invalidArgument "pump X11 continuations first")
  if state.inputWaiting && (input matches .display _) then
    throw (.invalidArgument "resolve the pending input method key first")
  (← state.accept input).turn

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
  simp only [State.commit,bind,Except.bind,pure,Except.pure] at ok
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
          driveDrops := wire.xdndOwner?.isSome} answer) :=
        hear_keeps {s.tail wire rest with driveDrops := wire.xdndOwner?.isSome} answer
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
  · exact (observe_keeps {s with inputs := x.1} rt x.2).trans (deliver_keeps ok)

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
  simp only [State.turn,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i v e
  simp only [Std.Legacy.Range.forIn_eq_forIn_range'] at e
  have k := loop_keeps (fun b : State σ μ ε ρ lim × _ => Keeps s b.1) _ (by
    intro x b r h ok
    split at ok
    all_goals
      repeat' split at ok
      all_goals first
        | contradiction
        | (cases ok; exact h)
        | (rename_i e; have k := h.trans (Keeps.same (filter_same e)); cases ok; exact k)
        | (rename_i e; have k := h.trans (Keeps.same (dropDrive_same e)); cases ok; exact k)
        | (rename_i e; have k := h.trans (Keeps.same (stage_same e)); cases ok; exact k)
        | (rename_i e; have k := h.trans (run_keeps e); cases ok; exact k)
        | (rename_i e; have k := h.trans (clipboard_keeps e); cases ok; exact k)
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

end LeanGtk.X11.Multi
