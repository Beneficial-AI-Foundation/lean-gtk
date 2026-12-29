import LeanGtk.Backend.X11.Portal
import LeanGtk.Backend.Jobs

/-! # Typed host operations for X11 (Plan.md §3.4, §3.7, §4.10–11)

Each iteration consumes one bounded Multi turn, or continues writing the
same output. Keep the latest task registry in the caller's cleanup scope.
The optional second descriptor belongs to one service or to the input
method. For IBus, save readiness only until a clock has run, then check the
current transport state again. Never perform service work during a settings
grab. The first-byte permit function must run under the descriptor lock.

**Late answers** (`Backend/Jobs.lean`). A host with `Ops.bell` can end every wait of this loop from
another thread. No wake-up is lost, because of two orders:

* the host first puts the answer where `Ops.jobs.arrived` finds it, and rings after that;
* the loop first takes the ringing (`Bell` does it as part of the wait), and asks `arrived` after
  that, once in each turn, until there is no answer; only then may it block again.

So an answer that comes after the last `arrived` rings after it, and the bell is still ringing when
the wait begins. An answer that comes before it is found. Many answers with one ringing are all
found. `Spec/Correctness/LateLoop.lean` states this. While the loop cannot take a reply (a write in
progress, a settings grab, a held key) the wake-up is remembered in `State.rung`.

Without `Ops.bell` the loop waits as it did before, and asks `arrived`, if the host has it, whenever
it is awake for another reason.
-/
namespace LeanGtk.Driver.XHost
open Posix LeanGtk.Backend
open WindowRoster (Owner)

variable {m : Type → Type} {φ β σ μ ε ρ τ : Type}

/-- Opaque job handles and owner-specific completion queue. -/
abbrev Registry (μ ρ τ : Type) := Jobs.State Owner μ ρ τ .default

/-- One block of memory that the host can fill and hand to a display server. The host closes
it when the last reference is gone. -/
structure Memory (m : Type → Type) (φ : Type) where
  /-- Copy all bytes to an offset, or fail and write nothing. -/
  fill : Nat → ByteArray → m Unit
  /-- Send bytes with the descriptor on the first one. Zero means try again. -/
  attach : φ → ByteArray → m Nat

/-- Waits that another thread can end. Each one is as the operation of the same name in `Ops`, but
returns at once also after a wake-up, takes all wake-ups so far, and says whether there was one. A
wake-up between two waits ends the next one. -/
structure Bell (m : Type → Type) (φ : Type) where
  wait : φ → Bool → Option Duration → m (Ready × Bool)
  waitPair : φ → φ → Bool → Bool → Option Duration → m ((Ready × Ready) × Bool)

/-- The driver owns the sockets, task lifetime, clock and effects. The
loop receives only these operations and cannot open arbitrary resources. -/
structure Ops (m : Type → Type) (φ μ ε ρ τ : Type) where
  checked : {α : Type} → Result α → m α
  attempt : {α : Type} → m α → m (Result α)
  defaultDisplay : m String
  credentials : Nat → Option String → m (ByteArray × ByteArray)
  startupFonts : Option FontDirectory → m (LayoutFonts .default)
  display : Nat → (φ → m Stats) → m Stats
  clock : m Instant
  entropy : m ByteArray
  read : φ → Nat → m (Option ByteArray)
  write : φ → ByteArray → Nat → m Nat
  checkedWrite : φ → ByteArray → Nat → (Instant → Bool) → m Nat
  poll : φ → Bool → Option Nat → m Ready
  pair : φ → φ → Bool → Bool → Option Nat → m (Ready × Ready)
  /-- As `poll`, with the time in nanoseconds. It must not end early. By default it uses
  `poll` and rounds up to a whole millisecond. -/
  wait : φ → Bool → Option Duration → m Ready := fun s w ns =>
    poll s w (ns.map fun n => (n + 999999) / 1000000)
  /-- As `pair`, with the time in nanoseconds, under the same rule. -/
  waitPair : φ → φ → Bool → Bool → Option Duration → m (Ready × Ready) := fun a b wa wb ns =>
    pair a b wa wb (ns.map fun n => (n + 999999) / 1000000)
  close : φ → m Unit
  peer : DBus.Address → (Result (φ × UInt32) → m Stats) → m Stats
  jobs : Jobs.Ops m μ ε ρ τ
  get : m (Registry μ ρ τ)
  save : Registry μ ρ τ → m Unit
  drive : {α : Type} → α → (α → m (Sum Stats α)) → m Stats
  /-- Make a block of this many bytes. None on a platform without shared memory. -/
  reserve : Option (Nat → m (Memory m φ)) := none
  /-- When it is there, all waits go through it, and a wake-up makes the loop ask
  `jobs.arrived`. None on a host without late answers. -/
  bell : Option (Bell m φ) := none

/-- Exactly one optional local connection, selected by the host. -/
inductive Channel (σ μ ε : Type) where
  | display
  | desktop (grant : Loop.Grant σ μ ε)
  | ibus (address : DBus.Address) (timeout : Duration)

private abbrev State := Loop.State
private abbrev Display (σ μ ε ρ : Type) := X11.Multi.State σ μ ε ρ .default
private abbrev Output := X11.Multi.Output

variable [Monad m]

private def diagnostic (s : State β σ μ ε ρ) (reason : Error) : State β σ μ ε ρ :=
  {s with stats.busError := s.stats.busError.orElse fun _ => some reason}

/-- Closing a peer can supply a diagnostic, without changing the service. -/
def peerClosed (s : Loop.State β σ μ ε ρ) : Result Unit → Loop.State β σ μ ε ρ
  | .error e => diagnostic s e
  | .ok _ => s

private def closePeer (ops : Ops m φ μ ε ρ τ) (bus : φ) (s : State β σ μ ε ρ) :
    m (State β σ μ ε ρ) := do
  return peerClosed s (← ops.attempt (ops.close bus))

/-- The host can supply only the response for the selected operation.
No callback can substitute a new application update or pump input. -/
def ServiceReply : Result (Loop.Work σ μ ε) → Type
  | .ok (.step (.application _)) => ByteArray
  | .ok (.write ..) => Nat
  | .ok (.read _) => Option ByteArray
  | _ => Unit

/-- Invoke the selected operation. A checked write carries the permit
for this display state and output, evaluated at the transport sample. -/
def serviceIO (ops : Ops m φ μ ε ρ τ) (bus : φ) (s : Loop.State β σ μ ε ρ)
    (x : X11.Multi.State σ μ ε ρ .default) (out : X11.Multi.Output μ ε) :
    (work : Result (Loop.Work σ μ ε)) → m (ServiceReply work)
  | .ok (.step (.application u)) => if u.needsToken then ops.entropy else pure .empty
  | .ok (.write bytes offset) => ops.checkedWrite bus bytes offset (s.permit x out)
  | .ok (.read n) => ops.read bus n
  | .ok (.step .pump) | .ok (.step .eof) | .ok (.step (.read _)) | .ok (.step (.written _))
  | .ok .idle | .error _ => pure ()

/-- A blocked read leaves the service alone. An empty read signals EOF.
For a submission, entropy is the only host-supplied field. -/
def serviceDecision : (work : Result (Loop.Work σ μ ε)) → ServiceReply work →
    Result (Option (DBus.Pump.Input (Loop.Update σ μ ε)))
  | .error e, _ => .error e
  | .ok .idle, _ => .ok none
  | .ok (.step (.application u)), entropy =>
    .ok (some (.application {u with entropy := if u.needsToken then entropy else .empty}))
  | .ok (.step i), _ => .ok (some i)
  | .ok (.write ..), n => .ok (some (.written n))
  | .ok (.read _), bytes => .ok (bytes.map fun b => if b.isEmpty then .eof else .read b)

/-- A transport exception and a failed work decision both retire the
service. Only a successful input advances the pump. -/
def serviceResult (s : Loop.State β σ μ ε ρ) (t : Instant) (work : Result (Loop.Work σ μ ε))
    (reply : Result (ServiceReply work)) : Loop.State β σ μ ε ρ :=
  match reply.bind (serviceDecision work) with
  | .error e => s.failed e
  | .ok none => s
  | .ok (some i) => s.serviceStep i t

private def serviceTurn (ops : Ops m φ μ ε ρ τ) (s : State β σ μ ε ρ) (bus : φ) (r : Ready)
    (x : Display σ μ ε ρ) (out : Output μ ε) : m (State β σ μ ε ρ) := do
  let t ← ops.clock
  let work := s.work x out r t
  let reply ← ops.attempt (serviceIO ops bus s x out work)
  let next := serviceResult s t work reply
  if next.service.isNone then return ← closePeer ops bus next
  return next

private def incoming (r : Ready) := r.readable || r.hangup || r.error

private def inputTurn (ops : Ops m φ μ ε ρ τ) (s : State β σ μ ε ρ) (bus : φ)
    (x : Display σ μ ε ρ) (ready : Result Ready) : m (State β σ μ ε ρ) := do
  let s := {s with inputReady := none,preferInput := false}
  let result ← ops.attempt do
    let r ← ops.checked ready
    let read := x.inputReadLimit > 0 && incoming r
    if let some (bytes,offset) := x.inputWrite? then
      if r.writable && (s.preferInputWrite || !read) then
        let n ← ops.write bus bytes offset
        return {s with staged := some (.inputMethod (.written n)),preferInputWrite := false}
    if read then
      let some bytes ← ops.read bus x.inputReadLimit | return s
      let event := if bytes.isEmpty then X11.InputMethod.Input.eof else .read bytes
      return {s with staged := some (.inputMethod event),preferInputWrite := true}
    if incoming r && x.inputReadLimit == 0 then
      return {s with staged := some (.inputMethod (.failed (.protocol "IBus" "input budget")))}
    return s
  match result with
  | .ok next => return next
  | .error e => return {s with staged := some (.inputMethod (.failed e))}

private def readDisplay (ops : Ops m φ μ ε ρ τ) (s : State β σ μ ε ρ) (socket : φ)
    (p : Loop.Plan) (r : Ready) : m (State β σ μ ε ρ) := do
  if incoming r then
    if p.writing && p.readLimit == 0 && !r.writable then
      return ← ops.checked (.error (.protocol "X11" "display input budget"))
    if p.readLimit > 0 then
      if let some b ← ops.read socket p.readLimit then
        if p.writing && b.isEmpty then
          return ← ops.checked (.error (.protocol "X11" "display closed during upload"))
        return {s with lost := b.isEmpty,buf := s.buf ++ b}
  return s

/- The two waits, with the wake-up kept in the state if the host has a bell. -/
private def wait (ops : Ops m φ μ ε ρ τ) (a : φ) (writing : Bool) (ns : Option Duration) :
    m (Ready × Bool) := do
  match ops.bell with
  | none => return (← ops.wait a writing ns,false)
  | some bell => bell.wait a writing ns

private def waitPair (ops : Ops m φ μ ε ρ τ) (a b : φ) (writeA writeB : Bool)
    (ns : Option Duration) : m ((Ready × Ready) × Bool) := do
  match ops.bell with
  | none => return (← ops.waitPair a b writeA writeB ns,false)
  | some bell => bell.waitPair a b writeA writeB ns

private def exchange (ops : Ops m φ μ ε ρ τ) (s : State β σ μ ε ρ) (socket : φ)
    (peer : Option φ) (x : Display σ μ ε ρ) (out : Output μ ε) (jobs : Bool) :
    m (State β σ μ ε ρ) := do
  -- A clock can start new display work. Re-poll after any such
  -- interruption so stale readiness cannot hold up a display fence.
  let input := s.inputOpen && !x.inputRetired && !x.critical && !out.more &&
    s.off == out.display.size && s.staged.isNone && (x.inputReadLimit > 0 || x.inputWrite?.isSome)
  let s := if input then s else {s with inputReady := none}
  let p := s.plan x out jobs (← ops.clock)
  if let some bus := peer then
    if p.bus then
      let ((display,service),woken) ← if p.retryWrite then do
          let (display,woken) ← wait ops socket p.writing p.waitNs
          pure ((display,Ready.decode 2),woken)
        else waitPair ops socket bus p.writing p.busWriting p.waitNs
      return ← readDisplay ops (← serviceTurn ops (s.hear woken) bus service x out) socket p display
    if input then
      if let some ready := s.inputReady then return ← inputTurn ops s bus x ready
      -- During key backpressure the X socket may remain readable indefinitely.
      -- Only wait for the IME or the deadline that releases the held key.
      let polled ← ops.attempt <| if x.inputWaiting then do
          let (ready,woken) ← wait ops bus x.inputWrite?.isSome p.waitNs
          pure ((Ready.decode 0,ready),woken)
        else waitPair ops socket bus false x.inputWrite?.isSome p.waitNs
      let .ok ((display,ready),woken) := polled
        | return {s with inputReady := some (polled.map (·.1.2))}
      let s := s.hear woken
      let next ← readDisplay ops s socket p display
      let localWork := !next.buf.isEmpty || !s.replies.isEmpty
      if (incoming ready || ready.writable) && (x.inputWaiting || !localWork || s.preferInput) then
        return {next with inputReady := some (.ok ready)}
      return {next with preferInput := true}
  if p.readLimit == 0 && !p.writing && p.waitNs == some 0 then return s
  let (ready,woken) ← wait ops socket p.writing p.waitNs
  readDisplay ops (s.hear woken) socket p ready

private def issue (ops : Ops m φ μ ε ρ τ) (cmd : Jobs.Command Owner μ ε) : m Unit := do
  let work ← ops.checked ((← ops.get).issue cmd id)
  ops.save (← Jobs.perform ops.jobs work)

private def carry (ops : Ops m φ μ ε ρ τ) (o : Windows.Output μ ε) : m Unit := do
  for (owner,r) in o.records do
    match r.request with
    | .app i e => issue ops (.effect owner i e)
    | .task i task => issue ops (.launch owner i task)
    | _ => pure ()
  for (owner,i) in o.cancelTasks do issue ops (.cancel owner i)

/-- Do the work of the runtime's outputs in order. The first error that is not the refusal of a
command goes to the host as a failure, and nothing after it is done. -/
def commands (ops : Ops m φ μ ε ρ τ) : List (Windows.Output μ ε) → m Unit
  | [] => pure ()
  | o :: rest => match o.failures with
    | e :: _ => ops.checked (.error e)
    | [] => do
      carry ops o
      commands ops rest

/-- Why the X11 driver does not carry out an accepted command. A dialog has no effect only if no service
takes it (`Loop.State.serves`). -/
def declined (r : Commands.Receipt μ ε) : Option Error :=
  match r.request with
  | .announce _ => some (.unsupported "X11 announcements")
  | .privileged _ (.openDialog _) => some (.unsupported "X11 file dialogs")
  | _ => none

/-- The commands of these outputs that have no effect, with their reasons. -/
def refusals (outputs : List (Windows.Output μ ε)) : List Error :=
  outputs.flatMap fun o => o.refusals ++ o.records.toList.filterMap (declined ·.2)

private def replies (ops : Ops m φ μ ε ρ τ) (s : State β σ μ ε ρ) (x : Display σ μ ε ρ)
    (out : Output μ ε) : m (State β σ μ ε ρ) := do
  if !s.checkJobs x out || !s.replies.isEmpty then return s
  let jobs ← ops.get
  let ask := s.rung || (ops.bell.isNone && ops.jobs.arrived.isSome)
  let (jobs,s) ← if ask then do
      let (jobs,more) ← Jobs.perform ops.jobs (jobs.arrive Prod.mk)
      pure (jobs,s.asked more)
    else pure (jobs,s)
  let jobs ← if jobs.pending then pure jobs else Jobs.perform ops.jobs (jobs.probe id)
  ops.save jobs
  let some (reply,rest) := jobs.pop | return s
  ops.save rest
  let input := match reply with
    | .effect o i response => response.elim (X11.Multi.Input.acknowledge o i) (.effectDone o i)
    | .task o i msg => .taskDone o i msg
  return {s with replies := [input]}

/-- The commands of these outputs that have no effect, if a service takes those that `served` names. -/
def unserved (served : Commands.Receipt μ ε → Bool) (outputs : List (Windows.Output μ ε)) : List Error :=
  outputs.flatMap fun o => o.refusals ++ (o.records.toList.filter (!served ·.2)).filterMap (declined ·.2)

/- Send the last words of the service. The run is over, so this waits at most four times 25 ms, and only
for a peer that does not read. What cannot be sent is dropped. -/
private def farewell (ops : Ops m φ μ ε ρ τ) (bus : φ) (bytes : ByteArray) : Nat → Nat → m Unit
  | 0,_ => pure ()
  | tries+1,offset => do
    if bytes.size ≤ offset then return ()
    match ← ops.attempt (ops.write bus bytes offset) with
    | .error _ => return ()
    | .ok n =>
      if offset + n < bytes.size then
        let .ok _ ← ops.attempt (wait ops bus true (some 25000000)) | return ()
      farewell ops bus bytes tries (offset+n)

/-- One display output awaiting transfer. The loop can exchange service
messages while uploading it, but cannot step the display until it completes. -/
structure Batch (β σ μ ε ρ : Type) where
  loop : State β σ μ ε ρ
  display : Display σ μ ε ρ
  out : Output μ ε

/-- Only a completed transfer supplies a continuation that may step
the application. A terminating output supplies the exit code instead. -/
inductive Transfer (β σ μ ε ρ : Type) where
  | retry (sent : Loop.State β σ μ ε ρ)
      (keep : Loop.State β σ μ ε ρ → Batch β σ μ ε ρ)
  | complete (sent : Loop.State β σ μ ε ρ) (reports : List (Windows.Output μ ε))
      (finish : Sum UInt32 (Loop.State β σ μ ε ρ → Instant → Result (Batch β σ μ ε ρ)))

/-- Choose input only after the exchange, when the new clock is available. -/
def Batch.advance (b : Batch β σ μ ε ρ) (ready : Loop.State β σ μ ε ρ)
    (time : Instant) : Result (Batch β σ μ ε ρ) := do
  let (next,input) := ready.next b.display b.out time
  let (x,out) ← X11.Multi.step b.display input
  return ⟨next,x,out⟩

/-- Check one write, including the zero-byte case. The write cursor
belongs to the display transfer, independently of service activity. -/
def Batch.write (b : Batch β σ μ ε ρ) (n : Nat) (stop : Option Duration)
    (time : Instant) : Result (Transfer β σ μ ε ρ) := do
  let s ← b.loop.sent b.out n stop time b.display.critical
  if s.off < b.out.display.size then
    return .retry s fun ready => {b with loop := {ready with off := s.off}}
  return .complete s b.out.outputs.toList (match b.out.exit with
    | some code => .inl code
    | none => .inr b.advance)

private structure Turn (m : Type → Type) (φ β σ μ ε ρ : Type) where
  batch : Batch β σ μ ε ρ
  memory : List (UInt32 × Memory m φ) := []

/- Send the next piece of a batch. A handover that fails on this side is sent as an ordinary
packet. The server then refuses it, and the backend goes on without shared memory. -/
private def submit (ops : Ops m φ μ ε ρ τ) (socket : φ) (memory : List (UInt32 × Memory m φ))
    (out : Output μ ε) (off : Nat) : m (Nat × List (UInt32 × Memory m φ)) := do
  if out.attach.isEmpty then return (← ops.write socket out.display off,memory)
  let (stop,block) := out.piece off
  let bytes := out.display.extract off stop
  let some block := block | return (← ops.write socket bytes 0,memory)
  let some reserve := ops.reserve | return (← ops.write socket bytes 0,memory)
  let made ← match memory.lookup block.segment with
    | some x => pure (.ok x)
    | none => ops.attempt (reserve block.size)
  let .ok x := made | return (← ops.write socket bytes 0,memory)
  match ← ops.attempt (x.attach socket bytes) with
  | .ok n => return (n,(block.segment,x) :: memory.filter (·.1 != block.segment))
  | .error _ => return (← ops.write socket bytes 0,memory)

private def copies (ops : Ops m φ μ ε ρ τ) (memory : List (UInt32 × Memory m φ))
    (fills : List X11.Shm.Fill) : m Bool := do
  match fills with
  | [] => return true
  | f :: rest =>
    let some x := memory.lookup f.segment | return false
    match ← ops.attempt (x.fill f.offset f.bytes) with
    | .ok _ => copies ops memory rest
    | .error _ => return false

private def turn (ops : Ops m φ μ ε ρ τ) (socket : φ) (peer : Option φ)
    (stop : Option Duration) (current : Turn m φ β σ μ ε ρ) : m (Sum Stats (Turn m φ β σ μ ε ρ)) := do
  let ⟨batch,memory⟩ := current
  let ⟨s,x,out⟩ := batch
  let (n,memory) ← if s.off < out.display.size then submit ops socket memory out s.off
    else pure (0,memory)
  let transfer ← ops.checked (batch.write n stop (← ops.clock))
  match transfer with
  | .retry sent keep => return .inr ⟨keep (← exchange ops sent socket peer x out false),memory⟩
  | .complete sent reports finish =>
    let mut s := sent
    let memory := if out.released.isEmpty then memory
      else memory.filter fun x => !out.released.contains x.1
    if !out.fills.isEmpty then
      s := {s with filled := some (← copies ops memory out.fills.toList)}
    if s.inputOpen && x.inputRetired && !x.critical then
      s := {s with inputReady := none,inputOpen := false}
      if let some e := x.inputError then s := diagnostic s e
      if let some bus := peer then s ← closePeer ops bus s
    commands ops reports
    s := {s with stats := s.stats.refuse (unserved s.serves reports ++ out.refused)}
    let gone := reports.flatMap (·.removed)
    if !gone.isEmpty then ops.save ((← ops.get).forget gone.contains)
    match finish with
    | .inl code =>
      if let some bus := peer then farewell ops bus s.parting 4 0
      let jobs ← ops.get
      return .inl {s.stats with
        code,refused := s.stats.refused + jobs.refused,refusal := s.stats.refusal <|> jobs.refusal}
    | .inr advance =>
      s ← replies ops s x out
      s ← exchange ops s socket peer x out (← ops.get).running
      return .inr ⟨← ops.checked (advance s (← ops.clock)),memory⟩

/-- Select the transport before starting the application. Only the IBus
grant falls back to display-only startup on a connection error. Shared memory needs both
the flag and a host that can reserve it. -/
def run (ops : Ops m φ μ ε ρ τ) (socket : φ) (p : Program σ μ ε ρ)
    (cfg : X11.Backend.Config μ .default) (name token : ByteArray) (mode : Runtime.Mode μ)
    (stop : Option Duration) (channel : Channel σ μ ε) (sharedMemory : Bool := false)
    (vsync : Bool := false) (latching : Bool := false) : m Stats := do
  let shared := fun (x,out) => ((X11.Multi.State.share x (sharedMemory && ops.reserve.isSome)).pace vsync |>.latch latching,out)
  let ordinary := fun time => shared <$> X11.Multi.start p cfg name token mode time
  match channel with
  | .display =>
    let (x,out) ← ops.checked (ordinary (← ops.clock))
    ops.drive (Turn.mk (β := Unit) ⟨{},x,out⟩ []) (turn ops socket none stop)
  | .desktop b => ops.peer b.config.address fun result => do
    let (peer,uid) ← ops.checked result
    let t ← ops.clock
    let service ← ops.checked (Loop.start b.config uid t b.hooks)
    let (x,out) ← ops.checked (ordinary t)
    ops.drive (Turn.mk ⟨{service := some service,unserved := b.hooks.unserved},x,out⟩ []) (turn ops socket (some peer) stop)
  | .ibus address timeout => ops.peer address fun result => do
    let t ← ops.clock
    match result with
    | .error e =>
      let (x,out) ← ops.checked (ordinary t)
      ops.drive (Turn.mk (β := Unit) ⟨{stats.busError := some e},x,out⟩ []) (turn ops socket none stop)
    | .ok (peer,uid) =>
      let (x,out) ← ops.checked
        (shared <$> X11.Multi.startWithInputMethod p cfg address uid name token mode t timeout)
      ops.drive (Turn.mk (β := Unit) ⟨{inputOpen := true},x,out⟩ []) (turn ops socket (some peer) stop)

private def withDisplay (ops : Ops m φ μ ε ρ τ) (cfg : Config)
    (launch : φ → X11.Backend.Config μ .default → ByteArray → ByteArray → m Stats) : m Stats := do
  let address ← match cfg.display with
    | some d => pure d
    | none => ops.defaultDisplay
  let (number,screen) ← ops.checked (X11.Startup.display address)
  let (name,token) ← ops.credentials number cfg.authority
  let startup := {screen,size := cfg.size,scale := cfg.scale,xsettings := true,xkb := true,title := ""
                  wm := {instanceName := "lean-gtk",className := cfg.windowClass}
                  icons := cfg.icons : X11.Startup.Config}
  let backend := {startup,fonts := ← ops.startupFonts cfg.fontDirectory,background := cfg.background,
                  host.interval := cfg.interval,applicationName := cfg.applicationName : X11.Backend.Config μ .default}
  ops.display number fun socket => launch socket backend name token

/-- Resolve the display and load only the selected startup grants. -/
def connect (ops : Ops m φ μ ε ρ τ) (p : Program σ μ ε ρ) (cfg : Config)
    (mode : Runtime.Mode μ) (bus : Channel σ μ ε) : m Stats :=
  withDisplay ops cfg fun socket backend name token =>
    run ops socket p backend name token mode cfg.stopAfter bus cfg.sharedMemory cfg.vsync cfg.latching

-- There is no application effect handler, announcement service or portal connection.
private def supported : Capability → Bool
  | .display | .scheduling | .shutdown | .task | .clipboardRead | .clipboardWrite
  | .fieldPaste | .dragDrop => true
  | .appEffect | .openURI | .notification | .dialog | .announcement => false

/-- Reject unsupported application grants and optional native resources before
display discovery. The restricted host uses bundled fonts and socket uploads. -/
def checkRestricted (profile : Windows.Restricted.Profile) (cfg : Config) : Result Unit := do
  if !profile.policy.grants.all supported then
    throw (.unsupported "unsupported application grant for restricted X11")
  if cfg.fontDirectory.isSome || cfg.sharedMemory then
    throw (.unsupported "restricted X11 needs bundled fonts and socket uploads")

/-- Drive the restricted display-only path with the same profile for every
budget. The concrete driver checks the OS before supplying its operations. -/
def connectRestricted (ops : Ops m φ μ Empty ρ τ) (profile : Windows.Restricted.Profile)
    (p : Program σ μ Empty ρ) (cfg : Config) : m Stats := do
  match checkRestricted profile cfg with
  | .error e => ops.checked (.error e)
  | .ok () => withDisplay ops cfg fun socket backend name token => do
    let (x,out) ← ops.checked
      (X11.Multi.startRestricted profile p backend name token .ordinary (← ops.clock))
    let x := ((x.share false).pace cfg.vsync).latch cfg.latching
    ops.drive (Turn.mk (β := Unit) ⟨{},x,out⟩ []) (turn ops socket none cfg.stopAfter)

end LeanGtk.Driver.XHost
