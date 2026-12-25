import LeanGtk.Backend.X11.Portal
import LeanGtk.Backend.Jobs

/-! # Typed host operations for X11 (Plan.md §3.4, §3.7, §4.10–11)

Each iteration consumes one bounded Multi turn, or continues writing the
same output. Keep the latest task registry in the caller's cleanup scope.
The optional second descriptor belongs to one service or to the input
method. For IBus, save readiness only until a clock has run, then check the
current transport state again. Never perform service work during a settings
grab. The first-byte permit function must run under the descriptor lock.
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

private def closePeer (ops : Ops m φ μ ε ρ τ) (bus : φ) (s : State β σ μ ε ρ) :
    m (State β σ μ ε ρ) := do
  match ← ops.attempt (ops.close bus) with
  | .error e => return diagnostic s e
  | .ok _ => return s

private def serviceTurn (ops : Ops m φ μ ε ρ τ) (s : State β σ μ ε ρ) (bus : φ) (r : Ready)
    (x : Display σ μ ε ρ) (out : Output μ ε) : m (State β σ μ ε ρ) := do
  let t ← ops.clock
  let result ← ops.attempt do
    match s.work x out r t with
    | .error e => return s.failed e
    | .ok .idle => return s
    | .ok (.step (.application u)) =>
      let entropy ← if u.needsToken then ops.entropy else pure .empty
      return s.serviceStep (.application {u with entropy}) t
    | .ok (.step i) => return s.serviceStep i t
    | .ok (.write bytes offset) =>
      let n ← ops.checkedWrite bus bytes offset (s.permit x out)
      return s.serviceStep (.written n) t
    | .ok (.read n) =>
      match ← ops.read bus n with
      | none => return s
      | some b => return s.serviceStep (if b.isEmpty then .eof else .read b) t
  let next := match result with | .error e => s.failed e | .ok next => next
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
      let (display,service) ← if p.retryWrite then
          pure (← ops.wait socket p.writing p.waitNs,Ready.decode 2)
        else ops.waitPair socket bus p.writing p.busWriting p.waitNs
      return ← readDisplay ops (← serviceTurn ops s bus service x out) socket p display
    if input then
      if let some ready := s.inputReady then return ← inputTurn ops s bus x ready
      -- During key backpressure the X socket may remain readable indefinitely.
      -- Only wait for the IME or the deadline that releases the held key.
      let polled ← ops.attempt <| if x.inputWaiting then do
          pure (Ready.decode 0,← ops.wait bus x.inputWrite?.isSome p.waitNs)
        else ops.waitPair socket bus false x.inputWrite?.isSome p.waitNs
      let .ok (display,ready) := polled
        | return {s with inputReady := some (polled.map Prod.snd)}
      let next ← readDisplay ops s socket p display
      let localWork := !next.buf.isEmpty || !s.replies.isEmpty
      if (incoming ready || ready.writable) && (x.inputWaiting || !localWork || s.preferInput) then
        return {next with inputReady := some (.ok ready)}
      return {next with preferInput := true}
  if p.readLimit == 0 && !p.writing && p.waitNs == some 0 then return s
  readDisplay ops s socket p (← ops.wait socket p.writing p.waitNs)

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

/-- Why the X11 driver does not carry out an accepted command. -/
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
  let jobs ← if jobs.pending then pure jobs else Jobs.perform ops.jobs (jobs.probe id)
  ops.save jobs
  let some (reply,rest) := jobs.pop | return s
  ops.save rest
  let input := match reply with
    | .effect o i response => response.elim (X11.Multi.Input.acknowledge o i) (.effectDone o i)
    | .task o i msg => .taskDone o i msg
  return {s with replies := [input]}

private structure Turn (m : Type → Type) (φ β σ μ ε ρ : Type) where
  loop : State β σ μ ε ρ
  display : Display σ μ ε ρ
  out : Output μ ε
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
  let ⟨s,x,out,memory⟩ := current
  let (n,memory) ← if s.off < out.display.size then submit ops socket memory out s.off
    else pure (0,memory)
  let mut s ← ops.checked (s.sent out n stop (← ops.clock) x.critical)
  if s.off < out.display.size then
    return .inr {current with loop := ← exchange ops s socket peer x out false,memory}
  let memory := if out.released.isEmpty then memory
    else memory.filter fun x => !out.released.contains x.1
  if !out.fills.isEmpty then
    s := {s with filled := some (← copies ops memory out.fills.toList)}
  if s.inputOpen && x.inputRetired && !x.critical then
    s := {s with inputReady := none,inputOpen := false}
    if let some e := x.inputError then s := diagnostic s e
    if let some bus := peer then s ← closePeer ops bus s
  commands ops out.outputs.toList
  s := {s with stats := s.stats.refuse (refusals out.outputs.toList)}
  if let some code := out.exit then return .inl {s.stats with code}
  s ← replies ops s x out
  s ← exchange ops s socket peer x out (← ops.get).running
  let (next,input) := s.next x out (← ops.clock)
  let (x,out) ← ops.checked (X11.Multi.step x input)
  return .inr ⟨next,x,out,memory⟩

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
    ops.drive (Turn.mk (β := Unit) {} x out []) (turn ops socket none stop)
  | .desktop b => ops.peer b.config.address fun result => do
    let (peer,uid) ← ops.checked result
    let t ← ops.clock
    let service ← ops.checked (Loop.start b.config uid t b.hooks)
    let (x,out) ← ops.checked (ordinary t)
    ops.drive (Turn.mk {service := some service} x out []) (turn ops socket (some peer) stop)
  | .ibus address timeout => ops.peer address fun result => do
    let t ← ops.clock
    match result with
    | .error e =>
      let (x,out) ← ops.checked (ordinary t)
      ops.drive (Turn.mk (β := Unit) {stats.busError := some e} x out []) (turn ops socket none stop)
    | .ok (peer,uid) =>
      let (x,out) ← ops.checked
        (shared <$> X11.Multi.startWithInputMethod p cfg address uid name token mode t timeout)
      ops.drive (Turn.mk (β := Unit) {inputOpen := true} x out []) (turn ops socket (some peer) stop)

/-- Resolve the display and load only the selected startup grants. -/
def connect (ops : Ops m φ μ ε ρ τ) (p : Program σ μ ε ρ) (cfg : Config)
    (mode : Runtime.Mode μ) (bus : Channel σ μ ε) : m Stats := do
  let address ← match cfg.display with
    | some d => pure d
    | none => ops.defaultDisplay
  let (number,screen) ← ops.checked (X11.Startup.display address)
  let (name,token) ← ops.credentials number cfg.authority
  let startup := {screen,size := cfg.size,scale := cfg.scale,xsettings := true,title := ""
                  wm := {instanceName := "lean-gtk",className := cfg.windowClass}
                  icons := cfg.icons : X11.Startup.Config}
  let backend := {startup,fonts := ← ops.startupFonts cfg.fontDirectory,background := cfg.background,
                  host.interval := cfg.interval,applicationName := cfg.applicationName : X11.Backend.Config μ .default}
  ops.display number fun socket => run ops socket p backend name token mode cfg.stopAfter bus
    cfg.sharedMemory cfg.vsync cfg.latching

end LeanGtk.Driver.XHost
