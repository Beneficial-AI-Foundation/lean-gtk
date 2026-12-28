import LeanGtk.Backend.Jobs
import LeanGtk.Backend.Wayland.Backend

/-! # Serialized Wayland transport (Plan.md §3.4, §4.10 B-6 through B-9)

Apply a turn's ordered pool operations before sending its immutable bytes.
Never advance the backend with an unfinished batch. The inbound byte and
descriptor FIFOs are independent (Wayland wire format, ancillary data).
Under write pressure or while waiting for a descriptor, retain at most one
displayReply of additional input. The endpoint owns all descriptors and
mappings, including those left over on exceptions.

Run perform repeatedly. Store each completed state in a host reference
so cleanup in finally sees the latest endpoint and task handles.
-/
namespace LeanGtk.Wayland.Loop
open LeanGtk.Backend
variable {σ μ ε ρ τ δ α : Type} {lim : Limits}

private def bad := Error.protocol "Wayland transport"
@[noinline] private def stall : Duration := 10000000000

/-- Host-supplied absolute socket path and total bytes available across
the current and draining mappings. Stop after the first upload plus the
specified duration in nanoseconds, or run until close. -/
structure Config (μ : Type) (lim : Limits) where
  /-- Fonts, window size, background and the other settings of the runtime. -/
  backend : Backend.Config μ lim
  /-- Absolute path of the compositor's socket, at most 107 bytes. -/
  path : String
  /-- Most bytes of shared memory for frames, between 1 and 4294967295. -/
  poolBudget : Nat
  /-- Close the window this many nanoseconds after the first frame. `none` runs until the program
  ends. -/
  stopAfter : Option Duration := none

/-- ABI arguments after checking generation, size and offset ranges. -/
inductive Mutation where
  | alloc (key : UInt64) (size : UInt32)
  | write (key : UInt64) (offset : UInt32) (pixels : ByteArray)
  | dispose (key : UInt64)

/-- The original bytes, a nonempty send range, and zero or one pool key. -/
structure Segment where
  bytes : ByteArray
  offset : UInt32
  length : UInt32
  key : UInt64

/-- A descriptor must be sent at the precise offset of create_pool.
The suffix after any positive transfer never repeats that descriptor. -/
structure Batch where
  private mk ::
  private bytes : ByteArray
  private offset : Nat := 0
  private anchors : List (Nat × UInt64) := []

/-- Construct bounded, strictly ordered attachment points. -/
def batch (bytes : ByteArray) (anchors : List (Nat × UInt64)) : Result Batch := do
  if bytes.size > 0xffffffff then throw (bad "batch exceeds ABI offset range")
  let mut lower := 0
  for (atByte,key) in anchors do
    if key == 0 || atByte < lower || atByte ≥ bytes.size then throw (bad "invalid pool attachment")
    lower := atByte+1
  return {bytes,anchors}

/-- Split at every attachment and the native 64 KiB limit. -/
def Batch.next (b : Batch) : Option Segment := do
  guard (b.offset < b.bytes.size)
  let (key,rest) := match b.anchors with
    | (offset,key)::rest => if b.offset == offset then (key,rest) else (0,b.anchors)
    | [] => (0,[])
  let stop := (rest.head?.map Prod.fst).getD b.bytes.size
  return ⟨b.bytes,b.offset.toUInt32,(min 65536 (stop-b.offset)).toUInt32,key⟩

/-- Advance only by the count accepted by the kernel. -/
def Batch.sent (b : Batch) (n : UInt32) : Result Batch := do
  let some segment := b.next | throw (bad "no pending bytes")
  if n > segment.length then throw (bad "invalid send count")
  if n == 0 then return b
  return {b with
    offset := b.offset+n.toNat
    anchors := if segment.key == 0 then b.anchors else b.anchors.drop 1}

private structure Pools where
  latest : Nat := 0
  live : List (UInt64 × Nat) := []

private def poolKey (h : Registry.Handle "wl_shm_pool") : Result UInt64 := do
  if h.generation == 0 || h.generation > 0xffffffffffffffff then throw (bad "invalid generation")
  return h.generation.toUInt64

private def prepare (initial : Pools) (budget : Nat) (ops : Array Operation)
    (display : ByteArray) : Result (Pools × List Mutation × Batch) := do
  let mut pools := initial
  let mut actions := #[]
  let mut anchors := #[]
  for op in ops do
    match op with
    | .allocate handle size offset =>
      let key ← poolKey handle
      if handle.generation ≤ pools.latest || pools.live.length ≥ 2 then throw (bad "invalid new pool")
      if size == 0 || size > 0x7fffffff || pools.live.foldl (fun n p => n+p.2) size > budget then
        throw (bad "pool budget exceeded")
      pools := ⟨handle.generation,(key,size)::pools.live⟩
      actions := actions.push (Mutation.alloc key size.toUInt32)
      anchors := anchors.push (offset,key)
    | .write handle offset pixels =>
      let key ← poolKey handle
      let some size := pools.live.lookup key | throw (bad "unknown mapping")
      if pixels.isEmpty || offset + pixels.size > size then throw (bad "invalid write range")
      actions := actions.push (.write key offset.toUInt32 pixels)
    | .dispose handle =>
      let key ← poolKey handle
      if (pools.live.lookup key).isNone || anchors.any (·.2 == key) then
        throw (bad "invalid pool disposal")
      pools := {pools with live := pools.live.eraseP (·.1 == key)}
      actions := actions.push (.dispose key)
    | .receive _ => throw (bad "a pipe for the clipboard is not supported yet")
  return (pools,actions.toList,← batch display anchors.toList)

/-- Absolute nanosecond deadline to relative poll delay, rounding up
positive fractions and respecting the native sixty-second cap. -/
def timeout (now : Instant) (deadline : Option Instant) : UInt32 :=
  match deadline with
  | none => 60000
  | some t => (min 60000 ((t-now+999999)/1000000)).toUInt32

/-- Count uploads only when the entire associated batch reached the socket. -/
structure Stats where
  /-- Number of frames sent. -/
  frames : Nat := 0
  /-- The exit code. 0 is a normal end. -/
  code : UInt32 := 0
  /-- Whether the compositor ended the connection. -/
  disconnected : Bool := false
  /-- Commands that were refused, or that this driver cannot carry out. They do not end the run. -/
  refused : Nat := 0
  /-- Why the first of them was. -/
  refusal : Option Error := none
  deriving Repr, DecidableEq

/-- Count refused commands and keep the first reason. -/
def Stats.refuse (s : Stats) (reasons : List Error) : Stats :=
  {s with refused := s.refused + reasons.length,refusal := s.refusal <|> reasons.head?}

/-- Each operation accepts only its corresponding native response. -/
inductive Action (δ μ ε ρ τ α : Type) where
  | connect (path : ByteArray) (budget : UInt32) (resume : δ → α)
  | mutate (endpoint : δ) (op : Mutation) (next : α)
  | poll (endpoint : δ) (writing : Bool) (ms : UInt32) (resume : UInt32 → Instant → α)
  | recv (endpoint : δ) (cap : UInt32) (resume : Option (ByteArray × UInt32) → Instant → α)
  | take (endpoint : δ) (length : UInt32) (resume : ByteArray → α)
  | send (endpoint : δ) (segment : Segment) (resume : UInt32 → Instant → α)
  | job (work : Jobs.Work Unit μ ε ρ τ α)
  | advance (next : α)
  | done (stats : Stats)

private inductive Ready where
  | wait | read | write | woke

/-- The state keeps one unacknowledged native operation at a time. -/
structure State (σ μ ε ρ τ δ : Type) (lim : Limits) where
  private mk ::
  private cfg : Config μ lim
  private endpoint : Option δ := none
  private backend : Backend.State σ μ ε ρ lim
  private out : Output μ ε
  private pools : Pools := {}
  private mutations : List Mutation := []
  private batch : Batch
  private received : ByteArray := .empty
  private depth : Nat := 0
  private ready : Ready := .wait
  private preferWrite : Bool := true
  private work : List (Jobs.Command Unit μ ε) := []
  private jobs : Jobs.State Unit μ ρ τ lim := {}
  private staged : Option (HostInput μ ρ) := none
  private probed : Bool := false
  private preferReply : Bool := false
  private now : Instant := 0
  private startup : Option Instant := none
  private writeUntil : Option Instant := none
  private fdUntil : Option Instant := none
  private stopAt : Option Instant := none
  stats : Stats := {}

/-- Validate the explicit Linux Unix socket grant before opening the endpoint. -/
def start (p : Program σ μ ε ρ) (cfg : Config μ lim) (mode : Runtime.Mode μ := .ordinary) :
    Result (State σ μ ε ρ τ δ lim) := do
  if !cfg.path.startsWith "/" || cfg.path.utf8ByteSize > 107 || cfg.path.contains (Char.ofNat 0) then
    throw (.invalidArgument "invalid Wayland socket path")
  if cfg.poolBudget == 0 || cfg.poolBudget > 0xffffffff then
    throw (.invalidArgument "invalid Wayland pool budget")
  -- This loop has no pipes yet. It refuses the clipboard requests itself (`declined`).
  let (backend,out) ← Backend.start p {cfg.backend with clipboard := false} mode
  let (pools,mutations,bytes) ← prepare {} cfg.poolBudget backend.session.operations out.display
  return {cfg,backend,out,pools,mutations,batch := bytes}

/-- Why the Wayland driver does not carry out an accepted command. Text that is dragged inside the
window is the runtime's own work. -/
def declined (r : Commands.Receipt μ ε) : Option Error :=
  match r.request with
  | .privileged _ (.startDrag _) => none
  | .privileged .. | .clipboardRead _ | .announce _ => some (.unsupported "Wayland desktop services")
  | .fieldPaste _ => some (.unsupported "paste into a text field")
  | _ => none

/-- Take over the result of one backend step: its bytes, its work and its diagnostics. The first
error that is not the refusal of a command ends the loop. Refused commands are only counted. -/
def State.install (s : State σ μ ε ρ τ δ lim)
    (result : Backend.State σ μ ε ρ lim × Output μ ε) : Result (State σ μ ε ρ τ δ lim) := do
  let (backend,out) := result
  let outputs := out.outputs.toList
  if let e::_ := outputs.flatMap (·.failures) then throw e
  let work := outputs.flatMap (Jobs.commands ())
  let refused := outputs.flatMap fun o => o.refusals ++ o.records.filterMap declined
  let (pools,mutations,bytes) ← prepare s.pools s.cfg.poolBudget backend.session.operations out.display
  let writeUntil := if bytes.next.isSome then some (s.now+stall) else none
  let fdUntil := if backend.keymapBytes.isSome then some (s.now+stall) else none
  return {s with backend,out,pools,mutations,batch := bytes,work,writeUntil,fdUntil,ready := .wait
                 stats := s.stats.refuse refused}

private def State.step (s : State σ μ ε ρ τ δ lim) (input : HostInput μ ρ) :
    Result (State σ μ ε ρ τ δ lim) := do
  s.install (← Backend.step s.backend input)

private def State.sent (s : State σ μ ε ρ τ δ lim) (count : UInt32) (sample : Instant) :
    Result (State σ μ ε ρ τ δ lim) := do
  let now := max s.now sample
  let bytes ← s.batch.sent count
  let writeUntil := if bytes.next.isNone then none
    else if count == 0 then s.writeUntil else some (now+stall)
  let uploaded := if bytes.next.isNone then s.out.uploaded else 0
  let first := uploaded != 0 && s.stats.frames == 0
  return {s with
    now,batch := bytes,writeUntil,ready := .wait,preferWrite := false
    stats.frames := s.stats.frames+uploaded
    startup := if first then none else s.startup
    stopAt := if first then s.cfg.stopAfter.map (now+·) else s.stopAt}

private def State.eof (s : State σ μ ε ρ τ δ lim) : Result (State σ μ ε ρ τ δ lim) := do
  if s.batch.next.isSome then throw (bad "disconnect with pending write")
  if s.backend.keymapBytes.isSome || s.depth != 0 || s.out.readLimit < lim.displayReply then
    throw (bad "truncated input or unmatched descriptors")
  State.step {s with stats.disconnected := true,startup := none} (.native (.window .disconnected))

private def State.capacity (s : State σ μ ε ρ τ δ lim) :=
  let available := if s.out.readLimit == 0 then lim.displayReply else s.out.readLimit
  min 65536 (available - s.received.size)

private def State.recv (s : State σ μ ε ρ τ δ lim)
    (packet : Option (ByteArray × UInt32)) (sample : Instant) : Result (State σ μ ε ρ τ δ lim) := do
  let s := {s with now := max s.now sample,ready := .wait,preferWrite := true}
  let some (bytes,depth) := packet | return {s with ready := .woke}
  -- The native count is the entire FIFO, not a per-fragment increment.
  if depth > 28 || depth.toNat < s.depth then throw (bad "invalid descriptor depth")
  if bytes.isEmpty then return ← State.eof {s with depth := depth.toNat}
  if bytes.size > s.capacity then throw (bad "receive exceeded capacity")
  return {s with received := s.received ++ bytes,depth := depth.toNat}

private def State.polled (s : State σ μ ε ρ τ δ lim) (mask : UInt32) (sample : Instant) :
    Result (State σ μ ε ρ τ δ lim) := do
  let s := {s with now := max s.now sample}
  let write := mask &&& 2 != 0
  let read := mask &&& 1 != 0
  let lost := mask &&& 4 != 0
  if mask > 7 || (write && s.batch.next.isNone) then throw (bad "invalid poll response")
  if lost && !read then return ← s.eof
  if write && !lost && (!read || s.preferWrite || s.capacity == 0) then
    return {s with ready := .write}
  if read then
    if s.capacity == 0 then throw (bad "staged input exhausted")
    return {s with ready := .read}
  return {s with ready := .woke}

private def State.clock (s : State σ μ ε ρ τ δ lim) : Result (State σ μ ε ρ τ δ lim) := do
  let s := {s with probed := false}
  if s.preferReply || s.received.isEmpty then
    if let some (reply,jobs) := s.jobs.pop then
      return ← State.step {s with staged := some reply.single,jobs,preferReply := false} (.clock s.now)
  if !s.received.isEmpty then
    let n := min s.out.readLimit s.received.size
    if n == 0 then throw (bad "decoder exhausted")
    let bytes := s.received.extract 0 n
    let rest := s.received.extract n s.received.size
    return ← State.step {s with staged := some (.display bytes),received := rest,preferReply := true}
      (.clock s.now)
  s.step (.clock s.now)

private def State.take (s : State σ μ ε ρ τ δ lim) (bytes : ByteArray) :
    Result (State σ μ ε ρ τ δ lim) := do
  State.install {s with depth := s.depth-1} (← Backend.keymap s.backend bytes)

/-- Select one native operation or one backend transition. Take a keymap
before any later message. Write pressure can stage reads, but no later
turn can retire an outstanding send's pool. -/
def State.plan (state : State σ μ ε ρ τ δ lim) (sample : Instant) :
    Result (Action δ μ ε ρ τ (Result (State σ μ ε ρ τ δ lim))) := do
  let now := max state.now sample
  let s := {state with now}
  let some endpoint := s.endpoint | do
    let deadline := some (now+stall)
    return .connect s.cfg.path.toUTF8 s.cfg.poolBudget.toUInt32 fun e =>
      .ok {s with endpoint := some e,startup := deadline,writeUntil := deadline}
  let deadlines := [s.startup,s.writeUntil,s.fdUntil].reduceOption
  if deadlines.any (· ≤ now) then throw (bad "startup, write or descriptor timeout")
  if let op::rest := s.mutations then
    return .mutate endpoint op (.ok {s with mutations := rest})
  if s.ready matches .read then
    return .recv endpoint s.capacity.toUInt32 s.recv
  if let some segment := s.batch.next then
    if s.ready matches .write then return .send endpoint segment s.sent
    return .poll endpoint true (timeout now deadlines.min?) s.polled
  if let cmd::rest := s.work then
    return .job (← s.jobs.issue cmd fun jobs => .ok {s with jobs,work := rest})
  if let some code := s.out.exit then return .done {s.stats with code}
  if let some size := s.backend.keymapBytes then
    if size > 262144 then throw (bad "keymap exceeds native limit")
    if s.depth > 0 then return .take endpoint size.toUInt32 s.take
    return .poll endpoint false (timeout now deadlines.min?) s.polled
  if s.out.more then return .advance (s.step .pump)
  if s.stopAt.any (· ≤ now) then
    return .advance (State.step {s with stopAt := none,staged := none} (.native (.window .closed)))
  if let some input := s.staged then
    return .advance (State.step {s with staged := none} input)
  if !s.probed && s.jobs.running then
    return .job (s.jobs.probe fun jobs => .ok {s with jobs,probed := true})
  if !s.received.isEmpty || (s.ready matches .woke) || (s.preferReply && s.jobs.pending) then
    return .advance s.clock
  let job := if s.jobs.running then some (now+2000000) else none
  let wake := [job,s.stopAt,s.out.wakeAt].reduceOption ++ deadlines
  return .poll endpoint false (if s.jobs.pending then 0 else timeout now wake.min?) s.polled

/-- Bindings in c/lgtk_wl_lean.c, plus a monotone nanosecond clock
and the shared application task and effect interpreter. -/
structure Ops (m : Type → Type) (μ ε ρ τ δ : Type) where
  now : m Instant
  connect : ByteArray → UInt32 → m δ
  close : δ → m Unit
  poll : δ → Bool → UInt32 → m UInt32
  recv : δ → UInt32 → m (Option (ByteArray × UInt32))
  take : δ → UInt32 → m ByteArray
  alloc : δ → UInt64 → UInt32 → m Unit
  write : δ → UInt64 → UInt32 → ByteArray → m Unit
  dispose : δ → UInt64 → m Unit
  send : δ → ByteArray → UInt32 → UInt32 → UInt64 → m UInt32
  jobs : Jobs.Ops m μ ε ρ τ

variable {m : Type → Type} [Monad m]

/-- Interpret one action and report either terminal statistics or the next
state. Native failures unwind directly to the caller's cleanup scope. -/
def perform (ops : Ops m μ ε ρ τ δ) (s : State σ μ ε ρ τ δ lim) :
    m (Result (Sum Stats (State σ μ ε ρ τ δ lim))) := do
  match s.plan (← ops.now) with
  | .error e => return .error e
  | .ok action =>
    let result ← match action with
      | .done stats => return .ok (.inl stats)
      | .advance next => pure next
      | .job work => Jobs.perform ops.jobs work
      | .connect path budget resume => do pure (resume (← ops.connect path budget))
      | .mutate e op next => do
        match op with
        | .alloc key size => ops.alloc e key size
        | .write key offset pixels => ops.write e key offset pixels
        | .dispose key => ops.dispose e key
        pure next
      | .take e size resume => do pure (resume (← ops.take e size))
      | .poll e writing ms resume => do
        let mask ← ops.poll e writing ms
        pure (resume mask (← ops.now))
      | .recv e cap resume => do
        let packet ← ops.recv e cap
        pure (resume packet (← ops.now))
      | .send e segment resume => do
        let n ← ops.send e segment.bytes segment.offset segment.length segment.key
        pure (resume n (← ops.now))
    return Sum.inr <$> result

/-- Cancel remaining work and close the endpoint once. Native close
discards every pending descriptor and both active and draining mappings. -/
def cleanup [MonadFinally m] (ops : Ops m μ ε ρ τ δ) (s : State σ μ ε ρ τ δ lim) : m Unit := do
  try s.jobs.cleanup ops.jobs
  finally if let some endpoint := s.endpoint then ops.close endpoint

end LeanGtk.Wayland.Loop
