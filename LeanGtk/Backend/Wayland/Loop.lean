import LeanGtk.Backend.Jobs
import LeanGtk.Backend.LateQueue
import LeanGtk.Backend.Wayland.Backend
import LeanGtk.Backend.Wayland.History

/-! # Serialized Wayland transport (Plan.md §3.4, §4.10 B-6 through B-9)

Apply a turn's ordered pool operations before sending its immutable bytes.
Never advance the backend with an unfinished batch. The inbound byte and
descriptor FIFOs are independent (Wayland wire format, ancillary data).
Under write pressure or while waiting for a descriptor, retain at most one
displayReply of additional input. The endpoint owns all descriptors and
mappings, including those left over on exceptions.

**The clipboard** (docs/wayland-clipboard-plan.md §5.8). The loop holds the pipe of one read and at most
8 sinks, which are descriptors that other programs gave to be written (`Transfers`). `poll` waits for the
socket, the pipe and all sinks at once. After each poll everything that was ready is served once: the pipe
and the sinks by one call each, then the socket. So nobody waits for anybody else, and a program can read
its own text. As long as only pipes are ready, and nothing of the program is due, the program does not run.
What another program does at a pipe ends one transfer and is never an error of the loop.

**Key repeat.** `poll` sleeps no longer than until the next repeat of a held key. A repeat is made only
right after a `poll` that found nothing to read, even if its time had come before: then one `poll` that does
not wait goes first. So a release that has arrived ends the repeat. After a repeat the other work whose time
has come goes first, so that a program that is slower than its keyboard still gets its timers and tasks.

**Late answers** (`Backend/Jobs.lean`). A host with `Ops.jobs.arrived` ends the present or the next `poll`
from another thread after it has put an answer where `arrived` finds it, and `poll` says nothing about it.
Once the host has answered `.later` for the first time, the loop asks for one answer after every `poll`. If
there was one, the next `poll` does not wait and the loop asks again (`LateEar`). So every message of the
compositor and every pipe is still served between two answers, and nobody looks at the clock for them. A host
that never answers `.later` is never asked.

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
  /-- Make the pipe of a read. Its write end goes out with the batch. -/
  | pipe (key : UInt64)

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
  -- The range of the display output that was left out of `bytes`.
  private gap : Option (Nat × Nat) := none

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

/-- Leave the bytes between `start` and `stop` out. Only a range that has not been reached and that no
descriptor goes with can be left out. Everything after it moves up, with its descriptors. -/
def Batch.cut (b : Batch) (start stop : Nat) : Result Batch := do
  if b.gap.isSome || start < b.offset || stop ≤ start || stop > b.bytes.size ||
      b.anchors.any (fun a => start ≤ a.1 && a.1 < stop) then throw (bad "misplaced selection request")
  return {
    bytes := DataDevice.without start stop b.bytes,offset := b.offset,gap := some (start,stop)
    anchors := b.anchors.map fun a => if a.1 < start then a else (a.1-(stop-start),a.2)}

/-! ## Transfers of the clipboard -/

/-- A descriptor of a transfer, by its key. -/
inductive Place where
  /-- The pipe of a read. -/
  | pipe (key : UInt64)
  /-- A descriptor that another program reads from. -/
  | sink (key : UInt64)
  deriving DecidableEq, Repr

/-- The read of the clipboard. `Backend.State.reader` is who gets the text. -/
inductive Reading (lim : Limits) where
  | idle
  /-- The write end of the pipe goes with the batch, and has not been sent. -/
  | asked (key : UInt64)
  /-- The owner of the text has the write end. -/
  | flowing (key : UInt64) (data : Transfer.Incoming lim)
  /-- All bytes, or why there is no text. The backend has not been told. -/
  | ended (result : Result ByteArray)

/-- Everything that the loop knows about pipes. -/
structure Transfers (lim : Limits) where
  reading : Reading lim := .idle
  writes : Transfer.Sinks lim := {}
  /-- The number of the bit in the answer of `poll`, for every open sink. -/
  slots : List (UInt64 × UInt32) := []
  /-- What the last poll found ready. Each is served once before the next poll. -/
  due : List Place := []
  /-- Transfers that have ended. These descriptors are closed before anything else is done. -/
  closing : List Place := []
  /-- The key of the last pipe. The top bit is set, so it is no key of a pool. -/
  lastPipe : UInt64 := 0x8000000000000000
  /-- The key of the last sink. -/
  lastSink : UInt64 := 0

namespace Transfers

/-- No transfer waits for another program. -/
def quiet (t : Transfers lim) : Bool :=
  t.writes.entries.isEmpty && !(t.reading matches .flowing ..)

/-- The first time at which an open transfer ends at the latest. -/
def latest (t : Transfers lim) : Option Nat :=
  match t.reading with
  | .flowing _ data => (data.latest :: t.writes.earliest.toList).min?
  | _ => t.writes.earliest

private def bit (slot : UInt32) : UInt32 := 16 <<< slot

/-- The bits that `poll` may answer: those of the socket, and those of the open transfers. -/
def watched (t : Transfers lim) : UInt32 :=
  t.slots.foldl (fun mask x => mask ||| bit x.2) (if t.reading matches .flowing .. then 15 else 7)

/-- What an answer of `poll` says to serve. -/
def ready (t : Transfers lim) (mask : UInt32) : List Place :=
  (match t.reading with
    | .flowing key _ => if mask &&& 8 != 0 then [.pipe key] else []
    | _ => []) ++
  t.slots.filterMap fun x => if mask &&& bit x.2 != 0 then some (.sink x.1) else none

/-- The backend wants no text any more, because the window has ended. -/
def abandon (t : Transfers lim) : Transfers lim :=
  match t.reading with
  | .idle => t
  | .asked key | .flowing key _ => {t with reading := .idle,closing := t.closing ++ [.pipe key]}
  | .ended _ => {t with reading := .idle}

/-- The write end has been sent with the bytes of this segment. The time of the read starts. -/
def asked (t : Transfers lim) (key : UInt64) (now : Instant) : Transfers lim :=
  match t.reading with
  | .asked own => if key == own then {t with reading := .flowing own (.start lim now)} else t
  | _ => t

/-- The event of a read for an answer of the pipe. No bytes at all are the end of the text. -/
def event : Result (Option ByteArray) → Transfer.Incoming.Event
  | .ok none => .idle
  | .ok (some bytes) => if bytes.isEmpty then .stop else .bytes bytes
  | .error why => .failed why

/-- The pipe has answered. The match takes the state apart, so that nobody else holds the buffer when it
grows. -/
def poured (t : Transfers lim) (answer : Result (Option ByteArray)) (now : Instant) : Transfers lim :=
  match t with
  | ⟨.flowing key data,writes,slots,due,closing,lastPipe,lastSink⟩ =>
    match data.step now (event answer) with
    | .more next => ⟨.flowing key next,writes,slots,due,closing,lastPipe,lastSink⟩
    | .done text => ⟨.ended (.ok text),writes,slots,due,closing ++ [.pipe key],lastPipe,lastSink⟩
    | .refused why => ⟨.ended (.error why),writes,slots,due,closing ++ [.pipe key],lastPipe,lastSink⟩
  | t => t

/-- Why a write to another program failed. 32 is `EPIPE`: the reader has gone. -/
def gone (errno : UInt32) : Error := .protocol "Wayland" s!"clipboard reader, error {errno}"

private def shut (t : Transfers lim) (key : UInt64) : Transfers lim :=
  {t with slots := t.slots.filter (·.1 != key),closing := t.closing ++ [.sink key]}

/-- A sink did this. If its write ended without the whole text, the reason comes back. -/
def drained (t : Transfers lim) (key : UInt64) (e : Transfer.Outgoing.Event) (now : Instant) :
    Transfers lim × List Error :=
  match t.writes.step key now e with
  | none => (t,[])
  | some (writes,none) => ({t with writes},[])
  | some (writes,some (.ok ())) => ({t with writes}.shut key,[])
  | some (writes,some (.error why)) => ({t with writes}.shut key,[why])

/-- End every transfer whose latest time has come. The reasons are those of the writes. The backend counts
that of the read. -/
def expire (t : Transfers lim) (now : Instant) : Transfers lim × List Error :=
  let t : Transfers lim := match t.reading with
    | .flowing key data => if data.expired now then
        {t with reading := .ended (.error Transfer.late),closing := t.closing ++ [.pipe key]} else t
    | _ => t
  let (writes,late) := t.writes.expire now
  ({t with
    writes,slots := t.slots.filter fun x => !late.contains x.1
    closing := t.closing ++ late.map Place.sink},late.map fun _ => Transfer.late)

/-- Why no further sink can be opened. -/
def full (t : Transfers lim) : Option Error :=
  if t.writes.entries.length ≥ 8 || t.lastSink == 0xffffffffffffffff then
    some (.protocol "Wayland" "more than 8 clipboard readers at once")
  else none

/-- The descriptor of a reader has become the sink of the next key. -/
def opened (t : Transfers lim) (slot : UInt32) (payload : Clipboard.Payload lim) (now : Instant)
    (grant : Option Transfer.Grant := none) :
    Transfers lim × List Error :=
  let key := t.lastSink+1
  let t := {t with lastSink := key}
  match t.writes.add key payload now grant with
  | .ok writes => ({t with writes,slots := t.slots ++ [(key,slot)]},[])
  | .error why => ({t with closing := t.closing ++ [.sink key]},[why])

end Transfers

/-! ## Pools and batches -/

private structure Pools where
  latest : Nat := 0
  live : List (UInt64 × Nat) := []

private def poolKey (h : Registry.Handle "wl_shm_pool") : Result UInt64 := do
  let key := h.generation.toUInt64
  -- Keys with the top bit are pipes.
  if h.generation == 0 || key.toNat != h.generation || key ≥ 0x8000000000000000 then
    throw (bad "invalid generation")
  return key

-- The native work of a turn so far.
private structure Draft (lim : Limits) where
  pools : Pools
  transfers : Transfers lim
  actions : Array Mutation := #[]
  anchors : Array (Nat × UInt64) := #[]

private def Draft.add (budget : Nat) (d : Draft lim) (op : Operation) : Result (Draft lim) := do
  match op with
  | .allocate handle size offset =>
    let key ← poolKey handle
    if handle.generation ≤ d.pools.latest || d.pools.live.length ≥ 2 then throw (bad "invalid new pool")
    if size == 0 || size > 0x7fffffff || d.pools.live.foldl (fun n p => n+p.2) size > budget then
      throw (bad "pool budget exceeded")
    return {d with
      pools := ⟨handle.generation,(key,size)::d.pools.live⟩
      actions := d.actions.push (.alloc key size.toUInt32)
      anchors := d.anchors.push (offset,key)}
  | .write handle offset pixels =>
    let key ← poolKey handle
    let some size := d.pools.live.lookup key | throw (bad "unknown mapping")
    if pixels.isEmpty || offset + pixels.size > size then throw (bad "invalid write range")
    return {d with actions := d.actions.push (.write key offset.toUInt32 pixels)}
  | .dispose handle =>
    let key ← poolKey handle
    if (d.pools.live.lookup key).isNone || d.anchors.any (·.2 == key) then
      throw (bad "invalid pool disposal")
    return {d with
      pools := {d.pools with live := d.pools.live.eraseP (·.1 == key)}
      actions := d.actions.push (.dispose key)}
  | .receive offset =>
    let last := d.transfers.lastPipe
    if !(d.transfers.reading matches .idle) || last == 0xffffffffffffffff then
      throw (bad "a second read of the clipboard")
    return {d with
      transfers := {d.transfers with reading := .asked (last+1),lastPipe := last+1}
      actions := d.actions.push (.pipe (last+1))
      anchors := d.anchors.push (offset,last+1)}

private def prepare (pools : Pools) (transfers : Transfers lim) (budget : Nat) (ops : Array Operation)
    (display : ByteArray) : Result (Draft lim × Batch) := do
  let d ← ops.toList.foldlM (Draft.add budget) {pools,transfers}
  return (d,← batch display d.anchors.toList)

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
  /-- Commands that were refused, or that this driver cannot carry out, and transfers of the clipboard
  that failed. They do not end the run. A read counts once if the program or the field got no text: there was
  nothing to read, the owner failed or took too long, or the bytes were too many or no UTF-8. A text for
  another program counts once if that program did not take all of it: it went away, it took longer than
  `Limits.activationWindow`, its descriptor could not be written, or 8 others were being served. A text
  that is still being taken when the run ends is not counted. At the end the late answers that no effect
  waited for, and the effects over the limit, are added (`Jobs.State.refused`). -/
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
  /-- Close one descriptor of the clipboard. -/
  | close (endpoint : δ) (place : Place) (next : α)
  /-- Read the pipe once. `ok none` is nothing now, `ok (some empty)` the end. -/
  | pipeRead (endpoint : δ) (key : UInt64) (cap : UInt32)
      (resume : Result (Option ByteArray) → Instant → α)
  /-- The oldest descriptor becomes the sink of this key. The answer is its slot, or the error of the
  system, after which the descriptor is closed. -/
  | sink (endpoint : δ) (key : UInt64) (resume : Except UInt32 UInt32 → Instant → α)
  /-- Write these bytes once. The answer is how many were taken, or the error of the system. -/
  | sinkWrite (endpoint : δ) (key : UInt64) (data : ByteArray) (offset length : UInt32)
      (resume : Except UInt32 UInt32 → Instant → α)
  | send (endpoint : δ) (segment : Segment) (resume : UInt32 → Instant → α)
  | job (work : Jobs.Work Unit μ ε ρ τ α)
  | advance (next : α)
  | done (stats : Stats)

private inductive Ready where
  | wait | read | write | woke
  /-- Nothing is there to read, and the held key repeats now. -/
  | again
  deriving DecidableEq

/-- The state keeps one unacknowledged native operation at a time. -/
structure State (σ μ ε ρ τ δ : Type) (lim : Limits) where
  private mk ::
  private cfg : Config μ lim
  private endpoint : Option δ := none
  private backend : Backend.State σ μ ε ρ lim
  private out : Output μ ε
  private pools : Pools := {}
  /-- The pipes of the clipboard. -/
  transfers : Transfers lim := {}
  /-- The descriptor of a `send` was opened or closed, and the backend has not been told. -/
  private handled : Bool := false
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
  -- When to look at the tasks again. It stands still while only pipes are ready.
  private jobAt : Option Instant := none
  private preferReply : Bool := false
  -- Whether the host is to be asked for a late answer before the next wait.
  private ear : LateEar := .asleep
  -- A repeat was made since the program last got the time by itself.
  private repeated : Bool := false
  private now : Instant := 0
  private startup : Option Instant := none
  private writeUntil : Option Instant := none
  private fdUntil : Option Instant := none
  private stopAt : Option Instant := none
  -- A selection request that was left out, until the backend has been told.
  private denied : Option Backend.SelectionClaim := none
  stats : Stats := {}

/-- Validate the explicit Linux Unix socket grant before opening the endpoint. `asks` tells which effects are
questions to the authentication service: after one the program gets no keys for a while (`Authentication.Hold`).
`held`: an earlier run ended in that time, so this one begins in it. -/
def start (p : Program σ μ ε ρ) (cfg : Config μ lim) (mode : Runtime.Mode μ := .ordinary)
    (asks : ε → Bool := fun _ => false)
    (held : Bool := false) : Result (State σ μ ε ρ τ δ lim) := do
  if !cfg.path.startsWith "/" || cfg.path.utf8ByteSize > 107 || cfg.path.contains (Char.ofNat 0) then
    throw (.invalidArgument "invalid Wayland socket path")
  if cfg.poolBudget == 0 || cfg.poolBudget > 0xffffffff then
    throw (.invalidArgument "invalid Wayland pool budget")
  let (backend,out) ← Backend.start p {cfg.backend with clipboard := true} mode 0 asks held
  let (d,bytes) ← prepare {} {} cfg.poolBudget backend.session.operations out.display
  return {cfg,backend,out,pools := d.pools,transfers := d.transfers,mutations := d.actions.toList,batch := bytes}

/-- Why the Wayland driver does not carry out an accepted command. Text that is dragged inside the
window is the runtime's own work. The clipboard is the work of the backend, which counts what it refuses
in `Backend.State.refused`. -/
def declined (r : Commands.Receipt μ ε) : Option Error :=
  match r.request with
  | .privileged _ (.startDrag _) | .privileged _ (.clipboardWrite _) => none
  | .privileged .. | .announce _ => some (.unsupported "Wayland desktop services")
  | _ => none

/-- Take over the result of one backend step: its bytes, its work and its diagnostics. The first
error that is not the refusal of a command ends the loop. Refused commands are only counted. What the
backend itself refused is counted by the caller, as in the macOS loop. -/
def State.install (s : State σ μ ε ρ τ δ lim)
    (result : Backend.State σ μ ε ρ lim × Output μ ε) : Result (State σ μ ε ρ τ δ lim) := do
  let (backend,out) := result
  let outputs := out.outputs.toList
  if let e::_ := outputs.flatMap (·.failures) then throw e
  let work := outputs.flatMap (Jobs.commands ())
  let refused := outputs.flatMap fun o => o.refusals ++ o.records.filterMap declined
  let transfers := if backend.reader.isNone then s.transfers.abandon else s.transfers
  let (d,bytes) ← prepare s.pools transfers s.cfg.poolBudget backend.session.operations out.display
  let writeUntil := if bytes.next.isSome then some (s.now+stall) else none
  let fdUntil := if backend.descriptor.isSome then some (s.now+stall) else none
  return {s with backend,out,batch := bytes,work,writeUntil,fdUntil,ready := .wait
                 pools := d.pools,transfers := d.transfers,mutations := d.actions.toList
                 stats := s.stats.refuse refused}

private def State.refuse (s : State σ μ ε ρ τ δ lim) (reasons : List Error) : State σ μ ε ρ τ δ lim :=
  {s with stats := s.stats.refuse reasons}

-- Count what the backend refused in this turn, then take over the rest.
private def State.follow (s : State σ μ ε ρ τ δ lim)
    (next : Backend.State σ μ ε ρ lim × Output μ ε) : Result (State σ μ ε ρ τ δ lim) :=
  (s.refuse next.1.refused).install next

private def State.step (s : State σ μ ε ρ τ δ lim) (input : HostInput μ ρ) :
    Result (State σ μ ε ρ τ δ lim) := do
  s.follow (← Backend.step s.backend input)

private def State.sent (s : State σ μ ε ρ τ δ lim) (count : UInt32) (sample : Instant) :
    Result (State σ μ ε ρ τ δ lim) := do
  let now := max s.now sample
  let bytes ← s.batch.sent count
  let writeUntil := if bytes.next.isNone then none
    else if count == 0 then s.writeUntil else some (now+stall)
  let uploaded := if bytes.next.isNone then s.out.uploaded else 0
  let first := uploaded != 0 && s.stats.frames == 0
  return {s with
    now,batch := bytes,writeUntil
    transfers := if count == 0 then s.transfers
      else s.batch.next.elim s.transfers fun segment => s.transfers.asked segment.key now
    ready := .wait,preferWrite := false
    stats.frames := s.stats.frames+uploaded
    startup := if first then none else s.startup
    stopAt := if first then s.cfg.stopAfter.map (now+·) else s.stopAt}

/-- The claim whose selection request begins in this segment, if its approval is missing or has ended at the
time of the loop. Once the first byte of the request has been taken the compositor gets the rest of it. As
long as no byte was taken, every new attempt is checked again. -/
def State.blocked (s : State σ μ ε ρ τ δ lim) (segment : Segment) : Option Backend.SelectionClaim :=
  if s.batch.gap.isSome then none
  else s.backend.claims.find? fun c =>
    s.batch.offset ≤ c.frame.start && c.frame.start < s.batch.offset+segment.length.toNat &&
      !(s.backend.claimGrant c).any fun g => s.now ≤ g.deadline

/-- Why a copy that the program was allowed to make has not changed the clipboard. -/
def unapproved : Error := .protocol "Wayland" "clipboard activation missing or expired"

/-- Leave the selection request out of the batch, whole, and count it as refused. If nothing else was left
to send, the batch has gone. -/
private def State.deny (s : State σ μ ε ρ τ δ lim) (c : Backend.SelectionClaim) :
    Result (State σ μ ε ρ τ δ lim) := do
  let bytes ← s.batch.cut c.frame.start c.frame.stop
  let over := bytes.next.isNone
  let uploaded := if over then s.out.uploaded else 0
  let first := uploaded != 0 && s.stats.frames == 0
  let s := s.refuse [unapproved]
  return {s with
    batch := bytes,denied := some c,ready := .wait
    writeUntil := if over then none else s.writeUntil
    stats.frames := s.stats.frames+uploaded
    startup := if first then none else s.startup
    stopAt := if first then s.cfg.stopAfter.map (s.now+·) else s.stopAt}

private def State.eof (s : State σ μ ε ρ τ δ lim) : Result (State σ μ ε ρ τ δ lim) := do
  if s.batch.next.isSome then throw (bad "disconnect with pending write")
  if s.backend.descriptor.isSome || s.depth != 0 || s.out.readLimit < lim.displayReply then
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

/-! ## What the pipes answer -/

-- The state without its transfers. The caller then holds the only reference to the buffer of the read.
@[noinline] private def State.part (s : State σ μ ε ρ τ δ lim) : Transfers lim × State σ μ ε ρ τ δ lim :=
  (s.transfers,{s with transfers := {}})

private def State.poured (s : State σ μ ε ρ τ δ lim) (answer : Result (Option ByteArray))
    (sample : Instant) : State σ μ ε ρ τ δ lim :=
  let (t,s) := s.part
  let now := max s.now sample
  let transfers := t.poured answer now
  {s with now,transfers}

private def State.settle (s : State σ μ ε ρ τ δ lim) (next : Transfers lim × List Error) :
    State σ μ ε ρ τ δ lim :=
  {s.refuse next.2 with transfers := next.1}

/-- A sink is offered at most 64 KiB per call. Reject impossible counts even
when the payload still contains that many bytes. The outgoing transfer
also rejects counts larger than the remaining suffix. -/
def Transfers.writeEvent : Except UInt32 UInt32 → Transfer.Outgoing.Event
  | .ok count => if count.toNat > 65536 then
      .failed (.invalidArgument "clipboard write count exceeds the offered chunk")
    else .wrote count.toNat
  | .error errno => .failed (Transfers.gone errno)

private def State.drained (s : State σ μ ε ρ τ δ lim) (key : UInt64) (answer : Except UInt32 UInt32)
    (sample : Instant) : State σ μ ε ρ τ δ lim :=
  let s := {s with now := max s.now sample}
  s.settle (s.transfers.drained key (Transfers.writeEvent answer) s.now)

private def State.opened (s : State σ μ ε ρ τ δ lim) (payload : Clipboard.Payload lim)
    (answer : Except UInt32 UInt32) (sample : Instant) : Result (State σ μ ε ρ τ δ lim) := do
  let s := {s with now := max s.now sample,depth := s.depth-1,handled := true}
  match answer with
  | .ok slot =>
    if slot ≥ 8 || s.transfers.slots.any (·.2 == slot) then throw (bad "invalid sink")
    return s.settle (s.transfers.opened slot payload s.now s.backend.sinkGrant)
  | .error errno => return s.refuse [Transfers.gone errno]

private def State.discarded (s : State σ μ ε ρ τ δ lim) (why : List Error) : State σ μ ε ρ τ δ lim :=
  {s.refuse why with depth := s.depth-1,handled := true}

/-- The backend goes on after the descriptor of a `send`. -/
private def State.serve (s : State σ μ ε ρ τ δ lim) : Result (State σ μ ε ρ τ δ lim) := do
  State.follow {s with handled := false} (← Backend.served s.backend)

/-- The backend gets the end of a read. -/
def State.paste (s : State σ μ ε ρ τ δ lim) (result : Result ByteArray) :
    Result (State σ μ ε ρ τ δ lim) := do
  State.follow {s with transfers.reading := .idle} (← Backend.pasted s.backend result)

/-- The backend ends the source that was never selected. A later copy that only gave this source a new text is
lost with it, and is counted too. -/
def State.release (s : State σ μ ε ρ τ δ lim) (c : Backend.SelectionClaim) :
    Result (State σ μ ε ρ τ δ lim) := do
  let lost := s.backend.session.clipboard.source.any (·.handle == c.frame.source) &&
    s.backend.copyGrant.map (·.token) != c.grant.map (·.token)
  State.follow {s with denied := none,stats := s.stats.refuse (if lost then [unapproved] else [])}
    (← Backend.denied s.backend c.frame.source)

/-- The backend repeats the held key. -/
def State.again (s : State σ μ ε ρ τ δ lim) : Result (State σ μ ε ρ τ δ lim) := do
  State.follow {s with repeated := true} (← Backend.repeated s.backend s.now)

-- `wake` is the next time at which the program has something to do, `job` the next look at its tasks, and
-- `beat` the next repeat of the held key. An answer that is only about pipes does not run the program
-- before that.
private def State.polled (s : State σ μ ε ρ τ δ lim) (wake job beat : Option Instant) (mask : UInt32)
    (sample : Instant) : Result (State σ μ ε ρ τ δ lim) := do
  let s := {s with now := max s.now sample,jobAt := job,ear := s.ear.heard s.jobs.deferred}
  let write := mask &&& 2 != 0
  let read := mask &&& 1 != 0
  let lost := mask &&& 4 != 0
  if mask &&& ~~~s.transfers.watched != 0 || (write && s.batch.next.isNone) then
    throw (bad "invalid poll response")
  if lost && !read then return ← s.eof
  let s := {s with transfers.due := s.transfers.ready mask}
  if write && !lost && (!read || s.preferWrite || s.capacity == 0) then
    return {s with ready := .write}
  if read then
    if s.capacity == 0 then throw (bad "staged input exhausted")
    return {s with ready := .read}
  let due := wake.any (· ≤ s.now)
  if beat.any (· ≤ s.now) && !(due && s.repeated) then return {s with ready := .again}
  return {s with ready := if s.transfers.quiet || due then .woke else .wait}

private def State.clock (s : State σ μ ε ρ τ δ lim) : Result (State σ μ ε ρ τ δ lim) := do
  let s := {s with probed := false,jobAt := none,repeated := false}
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
  State.follow {s with depth := s.depth-1} (← Backend.keymap s.backend bytes)

/-- The first byte spends the original approval. Backpressure leaves
the offset at zero, so the next attempt needs the same check. -/
def writeAllowed (o : Transfer.Outgoing lim) (now : Instant) : Bool :=
  o.grant.any fun g => o.offset != 0 || now ≤ g.deadline

-- Serve one thing that the last poll found ready. It may have ended since.
private def State.turn (s : State σ μ ε ρ τ δ lim) (endpoint : δ) :
    Place → Action δ μ ε ρ τ (Result (State σ μ ε ρ τ δ lim))
  | .pipe key => match s.transfers.reading with
    | .flowing own _ => if key == own then
        .pipeRead endpoint key 65536 fun answer sample => .ok (s.poured answer sample) else .advance (.ok s)
    | _ => .advance (.ok s)
  | .sink key => match s.transfers.writes.find key with
    | none => .advance (.ok s)
    | some o =>
      if o.payload.bytes.size > 0xffffffff then
        .advance (.ok (s.settle (s.transfers.drained key
          (.failed (.unsupported "a clipboard text of 4 GiB")) s.now)))
      else if o.remaining == 0 then .advance (.ok (s.drained key (.ok 0) s.now))
      else if !writeAllowed o s.now then
        .advance (.ok (s.settle (s.transfers.drained key
          (.failed (.protocol "Wayland" "clipboard activation missing or expired")) s.now)))
      else .sinkWrite endpoint key o.payload.bytes o.offset.toUInt32 (min 65536 o.remaining).toUInt32
        fun answer sample => .ok (s.drained key answer sample)

-- The descriptor of a `send` has arrived. An empty text needs no write: the reader sees the end.
private def State.answer (s : State σ μ ε ρ τ δ lim) (endpoint : δ) (payload : Clipboard.Payload lim) :
    Action δ μ ε ρ τ (Result (State σ μ ε ρ τ δ lim)) :=
  if payload.bytes.isEmpty then .take endpoint 0 fun _ => .ok (s.discarded [])
  else match s.transfers.full with
    | some why => .take endpoint 0 fun _ => .ok (s.discarded [why])
    | none => .sink endpoint (s.transfers.lastSink+1) (s.opened payload)

-- The rest of `plan`, when nothing is to be sent, closed or taken. `limits` are the times that end the run
-- or a transfer.
private def State.idle (s : State σ μ ε ρ τ δ lim) (endpoint : δ) (limits : List Instant) :
    Action δ μ ε ρ τ (Result (State σ μ ε ρ τ δ lim)) :=
  if s.out.more then .advance (s.step .pump)
  else if let .ended result := s.transfers.reading then .advance (s.paste result)
  else if let some c := s.denied then .advance (s.release c)
  else if s.stopAt.any (· ≤ s.now) then
    .advance (State.step {s with stopAt := none,staged := none} (.native (.window .closed)))
  else if s.ready == .again then .advance s.again
  else if let some input := s.staged then .advance (State.step {s with staged := none} input)
  else if !s.probed && s.jobs.running then
    .job (s.jobs.probe fun jobs => .ok {s with jobs,probed := true})
  else if s.ear == .woken then
    .job (s.jobs.arrive fun jobs more => .ok {s with jobs,ear := .asked more})
  else if !s.received.isEmpty || (s.ready == .woke) || (s.preferReply && s.jobs.pending) then
    .advance s.clock
  else
    let job := if s.jobs.running then some (s.jobAt.getD (s.now+2000000)) else none
    let wake := [job,s.stopAt,s.out.wakeAt].reduceOption
    let beat := s.backend.repeatAt
    .poll endpoint false (if s.jobs.pending || s.ear == .more then 0
        else timeout s.now (beat.toList ++ (wake ++ limits)).min?)
      (s.polled (if s.jobs.pending then some s.now else wake.min?) job beat)

/-- Select one native operation or one backend transition. Take a descriptor
before any later message. Close what has ended first, end what is late, then serve
every pipe that the last poll found ready, once, before the socket. Write pressure can stage reads, but no later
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
  if let place::closing := s.transfers.closing then
    return .close endpoint place (.ok {s with transfers.closing := closing})
  if let op::rest := s.mutations then
    return .mutate endpoint op (.ok {s with mutations := rest})
  if s.transfers.latest.any (· ≤ now) then return .advance (.ok (s.settle (s.transfers.expire now)))
  if let place::due := s.transfers.due then
    return State.turn {s with transfers.due := due} endpoint place
  let limits := deadlines ++ s.transfers.latest.toList
  if s.ready = .read then
    return .recv endpoint s.capacity.toUInt32 s.recv
  if let some segment := s.batch.next then
    if s.ready = .write then
      if let some c := s.blocked segment then return .advance (s.deny c)
      return .send endpoint segment s.sent
    return .poll endpoint true (timeout now limits.min?) (s.polled none s.jobAt none)
  if let cmd::rest := s.work then
    return .job (← s.jobs.issue cmd fun jobs => .ok {s with jobs,work := rest})
  if let some code := s.out.exit then
    return .done {s.stats with
      code,refused := s.stats.refused + s.jobs.refused,refusal := s.stats.refusal <|> s.jobs.refusal}
  if let some what := s.backend.descriptor then
    if s.handled then return .advance s.serve
    if let .keymap size := what then
      if size > 262144 then throw (bad "keymap exceeds native limit")
    if s.depth == 0 then return .poll endpoint false (timeout now limits.min?) (s.polled none s.jobAt none)
    return match what with
      | .keymap size => .take endpoint size.toUInt32 s.take
      | .discard => .take endpoint 0 fun _ => .ok (s.discarded [])
      | .sink payload => s.answer endpoint payload
  return s.idle endpoint limits

/-- With nothing left to send and no descriptor on its way, the loop waits only if it has asked for late
answers since the last wait. After an answer it does not wait, but looks at the socket and asks again. So an
answer after the last question finds the loop before or in its next `poll`, which the host then ends. -/
theorem State.plan_hears (s : State σ μ ε ρ τ δ lim) (t : Instant) {e : δ} {w : Bool} {ms : UInt32} {resume}
    (h : s.plan t = .ok (.poll e w ms resume)) :
    s.batch.next.isSome = true ∨ s.backend.descriptor.isSome = true ∨
      (s.ear ≠ .woken ∧ (s.ear = .more → ms = 0)) := by
  cases sending : s.batch.next with
  | some => exact .inl rfl
  | none =>
  cases coming : s.backend.descriptor with
  | some => exact .inr (.inl rfl)
  | none =>
  refine .inr (.inr ?_)
  simp only [State.plan,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw,sending,coming] at h
  split at h
  case h_2 => cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h
  · have h := Except.ok.inj h
    simp only [State.turn] at h
    repeat' split at h
    all_goals cases h
  split at h; · cases h
  split at h
  · split at h <;> cases h
  split at h; · cases h
  have h := Except.ok.inj h
  unfold State.idle at h
  dsimp only at h
  iterate 8
    split at h
    · cases h
  rename_i quiet
  split at h
  · cases h
  cases h
  refine ⟨fun x => quiet (by rw [x]; rfl),fun x => ?_⟩
  simp [x]

/-- The approved user actions of the window, with the start of the clock that dates them. For a host that
decides about effects (`Backend.State.presses`). -/
def State.presses (s : State σ μ ε ρ τ δ lim) : Option (Instant × Activation.State) := s.backend.presses

/-- Bindings in c/lgtk_wl_lean.c, plus a monotone nanosecond clock
and the shared application task and effect interpreter. -/
structure Ops (m : Type → Type) (μ ε ρ τ δ : Type) where
  now : m Instant
  connect : ByteArray → UInt32 → m δ
  close : δ → m Unit
  /-- With `jobs.arrived`, another thread must be able to end this wait and the next one after it has handed
  over an answer. That has no bit in the mask. -/
  poll : δ → Bool → UInt32 → m UInt32
  recv : δ → UInt32 → m (Option (ByteArray × UInt32))
  take : δ → UInt32 → m ByteArray
  alloc : δ → UInt64 → UInt32 → m Unit
  write : δ → UInt64 → UInt32 → ByteArray → m Unit
  dispose : δ → UInt64 → m Unit
  send : δ → ByteArray → UInt32 → UInt32 → UInt64 → m UInt32
  jobs : Jobs.Ops m μ ε ρ τ
  /-- Make the pipe of a read under a new key with the top bit. `send` takes its write end by this key. -/
  pipe : δ → UInt64 → m Unit
  /-- `ok none` is nothing now, `ok (some empty)` the end. A failed call ends the read, not the run. -/
  pipeRead : δ → UInt64 → UInt32 → m (Result (Option ByteArray))
  pipeDrop : δ → UInt64 → m Unit
  /-- The oldest descriptor becomes the sink of a new key and gets a slot, or it is closed. -/
  sink : δ → UInt64 → m (Except UInt32 UInt32)
  sinkWrite : δ → UInt64 → ByteArray → UInt32 → UInt32 → m (Except UInt32 UInt32)
  sinkClose : δ → UInt64 → m Unit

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
        | .pipe key => ops.pipe e key
        pure next
      | .close e place next => do
        match place with
        | .pipe key => ops.pipeDrop e key
        | .sink key => ops.sinkClose e key
        pure next
      | .pipeRead e key cap resume => do
        let answer ← ops.pipeRead e key cap
        pure (resume answer (← ops.now))
      | .sink e key resume => do
        let answer ← ops.sink e key
        pure (resume answer (← ops.now))
      | .sinkWrite e key data offset length resume => do
        let answer ← ops.sinkWrite e key data offset length
        pure (resume answer (← ops.now))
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

/-- The same state without its transfers, enough for `cleanup`. A driver that keeps the last state for its
cleanup keeps this one: a second reference to an open read copies its buffer at every chunk. -/
def State.calm (s : State σ μ ε ρ τ δ lim) : State σ μ ε ρ τ δ lim :=
  {s with transfers := {lastPipe := s.transfers.lastPipe,lastSink := s.transfers.lastSink}}

/-- The program gets no keys at the moment (`Authentication.Hold`). A driver that ends here begins its next run that
way (`start`, `held`). -/
def State.holding (s : State σ μ ε ρ τ δ lim) : Bool := s.backend.keys.holding

/-- Cancel remaining work and close the endpoint once. Native close
discards every pending descriptor and both active and draining mappings. -/
def cleanup [MonadFinally m] (ops : Ops m μ ε ρ τ δ) (s : State σ μ ε ρ τ δ lim) : m Unit := do
  try s.jobs.cleanup ops.jobs
  finally if let some endpoint := s.endpoint then ops.close endpoint

/-! ## What becomes of every descriptor

A model of the endpoint in `c/lgtk_wl_lean.c`, as far as it owns descriptors. `Desk.Allows` is what the
native code accepts, and `Desk.Gives` every answer that it can give. The socket itself is not in it. -/

/-- A descriptor of this process, by where it came from. -/
inductive Fd where
  /-- The one that arrived after so many others. -/
  | received (n : Nat)
  /-- The memory of a pool. The compositor gets a duplicate, and this one stays until `dispose`. -/
  | pool (key : UInt64)
  /-- The two ends of the pipe of a read. -/
  | reader (key : UInt64)
  | writer (key : UInt64)
  deriving DecidableEq, Repr

/-- The descriptors that the endpoint owns, and what became of the others. -/
structure Desk where
  /-- Received and not used yet, oldest first. -/
  queue : List Nat := []
  pools : List UInt64 := []
  /-- The memory that is mapped for them, each with its size in bytes. -/
  mapped : List (UInt64 × Nat) := []
  /-- The pipe, and whether its write end is still here. -/
  pipe : Option (UInt64 × Bool) := none
  /-- The sinks, each with the number of its descriptor. -/
  sinks : List (UInt64 × Nat) := []
  count : Nat := 0
  lastPool : Nat := 0
  lastPipe : Nat := 0
  lastSink : Nat := 0
  /-- Every descriptor that was made or received, in order. -/
  made : List Fd := []
  /-- Every `close`, in order. -/
  closed : List Fd := []
  /-- Every descriptor that was sent to the compositor, in order. -/
  handed : List Fd := []

namespace Desk

private def ends : Option (UInt64 × Bool) → List Fd
  | none => []
  | some (key,true) => [.reader key,.writer key]
  | some (key,false) => [.reader key]

/-- The descriptors that are open now. -/
def held (d : Desk) : List Fd :=
  d.queue.map .received ++ d.pools.map .pool ++ ends d.pipe ++ d.sinks.map fun x => .received x.2

/-- What closing the endpoint does. -/
def finish (d : Desk) : Desk :=
  {d with queue := [],pools := [],mapped := [],pipe := none,sinks := [],closed := d.closed ++ d.held}

/-- The native code accepts this work on a pool or a new pipe. -/
def Accepts (d : Desk) : Mutation → Prop
  | .alloc key _ => d.lastPool < key.toNat ∧ key.toNat < 2^63 ∧ d.pools.length < 2
  | .write key _ _ => key ∈ d.pools
  | .dispose key => key ∈ d.pools
  | .pipe key => d.pipe = none ∧ d.lastPipe < key.toNat ∧ 2^63 ≤ key.toNat

/-- The place is open. -/
def Has (d : Desk) : Place → Prop
  | .pipe key => ∃ writer, d.pipe = some (key,writer)
  | .sink key => key ∈ d.sinks.map (·.1)

/-- What a piece of work does to the mapped memory. -/
def remap (m : List (UInt64 × Nat)) : Mutation → List (UInt64 × Nat)
  | .alloc key size => (key,size.toNat) :: m
  | .dispose key => m.eraseP (·.1 == key)
  | _ => m

/-- Do it. -/
def mutate (d : Desk) (op : Mutation) : Desk :=
  let d := {d with mapped := remap d.mapped op}
  match op with
  | .alloc key _ => {d with pools := key :: d.pools,lastPool := key.toNat,made := d.made ++ [.pool key]}
  | .write .. => d
  | .dispose key => {d with pools := d.pools.erase key,closed := d.closed ++ [.pool key]}
  | .pipe key => {d with
      pipe := some (key,true),lastPipe := key.toNat,made := d.made ++ [.reader key,.writer key]}

/-- Close a pipe, with its write end if that is still here, or a sink. -/
def close (d : Desk) : Place → Desk
  | .pipe _ => {d with pipe := none,closed := d.closed ++ ends d.pipe}
  | .sink key => {d with
      sinks := d.sinks.filter (·.1 != key)
      closed := d.closed ++ (d.sinks.filter (·.1 == key)).map fun x => .received x.2}

/-- The oldest descriptor is closed. -/
def drop (d : Desk) : Desk :=
  {d with queue := d.queue.tail,closed := d.closed ++ d.queue.head?.toList.map .received}

/-- The oldest descriptor becomes a sink. -/
def serve (d : Desk) (key : UInt64) : Desk :=
  {d with
    queue := d.queue.tail,sinks := d.sinks ++ d.queue.head?.toList.map (key,·),lastSink := key.toNat}

/-- This many descriptors arrive. -/
def receive (d : Desk) (n : Nat) : Desk :=
  {d with
    queue := d.queue ++ List.range' d.count n,count := d.count+n
    made := d.made ++ (List.range' d.count n).map .received}

/-- The first byte of a segment with this key has been sent. The write end of a pipe is closed then. -/
def hand (d : Desk) (key : UInt64) : Desk :=
  if key = 0 then d
  else if d.pipe = some (key,true) then
    {d with pipe := some (key,false),handed := d.handed ++ [.writer key],closed := d.closed ++ [.writer key]}
  else {d with handed := d.handed ++ [.pool key]}

variable {α : Type}

/-- Everything that this action names is open, and there is room for what it makes. -/
def Allows (d : Desk) : Action δ μ ε ρ τ α → Prop
  | .mutate _ op _ => d.Accepts op
  | .close _ place _ => d.Has place
  | .take .. => d.queue ≠ []
  | .sink _ key _ => d.queue ≠ [] ∧ d.sinks.length < 8 ∧ d.lastSink < key.toNat
  | .sinkWrite _ key data offset length _ => d.Has (.sink key) ∧ 0 < length.toNat ∧
      length.toNat ≤ 65536 ∧ offset.toNat + length.toNat ≤ data.size
  | .pipeRead _ key cap _ => d.Has (.pipe key) ∧ 0 < cap.toNat ∧ cap.toNat ≤ 65536
  | .send _ segment _ => segment.key = 0 ∨ segment.key ∈ d.pools ∨ d.pipe = some (segment.key,true)
  | .connect .. | .poll .. | .recv .. | .job _ | .advance _ | .done _ => True

/-- What can come out of the work of a task or an effect, whatever the program does. -/
inductive Yields : Jobs.Work Unit μ ε ρ τ α → α → Prop
  | ready (value : α) : Yields (.ready value) value
  | effect {late : Option (EffectId × (Unit → α))} (payload : ε) (resume : Option ρ → α)
      (reply : Option ρ) : Yields (.effect (late := late) payload resume) (resume reply)
  | later (id : EffectId) (wait : Unit → α) (payload : ε) (resume : Option ρ → α) :
      Yields (.effect (late := some (id,wait)) payload resume) (wait ())
  | launch (job : Task μ) (resume : τ → α) (handle : τ) : Yields (.launch job resume) (resume handle)
  | cancel (handle : τ) (next : α) : Yields (.cancel handle next) next
  | probe (active : List ((Unit × TaskId) × τ)) (resume : Option ((Unit × TaskId) × μ) → α)
      (found : Option ((Unit × TaskId) × μ)) : Yields (.probe active resume) (resume found)
  | arrived (resume : Option (EffectId × Option ρ) → α) (reply : Option (EffectId × Option ρ)) :
      Yields (.arrived resume) (resume reply)

/-- An action has been carried out, with this result and these descriptors. All answers are possible: any
bytes, errors, counts, masks of `poll` and times. -/
inductive Gives (d : Desk) : Action δ μ ε ρ τ α → α → Desk → Prop
  | connect (path : ByteArray) (budget : UInt32) (resume : δ → α) (e : δ) :
      Gives d (.connect path budget resume) (resume e) d
  | mutate (e : δ) (op : Mutation) (next : α) : Gives d (.mutate e op next) next (d.mutate op)
  | close (e : δ) (place : Place) (next : α) : Gives d (.close e place next) next (d.close place)
  | poll (e : δ) (writing : Bool) (ms : UInt32) (resume : UInt32 → Instant → α) (mask : UInt32)
      (now : Instant) : Gives d (.poll e writing ms resume) (resume mask now) d
  | retry (e : δ) (cap : UInt32) (resume : Option (ByteArray × UInt32) → Instant → α) (now : Instant) :
      Gives d (.recv e cap resume) (resume none now) d
  /-- The answer has the length of the whole queue. -/
  | recv (e : δ) (cap : UInt32) (resume : Option (ByteArray × UInt32) → Instant → α) (now : Instant)
      (bytes : ByteArray) (depth : UInt32) (n : Nat) (all : depth.toNat = d.queue.length + n) :
      Gives d (.recv e cap resume) (resume (some (bytes,depth)) now) (d.receive n)
  | take (e : δ) (length : UInt32) (resume : ByteArray → α) (bytes : ByteArray) :
      Gives d (.take e length resume) (resume bytes) d.drop
  | sink (e : δ) (key : UInt64) (resume : Except UInt32 UInt32 → Instant → α) (slot : UInt32)
      (now : Instant) : Gives d (.sink e key resume) (resume (.ok slot) now) (d.serve key)
  | unusable (e : δ) (key : UInt64) (resume : Except UInt32 UInt32 → Instant → α) (errno : UInt32)
      (now : Instant) : Gives d (.sink e key resume) (resume (.error errno) now) d.drop
  | sinkWrite (e : δ) (key : UInt64) (data : ByteArray) (offset length : UInt32)
      (resume : Except UInt32 UInt32 → Instant → α) (answer : Except UInt32 UInt32) (now : Instant) :
      Gives d (.sinkWrite e key data offset length resume) (resume answer now) d
  | pipeRead (e : δ) (key : UInt64) (cap : UInt32)
      (resume : Result (Option ByteArray) → Instant → α) (answer : Result (Option ByteArray))
      (now : Instant) : Gives d (.pipeRead e key cap resume) (resume answer now) d
  | send (e : δ) (segment : Segment) (resume : UInt32 → Instant → α) (n : UInt32) (now : Instant) :
      Gives d (.send e segment resume) (resume n now) (if n = 0 then d else d.hand segment.key)
  | job (work : Jobs.Work Unit μ ε ρ τ α) (r : α) (h : Yields work r) : Gives d (.job work) r d
  | advance (next : α) : Gives d (.advance next) next d

/-! ### The descriptors stay in order -/

-- What the bookkeeping needs: a new key is new.
private structure Fair (d : Desk) : Prop where
  all : (d.closed ++ d.held).Perm d.made
  once : d.made.Nodup
  pools : ∀ key ∈ d.pools, key.toNat ≤ d.lastPool ∧ key.toNat < 2^63
  pipe : ∀ key writer, d.pipe = some (key,writer) → 2^63 ≤ key.toNat
  known : ∀ fd ∈ d.made, match fd with
    | .received n => n < d.count
    | .pool key => key.toNat ≤ d.lastPool
    | .reader key | .writer key => key.toNat ≤ d.lastPipe
  sent : d.handed.Nodup
  own : ∀ fd ∈ d.handed, fd ∈ d.made
  here : ∀ key, d.pipe = some (key,true) → .writer key ∉ d.handed

private theorem Fair.empty : Fair {} := by
  constructor <;> simp [held,ends]

private theorem Fair.mutate {d : Desk} (h : d.Fair) (op : Mutation) (ok : d.Accepts op) :
    (d.mutate op).Fair := by
  cases op with
  | write => exact h
  | alloc key size =>
    obtain ⟨new,low,_⟩ := ok
    have fresh : Fd.pool key ∉ d.made := fun m => by have := h.known _ m; dsimp only at this; omega
    refine ⟨?_,?_,?_,h.pipe,?_,h.sent,fun fd m => List.mem_append_left _ (h.own fd m),h.here⟩
    · refine .trans ?_ (h.all.append_right _)
      rw [List.perm_iff_count]; intro fd
      simp only [Desk.mutate,held,List.count_append,List.map_cons,List.count_cons,List.count_nil]; omega
    · exact List.nodup_append.mpr ⟨h.once,by simp,by
        rintro a m b hb rfl; cases List.mem_singleton.mp hb; exact fresh m⟩
    · intro k m
      rcases List.mem_cons.mp m with rfl|m
      · exact ⟨Nat.le_refl _,low⟩
      · have := h.pools k m; exact ⟨by simp only [Desk.mutate]; omega,this.2⟩
    · intro fd m
      rcases List.mem_append.mp m with m|m
      · have := h.known fd m
        cases fd <;> simp only [Desk.mutate] at this ⊢ <;> omega
      · cases List.mem_singleton.mp m; exact Nat.le_refl _
  | dispose key =>
    have perm : (key :: d.pools.erase key).Perm d.pools := (List.perm_cons_erase ok).symm
    refine ⟨?_,h.once,fun k m => h.pools k (List.mem_of_mem_erase m),h.pipe,h.known,h.sent,h.own,h.here⟩
    refine .trans ?_ h.all
    have := (perm.map Fd.pool).count_eq
    rw [List.perm_iff_count]; intro fd
    have := this fd
    simp only [Desk.mutate,held,List.count_append,List.map_cons,List.count_cons,List.count_nil] at this ⊢; omega
  | pipe key =>
    obtain ⟨none_,new,high⟩ := ok
    have r : Fd.reader key ∉ d.made := fun m => by have := h.known _ m; dsimp only at this; omega
    have w : Fd.writer key ∉ d.made := fun m => by have := h.known _ m; dsimp only at this; omega
    refine ⟨?_,?_,h.pools,?_,?_,h.sent,fun fd m => List.mem_append_left _ (h.own fd m),?_⟩
    · refine .trans ?_ (h.all.append_right _)
      rw [List.perm_iff_count]; intro fd
      simp only [Desk.mutate,held,List.count_append,none_,ends,List.count_nil]; omega
    · exact List.nodup_append.mpr ⟨h.once,by simp,by
        rintro a m b hb rfl
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
        rcases hb with rfl|rfl <;> contradiction⟩
    · intro k b e
      simp only [Desk.mutate,Option.some.injEq,Prod.mk.injEq] at e
      exact e.1 ▸ high
    · intro fd m
      rcases List.mem_append.mp m with m|m
      · have := h.known fd m
        cases fd <;> simp only [Desk.mutate] at this ⊢ <;> omega
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at m
        rcases m with rfl|rfl <;> exact Nat.le_refl _
    · intro k e m
      simp only [Desk.mutate,Option.some.injEq,Prod.mk.injEq,and_true] at e
      exact w (e ▸ h.own _ m)

private theorem Fair.close {d : Desk} (h : d.Fair) (place : Place) : (d.close place).Fair := by
  cases place with
  | pipe key =>
    refine ⟨?_,h.once,h.pools,nofun,h.known,h.sent,h.own,nofun⟩
    refine .trans ?_ h.all
    rw [List.perm_iff_count]; intro fd
    simp only [Desk.close,held,List.count_append,ends,List.count_nil]; omega
  | sink key =>
    refine ⟨?_,h.once,h.pools,h.pipe,h.known,h.sent,h.own,h.here⟩
    refine .trans ?_ h.all
    have := ((List.filter_append_perm (·.1 == key) d.sinks).map fun x => Fd.received x.2).count_eq
    rw [List.perm_iff_count]; intro fd
    have := this fd
    simp only [Desk.close,held,List.count_append,List.map_append,bne] at this ⊢; omega

private theorem head_tail {β : Type} (l : List β) : l.head?.toList ++ l.tail = l := by cases l <;> rfl

private theorem Fair.drop {d : Desk} (h : d.Fair) : d.drop.Fair := by
  refine ⟨?_,h.once,h.pools,h.pipe,h.known,h.sent,h.own,h.here⟩
  refine .trans ?_ h.all
  rw [List.perm_iff_count]; intro fd
  have := congrArg (fun l => List.count fd (l.map Fd.received)) (head_tail d.queue)
  simp only [Desk.drop,held,List.count_append,List.map_append] at this ⊢; omega

private theorem Fair.serve {d : Desk} (h : d.Fair) (key : UInt64) : (d.serve key).Fair := by
  refine ⟨?_,h.once,h.pools,h.pipe,h.known,h.sent,h.own,h.here⟩
  refine .trans ?_ h.all
  rw [List.perm_iff_count]; intro fd
  have := congrArg (fun l => List.count fd (l.map Fd.received)) (head_tail d.queue)
  simp only [Desk.serve,held,List.count_append,List.map_append,List.map_map] at this ⊢
  have same : ((fun x : UInt64 × Nat => Fd.received x.2) ∘ fun x => (key,x)) = Fd.received := rfl
  rw [same]; omega

private theorem Fair.receive {d : Desk} (h : d.Fair) (n : Nat) : (d.receive n).Fair := by
  have old (m : Nat) (hm : Fd.received m ∈ d.made) : m < d.count := h.known _ hm
  refine ⟨?_,?_,h.pools,h.pipe,?_,h.sent,fun fd m => List.mem_append_left _ (h.own fd m),h.here⟩
  · refine .trans ?_ (h.all.append_right _)
    rw [List.perm_iff_count]; intro fd
    simp only [Desk.receive,held,List.count_append,List.map_append]; omega
  · refine List.nodup_append.mpr ⟨h.once,?_,?_⟩
    · exact (List.nodup_range' (step := 1)).map _ fun a b ne e => ne (Fd.received.inj e)
    · rintro a m b hb rfl
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hb
      have := old i m
      have := (List.mem_range'_1.mp hi).1
      omega
  · intro fd m
    rcases List.mem_append.mp m with m|m
    · have := h.known fd m
      cases fd <;> simp only [Desk.receive] at this ⊢ <;> omega
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp m
      exact (List.mem_range'_1.mp hi).2

private theorem Fair.hand {d : Desk} (h : d.Fair) (key : UInt64)
    (ok : key = 0 ∨ (key ∈ d.pools ∧ .pool key ∉ d.handed) ∨ d.pipe = some (key,true)) :
    (d.hand key).Fair := by
  unfold Desk.hand
  split
  · exact h
  split
  · rename_i has
    have mem : Fd.writer key ∈ d.made := h.all.subset (by simp [held,has,ends])
    refine ⟨?_,h.once,h.pools,?_,h.known,?_,?_,by simp⟩
    · refine .trans ?_ h.all
      rw [List.perm_iff_count]; intro fd
      simp only [held,List.count_append,has,ends,List.count_cons,List.count_nil]; omega
    · intro k b e
      simp only [Option.some.injEq,Prod.mk.injEq] at e
      exact e.1 ▸ h.pipe key true has
    · exact List.nodup_append.mpr ⟨h.sent,by simp,by
        rintro a m b hb rfl; cases List.mem_singleton.mp hb; exact h.here key has m⟩
    · intro fd m
      rcases List.mem_append.mp m with m|m
      · exact h.own fd m
      · cases List.mem_singleton.mp m; exact mem
  · rename_i nonzero no
    obtain ⟨has,new⟩ := (ok.resolve_left nonzero).resolve_right no
    have mem : Fd.pool key ∈ d.made := h.all.subset (by simp [held,has])
    refine ⟨h.all,h.once,h.pools,h.pipe,h.known,?_,?_,?_⟩
    · exact List.nodup_append.mpr ⟨h.sent,by simp,by
        rintro a m b hb rfl; cases List.mem_singleton.mp hb; exact new m⟩
    · intro fd m
      rcases List.mem_append.mp m with m|m
      · exact h.own fd m
      · cases List.mem_singleton.mp m; exact mem
    · intro k e m
      rcases List.mem_append.mp m with m|m
      · exact h.here k e m
      · cases List.mem_singleton.mp m

end Desk

/-! ### The loop knows every open descriptor -/

-- What the state of the read says about the pipe.
private def Reading.pipe : Reading lim → Option (UInt64 × Bool)
  | .asked key => some (key,true)
  | .flowing key _ => some (key,false)
  | .idle | .ended _ => none

-- The endpoint and the state agree, when no work on descriptors is left.
private structure Settled (depth : Nat) (live : Pools) (t : Transfers lim)
    (marks : List (Nat × UInt64)) (d : Desk) : Prop where
  fair : d.Fair
  queue : d.queue.length = depth
  pools : d.pools = live.live.map (·.1)
  lastPool : d.lastPool = live.latest
  pipe : d.pipe = t.reading.pipe
  lastPipe : d.lastPipe ≤ t.lastPipe.toNat
  high : 2^63 ≤ t.lastPipe.toNat
  sinks : (d.sinks.map (·.1)).Perm (t.writes.entries.map (·.1))
  lastSink : d.lastSink ≤ t.lastSink.toNat
  low : ∀ key ∈ d.sinks.map (·.1), key.toNat ≤ t.lastSink.toNat
  anchors : ∀ a ∈ marks, (a.2 ∈ d.pools ∧ .pool a.2 ∉ d.handed) ∨ d.pipe = some (a.2,true)
  distinct : (marks.map (·.2)).Nodup

-- `goal` holds after this work, and each part of it can be done.
private def Later (goal : Desk → Prop) : List Mutation → Desk → Prop
  | [],d => goal d
  | op :: ops,d => d.Accepts op ∧ Later goal ops (d.mutate op)

private def Shuts (goal : Desk → Prop) : List Place → Desk → Prop
  | [],d => goal d
  | place :: places,d => d.Has place ∧ Shuts goal places (d.close place)

private theorem Later.push {G H : Desk → Prop} {op : Mutation}
    (one : ∀ d, G d → d.Accepts op ∧ H (d.mutate op)) :
    ∀ (ops : List Mutation) (d : Desk), Later G ops d → Later H (ops ++ [op]) d
  | [],d,h => one d h
  | _ :: ops,_,h => ⟨h.1,Later.push one ops _ h.2⟩

private theorem Later.mono {G H : Desk → Prop} (all : ∀ d, G d → H d) :
    ∀ (ops : List Mutation) (d : Desk), Later G ops d → Later H ops d
  | [],d,h => all d h
  | _ :: ops,_,h => ⟨h.1,Later.mono all ops _ h.2⟩

private theorem Shuts.mono {G H : Desk → Prop} (all : ∀ d, G d → H d) :
    ∀ (places : List Place) (d : Desk), Shuts G places d → Shuts H places d
  | [],d,h => all d h
  | _ :: places,_,h => ⟨h.1,Shuts.mono all places _ h.2⟩

private theorem Shuts.reach {G : Desk → Prop} : ∀ {places : List Place} {d : Desk},
    Shuts G places d → ∃ e, G e
  | [],d,h => ⟨d,h⟩
  | _ :: _,_,h => Shuts.reach h.2

section
variable {depth : Nat} {pools : Pools} {t : Transfers lim} {anchors : List (Nat × UInt64)} {d : Desk}

private theorem mem_find (w : Transfer.Sinks lim) (key : UInt64) :
    key ∈ w.entries.map (·.1) ↔ (w.find key).isSome := by
  unfold Transfer.Sinks.find
  induction w.entries with
  | nil => simp
  | cons x l ih =>
    obtain ⟨k,o⟩ := x
    by_cases e : key = k
    · simp [e]
    · simp only [List.map_cons,List.mem_cons,e,false_or,ih,List.lookup_cons,beq_eq_false_iff_ne.mpr e]

private theorem Settled.has (h : Settled depth pools t anchors d) {key : UInt64} :
    d.Has (.sink key) ↔ (t.writes.find key).isSome := by
  rw [← mem_find]; exact h.sinks.mem_iff

-- The pipe is closed and the read has gone on without it.
private theorem Settled.pipeless (h : Settled depth pools t anchors d) {r : Reading lim}
    (none_ : r.pipe = none) (key : UInt64) (sent : anchors = [] ∨ ∀ k, d.pipe ≠ some (k,true)) {closing due} :
    Settled depth pools {t with reading := r,closing,due} anchors (d.close (.pipe key)) := by
  refine ⟨h.fair.close _,h.queue,h.pools,h.lastPool,none_.symm,h.lastPipe,h.high,h.sinks,h.lastSink,h.low,?_,h.distinct⟩
  intro a m
  rcases sent with rfl|sent
  · cases m
  · exact .inl ((h.anchors a m).resolve_right (sent _))

-- One sink is closed.
private theorem Settled.shut (h : Settled depth pools t anchors d) (key : UInt64)
    {writes : Transfer.Sinks lim} {slots closing due}
    (gone : ∀ k, k ∈ writes.entries.map (·.1) ↔ k ≠ key ∧ k ∈ t.writes.entries.map (·.1)) :
    Settled depth pools {t with writes,slots,closing,due} anchors (d.close (.sink key)) := by
  refine ⟨h.fair.close _,h.queue,h.pools,h.lastPool,h.pipe,h.lastPipe,h.high,?_,h.lastSink,
    fun k m => h.low k ((List.filter_sublist.map _).subset m),h.anchors,h.distinct⟩
  have nodup : (d.sinks.map (·.1)).Nodup := h.sinks.nodup_iff.mpr t.writes.distinct
  refine (List.perm_ext_iff_of_nodup (nodup.sublist (List.filter_sublist.map _)) writes.distinct).mpr fun k => ?_
  rw [gone k,← h.sinks.mem_iff]
  simp only [List.mem_map,List.mem_filter,bne_iff_ne]
  constructor
  · rintro ⟨x,⟨m,ne⟩,rfl⟩; exact ⟨ne,x,m,rfl⟩
  · rintro ⟨ne,x,m,rfl⟩; exact ⟨x,⟨m,ne⟩,rfl⟩

-- Only the parts that no descriptor belongs to differ.
private theorem Settled.like (h : Settled depth pools t anchors d) {u : Transfers lim}
    (a : u.reading.pipe = t.reading.pipe)
    (b : ∀ k, k ∈ u.writes.entries.map (·.1) ↔ k ∈ t.writes.entries.map (·.1))
    (c : u.lastPipe = t.lastPipe) (e : u.lastSink = t.lastSink) : Settled depth pools u anchors d := by
  refine ⟨h.fair,h.queue,h.pools,h.lastPool,a ▸ h.pipe,c ▸ h.lastPipe,c ▸ h.high,?_,e ▸ h.lastSink,e ▸ h.low,h.anchors,h.distinct⟩
  exact h.sinks.trans ((List.perm_ext_iff_of_nodup t.writes.distinct u.writes.distinct).mpr fun k => (b k).symm)

private theorem poured_settled (h : Settled depth pools t anchors d) (none_ : t.closing = [])
    (answer : Result (Option ByteArray)) (now : Instant) :
    Shuts (Settled depth pools (t.poured answer now) anchors) (t.poured answer now).closing d := by
  obtain ⟨reading,writes,slots,due,closing,lastPipe,lastSink⟩ := t
  cases none_
  cases reading with
  | flowing key data =>
    have sent : ∀ k, d.pipe ≠ some (k,true) := fun k e => by rw [h.pipe] at e; cases e
    simp only [Transfers.poured]
    split
    · exact h.like rfl (fun _ => .rfl) rfl rfl
    · exact ⟨⟨_,h.pipe⟩,h.pipeless rfl key (.inr sent)⟩
    · exact ⟨⟨_,h.pipe⟩,h.pipeless rfl key (.inr sent)⟩
  | idle | asked | ended => exact h

private theorem drained_settled (h : Settled depth pools t anchors d) (none_ : t.closing = [])
    (key : UInt64) (e : Transfer.Outgoing.Event) (now : Instant) :
    Shuts (Settled depth pools (t.drained key e now).1 anchors) (t.drained key e now).1.closing d := by
  unfold Transfers.drained
  split
  · rw [none_]; exact h
  all_goals
    rename_i writes result
    obtain ⟨o,found,others,own⟩ := Transfer.Sinks.step_find _ _ _ _ _ _ result
  · simp only [none_]
    refine h.like rfl (fun k => ?_) rfl rfl
    rw [mem_find,mem_find]
    by_cases same : k = key
    · subst same
      split at own
      · simp [own.1,found]
      · simp at own
      · simp at own
    · rw [others k same]
  all_goals
    simp only [Transfers.shut,none_,List.nil_append]
    refine ⟨h.has.mpr (by simp [found]),h.shut key fun k => ?_⟩
    rw [mem_find,mem_find]
    by_cases same : k = key
    · subst same
      split at own
      · simp at own
      all_goals simp [own.1]
    · simp [others k same,same]

private theorem late_keys (w : Transfer.Sinks lim) (now : Instant) (k : UInt64) :
    k ∈ (w.expire now).1.entries.map (·.1) ↔
      k ∉ (w.expire now).2 ∧ k ∈ w.entries.map (·.1) := by
  have only := w.distinct
  show k ∈ (w.entries.filter (!·.2.expired now)).map (·.1) ↔
    k ∉ (w.entries.filter (·.2.expired now)).map (·.1) ∧ _
  revert only
  generalize w.entries = l
  induction l with
  | nil => simp
  | cons x l ih =>
    intro only
    simp only [List.map_cons,List.nodup_cons] at only
    have ih := ih only.2
    have sub (p : UInt64 × Transfer.Outgoing lim → Bool) (m : x.1 ∈ (l.filter p).map (·.1)) : False :=
      only.1 ((List.filter_sublist.map _).subset m)
    by_cases old : x.2.expired now
    · simp only [List.filter_cons,old,Bool.not_true,Bool.false_eq_true,ite_false,ite_true,List.map_cons,
        List.mem_cons,not_or]
      rw [ih]
      constructor
      · rintro ⟨a,b⟩; exact ⟨⟨fun e => only.1 (e ▸ b),a⟩,.inr b⟩
      · rintro ⟨⟨a,b⟩,c⟩; exact ⟨b,c.resolve_left a⟩
    · simp only [List.filter_cons,old,Bool.not_false,Bool.false_eq_true,ite_false,ite_true,List.map_cons,
        List.mem_cons]
      rw [ih]
      constructor
      · rintro (rfl|⟨a,b⟩)
        · exact ⟨fun m => sub _ m,.inl rfl⟩
        · exact ⟨a,.inr b⟩
      · rintro ⟨a,b|b⟩
        · exact .inl b
        · exact .inr ⟨a,b⟩

private theorem shut_all : ∀ (keys : List UInt64) (t : Transfers lim) (d : Desk),
    Settled depth pools t anchors d → keys.Nodup → (∀ k ∈ keys, k ∈ t.writes.entries.map (·.1)) →
    ∀ (writes : Transfer.Sinks lim) slots closing,
      (∀ k, k ∈ writes.entries.map (·.1) ↔ k ∉ keys ∧ k ∈ t.writes.entries.map (·.1)) →
      Shuts (Settled depth pools {t with writes,slots,closing} anchors) (keys.map .sink) d
  | [],t,d,h,_,_,writes,slots,closing,rest => h.like rfl (by simpa using rest) rfl rfl
  | key :: keys,t,d,h,only,all,writes,slots,closing,rest => by
    rw [List.nodup_cons] at only
    have gone (k) : k ∈ (t.writes.remove key).entries.map (·.1) ↔ k ≠ key ∧ k ∈ t.writes.entries.map (·.1) := by
      rw [mem_find,mem_find,Transfer.Sinks.find_remove]; by_cases e : k = key <;> simp [e]
    have next := h.shut key (slots := t.slots) (closing := t.closing) (due := t.due) gone
    refine ⟨h.has.mpr ((mem_find ..).mp (all key List.mem_cons_self)),?_⟩
    refine shut_all keys {t with writes := t.writes.remove key} _ next only.2 (fun k m => ?_) writes slots
      closing fun k => ?_
    · exact (gone k).mpr ⟨fun e => only.1 (e ▸ m),all k (List.mem_cons_of_mem _ m)⟩
    · rw [rest,gone,List.mem_cons,not_or]
      exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨b,a,c⟩,fun ⟨b,a,c⟩ => ⟨⟨a,b⟩,c⟩⟩

private theorem late_nodup (w : Transfer.Sinks lim) (now : Instant) : (w.expire now).2.Nodup :=
  w.distinct.sublist (List.filter_sublist.map _)

private theorem late_known (w : Transfer.Sinks lim) (now : Instant) (k : UInt64)
    (m : k ∈ (w.expire now).2) : k ∈ w.entries.map (·.1) := (List.filter_sublist.map _).subset m

private theorem expire_settled (h : Settled depth pools t anchors d) (none_ : t.closing = []) (now : Instant) :
    Shuts (Settled depth pools (t.expire now).1 anchors) (t.expire now).1.closing d := by
  unfold Transfers.expire
  have plain (u : Transfers lim) (d : Desk) (h : Settled depth pools u anchors d) (closing) :
      Shuts (Settled depth pools {u with
        writes := (u.writes.expire now).1,slots := u.slots.filter fun x => !(u.writes.expire now).2.contains x.1
        closing} anchors) ((u.writes.expire now).2.map .sink) d :=
    shut_all _ u d h (late_nodup ..) (late_known _ now) _ _ _ (late_keys _ now)
  dsimp only
  split
  · rename_i key data reading
    split
    · simp only [none_,List.nil_append]
      refine ⟨⟨false,by rw [h.pipe,reading]; rfl⟩,?_⟩
      exact plain {t with reading := .ended (.error Transfer.late),closing := [.pipe key]} _
        (h.pipeless rfl key (.inr fun k e => by rw [h.pipe,reading] at e; cases e)) _
    · simp only [none_,List.nil_append]; exact plain t d h _
  · simp only [none_,List.nil_append]; exact plain t d h _

private theorem opened_settled (h : Settled depth pools t anchors d) (none_ : t.closing = [])
    (ready : d.queue ≠ []) (small : t.lastSink ≠ 0xffffffffffffffff) (slot : UInt32)
    (payload : Clipboard.Payload lim) (now : Instant) (grant : Option Transfer.Grant) :
    Shuts (Settled (depth-1) pools (t.opened slot payload now grant).1 anchors)
      (t.opened slot payload now grant).1.closing (d.serve (t.lastSink+1)) := by
  have next : (t.lastSink+1).toNat = t.lastSink.toNat+1 := by
    have := t.lastSink.toNat_lt
    have : t.lastSink.toNat ≠ 18446744073709551615 := fun e => small (UInt64.toNat_inj.mp e)
    rw [UInt64.toNat_add]; simp; omega
  obtain ⟨n,rest,queue⟩ := List.exists_cons_of_ne_nil ready
  have keys : (d.serve (t.lastSink+1)).sinks.map (·.1) = d.sinks.map (·.1) ++ [t.lastSink+1] := by
    simp [Desk.serve,queue]
  have len : (d.serve (t.lastSink+1)).queue.length = depth-1 := by
    rw [← h.queue]; simp [Desk.serve]
  have low (k : UInt64) (m : k ∈ (d.serve (t.lastSink+1)).sinks.map (·.1)) : k.toNat ≤ (t.lastSink+1).toNat := by
    rw [keys] at m
    rcases List.mem_append.mp m with m|m
    · have := h.low k m; omega
    · cases List.mem_singleton.mp m; exact Nat.le_refl _
  unfold Transfers.opened
  dsimp only
  split
  · rename_i writes added
    rw [none_]
    refine ⟨h.fair.serve _,len,h.pools,h.lastPool,h.pipe,h.lastPipe,h.high,?_,Nat.le_refl _,low,h.anchors,h.distinct⟩
    rw [keys]
    unfold Transfer.Sinks.add at added
    split at added <;> try contradiction
    split at added <;> try contradiction
    cases added
    simpa using h.sinks.append_right [t.lastSink+1]
  · rename_i why refused
    simp only [none_,List.nil_append]
    refine ⟨by show _ ∈ _; rw [keys]; simp,?_⟩
    refine ⟨(h.fair.serve _).close _,len,h.pools,h.lastPool,h.pipe,h.lastPipe,h.high,?_,Nat.le_refl _,
      fun k m => low k ((List.filter_sublist.map _).subset m),h.anchors,h.distinct⟩
    have old : ∀ x ∈ d.sinks, (x.1 != t.lastSink+1) = true := fun x m => by
      have := h.low x.1 (List.mem_map_of_mem m)
      simp only [bne_iff_ne]; intro e; rw [e] at this; omega
    have same : ((d.serve (t.lastSink+1)).close (.sink (t.lastSink+1))).sinks = d.sinks := by
      simp only [Desk.close,Desk.serve,queue,List.head?_cons,Option.toList_some,List.map_cons,List.map_nil,
        List.filter_append,List.filter_eq_self.mpr old]
      simp
    rw [same]; exact h.sinks

private theorem Settled.unmarked (h : Settled depth pools t anchors d) : Settled depth pools t [] d :=
  ⟨h.fair,h.queue,h.pools,h.lastPool,h.pipe,h.lastPipe,h.high,h.sinks,h.lastSink,h.low,nofun,List.nodup_nil⟩

private theorem abandon_settled (h : Settled depth pools t [] d) (none_ : t.closing = []) :
    Shuts (Settled depth pools t.abandon []) t.abandon.closing d := by
  unfold Transfers.abandon
  split
  · rw [none_]; exact h
  all_goals rename_i reading
  · simp only [none_,List.nil_append]
    exact ⟨⟨true,by rw [h.pipe,reading]; rfl⟩,h.pipeless rfl _ (.inl rfl)⟩
  · simp only [none_,List.nil_append]
    exact ⟨⟨false,by rw [h.pipe,reading]; rfl⟩,h.pipeless rfl _ (.inl rfl)⟩
  · simp only [none_]
    exact h.like (by rw [reading]; rfl) (fun _ => .rfl) rfl rfl

/-! What a turn of the backend asks for. -/

private theorem poolKey_nat {g : Registry.Handle "wl_shm_pool"} {key : UInt64} (ok : poolKey g = .ok key) :
    key.toNat = g.generation ∧ key.toNat < 2^63 := by
  simp only [poolKey,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  split at ok <;> cases ok
  rename_i small
  simp only [Bool.or_eq_true,bne_iff_ne,decide_eq_true_eq,not_or,Decidable.not_not] at small
  exact ⟨small.1.2,UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp small.2)⟩

private theorem lookup_mem {β : Type} {l : List (UInt64 × β)} {key : UInt64} {v : β}
    (h : l.lookup key = some v) : key ∈ l.map (·.1) := by
  induction l with
  | nil => cases h
  | cons x l ih =>
    by_cases e : key = x.1
    · simp [e]
    · rw [List.lookup_cons,beq_eq_false_iff_ne.mpr e] at h
      exact List.mem_cons_of_mem _ (ih h)

private theorem erase_keys (l : List (UInt64 × Nat)) (key : UInt64) :
    (l.eraseP (·.1 == key)).map (·.1) = (l.map (·.1)).erase key := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    by_cases e : x.1 = key
    · simp [e]
    · simp [beq_eq_false_iff_ne.mpr e,ih]

private theorem Draft.add_settled {budget : Nat} {a b : Draft lim} {op : Operation} {d : Desk}
    (ok : a.add budget op = .ok b)
    (h : Later (Settled depth a.pools a.transfers a.anchors.toList) a.actions.toList d) :
    Later (Settled depth b.pools b.transfers b.anchors.toList) b.actions.toList d ∧
      b.transfers.closing = a.transfers.closing := by
  cases op with
  | allocate handle size offset =>
    simp only [Draft.add,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
    split at ok <;> try contradiction
    rename_i key named
    obtain ⟨gen,low⟩ := poolKey_nat named
    split at ok <;> try contradiction
    rename_i new
    split at ok <;> cases ok
    simp only [Bool.or_eq_true,decide_eq_true_eq,not_or,Nat.not_le] at new
    refine ⟨?_,rfl⟩
    rw [Array.toList_push,Array.toList_push]
    refine Later.push (fun d h => ?_) _ _ h
    have later : d.lastPool < key.toNat := by rw [h.lastPool]; omega
    have fresh : Fd.pool key ∉ d.handed := fun m => by
      have := h.fair.known _ (h.fair.own _ m); dsimp only at this; omega
    have can : d.Accepts (.alloc key size.toUInt32) := ⟨later,low,by rw [h.pools]; simpa using new.2⟩
    refine ⟨can,h.fair.mutate _ can,h.queue,?_,gen,h.pipe,h.lastPipe,h.high,h.sinks,h.lastSink,h.low,?_,?_⟩
    · simp [Desk.mutate,h.pools]
    · intro x m
      rcases List.mem_append.mp m with m|m
      · exact (h.anchors x m).imp (fun ⟨a,b⟩ => ⟨List.mem_cons_of_mem _ a,b⟩) id
      · cases List.mem_singleton.mp m; exact .inl ⟨List.mem_cons_self,fresh⟩
    · rw [List.map_append]
      refine List.nodup_append.mpr ⟨h.distinct,by simp,?_⟩
      rintro x m y my rfl
      cases List.mem_singleton.mp my
      obtain ⟨p,mp,e⟩ := List.mem_map.mp m
      rcases h.anchors p mp with ⟨q,_⟩|q
      · have := (h.fair.pools _ q).1; rw [e] at this; dsimp only at this; omega
      · have := h.fair.pipe _ _ q; rw [e] at this; dsimp only at this; omega
  | write handle offset pixels =>
    simp only [Draft.add,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i found
    split at ok <;> cases ok
    refine ⟨?_,rfl⟩
    rw [Array.toList_push]
    exact Later.push (fun d h => ⟨by show _ ∈ d.pools; rw [show d.pools = _ from h.pools]; exact lookup_mem found,h⟩) _ _ h
  | dispose handle =>
    simp only [Draft.add,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
    split at ok <;> try contradiction
    rename_i key named
    split at ok <;> cases ok
    rename_i can
    simp only [Bool.or_eq_true,not_or,Option.isNone_iff_eq_none,Array.any_eq_true,beq_iff_eq,not_exists] at can
    obtain ⟨v,found⟩ := Option.ne_none_iff_exists'.mp can.1
    refine ⟨?_,rfl⟩
    rw [Array.toList_push]
    refine Later.push (fun d h => ?_) _ _ h
    have can' : d.Accepts (.dispose key) := by show _ ∈ _; rw [h.pools]; exact lookup_mem found
    refine ⟨can',h.fair.mutate _ can',h.queue,?_,h.lastPool,h.pipe,h.lastPipe,h.high,h.sinks,h.lastSink,h.low,?_,h.distinct⟩
    · simp only [Desk.mutate,h.pools,erase_keys]
    · intro x m
      refine (h.anchors x m).imp (fun ⟨p,q⟩ => ⟨(List.mem_erase_of_ne ?_).mpr p,q⟩) id
      intro e
      obtain ⟨i,hi,same⟩ := List.mem_iff_getElem.mp m
      exact can.2 i (by simpa using hi) (by simpa [← same] using e)
  | receive offset =>
    simp only [Draft.add,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
    have idle : a.transfers.reading = .idle := by
      cases reading : a.transfers.reading with
      | idle => rfl
      | asked | flowing | ended => simp [reading] at ok
    have small : a.transfers.lastPipe ≠ 0xffffffffffffffff := fun e => by simp [e] at ok
    simp only [idle,beq_eq_false_iff_ne.mpr small,Bool.not_true,Bool.or_false,Bool.false_eq_true,
      ite_false,Except.ok.injEq] at ok
    subst ok
    refine ⟨?_,rfl⟩
    rw [Array.toList_push,Array.toList_push]
    refine Later.push (fun d h => ?_) _ _ h
    have next : (a.transfers.lastPipe+1).toNat = a.transfers.lastPipe.toNat+1 := by
      have := a.transfers.lastPipe.toNat_lt
      have : a.transfers.lastPipe.toNat ≠ 18446744073709551615 := fun e => small (UInt64.toNat_inj.mp e)
      rw [UInt64.toNat_add]; simp; omega
    have nothing : d.pipe = none := by
      rw [h.pipe,idle]; rfl
    have := h.lastPipe
    have high := h.high
    have can : d.Accepts (.pipe (a.transfers.lastPipe+1)) := ⟨nothing,by omega,by omega⟩
    refine ⟨can,h.fair.mutate _ can,h.queue,h.pools,h.lastPool,rfl,Nat.le_refl _,
      by show 2^63 ≤ (a.transfers.lastPipe+1).toNat; omega,h.sinks,h.lastSink,h.low,?_,?_⟩
    · intro x m
      rcases List.mem_append.mp m with m|m
      · exact .inl ((h.anchors x m).resolve_right (by rw [nothing]; nofun))
      · cases List.mem_singleton.mp m; exact .inr rfl
    · rw [List.map_append]
      refine List.nodup_append.mpr ⟨h.distinct,by simp,?_⟩
      rintro x m y my rfl
      cases List.mem_singleton.mp my
      obtain ⟨p,mp,e⟩ := List.mem_map.mp m
      have := ((h.anchors p mp).resolve_right (by rw [nothing]; nofun)).1
      have := (h.fair.pools _ this).2
      rw [e] at this; dsimp only at this; omega

private theorem adds_settled {budget : Nat} {d : Desk} : ∀ (ops : List Operation) {a b : Draft lim},
    ops.foldlM (Draft.add budget) a = .ok b →
    Later (Settled depth a.pools a.transfers a.anchors.toList) a.actions.toList d →
    Later (Settled depth b.pools b.transfers b.anchors.toList) b.actions.toList d ∧
      b.transfers.closing = a.transfers.closing
  | [],_,_,ok,h => by cases ok; exact ⟨h,rfl⟩
  | op :: ops,a,b,ok,h => by
    rw [List.foldlM_cons] at ok
    simp only [bind,Except.bind] at ok
    split at ok <;> try contradiction
    rename_i next one
    have := Draft.add_settled one h
    have later := adds_settled ops ok this.1
    exact ⟨later.1,later.2.trans this.2⟩

private theorem batch_anchors {bytes : ByteArray} {anchors : List (Nat × UInt64)} {b : Batch}
    (ok : batch bytes anchors = .ok b) : b.anchors = anchors := by
  simp only [batch,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  split at ok <;> try contradiction
  split at ok <;> cases ok
  rfl

private theorem prepare_settled {budget : Nat} {ops : Array Operation} {display : ByteArray}
    {b : Draft lim} {bytes : Batch} (ok : prepare pools t budget ops display = .ok (b,bytes))
    (h : Settled depth pools t [] d) :
    Later (Settled depth b.pools b.transfers bytes.anchors) b.actions.toList d ∧
      b.transfers.closing = t.closing := by
  simp only [prepare,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i all
  split at ok <;> cases ok
  rename_i made
  rw [batch_anchors made]
  exact adds_settled _ all h

private theorem next_key {b : Batch} {segment : Segment} (h : b.next = some segment) :
    segment.key = 0 ∨ ∃ a rest, b.anchors = a :: rest ∧ segment.key = a.2 := by
  unfold Batch.next at h
  simp only [guard,bind,Option.bind] at h
  split at h <;> try contradiction
  cases anchors : b.anchors with
  | nil => simp [anchors] at h; exact .inl (by rw [← h])
  | cons a rest =>
    simp only [anchors] at h
    split at h <;> cases h
    · exact .inr ⟨a,rest,rfl,rfl⟩
    · exact .inl rfl

private theorem sent_settled {b c : Batch} {segment : Segment} {n : UInt32} {now : Instant}
    (h : Settled depth pools t b.anchors d) (next : b.next = some segment) (ok : b.sent n = .ok c) :
    Settled depth pools (if n == 0 then t else b.next.elim t fun s => t.asked s.key now) c.anchors
      (if n = 0 then d else d.hand segment.key) := by
  simp only [Batch.sent,next,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  split at ok <;> try contradiction
  by_cases zero : n = 0
  · subst zero; simp at ok; subst ok; simpa using h
  simp only [beq_eq_false_iff_ne.mpr zero,Bool.false_eq_true,ite_false,Except.ok.injEq] at ok
  subst ok
  simp only [beq_eq_false_iff_ne.mpr zero,zero,Bool.false_eq_true,ite_false,next,Option.elim]
  have apart {key} (m : key ∈ d.pools) {own w} (e : d.pipe = some (own,w)) : key ≠ own := fun same => by
    have := (h.fair.pools _ m).2; have := h.fair.pipe _ _ e; rw [same] at *; omega
  -- A key that is not that of the pipe changes nothing about the read.
  have other (key : UInt64) (no : ∀ w, d.pipe ≠ some (key,w)) : t.asked key now = t := by
    unfold Transfers.asked
    split
    · rename_i own reading
      have : d.pipe = some (own,true) := by rw [h.pipe,reading]; rfl
      rw [ite_eq_right]
      intro same; exact no true (by rw [this,beq_iff_eq.mp same])
    · rfl
  by_cases plain : segment.key = 0
  · have no (w) : d.pipe ≠ some (segment.key,w) := fun e => by
      have := h.fair.pipe _ _ e; rw [plain] at this; simp at this
    rw [other _ no]
    simpa [plain,Desk.hand] using h
  obtain ⟨a,rest,anchors,same⟩ := (next_key next).resolve_left plain
  have mine := h.anchors a (by simp [anchors])
  have distinct := h.distinct
  rw [anchors,List.map_cons,List.nodup_cons] at distinct
  have apart' (x) (m : x ∈ rest) : x.2 ≠ segment.key := fun e =>
    distinct.1 (by rw [← same,← e]; exact List.mem_map_of_mem m)
  have old (x) (m : x ∈ rest) := h.anchors x (by simp [anchors,m])
  simp only [beq_eq_false_iff_ne.mpr plain,Bool.false_eq_true,ite_false,anchors,List.drop_succ_cons,List.drop_zero]
  have fair := h.fair.hand segment.key (.inr (by rw [same]; exact mine))
  rcases mine with ⟨mem,_⟩|pipe
  · have no (w) : d.pipe ≠ some (segment.key,w) := fun e => apart mem e (by rw [same])
    rw [other _ no]
    have hand : d.hand segment.key = {d with handed := d.handed ++ [.pool segment.key]} := by
      simp [Desk.hand,plain,no true]
    rw [hand] at fair ⊢
    refine ⟨fair,h.queue,h.pools,h.lastPool,h.pipe,h.lastPipe,h.high,h.sinks,h.lastSink,h.low,?_,distinct.2⟩
    intro x m
    refine (old x m).imp (fun ⟨p,q⟩ => ⟨p,fun l => ?_⟩) id
    rcases List.mem_append.mp l with l|l
    · exact q l
    · exact apart' x m (Fd.pool.inj (List.mem_singleton.mp l))
  · rw [← same] at pipe
    have hand : d.hand segment.key = {d with
        pipe := some (segment.key,false),handed := d.handed ++ [.writer segment.key]
        closed := d.closed ++ [.writer segment.key]} := by simp [Desk.hand,plain,pipe]
    have asked : t.asked segment.key now = {t with reading := .flowing segment.key (.start lim now)} := by
      have := h.pipe
      rw [pipe] at this
      unfold Transfers.asked
      cases reading : t.reading <;> simp [reading,Reading.pipe] at this ⊢
      simp [this]
    rw [hand] at fair ⊢
    rw [asked]
    refine ⟨fair,h.queue,h.pools,h.lastPool,rfl,h.lastPipe,h.high,h.sinks,h.lastSink,h.low,?_,distinct.2⟩
    intro x m
    refine .inl (((old x m).resolve_right fun e => ?_).imp id fun q l => ?_)
    · rw [pipe] at e; exact apart' x m (Prod.mk.inj (Option.some.inj e)).1.symm
    · rcases List.mem_append.mp l with l|l
      · exact q l
      · cases List.mem_singleton.mp l

end

/-! The whole state. -/

private def Track (s : State σ μ ε ρ τ δ lim) (d : Desk) : Prop :=
  d.Fair ∧ (s.endpoint = none → d = {}) ∧
    Shuts (Later (Settled s.depth s.pools s.transfers s.batch.anchors) s.mutations) s.transfers.closing d

-- The same for a state that has no work on descriptors left.
private structure Calm (s : State σ μ ε ρ τ δ lim) (d : Desk) : Prop where
  live : s.endpoint ≠ none
  closing : s.transfers.closing = []
  mutations : s.mutations = []
  settled : Settled s.depth s.pools s.transfers s.batch.anchors d

private theorem Calm.track {s : State σ μ ε ρ τ δ lim} {d : Desk} (h : Calm s d) : Track s d :=
  ⟨h.settled.fair,fun e => absurd e h.live,by rw [h.closing,h.mutations]; exact h.settled⟩

-- The transfers have gone on, and nothing else that matters here.
private theorem Track.of {s : State σ μ ε ρ τ δ lim} {d : Desk} (live : s.endpoint ≠ none)
    (mutations : s.mutations = []) (fair : d.Fair)
    (h : Shuts (Settled s.depth s.pools s.transfers s.batch.anchors) s.transfers.closing d) : Track s d :=
  ⟨fair,fun e => absurd e live,by rw [mutations]; exact h⟩

private theorem install_track {s t : State σ μ ε ρ τ δ lim} {d : Desk} (h : Calm s d)
    {next : Backend.State σ μ ε ρ lim × Output μ ε} (ok : s.install next = .ok t) : Track t d := by
  simp only [State.install,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i work made
  cases ok
  refine ⟨h.settled.fair,fun e => absurd e h.live,?_⟩
  have start : Shuts (Settled s.depth s.pools
      (if next.1.reader.isNone then s.transfers.abandon else s.transfers) [])
      (if next.1.reader.isNone then s.transfers.abandon else s.transfers).closing d := by
    split
    · exact abandon_settled h.settled.unmarked h.closing
    · rw [h.closing]; exact h.settled.unmarked
  have same : work.1.transfers.closing =
      (if next.1.reader.isNone then s.transfers.abandon else s.transfers).closing := by
    obtain ⟨b,bytes⟩ := work
    obtain ⟨e,settled⟩ := start.reach
    exact (prepare_settled made settled).2
  show Shuts _ work.1.transfers.closing d
  rw [same]
  exact start.mono fun d h => (prepare_settled made h).1

private theorem step_track {s t : State σ μ ε ρ τ δ lim} {d : Desk} (h : Calm s d)
    {input : HostInput μ ρ} (ok : s.step input = .ok t) : Track t d := by
  simp only [State.step,bind,Except.bind] at ok
  split at ok <;> try contradiction
  exact install_track (s := s.refuse _) ⟨h.live,h.closing,h.mutations,h.settled⟩ ok

private theorem eof_track {s t : State σ μ ε ρ τ δ lim} {d : Desk} (h : Calm s d)
    (ok : s.eof = .ok t) : Track t d := by
  simp only [State.eof,bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | exact step_track (s := {s with stats.disconnected := true,startup := none})
        ⟨h.live,h.closing,h.mutations,h.settled⟩ ok

private theorem polled_track {s t : State σ μ ε ρ τ δ lim} {d : Desk} (h : Calm s d)
    {wake job beat : Option Instant} {mask : UInt32} {sample : Instant}
    (ok : s.polled wake job beat mask sample = .ok t) : Track t d := by
  have due {u : State σ μ ε ρ τ δ lim} {places} (a : u.endpoint = s.endpoint) (b : u.depth = s.depth)
      (c : u.pools = s.pools) (e : u.transfers = {s.transfers with due := places})
      (f : u.batch = s.batch) (g : u.mutations = s.mutations) : Calm u d :=
    ⟨a ▸ h.live,e ▸ h.closing,g ▸ h.mutations,by
      rw [b,c,e,f]; exact h.settled.like rfl (fun _ => .rfl) rfl rfl⟩
  simp only [State.polled,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; refine Calm.track ?_; exact due rfl rfl rfl rfl rfl rfl)
    | (refine eof_track ?_ ok; exact ⟨h.live,h.closing,h.mutations,h.settled⟩)

private theorem recv_track {s t : State σ μ ε ρ τ δ lim} {d : Desk} (h : Calm s d)
    {bytes : ByteArray} {depth : UInt32} {n : Nat} {sample : Instant}
    (all : depth.toNat = d.queue.length + n)
    (ok : s.recv (some (bytes,depth)) sample = .ok t) : Track t (d.receive n) := by
  have more : Settled depth.toNat s.pools s.transfers s.batch.anchors (d.receive n) := by
    have h := h.settled
    exact ⟨h.fair.receive n,by simp [Desk.receive,all],h.pools,h.lastPool,h.pipe,h.lastPipe,h.high,
      h.sinks,h.lastSink,h.low,h.anchors,h.distinct⟩
  simp only [State.recv,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; exact Calm.track ⟨h.live,h.closing,h.mutations,more⟩)
    | (refine eof_track ?_ ok; exact ⟨h.live,h.closing,h.mutations,more⟩)

private theorem clock_track {s t : State σ μ ε ρ τ δ lim} {d : Desk} (h : Calm s d)
    (ok : s.clock = .ok t) : Track t d := by
  simp only [State.clock,bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (refine step_track ?_ ok; exact ⟨h.live,h.closing,h.mutations,h.settled⟩)

private theorem dropped {depth : Nat} {pools : Pools} {t : Transfers lim}
    {anchors : List (Nat × UInt64)} {d : Desk} (h : Settled depth pools t anchors d) :
    Settled (depth-1) pools t anchors d.drop :=
  ⟨h.fair.drop,by simp [Desk.drop,h.queue],h.pools,h.lastPool,h.pipe,h.lastPipe,h.high,
    h.sinks,h.lastSink,h.low,h.anchors,h.distinct⟩

private theorem drained_track {s : State σ μ ε ρ τ δ lim} {d : Desk} (h : Calm s d) (key : UInt64)
    (answer : Except UInt32 UInt32) (sample : Instant) : Track (s.drained key answer sample) d :=
  Track.of (s := s.drained key answer sample) h.live h.mutations h.settled.fair
    (drained_settled h.settled h.closing key _ _)

-- What a look at one ready place may lead to.
private theorem turn_track {s : State σ μ ε ρ τ δ lim} {d : Desk} (h : Calm s d)
    (endpoint : δ) (place : Place) :
    d.Allows (s.turn endpoint place) ∧
      ∀ r e t, d.Gives (s.turn endpoint place) r e → r = .ok t → Track t e := by
  have settled := h.settled
  cases place with
  | pipe key =>
    simp only [State.turn]
    split
    · rename_i own data reading
      split
      · rename_i same
        cases beq_iff_eq.mp same
        refine ⟨⟨⟨false,by rw [settled.pipe,reading]; rfl⟩,by decide,by decide⟩,?_⟩
        rintro r e t ⟨⟩ same
        cases same
        refine Track.of h.live h.mutations settled.fair ?_
        exact poured_settled settled h.closing _ _
      · refine ⟨trivial,?_⟩; rintro r e t ⟨⟩ same; cases same; exact h.track
    · refine ⟨trivial,?_⟩; rintro r e t ⟨⟩ same; cases same; exact h.track
  | sink key =>
    simp only [State.turn]
    split
    · refine ⟨trivial,?_⟩; rintro r e t ⟨⟩ same; cases same; exact h.track
    rename_i o found
    split
    · refine ⟨trivial,?_⟩; rintro r e t ⟨⟩ same; cases same
      exact Track.of h.live h.mutations settled.fair (drained_settled settled h.closing key _ _)
    rename_i size
    split
    · refine ⟨trivial,?_⟩; rintro r e t ⟨⟩ same; cases same; exact drained_track h ..
    rename_i left
    split
    · refine ⟨trivial,?_⟩; rintro r e t ⟨⟩ same; cases same
      exact Track.of h.live h.mutations settled.fair (drained_settled settled h.closing key _ _)
    refine ⟨⟨settled.has.mpr (by simp [found]),?_⟩,?_⟩
    · have := o.inside
      have small : ¬ o.payload.bytes.size > 4294967295 := size
      have left : o.payload.bytes.size - o.offset ≠ 0 := by simpa [Transfer.Outgoing.remaining] using left
      have a : o.offset.toUInt32.toNat = o.offset := Nat.mod_eq_of_lt (by omega)
      have b : (min 65536 o.remaining).toUInt32.toNat = min 65536 o.remaining :=
        Nat.mod_eq_of_lt (by omega)
      rw [a,b]; unfold Transfer.Outgoing.remaining; omega
    · rintro r e t ⟨⟩ same; cases same; exact drained_track h ..

private theorem issue_yields {jobs : Jobs.State Unit μ ρ τ lim} {cmd : Jobs.Command Unit μ ε}
    {α : Type} {resume : Jobs.State Unit μ ρ τ lim → α} {work : Jobs.Work Unit μ ε ρ τ α}
    (ok : jobs.issue cmd resume = .ok work) {r : α} (h : Desk.Yields work r) : ∃ next, r = resume next := by
  cases cmd <;>
    simp only [Jobs.State.issue,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  all_goals repeat' split at ok
  all_goals first | contradiction | (cases ok; cases h <;> exact ⟨_,rfl⟩)

private theorem probe_yields {jobs : Jobs.State Unit μ ρ τ lim} {α : Type}
    {resume : Jobs.State Unit μ ρ τ lim → α} {r : α}
    (h : Desk.Yields (ε := ε) (jobs.probe resume) r) : ∃ next, r = resume next := by
  cases h
  rename_i found
  cases found with
  | none => exact ⟨_,rfl⟩
  | some x =>
    simp only [Id.run,pure]
    split <;> exact ⟨_,rfl⟩

private theorem arrive_yields {jobs : Jobs.State Unit μ ρ τ lim} {α : Type}
    {resume : Jobs.State Unit μ ρ τ lim → Bool → α} {r : α}
    (h : Desk.Yields (ε := ε) (jobs.arrive resume) r) : ∃ next more, r = resume next more := by
  cases h
  rename_i found
  cases found <;> exact ⟨_,_,rfl⟩

private theorem answer_track {s : State σ μ ε ρ τ δ lim} {d : Desk} (h : Calm s d) (ready : s.depth ≠ 0)
    (endpoint : δ) (payload : Clipboard.Payload lim) :
    d.Allows (s.answer endpoint payload) ∧
      ∀ r e t, d.Gives (s.answer endpoint payload) r e → r = .ok t → Track t e := by
  have settled := h.settled
  have queue : d.queue ≠ [] := fun e => ready (by rw [← settled.queue,e]; rfl)
  have away (why : List Error) : Track (s.discarded why) d.drop :=
    Calm.track (s := s.discarded why) ⟨h.live,h.closing,h.mutations,dropped settled⟩
  unfold State.answer
  split
  · refine ⟨queue,?_⟩; rintro r e t ⟨⟩ same; cases same; exact away _
  split
  · refine ⟨queue,?_⟩; rintro r e t ⟨⟩ same; cases same; exact away _
  rename_i room
  simp only [Transfers.full,ite_eq_right_iff,reduceCtorEq,imp_false,Bool.or_eq_true,decide_eq_true_eq,
    beq_iff_eq,not_or,Nat.not_le] at room
  refine ⟨⟨queue,?_,?_⟩,?_⟩
  · have := settled.sinks.length_eq
    simp only [List.length_map] at this
    omega
  · have := s.transfers.lastSink.toNat_lt
    have : s.transfers.lastSink.toNat ≠ 18446744073709551615 := fun e => room.2 (UInt64.toNat_inj.mp e)
    have := settled.lastSink
    rw [UInt64.toNat_add]; simp; omega
  · rintro r e t ⟨⟩ same
    · simp only [State.opened,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at same
      split at same <;> cases same
      exact Track.of h.live h.mutations (settled.fair.serve _)
        (opened_settled settled h.closing queue room.2 ..)
    · cases same
      exact Calm.track ⟨h.live,h.closing,h.mutations,dropped settled⟩

private theorem idle_track {s : State σ μ ε ρ τ δ lim} {d : Desk} (h : Calm s d) (endpoint : δ)
    (limits : List Instant) : d.Allows (s.idle endpoint limits) ∧
      ∀ r e t, d.Gives (s.idle endpoint limits) r e → r = .ok t → Track t e := by
  unfold State.idle
  have step {x : State σ μ ε ρ τ δ lim} {input : HostInput μ ρ} (h : Calm x d) :
      d.Allows (δ := δ) (ρ := ρ) (μ := μ) (ε := ε) (τ := τ) (.advance (x.step input)) ∧
      ∀ r e t, d.Gives (δ := δ) (ρ := ρ) (μ := μ) (ε := ε) (τ := τ) (.advance (x.step input)) r e →
        r = .ok t → Track t e := by
    refine ⟨trivial,?_⟩
    rintro r e t ⟨⟩ same
    exact step_track h same
  split
  · exact step ⟨h.live,h.closing,h.mutations,h.settled⟩
  split
  · rename_i result reading
    refine ⟨trivial,?_⟩
    rintro r e t ⟨⟩ same
    simp only [State.paste,bind,Except.bind] at same
    split at same <;> try contradiction
    refine install_track ?_ same
    exact ⟨h.live,h.closing,h.mutations,h.settled.like (by rw [reading]; rfl) (fun _ => .rfl) rfl rfl⟩
  split
  · refine ⟨trivial,?_⟩
    rintro r e t ⟨⟩ same
    simp only [State.release,bind,Except.bind] at same
    split at same <;> try contradiction
    refine install_track ?_ same
    exact ⟨h.live,h.closing,h.mutations,h.settled⟩
  split
  · exact step ⟨h.live,h.closing,h.mutations,h.settled⟩
  split
  · refine ⟨trivial,?_⟩
    rintro r e t ⟨⟩ same
    simp only [State.again,bind,Except.bind] at same
    split at same <;> try contradiction
    refine install_track ?_ same
    exact ⟨h.live,h.closing,h.mutations,h.settled⟩
  split
  · exact step ⟨h.live,h.closing,h.mutations,h.settled⟩
  split
  · refine ⟨trivial,?_⟩
    rintro r e t ⟨⟩ same
    rename_i yields
    obtain ⟨_,rfl⟩ := probe_yields yields
    cases same
    exact Calm.track ⟨h.live,h.closing,h.mutations,h.settled⟩
  split
  · refine ⟨trivial,?_⟩
    rintro r e t ⟨⟩ same
    rename_i yields
    obtain ⟨_,_,rfl⟩ := arrive_yields yields
    cases same
    exact Calm.track ⟨h.live,h.closing,h.mutations,h.settled⟩
  split
  · refine ⟨trivial,?_⟩
    rintro r e t ⟨⟩ same
    refine clock_track ?_ same
    exact ⟨h.live,h.closing,h.mutations,h.settled⟩
  · refine ⟨trivial,?_⟩
    rintro r e t ⟨⟩ same
    exact polled_track h same

private theorem cut_keys {b c : Batch} {start stop : Nat} (ok : b.cut start stop = .ok c) :
    c.anchors.map (·.2) = b.anchors.map (·.2) := by
  simp only [Batch.cut,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  split at ok <;> cases ok
  rw [List.map_map]
  refine List.map_congr_left fun a _ => ?_
  simp only [Function.comp]
  split <;> rfl

private theorem deny_track {s t : State σ μ ε ρ τ δ lim} {d : Desk} (h : Calm s d)
    {c : Backend.SelectionClaim} (ok : s.deny c = .ok t) : Track t d := by
  simp only [State.deny,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> cases ok
  rename_i made
  have keys := cut_keys made
  obtain ⟨a₁,a₂,a₃,a₄,a₅,a₆,a₇,a₈,a₉,a₁₀,anchors,distinct⟩ := h.settled
  refine Calm.track ⟨h.live,h.closing,h.mutations,
    ⟨a₁,a₂,a₃,a₄,a₅,a₆,a₇,a₈,a₉,a₁₀,fun a m => ?_,by rw [keys]; exact distinct⟩⟩
  have m := List.mem_map_of_mem (f := (·.2)) m
  rw [keys] at m
  obtain ⟨b,mem,same⟩ := List.mem_map.mp m
  have := anchors b mem
  rwa [same] at this

private theorem plan_track {s : State σ μ ε ρ τ δ lim} {d : Desk} (h : Track s d) {sample : Instant}
    {a : Action δ μ ε ρ τ (Result (State σ μ ε ρ τ δ lim))} (ok : s.plan sample = .ok a) :
    d.Allows a ∧ ∀ r e t, d.Gives a r e → r = .ok t → Track t e := by
  obtain ⟨fair,empty,work⟩ := h
  simp only [State.plan,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  split at ok
  case h_2 none_ =>
    cases ok
    have none_ : s.endpoint = none := by
      cases e : s.endpoint with
      | none => rfl
      | some x => exact absurd e (none_ x)
    refine ⟨trivial,?_⟩
    rintro r e t ⟨⟩ same
    cases same
    exact ⟨fair,nofun,work⟩
  rename_i endpoint live
  split at ok <;> try contradiction
  have live : s.endpoint ≠ none := by rw [live]; nofun
  cases closing : s.transfers.closing with
  | cons place rest =>
    simp only [closing] at ok
    cases ok
    rw [closing] at work
    refine ⟨work.1,?_⟩
    rintro r e t ⟨⟩ same
    cases same
    refine ⟨fair.close _,fun e => absurd e live,?_⟩
    exact work.2.mono fun d h => h.mono (fun d h => h.like rfl (fun _ => .rfl) rfl rfl) _ _
  | nil =>
  simp only [closing] at ok
  cases mutations : s.mutations with
  | cons op rest =>
    simp only [mutations] at ok
    cases ok
    rw [closing,mutations] at work
    refine ⟨work.1,?_⟩
    rintro r e t ⟨⟩ same
    cases same
    refine ⟨fair.mutate _ work.1,fun e => absurd e live,?_⟩
    show Shuts _ s.transfers.closing _
    rw [closing]
    exact work.2
  | nil =>
  simp only [mutations] at ok
  rw [closing,mutations] at work
  have h : Calm s d := ⟨live,closing,mutations,work⟩
  have settled := h.settled
  split at ok
  · cases ok
    refine ⟨trivial,?_⟩
    rintro r e t ⟨⟩ same; cases same
    exact Track.of h.live rfl fair (expire_settled settled h.closing _)
  split at ok
  · cases ok
    refine turn_track ?_ endpoint _
    exact ⟨h.live,rfl,rfl,settled.like rfl (fun _ => .rfl) rfl rfl⟩
  split at ok
  · cases ok
    refine ⟨trivial,?_⟩
    rintro r e t ⟨⟩ same
    · cases same; exact Calm.track ⟨h.live,by first | exact h.closing | rfl,by first | exact h.mutations | rfl,settled⟩
    · refine recv_track (s := {s with now := max s.now sample,mutations := []}) ?_ ‹_› same
      exact ⟨h.live,by first | exact h.closing | rfl,by first | exact h.mutations | rfl,settled⟩
  have poll {writing ms wake job beat} : d.Allows (ρ := ρ) (μ := μ) (ε := ε) (τ := τ) (.poll endpoint writing ms
        ({s with now := max s.now sample,mutations := []}.polled wake job beat)) ∧
      ∀ r e t, d.Gives (ρ := ρ) (μ := μ) (ε := ε) (τ := τ) (.poll endpoint writing ms
        ({s with now := max s.now sample,mutations := []}.polled wake job beat)) r e → r = .ok t → Track t e := by
    refine ⟨trivial,?_⟩
    rintro r e t ⟨⟩ same
    refine polled_track (s := {s with now := max s.now sample,mutations := []}) ?_ same
    exact ⟨h.live,by first | exact h.closing | rfl,by first | exact h.mutations | rfl,settled⟩
  split at ok
  · rename_i segment next
    split at ok
    · split at ok
      · cases ok
        refine ⟨trivial,?_⟩
        rintro r e t ⟨⟩ same
        refine deny_track (s := {s with now := max s.now sample,mutations := []}) ?_ same
        exact ⟨h.live,by first | exact h.closing | rfl,by first | exact h.mutations | rfl,settled⟩
      cases ok
      refine ⟨?_,?_⟩
      · refine (next_key next).imp id ?_
        rintro ⟨a,rest,anchors,same⟩
        rw [same]
        exact (settled.anchors a (by simp [anchors])).imp (·.1) id
      · rintro r e t ⟨⟩ same
        rename_i n now
        simp only [State.sent,bind,Except.bind,pure,Except.pure] at same
        split at same <;> cases same
        rename_i sent
        refine Calm.track ⟨h.live,?_,rfl,sent_settled settled next sent⟩
        show Transfers.closing (if n == 0 then s.transfers else _) = []
        split
        · exact h.closing
        · rw [next]; simp only [Option.elim,Transfers.asked]
          repeat' split
          all_goals exact h.closing
    · cases ok; exact poll
  split at ok
  · split at ok <;> cases ok
    rename_i issued
    refine ⟨trivial,?_⟩
    rintro r e t ⟨⟩ same
    rename_i yields
    obtain ⟨_,rfl⟩ := issue_yields issued yields
    cases same
    exact Calm.track ⟨h.live,by first | exact h.closing | rfl,by first | exact h.mutations | rfl,settled⟩
  split at ok
  · cases ok; refine ⟨trivial,?_⟩; rintro r e t ⟨⟩
  split at ok
  · rename_i what _
    split at ok
    · cases ok
      refine ⟨trivial,?_⟩
      rintro r e t ⟨⟩ same
      simp only [State.serve,bind,Except.bind] at same
      split at same <;> try contradiction
      refine install_track ?_ same
      exact ⟨h.live,by first | exact h.closing | rfl,by first | exact h.mutations | rfl,settled⟩
    have ready (full : ¬ (s.depth == 0) = true) : d.queue ≠ [] := fun e =>
      full (by rw [← settled.queue,e]; rfl)
    cases what with
    | keymap size =>
      dsimp only at ok
      split at ok <;> try contradiction
      split at ok
      · cases ok; exact poll
      · rename_i full
        cases ok
        refine ⟨ready full,?_⟩
        rintro r e t ⟨⟩ same
        simp only [State.take,bind,Except.bind] at same
        split at same <;> try contradiction
        refine install_track ?_ same
        exact ⟨h.live,by first | exact h.closing | rfl,by first | exact h.mutations | rfl,dropped settled⟩
    | discard =>
      dsimp only at ok
      split at ok
      · cases ok; exact poll
      · rename_i full
        cases ok
        refine ⟨ready full,?_⟩
        rintro r e t ⟨⟩ same
        cases same
        exact Calm.track ⟨h.live,by first | exact h.closing | rfl,by first | exact h.mutations | rfl,dropped settled⟩
    | sink payload =>
      dsimp only at ok
      split at ok
      · cases ok; exact poll
      · rename_i full
        cases ok
        refine answer_track (s := {s with now := max s.now sample,mutations := []}) ?_ (by simpa using full) endpoint payload
        exact ⟨h.live,by first | exact h.closing | rfl,by first | exact h.mutations | rfl,settled⟩
  cases ok
  exact idle_track (s := {s with now := max s.now sample,mutations := []})
    ⟨h.live,by first | exact h.closing | rfl,by first | exact h.mutations | rfl,settled⟩ endpoint _

/-- A run of the loop, with the descriptors after each action. `plan` chooses the action, and the answer
and all times are arbitrary. A run in which something fails has no next state: the driver then closes the
endpoint (`cleanup`, `Desk.finish`). -/
inductive History (p : Program σ μ ε ρ) (cfg : Config μ lim) (mode : Runtime.Mode μ) :
    State σ μ ε ρ τ δ lim → Desk → Prop where
  | start {s : State σ μ ε ρ τ δ lim} {asks : ε → Bool} {held : Bool} (ok : start p cfg mode asks held = .ok s) : History p cfg mode s {}
  | step {s t : State σ μ ε ρ τ δ lim} {d e : Desk} (h : History p cfg mode s d) (now : Instant)
      {a : Action δ μ ε ρ τ (Result (State σ μ ε ρ τ δ lim))} (ok : s.plan now = .ok a)
      (answer : d.Gives a (.ok t) e) : History p cfg mode t e

/-- The endpoint is open. `cleanup` closes it. -/
def State.linked (s : State σ μ ε ρ τ δ lim) : Bool := s.endpoint.isSome

/-- The loop knows this many received descriptors that it has not used yet. -/
def State.queued (s : State σ μ ε ρ τ δ lim) : Nat := s.depth

private theorem start_track {p : Program σ μ ε ρ} {cfg : Config μ lim} {mode : Runtime.Mode μ}
    {s : State σ μ ε ρ τ δ lim} {asks : ε → Bool} {held : Bool} (ok : start p cfg mode asks held = .ok s) : Track s {} := by
  have none_ : Settled (lim := lim) 0 {} {} [] {} :=
    ⟨.empty,rfl,rfl,rfl,rfl,Nat.zero_le _,Nat.le_refl (2^63),.refl _,Nat.zero_le _,nofun,nofun,.nil⟩
  simp only [start,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  repeat' split at ok
  all_goals try contradiction
  rename_i made
  cases ok
  have h := prepare_settled made none_
  refine ⟨.empty,fun _ => rfl,?_⟩
  show Shuts _ _ _
  rw [h.2]
  exact h.1

private theorem History.track {p : Program σ μ ε ρ} {cfg : Config μ lim} {mode : Runtime.Mode μ}
    {s : State σ μ ε ρ τ δ lim} {d : Desk} (h : History p cfg mode s d) : Track s d := by
  induction h with
  | start ok => exact start_track ok
  | step _ _ ok answer ih => exact (plan_track ih ok).2 _ _ _ answer rfl

private theorem Later.keeps {G : Desk → Prop} : ∀ {ops : List Mutation} {d : Desk}, Later G ops d →
    ∃ e, G e ∧ e.queue = d.queue ∧ e.sinks = d.sinks ∧ ∀ x, d.pipe = some x → e.pipe = some x
  | [],d,h => ⟨d,h,rfl,rfl,fun _ e => e⟩
  | op :: ops,d,h => by
    obtain ⟨e,goal,a,b,c⟩ := Later.keeps h.2
    refine ⟨e,goal,a.trans ?_,b.trans ?_,fun x has => c x ?_⟩
    · cases op <;> rfl
    · cases op <;> rfl
    · cases op with
      | pipe => rw [h.1.1] at has; cases has
      | alloc | write | dispose => exact has

private theorem Shuts.keeps {G : Desk → Prop} : ∀ {places : List Place} {d : Desk}, Shuts G places d →
    ∃ e, G e ∧ e.queue = d.queue ∧
      (∀ key ∈ d.sinks.map (·.1), .sink key ∈ places ∨ key ∈ e.sinks.map (·.1)) ∧
      ∀ key w, d.pipe = some (key,w) → .pipe key ∈ places ∨ e.pipe = some (key,w)
  | [],d,h => ⟨d,h,rfl,fun _ m => .inr m,fun _ _ e => .inr e⟩
  | place :: places,d,h => by
    obtain ⟨e,goal,a,b,c⟩ := Shuts.keeps h.2
    refine ⟨e,goal,a.trans (by cases place <;> rfl),fun key m => ?_,fun key w has => ?_⟩
    · by_cases same : place = .sink key
      · exact .inl (same ▸ List.mem_cons_self)
      · refine (b key ?_).imp (List.mem_cons_of_mem _) id
        cases place with
        | pipe => exact m
        | sink other =>
          obtain ⟨x,mx,rfl⟩ := List.mem_map.mp m
          refine List.mem_map_of_mem (List.mem_filter.mpr ⟨mx,?_⟩)
          exact bne_iff_ne.mpr fun e => same (by rw [e])
    · cases place with
      | pipe other =>
        obtain ⟨_,own⟩ := h.1
        rw [has] at own
        cases own
        exact .inl List.mem_cons_self
      | sink => exact (c key w has).imp (List.mem_cons_of_mem _) id

private theorem Desk.Gives.sends {d e : Desk} {α : Type} {a : Action δ μ ε ρ τ α} {r : α}
    (g : d.Gives a r e) (h : ∀ n, .received n ∉ d.handed) : ∀ n, .received n ∉ e.handed := by
  cases g with
  | mutate _ op => cases op <;> exact h
  | close _ place => cases place <;> exact h
  | send _ segment _ n =>
    intro m
    split
    · exact h m
    · unfold Desk.hand
      repeat' split
      all_goals simp [h m]
  | _ => exact h

/-- The loop and the endpoint agree about every descriptor, in every run. -/
theorem History.sound {p : Program σ μ ε ρ} {cfg : Config μ lim} {mode : Runtime.Mode μ}
    {s : State σ μ ε ρ τ δ lim} {d : Desk} (h : History p cfg mode s d) :
    (∀ now a, s.plan now = .ok a → d.Allows a) ∧
    d.made.Nodup ∧ (d.closed ++ d.held).Perm d.made ∧
    d.handed.Nodup ∧ (∀ fd ∈ d.handed, fd ∈ d.made ∧ ∀ n, fd ≠ .received n) ∧
    (d.made ≠ [] → s.linked) ∧
    d.queue.length = s.queued ∧
    (∀ key ∈ d.sinks.map (·.1), (s.transfers.writes.find key).isSome ∨ .sink key ∈ s.transfers.closing) ∧
    (∀ key writer, d.pipe = some (key,writer) → .pipe key ∈ s.transfers.closing ∨
      s.transfers.reading = .asked key ∨ ∃ data, s.transfers.reading = .flowing key data) := by
  have track := h.track
  obtain ⟨fair,empty,work⟩ := h.track
  obtain ⟨e,later,queue,sinks,pipe⟩ := work.keeps
  obtain ⟨f,settled,queue',sinks',pipe'⟩ := later.keeps
  refine ⟨fun now a ok => (plan_track track ok).1,fair.once,fair.all,fair.sent,?_,?_,?_,?_,?_⟩
  · have sent : ∀ n, .received n ∉ d.handed := by
      clear track fair empty work e later queue sinks pipe f settled queue' sinks' pipe'
      induction h with
      | start => exact fun _ => List.not_mem_nil
      | step _ _ _ g ih => exact g.sends ih
    exact fun fd m => ⟨fair.own fd m,fun n e => sent n (e ▸ m)⟩
  · intro some_
    unfold State.linked
    cases live : s.endpoint with
    | some => rfl
    | none => rw [empty live] at some_; exact absurd rfl some_
  · rw [← queue,← queue']; exact settled.queue
  · intro key m
    refine (sinks key m).symm.imp (fun m => ?_) id
    rw [← sinks',settled.sinks.mem_iff] at m
    exact (mem_find ..).mp m
  · intro key w has
    refine (pipe key w has).imp id fun has => ?_
    have := settled.pipe
    rw [pipe' _ has] at this
    cases reading : s.transfers.reading <;> rw [reading] at this <;> cases this
    · exact .inl rfl
    · exact .inr ⟨_,rfl⟩

/-! ## What another program can do -/

/-- The same state at this time and with these refusals counted. -/
def State.counted (s : State σ μ ε ρ τ δ lim) (now : Instant) (reasons : List Error) :
    State σ μ ε ρ τ δ lim := {s with now,stats := s.stats.refuse reasons}

/-- The backend in the state of the loop. -/
def State.program (s : State σ μ ε ρ τ δ lim) : Backend.State σ μ ε ρ lim := s.backend

-- Whether work can be issued does not depend on what is done with it.
private theorem issue_error {jobs : Jobs.State Unit μ ρ τ lim} {cmd : Jobs.Command Unit μ ε}
    {α β : Type} {f : Jobs.State Unit μ ρ τ lim → α} {g : Jobs.State Unit μ ρ τ lim → β} {e : Error}
    (h : jobs.issue cmd f = .error e) : jobs.issue cmd g = .error e := by
  cases cmd <;>
    simp only [Jobs.State.issue,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at h ⊢
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; simp_all)

-- Why nothing can be planned, without a look at the transfers.
private def State.fault (s : State σ μ ε ρ τ δ lim) (sample : Instant) : Option Error :=
  if s.endpoint.isNone then none
  else if [s.startup,s.writeUntil,s.fdUntil].reduceOption.any (· ≤ max s.now sample) then
    some (bad "startup, write or descriptor timeout")
  else if s.mutations ≠ [] ∨ s.ready = .read ∨ s.batch.next.isSome then none
  else match s.work with
    | cmd :: _ => match s.jobs.issue cmd id with
      | .error e => some e
      | .ok _ => none
    | [] => if s.out.exit.isSome ∨ s.handled then none
      else match s.backend.descriptor with
        | some (.keymap size) => if size > 262144 then some (bad "keymap exceeds native limit") else none
        | _ => none

private theorem plan_fault {s : State σ μ ε ρ τ δ lim} {now : Instant} {e : Error}
    (h : s.plan now = .error e) : s.fault now = some e := by
  simp only [State.plan,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at h
  unfold State.fault
  cases live : s.endpoint with
  | none => simp only [live] at h; cases h
  | some endpoint =>
  simp only [live] at h
  simp only [Option.isNone_some,Bool.false_eq_true,ite_false]
  split at h
  · rename_i late; rw [ite_eq_left late]; cases h; rfl
  rename_i early
  rw [ite_eq_right early]
  split at h; · cases h
  split at h; · cases h
  rename_i mutations
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  rename_i reading
  split at h
  · split at h
    · split at h <;> cases h
    · cases h
  rename_i sent
  have nothing : ¬ (s.mutations ≠ [] ∨ s.ready = .read ∨ s.batch.next.isSome) := by
    rintro (a|a|a)
    · cases m : s.mutations with
      | nil => exact a m
      | cons op rest => exact mutations op rest m
    · exact reading a
    · obtain ⟨x,has⟩ := Option.isSome_iff_exists.mp a; exact sent x has
  rw [ite_eq_right nothing]
  split at h
  · rename_i work
    split at h <;> cases h
    rename_i failed
    simp only [work,issue_error failed]
  rename_i idle
  have idle : s.work = [] := by
    cases w : s.work with
    | nil => rfl
    | cons x l => exact absurd w (idle x l)
  simp only [idle]
  split at h; · cases h
  rename_i running
  split at h
  · rename_i what descriptor
    split at h; · cases h
    rename_i waits
    have runs : ¬ (s.out.exit.isSome ∨ s.handled = true) := by
      rintro (a|a)
      · obtain ⟨x,has⟩ := Option.isSome_iff_exists.mp a; exact running x has
      · exact waits a
    rw [ite_eq_right runs,descriptor]
    cases what with
    | keymap size =>
      dsimp only at h ⊢
      split at h
      · rename_i large; cases h; rw [ite_eq_left large]
      · split at h <;> cases h
    | discard | sink => dsimp only at h; split at h <;> cases h
  repeat' split at h
  all_goals cases h

private theorem fault_plan {s : State σ μ ε ρ τ δ lim} {now : Instant} {e : Error}
    (closing : s.transfers.closing = []) (due : s.transfers.due = []) (latest : s.transfers.latest = none)
    (h : s.fault now = some e) : s.plan now = .error e := by
  simp only [State.plan,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw]
  unfold State.fault at h
  split at h; · cases h
  rename_i live
  obtain ⟨endpoint,live⟩ : ∃ x, s.endpoint = some x := by
    cases has : s.endpoint with
    | none => exact absurd (by rw [has]; rfl) live
    | some x => exact ⟨x,rfl⟩
  simp only [live]
  split at h
  · rename_i late; rw [ite_eq_left late]; cases h; rfl
  rename_i early
  rw [ite_eq_right early]
  split at h; · cases h
  rename_i nothing
  simp only [not_or,ne_eq,Decidable.not_not] at nothing
  obtain ⟨mutations,reading,sent⟩ := nothing
  have sent : s.batch.next = none := Option.not_isSome_iff_eq_none.mp sent
  simp only [closing,mutations,due,latest,Option.any,Bool.false_eq_true,ite_false,reading,sent]
  split at h
  · rename_i work
    split at h <;> cases h
    rename_i failed
    simp only [work,issue_error failed]
  rename_i idle
  simp only [idle]
  split at h; · cases h
  rename_i runs
  simp only [not_or] at runs
  have running : s.out.exit = none := Option.not_isSome_iff_eq_none.mp runs.1
  simp only [running,runs.2,Bool.false_eq_true,ite_false]
  split at h
  · rename_i descriptor
    split at h <;> cases h
    rename_i large
    simp only [descriptor,large,ite_true]
  · cases h

/-- If no action can be planned, then none can be planned without the transfers either. -/
theorem plan_calm {s : State σ μ ε ρ τ δ lim} {now : Instant} {e : Error}
    (h : s.plan now = .error e) : s.calm.plan now = .error e :=
  fault_plan rfl rfl rfl (show s.calm.fault now = some e from plan_fault (s := s) h)

/-- Every read whose time has come ends without a text, and so does every write. The reasons of the writes
are counted, one for each. Then no transfer is late. -/
theorem expire_late (t : Transfers lim) (now : Instant) :
    (∀ first, (t.expire now).1.latest = some first → now < first) ∧
    (∀ key data, t.reading = .flowing key data → data.expired now →
      (t.expire now).1.reading = .ended (.error Transfer.late)) ∧
    (t.expire now).2.length = (t.writes.entries.filter (·.2.expired now)).length := by
  have writes : ∀ x ∈ (t.writes.expire now).1.entries, now < x.2.latest := fun x m => by
    have := (List.mem_filter.mp m).2
    simpa [Transfer.Outgoing.expired] using this
  have earliest : ∀ first, (t.writes.expire now).1.earliest = some first → now < first := fun first e => by
    have := (List.min?_eq_some_iff.mp e).1
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp this
    exact writes x m
  unfold Transfers.expire
  dsimp only
  split
  · rename_i key data reading
    split
    · exact ⟨earliest,fun _ _ _ _ => rfl,by simp [Transfer.Sinks.expire]⟩
    · rename_i early
      refine ⟨fun first e => ?_,fun _ _ same over => ?_,by simp [Transfer.Sinks.expire]⟩
      case refine_2 => cases reading.symm.trans same; exact absurd over early
      simp only [Transfers.latest,reading] at e
      have := (List.min?_eq_some_iff.mp e).1
      rcases List.mem_cons.mp this with rfl|m
      · simpa [Transfer.Incoming.expired] using early
      · exact earliest first (by simpa using m)
  · rename_i no
    refine ⟨fun first e => earliest first ?_,fun _ _ same => absurd same (no _ _),by simp [Transfer.Sinks.expire]⟩
    unfold Transfers.latest at e
    split at e
    · rename_i reading; exact absurd reading (no _ _)
    · exact e

private theorem wakes_soon (now t first : Nat) (a : t ≤ first) (b : now < first) :
    now + min 60000 ((t-now+999999)/1000000)*1000000 < first + 1000000 := by omega

private theorem timeout_wakes {now first : Instant} {times : List Instant} (m : first ∈ times)
    (later : now < first) : now + (timeout now times.min?).toNat*1000000 < first + 1000000 := by
  cases least : times.min? with
  | none => rw [List.min?_eq_none_iff.mp least] at m; cases m
  | some t =>
    have := (List.min?_eq_some_iff.mp least).2 first m
    have small (n : Nat) : (min 60000 n).toUInt32.toNat = min 60000 n :=
      UInt32.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (Nat.min_le_left ..) (by decide))
    simp only [timeout,small]
    exact wakes_soon now t first this later

/-- What the loop waits for, and what it does with the answers of pipes. -/
def State.Bears (s : State σ μ ε ρ τ δ lim) (now : Instant) :
    Action δ μ ε ρ τ (Result (State σ μ ε ρ τ δ lim)) → Prop
  | .pipeRead _ key _ resume => ∃ data, s.transfers.reading = .flowing key data ∧
      ∀ answer sample, ∃ t time, resume answer sample = .ok t ∧ now ≤ time ∧ sample ≤ time ∧
        t.calm = s.calm.counted time [] ∧ t.transfers.writes = s.transfers.writes ∧
        match data.step time (Transfers.event answer) with
        | .more next => t.transfers.reading = .flowing key next ∧ t.transfers.closing = s.transfers.closing
        | .done text => t.transfers.reading = .ended (.ok text) ∧ t.transfers.closing = s.transfers.closing ++ [.pipe key]
        | .refused why => t.transfers.reading = .ended (.error why) ∧ t.transfers.closing = s.transfers.closing ++ [.pipe key]
  | .sinkWrite _ key data offset length resume => ∃ o, s.transfers.writes.find key = some o ∧
      data = o.payload.bytes ∧ offset.toNat = o.offset ∧
      length.toNat = min 65536 o.remaining ∧ 0 < o.remaining ∧
      (∃ g, o.grant = some g ∧ (o.offset = 0 → now ≤ g.deadline)) ∧
      ∀ answer sample, ∃ t time, resume answer sample = .ok t ∧ now ≤ time ∧ sample ≤ time ∧
        t.transfers.reading = s.transfers.reading ∧
        (∀ other, other ≠ key → t.transfers.writes.find other = s.transfers.writes.find other) ∧
        match o.step time (Transfers.writeEvent answer) with
        | .more next => t.calm = s.calm.counted time [] ∧ t.transfers.writes.find key = some next ∧
            t.transfers.closing = s.transfers.closing
        | .done _ => t.calm = s.calm.counted time [] ∧ t.transfers.writes.find key = none ∧
            t.transfers.closing = s.transfers.closing ++ [.sink key]
        | .refused why => t.calm = s.calm.counted time [why] ∧ t.transfers.writes.find key = none ∧
            t.transfers.closing = s.transfers.closing ++ [.sink key]
  | .sink _ _ resume =>
      (∀ errno sample, ∃ t, resume (.error errno) sample = .ok t ∧
        t.stats = s.stats.refuse [Transfers.gone errno] ∧
        t.transfers.reading = s.transfers.reading ∧ t.transfers.writes = s.transfers.writes) ∧
      ∀ slot sample, slot < 8 → (∀ x ∈ s.transfers.slots, x.2 ≠ slot) →
        ∃ t, resume (.ok slot) sample = .ok t ∧ t.transfers.reading = s.transfers.reading ∧
          t.stats.refused ≤ s.stats.refused + 1
  | .poll _ _ ms resume =>
      (∀ first, s.transfers.latest = some first → ∃ time, now ≤ time ∧ time < first ∧
        time + ms.toNat*1000000 < first + 1000000) ∧
      ∀ mask sample, mask &&& ~~~s.transfers.watched = 0 → ∀ e,
        resume mask sample = .error e → resume (mask &&& 7) sample = .error e
  | _ => True

private theorem polled_masked {s : State σ μ ε ρ τ δ lim} {wake job beat : Option Instant} {mask : UInt32}
    {sample : Instant} (known : mask &&& ~~~s.transfers.watched = 0) {e : Error}
    (h : s.polled wake job beat mask sample = .error e) :
    s.polled wake job beat (mask &&& 7) sample = .error e := by
  have keep (bit : UInt32) (own : 7 &&& bit = bit) : mask &&& 7 &&& bit = mask &&& bit := by
    rw [UInt32.and_assoc,own]
  have known' : mask &&& 7 &&& ~~~s.transfers.watched = 0 := by
    rw [UInt32.and_assoc,UInt32.and_comm 7,← UInt32.and_assoc,known,UInt32.zero_and]
  simp only [State.polled,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw,known,known',
    keep 2 rfl,keep 1 rfl,keep 4 rfl,State.capacity] at h ⊢
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h; by_cases mask &&& 2 = 0 <;> simp_all; done)
    | (by_cases mask &&& 2 = 0 <;> simp_all; done)

private theorem turn_bears (s : State σ μ ε ρ τ δ lim) (endpoint : δ) (place : Place) :
    s.Bears s.now (s.turn endpoint place) := by
  cases place with
  | pipe key =>
    simp only [State.turn]
    split
    · rename_i own data reading
      split
      · rename_i same
        cases beq_iff_eq.mp same
        refine ⟨data,reading,fun answer sample => ⟨_,max s.now sample,rfl,Nat.le_max_left ..,Nat.le_max_right ..,?_⟩⟩
        cases whole : s.transfers with
        | mk r writes slots due closing lastPipe lastSink =>
        have r : r = .flowing key data := by rw [whole] at reading; exact reading
        subst r
        simp only [State.poured,State.part,whole,Transfers.poured]
        split <;> rename_i result <;>
          simp [State.calm,State.counted,Stats.refuse,whole]
      · exact True.intro
    · exact True.intro
  | sink key =>
    simp only [State.turn]
    split
    · exact True.intro
    rename_i o found
    split
    · exact True.intro
    rename_i size
    split
    · exact True.intro
    rename_i nz
    split
    · exact True.intro
    rename_i allowed
    have grant : ∃ g, o.grant = some g ∧ (o.offset = 0 → s.now ≤ g.deadline) := by
      cases h : o.grant with
      | none => simp [writeAllowed,h] at allowed
      | some g =>
        refine ⟨g,rfl,fun eq => ?_⟩
        simpa [writeAllowed,h,eq] using allowed
    have inside := o.inside
    refine ⟨o,found,rfl,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega),
      by simp at nz; omega,grant,fun answer sample =>
      ⟨_,max s.now sample,rfl,Nat.le_max_left ..,Nat.le_max_right ..,?_⟩⟩
    simp only [State.drained,State.settle,State.refuse,Transfers.drained]
    generalize Transfers.writeEvent answer = event
    split
    · rename_i none_
      simp [Transfer.Sinks.step,found] at none_
    all_goals
      rename_i writes result
      obtain ⟨p,has,others,own⟩ := Transfer.Sinks.step_find _ _ _ _ _ _ result
      cases found.symm.trans has
      refine ⟨rfl,others,?_⟩
      split at own <;> try simp only [and_false,reduceCtorEq] at own
      all_goals
        rename_i stepped
        try simp only [stepped]
        first
          | (refine absurd own.2 ?_; simp; done)
          | (refine ⟨?_,own.1,by first | rfl | trivial⟩; simp [State.calm,State.counted,Stats.refuse]; done)
          | (obtain ⟨gone,same⟩ := own
             first | cases same | skip
             unfold Transfers.shut
             exact ⟨by simp [State.calm,State.counted,Stats.refuse],gone,by first | rfl | trivial⟩)

private theorem answer_bears (s : State σ μ ε ρ τ δ lim) (endpoint : δ) (payload : Clipboard.Payload lim) :
    s.Bears s.now (s.answer endpoint payload) := by
  unfold State.answer
  split
  · exact True.intro
  split
  · exact True.intro
  refine ⟨fun errno sample => ⟨_,rfl,rfl,rfl,rfl⟩,fun slot sample small free => ?_⟩
  have free : s.transfers.slots.any (·.2 == slot) = false := by
    rw [List.any_eq_false]; intro x m; simpa using free x m
  have small : ¬ slot ≥ 8 := by simpa using small
  refine ⟨_,by simp only [State.opened,small,free,decide_false,Bool.or_self,Bool.false_eq_true,ite_false]; rfl,?_,?_⟩
  · simp only [State.settle,Transfers.opened]; split <;> rfl
  · simp only [State.settle,State.refuse,Stats.refuse,Transfers.opened]; split <;> simp

private theorem State.Bears.like {s : State σ μ ε ρ τ δ lim} {now : Instant} {due : List Place}
    {time : Instant} {a : Action δ μ ε ρ τ (Result (State σ μ ε ρ τ δ lim))}
    (h : {s with now := now,transfers.due := due}.Bears time a) : s.Bears time a := by
  cases a <;> exact h

/-- Every action bears whatever the pipes do. -/
theorem plan_bears {s : State σ μ ε ρ τ δ lim} {sample : Instant}
    {a : Action δ μ ε ρ τ (Result (State σ μ ε ρ τ δ lim))} (ok : s.plan sample = .ok a) :
    s.Bears sample a := by
  have sooner {x : State σ μ ε ρ τ δ lim} : x.Bears (max s.now sample) a → x.Bears sample a := by
    have le : sample ≤ max s.now sample := Nat.le_max_right ..
    cases a <;> simp only [State.Bears]
    case pipeRead =>
      rintro ⟨data,r,all⟩
      exact ⟨data,r,fun x y => let ⟨t,time,a,b,c⟩ := all x y; ⟨t,time,a,Nat.le_trans le b,c⟩⟩
    case sinkWrite =>
      rintro ⟨o,r,p,q,l,pos,⟨g,eq,early⟩,all⟩
      exact ⟨o,r,p,q,l,pos,⟨g,eq,fun h => Nat.le_trans le (early h)⟩,fun x y => let ⟨t,time,a,b,c⟩ := all x y; ⟨t,time,a,Nat.le_trans le b,c⟩⟩
    case poll =>
      rintro ⟨all,masks⟩
      exact ⟨fun x y => let ⟨time,b,c⟩ := all x y; ⟨time,Nat.le_trans le b,c⟩,masks⟩
    all_goals exact id
  simp only [State.plan,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  split at ok
  case h_2 => cases ok; exact True.intro
  rename_i endpoint live
  split at ok; · cases ok
  split at ok; · cases ok; exact True.intro
  split at ok; · cases ok; exact True.intro
  split at ok; · cases ok; exact True.intro
  rename_i early
  split at ok
  · cases ok
    exact sooner (turn_bears {s with now := max s.now sample,transfers.due := ‹_›} endpoint ‹_›).like
  have waits {writing : Bool} {wake job beat : Option Instant} {times : List Instant} {ms : UInt32}
      (m : ∀ first, s.transfers.latest = some first → first ∈ times)
      (is : ms = 0 ∨ ms = timeout (max s.now sample) times.min?) :
      s.Bears sample (.poll endpoint writing ms ({s with now := max s.now sample}.polled wake job beat)) := by
    refine ⟨fun first e => ⟨max s.now sample,Nat.le_max_right ..,?_⟩,fun mask at_ known e h => ?_⟩
    · have later : max s.now sample < first := by
        rw [e] at early; simpa using early
      refine ⟨later,?_⟩
      rcases is with rfl|rfl
      · exact Nat.lt_of_lt_of_le later (Nat.le_add_right ..)
      · exact timeout_wakes (m first e) later
    · exact polled_masked (s := {s with now := max s.now sample}) known h
  have own (l : List Instant) : ∀ first, s.transfers.latest = some first →
      first ∈ l ++ s.transfers.latest.toList := fun first e => by
    rw [e]; exact List.mem_append_right _ List.mem_cons_self
  split at ok; · cases ok; exact True.intro
  split at ok
  · split at ok
    · split at ok <;> cases ok <;> exact True.intro
    · cases ok; exact waits (own _) (.inr rfl)
  split at ok
  · split at ok <;> cases ok
    exact True.intro
  split at ok; · cases ok; exact True.intro
  split at ok
  · split at ok; · cases ok; exact True.intro
    split at ok
    · split at ok; · cases ok
      split at ok <;> cases ok
      · exact waits (own _) (.inr rfl)
      · exact True.intro
    · split at ok <;> cases ok
      · exact waits (own _) (.inr rfl)
      · split
        · exact True.intro
        · exact True.intro
        · exact (sooner (answer_bears {s with now := max s.now sample} endpoint _)).like
            (due := s.transfers.due)
  cases ok
  unfold State.idle
  repeat' split
  all_goals
    first
      | exact True.intro
      | exact waits (own []) (.inl rfl)
      | exact waits (fun first e => List.mem_append_right _ (List.mem_append_right _ (own _ first e))) (.inr rfl)

/-- The end of a read goes to the backend, and nothing else does. -/
theorem paste_backend {s t : State σ μ ε ρ τ δ lim} {result : Result ByteArray}
    (ok : s.paste result = .ok t) : ∃ out, Backend.pasted s.program result = .ok (t.program,out) := by
  simp only [State.paste,State.follow,State.install,bind,Except.bind,pure,Except.pure,throw,throwThe,
    MonadExceptOf.throw] at ok
  split at ok; · cases ok
  rename_i next turn
  split at ok; · cases ok
  split at ok; · cases ok
  cases ok
  exact ⟨next.2,turn⟩

/-- Two ends of a read that are the same to the backend are the same to the loop. -/
theorem paste_same {s : State σ μ ε ρ τ δ lim} {a b : Result ByteArray}
    (same : Backend.pasted s.program a = Backend.pasted s.program b) : s.paste a = s.paste b := by
  have same : Backend.pasted s.backend a = Backend.pasted s.backend b := same
  simp only [State.paste,same]

/-- A read that failed is one refusal, with the reads behind it that the backend refuses now. The reason
decides nothing else: the turn fails for all reasons or for none. -/
theorem paste_refused {s : State σ μ ε ρ τ δ lim} {reader} (reading : s.program.reader = some reader)
    (why other : Error) :
    (∀ e, s.paste (.error why) = .error e → s.paste (.error other) = .error e) ∧
    ∀ t, s.paste (.error why) = .ok t →
      (∃ rest, t.program.refused = reader.told why :: rest ∧
        t.stats = s.stats.refuse (reader.told why :: rest)) ∧
      ∃ u, s.paste (.error other) = .ok u := by
  obtain ⟨fails,works⟩ := Backend.pasted_refused (s := s.backend) reading why other
  simp only [State.paste,bind,Except.bind]
  cases turn : Backend.pasted s.backend (.error why) with
  | error e => rw [fails e turn]; exact ⟨fun _ h => h,fun _ h => by cases h⟩
  | ok next =>
    obtain ⟨backend,out⟩ := next
    obtain ⟨outputs,rest,refused,same⟩ := works backend out turn
    rw [same]
    simp only [State.follow,State.install,State.refuse,outputs,bind,Except.bind,pure,Except.pure,List.flatMap_nil]
    cases prepare _ _ _ _ _ with
    | error => exact ⟨fun _ h => h,fun _ h => by cases h⟩
    | ok =>
      refine ⟨(fun _ h => by cases h),fun t h => ?_⟩
      cases h
      exact ⟨⟨rest,refused,by simp [refused,Stats.refuse]⟩,_,rfl⟩

/-! ## When the held key repeats -/

/-- The time of the loop. It never goes back. -/
def State.time (s : State σ μ ε ρ τ δ lim) : Instant := s.now

/-- The loop repeats the held key next, before it reads again. -/
def State.beats (s : State σ μ ε ρ τ δ lim) : Bool := s.ready == .again

/-- The only place where the loop repeats a key is a turn of `Backend.repeated`. -/
theorem again_backend {s t : State σ μ ε ρ τ δ lim} (ok : s.again = .ok t) :
    t.beats = false ∧ ∃ out, Backend.repeated s.program s.time = .ok (t.program,out) := by
  simp only [State.again,State.follow,State.install,bind,Except.bind,pure,Except.pure,throw,throwThe,
    MonadExceptOf.throw] at ok
  split at ok; · cases ok
  rename_i next turn
  split at ok; · cases ok
  split at ok; · cases ok
  cases ok
  exact ⟨rfl,next.2,turn⟩

private theorem follow_beats {s t : State σ μ ε ρ τ δ lim} {next : Backend.State σ μ ε ρ lim × Output μ ε}
    (ok : s.follow next = .ok t) : t.beats = false := by
  simp only [State.follow,State.install,bind,Except.bind,pure,Except.pure,throw,throwThe,
    MonadExceptOf.throw] at ok
  split at ok; · cases ok
  split at ok; · cases ok
  cases ok
  rfl

private theorem step_beats {s t : State σ μ ε ρ τ δ lim} {input : HostInput μ ρ}
    (ok : s.step input = .ok t) : t.beats = false := by
  simp only [State.step,bind,Except.bind] at ok
  split at ok; · cases ok
  exact follow_beats ok

private theorem eof_beats {s t : State σ μ ε ρ τ δ lim} (ok : s.eof = .ok t) : t.beats = false := by
  simp only [State.eof,bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at ok
  repeat' split at ok
  all_goals first | contradiction | exact step_beats ok

private theorem polled_beats {s t : State σ μ ε ρ τ δ lim} {wake job beat : Option Instant} {mask : UInt32}
    {sample : Instant} (ok : s.polled wake job beat mask sample = .ok t)
    (beats : t.beats = true) : mask &&& 1 = 0 ∧ ∃ due, beat = some due ∧ due ≤ t.time := by
  simp only [State.polled,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  repeat' split at ok
  all_goals try contradiction
  all_goals try (rw [eof_beats ok] at beats; cases beats)
  all_goals try (cases ok; cases beats; done)
  all_goals
    cases ok
    rename_i unread now_
    obtain ⟨due,has,early⟩ := (Option.any_eq_true ..).mp (Bool.and_eq_true_iff.mp now_).1
    exact ⟨by simpa using unread,due,has,of_decide_eq_true early⟩

/-- What an action does for the repeat of a held key.

A `poll` that only waits, with no descriptor missing, sleeps no longer than until the next repeat, rounded up
to a millisecond. The answer of a `poll` lets the loop repeat the key next (`State.beats`) only if nothing is
there to read and the time has come. No other action does that. -/
def State.Paces (s : State σ μ ε ρ τ δ lim) (sample : Instant) :
    Action δ μ ε ρ τ (Result (State σ μ ε ρ τ δ lim)) → Prop
  | .poll _ writing ms resume =>
    (writing = false → s.program.descriptor = none → ∀ due, s.program.repeatAt = some due →
      ms = 0 ∨ max s.time sample + ms.toNat*1000000 < due + 1000000) ∧
    ∀ mask later t, resume mask later = .ok t → t.beats = true →
      mask &&& 1 = 0 ∧ ∃ due, s.program.repeatAt = some due ∧ due ≤ t.time
  | a => ∀ (d : Desk) r e t, d.Gives a r e → r = .ok t → t.beats = true → s.beats = true

private theorem timeout_late {now first : Instant} {times : List Instant} (m : first ∈ times)
    (late : first ≤ now) : timeout now times.min? = 0 := by
  cases least : times.min? with
  | none => rw [List.min?_eq_none_iff.mp least] at m; cases m
  | some t =>
    have := Nat.le_trans ((List.min?_eq_some_iff.mp least).2 first m) late
    have zero : t - now = 0 := Nat.sub_eq_zero_of_le this
    simp [timeout,zero]

private theorem idle_paces (s : State σ μ ε ρ τ δ lim) (endpoint : δ) (limits : List Instant) :
    s.Paces s.now (s.idle endpoint limits) := by
  have step {x : State σ μ ε ρ τ δ lim} {input : HostInput μ ρ} :
      s.Paces s.now (.advance (x.step input)) := by
    rintro d r e t ⟨⟩ same beats
    rw [step_beats same] at beats; cases beats
  unfold State.idle
  split
  · exact step
  split
  · rintro d r e t ⟨⟩ same beats
    simp only [State.paste,bind,Except.bind] at same
    split at same <;> try contradiction
    rw [follow_beats same] at beats; cases beats
  split
  · rintro d r e t ⟨⟩ same beats
    simp only [State.release,bind,Except.bind] at same
    split at same <;> try contradiction
    rw [follow_beats same] at beats; cases beats
  split
  · exact step
  split
  · rintro d r e t ⟨⟩ same beats
    rw [(again_backend same).1] at beats; cases beats
  split
  · exact step
  split
  · rintro d r e t ⟨⟩ same beats
    rename_i yields
    obtain ⟨_,rfl⟩ := probe_yields yields
    cases same
    exact beats
  split
  · rintro d r e t ⟨⟩ same beats
    rename_i yields
    obtain ⟨_,_,rfl⟩ := arrive_yields yields
    cases same
    exact beats
  split
  · rintro d r e t ⟨⟩ same beats
    simp only [State.clock,bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at same
    repeat' split at same
    all_goals first | contradiction | (rw [step_beats same] at beats; cases beats)
  · refine ⟨fun _ _ due has => ?_,fun mask later t same beats => polled_beats same beats⟩
    have has : s.backend.repeatAt = some due := has
    split
    · exact .inl rfl
    · by_cases later : s.now < due
      · refine .inr ?_
        show max s.now s.now + _ < _
        rw [Nat.max_self]
        exact timeout_wakes (by rw [has]; exact List.mem_append_left _ List.mem_cons_self) later
      · exact .inl (timeout_late (by rw [has]; exact List.mem_append_left _ List.mem_cons_self)
          (Nat.le_of_not_lt later))

private theorem turn_paces (s : State σ μ ε ρ τ δ lim) (endpoint : δ) (place : Place) :
    s.Paces s.now (s.turn endpoint place) := by
  cases place <;> simp only [State.turn]
  all_goals repeat' split
  all_goals
    rintro d r e t ⟨⟩ same beats
    cases same
    exact beats

private theorem answer_paces (s : State σ μ ε ρ τ δ lim) (endpoint : δ) (payload : Clipboard.Payload lim) :
    s.Paces s.now (s.answer endpoint payload) := by
  unfold State.answer
  repeat' split
  all_goals
    rintro d r e t ⟨⟩ same beats
    first
      | (cases same; exact beats)
      | (simp only [State.opened,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at same
         repeat' split at same
         all_goals first | contradiction | (cases same; exact beats))

private theorem recv_beats {s t : State σ μ ε ρ τ δ lim} {packet : Option (ByteArray × UInt32)}
    {sample : Instant} (ok : s.recv packet sample = .ok t) : t.beats = false := by
  simp only [State.recv,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; rfl) | exact eof_beats ok

private theorem sent_beats {s t : State σ μ ε ρ τ δ lim} {n : UInt32} {sample : Instant}
    (ok : s.sent n sample = .ok t) : t.beats = false := by
  simp only [State.sent,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> cases ok
  rfl

private theorem deny_beats {s t : State σ μ ε ρ τ δ lim} {c : Backend.SelectionClaim}
    (ok : s.deny c = .ok t) : t.beats = false := by
  simp only [State.deny,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> cases ok
  rfl

/-- Every action keeps to that. -/
theorem plan_paces {s : State σ μ ε ρ τ δ lim} {sample : Instant}
    {a : Action δ μ ε ρ τ (Result (State σ μ ε ρ τ δ lim))} (ok : s.plan sample = .ok a) :
    s.Paces sample a := by
  have waits {endpoint : δ} {writing : Bool} {wake job : Option Instant} {ms : UInt32}
      (no : writing = true ∨ s.backend.descriptor ≠ none) :
      s.Paces sample (.poll endpoint writing ms ({s with now := max s.now sample}.polled wake job none)) := by
    refine ⟨fun a b => ?_,fun mask later t same beats => ?_⟩
    · rcases no with no | no
      · rw [a] at no; cases no
      · exact absurd b no
    · obtain ⟨_,_,none_,_⟩ := polled_beats same beats
      cases none_
  -- The time in the state is the only difference.
  have sooner {x : State σ μ ε ρ τ δ lim} (h : x.Paces x.now a) (time : x.now = max s.now sample)
      (ready : x.ready = s.ready) (same : x.backend = s.backend) : s.Paces sample a := by
    have beats : x.beats = s.beats := by simp only [State.beats,ready]
    cases a
    case poll =>
      simp only [State.Paces,State.program,State.time,same,time,Nat.max_self] at h ⊢
      exact h
    all_goals exact fun d r e t a b c => beats ▸ h d r e t a b c
  simp only [State.plan,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  split at ok
  case h_2 => cases ok; rintro d r e t ⟨⟩ same beats; cases same; exact beats
  split at ok; · cases ok
  split at ok; · cases ok; rintro d r e t ⟨⟩ same beats; cases same; exact beats
  split at ok; · cases ok; rintro d r e t ⟨⟩ same beats; cases same; exact beats
  split at ok; · cases ok; rintro d r e t ⟨⟩ same beats; cases same; exact beats
  split at ok
  · cases ok
    rename_i place rest _
    exact sooner (x := {s with now := max s.now sample,transfers.due := rest}) (turn_paces _ _ _) rfl rfl rfl
  split at ok
  · cases ok
    rintro d r e t ⟨⟩ same beats <;> (rw [recv_beats same] at beats; cases beats)
  split at ok
  · split at ok
    · split at ok <;> cases ok
      · rintro d r e t ⟨⟩ same beats
        rw [deny_beats same] at beats; cases beats
      · rintro d r e t ⟨⟩ same beats
        rw [sent_beats same] at beats; cases beats
    · cases ok; exact waits (.inl rfl)
  split at ok
  · split at ok <;> cases ok
    rename_i issued
    rintro d r e t ⟨⟩ same beats
    rename_i yields
    obtain ⟨_,rfl⟩ := issue_yields issued yields
    cases same
    exact beats
  split at ok; · cases ok; rintro d r e t ⟨⟩
  split at ok
  · rename_i what wanted
    have no : s.backend.descriptor ≠ none := by rw [wanted]; nofun
    split at ok
    · cases ok
      rintro d r e t ⟨⟩ same beats
      simp only [State.serve,bind,Except.bind] at same
      split at same <;> try contradiction
      rw [follow_beats same] at beats; cases beats
    split at ok
    · split at ok; · cases ok
      split at ok <;> cases ok
      · exact waits (.inr no)
      · rintro d r e t ⟨⟩ same beats
        simp only [State.take,bind,Except.bind] at same
        split at same <;> try contradiction
        rw [follow_beats same] at beats; cases beats
    · split at ok <;> cases ok
      · exact waits (.inr no)
      · split
        · rintro d r e t ⟨⟩ same beats
          simp only [State.take,bind,Except.bind] at same
          split at same <;> try contradiction
          rw [follow_beats same] at beats; cases beats
        · rintro d r e t ⟨⟩ same beats; cases same; exact beats
        · exact sooner (answer_paces {s with now := max s.now sample} _ _) rfl rfl rfl
  cases ok
  exact sooner (idle_paces {s with now := max s.now sample} _ _) rfl rfl rfl

/-! ## Installing a backend turn (review/PLAN.md §3c, C-1, B-7) -/

/-- Ordered projection of a session's operations into native mutations,
descriptor attachments and read state. Only a receive changes the transfers.
Its single fresh key occurs at the byte designated by the session. -/
inductive Assembly : Transfers lim → List Operation → List Mutation →
    List (Nat × UInt64) → Transfers lim → Prop where
  | nil (t) : Assembly t [] [] [] t
  | allocate {t ops work marks u} (h : Registry.Handle "wl_shm_pool") (size offset key)
      (gen : UInt64.toNat key = h.generation) (low : key.toNat < 2^63)
      (tail : Assembly t ops work marks u) :
      Assembly t (.allocate h size offset :: ops) (.alloc key size.toUInt32 :: work)
        ((offset,key) :: marks) u
  | write {t ops work marks u} (h : Registry.Handle "wl_shm_pool") (offset pixels key)
      (gen : UInt64.toNat key = h.generation) (low : key.toNat < 2^63)
      (tail : Assembly t ops work marks u) :
      Assembly t (.write h offset pixels :: ops) (.write key offset.toUInt32 pixels :: work) marks u
  | dispose {t ops work marks u} (h : Registry.Handle "wl_shm_pool") (key : UInt64)
      (gen : key.toNat = h.generation) (low : key.toNat < 2^63)
      (tail : Assembly t ops work marks u) :
      Assembly t (.dispose h :: ops) (.dispose key :: work) marks u
  | receive {t : Transfers lim} {ops work marks u} (offset : Nat)
      (idle : t.reading = .idle) (room : t.lastPipe ≠ 0xffffffffffffffff)
      (tail : Assembly {t with reading := .asked (t.lastPipe+1),lastPipe := t.lastPipe+1}
        ops work marks u) :
      Assembly t (.receive offset :: ops) (.pipe (t.lastPipe+1) :: work)
        ((offset,t.lastPipe+1) :: marks) u

private theorem Draft.assembly {budget : Nat} : ∀ (ops : List Operation) {a b : Draft lim},
    ops.foldlM (Draft.add budget) a = .ok b →
    ∃ work marks, b.actions.toList = a.actions.toList ++ work ∧
      b.anchors.toList = a.anchors.toList ++ marks ∧ Assembly a.transfers ops work marks b.transfers
  | [],a,b,ok => by
    cases ok
    exact ⟨[],[],by simp,by simp,.nil _⟩
  | op :: ops,a,b,ok => by
    rw [List.foldlM_cons] at ok
    simp only [bind,Except.bind] at ok
    split at ok <;> try contradiction
    rename_i next one
    obtain ⟨work,marks,actions,anchors,tail⟩ := Draft.assembly ops ok
    cases op with
    | allocate h size offset =>
      simp only [Draft.add,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at one
      split at one <;> try contradiction
      rename_i key named
      obtain ⟨gen,low⟩ := poolKey_nat named
      repeat' split at one <;> try contradiction
      cases one
      refine ⟨_,_,?_,?_,.allocate h size offset key gen low tail⟩
      · simpa using actions
      · simpa using anchors
    | write h offset pixels =>
      simp only [Draft.add,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at one
      split at one <;> try contradiction
      rename_i key named
      obtain ⟨gen,low⟩ := poolKey_nat named
      repeat' split at one <;> try contradiction
      cases one
      exact ⟨_,_,by simpa using actions,anchors,.write h offset pixels key gen low tail⟩
    | dispose h =>
      simp only [Draft.add,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at one
      split at one <;> try contradiction
      rename_i key named
      obtain ⟨gen,low⟩ := poolKey_nat named
      split at one <;> cases one
      exact ⟨_,_,by simpa using actions,anchors,.dispose h key gen low tail⟩
    | receive offset =>
      simp only [Draft.add,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at one
      have idle : a.transfers.reading = .idle := by
        cases reading : a.transfers.reading with
        | idle => rfl
        | asked | flowing | ended => simp [reading] at one
      have room : a.transfers.lastPipe ≠ 0xffffffffffffffff := fun e => by simp [e] at one
      simp only [idle,beq_eq_false_iff_ne.mpr room,Bool.not_true,Bool.or_false,Bool.false_eq_true,
        ite_false,Except.ok.injEq] at one
      subst next
      refine ⟨_,_,?_,?_,.receive offset idle room tail⟩
      · simpa using actions
      · simpa using anchors

/-- Every pending attachment is ahead of the cursor, inside the batch,
and strictly before the next one. Zero denotes a plain send. -/
def Ordered (stop lower : Nat) : List (Nat × UInt64) → Prop
  | [] => True
  | (i,key)::rest => lower ≤ i ∧ i < stop ∧ key ≠ 0 ∧ Ordered stop (i+1) rest

/-- The cursor and all attachments fit the actual bytes and native ABI. -/
def Batch.Valid (b : Batch) : Prop :=
  b.bytes.size ≤ 0xffffffff ∧ b.offset ≤ b.bytes.size ∧ Ordered b.bytes.size b.offset b.anchors

private theorem checked {bytes : ByteArray} {marks : List (Nat × UInt64)} {lower final : Nat}
    (h : (forIn marks lower fun x n =>
      if x.2 == 0 || decide (x.1 < n) || decide (x.1 ≥ bytes.size) then
        Except.error (bad "invalid pool attachment")
      else Except.ok (ForInStep.yield (x.1+1))) = Except.ok final) :
    Ordered bytes.size lower marks := by
  induction marks generalizing lower with
  | nil => trivial
  | cons a rest ih =>
    simp only [List.forIn_cons,bind,Except.bind] at h
    split at h <;> try contradiction
    rename_i act
    split at act <;> cases act
    rename_i valid
    simp at valid
    exact ⟨by omega,by omega,valid.1.1,ih h⟩

/-- Every successful batch starts with a valid native send cursor. -/
theorem batch_valid {bytes anchors b} (ok : batch bytes anchors = .ok b) : b.Valid := by
  simp only [batch,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  split at ok <;> try contradiction
  split at ok <;> cases ok
  rename_i done
  exact ⟨by dsimp; omega,Nat.zero_le _,checked done⟩

/-- Remaining attachment list following any positive send. -/
def Batch.remaining (b : Batch) (key : UInt64) :=
  if key == 0 then b.anchors else b.anchors.drop 1

/-- The raw bytes stay intact. The offered range is positive and cannot
cross another attachment, even if only a prefix is acknowledged. -/
structure Batch.Range (b : Batch) (seg : Segment) : Prop where
  bytes : seg.bytes = b.bytes
  start : seg.offset.toNat = b.offset
  positive : 0 < seg.length.toNat
  bounded : seg.length.toNat ≤ 65536
  inside : b.offset + seg.length.toNat ≤ b.bytes.size
  key : seg.key ≠ 0 → b.anchors = (b.offset,seg.key) :: b.remaining seg.key
  after : ∀ n ≤ seg.length.toNat, Ordered b.bytes.size (b.offset+n) (b.remaining seg.key)

private theorem gap {stop off : Nat} {rest : List (Nat × UInt64)}
    (live : off < stop) (ord : Ordered stop (off+1) rest) :
    let endAt := (rest.head?.map Prod.fst).getD stop
    off < endAt ∧ endAt ≤ stop ∧ ∀ n ≤ endAt-off, Ordered stop (off+n) rest := by
  cases rest with
  | nil => exact ⟨live,Nat.le_refl _,fun _ _ => trivial⟩
  | cons a rest =>
    simp only [Ordered] at ord
    simp only [List.head?_cons,Option.map_some,Option.getD_some,Ordered]
    exact ⟨by omega,by omega,fun n h => ⟨by omega,ord.2⟩⟩

private theorem range_aux {b : Batch} (valid : b.Valid) (live : b.offset < b.bytes.size)
    (key : UInt64) (rest : List (Nat × UInt64)) (same : b.remaining key = rest)
    (attached : key ≠ 0 → b.anchors = (b.offset,key)::rest)
    (ord : Ordered b.bytes.size (b.offset+1) rest) :
    b.Range ⟨b.bytes,b.offset.toUInt32,
      (min 65536 ((rest.head?.map Prod.fst).getD b.bytes.size-b.offset)).toUInt32,key⟩ := by
  obtain ⟨ahead,inside,later⟩ := gap live ord
  have size := valid.1
  have len : ∀ n, (min 65536 n).toUInt32.toNat = min 65536 n :=
    fun _ => Nat.mod_eq_of_lt (by omega)
  refine ⟨rfl,Nat.mod_eq_of_lt (by omega),?_,?_,?_,?_,?_⟩
  · simp only [len]; omega
  · simp only [len]; omega
  · simp only [len]; omega
  · rw [same]; exact attached
  · simp only [same,len]; exact fun n h => later n (by omega)

/-- The actual segment is bounded and uses just the current attachment. -/
theorem Batch.next_range {b : Batch} {seg : Segment} (valid : b.Valid)
    (offer : b.next = some seg) : b.Range seg := by
  unfold Batch.next at offer
  simp only [guard,bind,Option.bind] at offer
  split at offer <;> try contradiction
  rename_i ready
  split at ready <;> try contradiction
  rename_i live
  have ord := valid.2.2
  cases marks : b.anchors with
  | nil =>
    simp [marks] at offer
    subst seg
    exact range_aux valid live 0 [] (by simp [Batch.remaining,marks]) (by simp) trivial
  | cons a rest =>
    rw [marks] at ord
    simp only [Ordered] at ord
    simp only [marks] at offer
    split at offer <;> cases offer
    · rename_i eq
      have same := beq_iff_eq.mp eq
      apply range_aux valid live a.2 rest
      · simp [Batch.remaining,marks,ord.2.2.1]
      · simp [marks,same]
      · rw [same]; exact ord.2.2.2
    · rename_i ne
      have diff := mt beq_iff_eq.mpr ne
      exact range_aux valid live 0 (a::rest) (by simp [Batch.remaining,marks]) (by simp)
        ⟨by omega,ord.2⟩

private theorem batch_exact {bytes anchors b} (ok : batch bytes anchors = .ok b) :
    b.bytes = bytes ∧ b.offset = 0 ∧ b.anchors = anchors := by
  simp only [batch,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  split at ok <;> try contradiction
  split at ok <;> cases ok
  exact ⟨rfl,rfl,rfl⟩

private theorem prepare_exact {pools : Pools} {t : Transfers lim} {budget : Nat} {ops : Array Operation} {display : ByteArray}
    {draft : Draft lim} {bytes : Batch} (ok : prepare pools t budget ops display = .ok (draft,bytes)) :
    bytes.bytes = display ∧ bytes.offset = 0 ∧ bytes.Valid ∧
    Assembly t ops.toList draft.actions.toList bytes.anchors draft.transfers := by
  simp only [prepare,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i all
  split at ok <;> cases ok
  rename_i made
  obtain ⟨raw,offset,marks⟩ := batch_exact made
  obtain ⟨_,_,actions,anchors,h⟩ := Draft.assembly _ all
  rw [marks,actions,anchors]
  exact ⟨raw,offset,batch_valid made,h⟩

open Backend.History (Call)

variable {s t : State σ μ ε ρ τ δ lim}
  {p : Program σ μ ε ρ} {cfg : Config μ lim} {mode : Runtime.Mode μ}
  {result : Backend.State σ μ ε ρ lim × Output μ ε}

/-- The backend and exact output installed together by the last successful
call. This includes discovery turns with no application reports. -/
def State.current (s : State σ μ ε ρ τ δ lim) := (s.backend,s.out)

/-- Transport position on a just-installed batch, before sending any
bytes or applying any native mutations. -/
def State.Prepared (s : State σ μ ε ρ τ δ lim) (base : Transfers lim) : Prop :=
  s.batch.bytes = s.out.display ∧ s.batch.offset = 0 ∧ s.batch.Valid ∧
  Assembly base s.backend.session.operations.toList s.mutations s.batch.anchors s.transfers

/-- Installation takes ownership of precisely the given backend result.
A missing reader abandons any previous read before staging new work.
The endpoint and incoming descriptor queue are carried through. -/
structure State.Installed (s : State σ μ ε ρ τ δ lim)
    (result : Backend.State σ μ ε ρ lim × Output μ ε) (t : State σ μ ε ρ τ δ lim) : Prop where
  current : t.current = result
  descriptor : t.program.descriptor = result.1.descriptor
  config : t.cfg = s.cfg
  endpoint : t.endpoint = s.endpoint
  depth : t.queued = s.queued
  handled : t.handled = s.handled
  received : t.received = s.received
  time : t.time = s.time
  work : t.work = result.2.outputs.toList.flatMap (Jobs.commands ())
  clean : result.2.outputs.toList.flatMap (·.failures) = []
  prepared : t.Prepared (if result.1.reader.isNone then s.transfers.abandon else s.transfers)
  timeout : t.fdUntil = if result.1.descriptor.isSome then some (s.time+stall) else none
  sending : t.writeUntil = if t.batch.next.isSome then some (s.time+stall) else none
  stats : t.stats = s.stats.refuse
    (result.2.outputs.toList.flatMap fun o => o.refusals ++ o.records.filterMap declined)

/-- An installation failure cannot supply a successor with a substitute
output. In every success the unmodified pair is retained. -/
theorem State.install_exact (ok : s.install result = .ok t) : Installed s result t := by
  simp only [install,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  split at ok <;> try contradiction
  rename_i clean
  split at ok <;> try contradiction
  rename_i draft made
  cases ok
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,prepare_exact made,rfl,rfl,rfl⟩
  cases h : result.2.outputs.toList.flatMap (·.failures) with
  | nil => rfl
  | cons => exact False.elim (clean _ _ h)

/-- The real loop enables the clipboard explicitly. Epoch zero is the
backend startup time, before the first configure. -/
theorem start_exact {asks : ε → Bool} {held : Bool} (ok : start p cfg mode asks held = .ok s) :
    Backend.start p {cfg.backend with clipboard := true} mode 0 asks held = .ok s.current ∧
    s.Prepared {} ∧ s.queued = 0 ∧ s.linked = false ∧ s.time = 0 ∧ s.cfg = cfg ∧
    s.handled = false ∧ s.received = .empty := by
  simp only [start,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  repeat' split at ok <;> try contradiction
  rename_i made
  cases ok
  exact ⟨by assumption,prepare_exact made,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Link each of the six actual callback results to its backend operation,
including calls whose backend or subsequent installation fails. -/
inductive Callback (s : State σ μ ε ρ τ δ lim) :
    Call μ ρ → Result (State σ μ ε ρ τ δ lim) → Prop where
  | step (i) : Callback s (.step i) (s.step i)
  | serve : Callback s .served s.serve
  | paste (answer) : Callback s (.pasted answer) (s.paste answer)
  | again : Callback s (.repeated s.time) s.again
  | release (claim) : Callback s (.denied claim.frame.source) (s.release claim)
  | take (bytes) : Callback s (.keymap bytes) (s.take bytes)

/-- The pre-install state used by the six callbacks. The end of a source that was never selected may count a
later copy that is lost with it. Keep the specific
descriptor accounting change for a keymap separate from the completion
of a sink, whose descriptor has already been consumed. -/
def State.Staged (s : State σ μ ε ρ τ δ lim) (op : Call μ ρ)
    (result : Backend.State σ μ ε ρ lim × Output μ ε) (u : State σ μ ε ρ τ δ lim) : Prop :=
  match op with
  | .step _ => u = s.refuse result.1.refused
  | .served => u = State.refuse {s with handled := false} result.1.refused
  | .pasted _ => u = State.refuse {s with transfers.reading := .idle} result.1.refused
  | .repeated _ => u = State.refuse {s with repeated := true} result.1.refused
  | .keymap _ => u = State.refuse {s with depth := s.depth - 1} result.1.refused
  | .denied _ => ∃ why, (why = [] ∨ why = [unapproved]) ∧
      u = State.refuse {s with denied := none,stats := s.stats.refuse why} result.1.refused

variable {op : Call μ ρ} {outcome : Result (State σ μ ε ρ τ δ lim)}

/-- Only the paste takes something from the transfers before the installation. -/
theorem State.Staged.transfers {u : State σ μ ε ρ τ δ lim} (h : s.Staged op result u) :
    u.transfers = match op with
      | .pasted _ => {s.transfers with reading := .idle}
      | _ => s.transfers := by
  cases op <;> simp only [State.Staged] at h <;>
    first | (subst u; rfl) | (obtain ⟨_,_,rfl⟩ := h; rfl)

/-- A backend error is propagated directly. Otherwise the loop installs
the same pair after charging the backend refusals exactly once. -/
theorem Callback.factor (actual : Callback s op outcome) :
    (∃ err, op.invoke s.program = .error err ∧ outcome = .error err) ∨
    ∃ result u, op.invoke s.program = .ok result ∧ s.Staged op result u ∧ u.install result = outcome := by
  cases actual with
  | release claim =>
    simp only [State.release,State.follow,Call.invoke,State.program,bind,Except.bind]
    cases invoke : Backend.denied s.backend claim.frame.source with
    | error err => exact .inl ⟨_,rfl,rfl⟩
    | ok result =>
      refine .inr ⟨_,_,rfl,⟨_,?_,rfl⟩,rfl⟩
      split <;> simp
  | step | serve | paste | again | take =>
  all_goals
    simp only [State.step,State.serve,State.paste,State.again,State.take,State.follow,
      Call.invoke,State.program,State.time,bind,Except.bind]
    split
  all_goals rename_i value invoke
  all_goals first
    | exact .inl ⟨_,invoke,rfl⟩
    | exact .inr ⟨_,_,invoke,rfl,rfl⟩

/-- A successful callback advances the backend by one exact call.
The only FIFO decrement here belongs to the actual keymap callback. -/
theorem Callback.success (actual : Callback s op (.ok t)) :
    op.invoke s.program = .ok t.current ∧
    (∃ u, s.Staged op t.current u ∧ u.install t.current = .ok t ∧ u.Installed t.current t) ∧
    t.queued = (match op with | .keymap _ => s.queued - 1 | _ => s.queued) ∧
    t.handled = (match op with | .served => false | _ => s.handled) ∧
    t.time = s.time ∧ t.endpoint = s.endpoint ∧ t.cfg = s.cfg ∧
    (∀ time, op = .repeated time → time = s.time) := by
  have timed : ∀ time, op = .repeated time → time = s.time := by
    intro time eq
    generalize h : (Except.ok t : Result _) = value at actual
    cases actual <;> cases eq
    rfl
  rcases actual.factor with ⟨_,_,bad⟩ | ⟨result,u,invoked,staged,ok⟩
  · contradiction
  have installed := State.install_exact ok
  have eq := installed.current
  subst result
  refine ⟨invoked,⟨u,staged,ok,installed⟩,?_,?_,?_,?_,?_,timed⟩
  all_goals
    cases op <;> simp only [State.Staged] at staged <;>
      first | subst u | (obtain ⟨why,_,rfl⟩ := staged)
  all_goals first | exact installed.depth | exact installed.handled | exact installed.time |
    exact installed.endpoint | exact installed.config

/-- A failed installation either propagates the first reported failure
or fails the actual bounded preparation of the display and descriptors. -/
theorem State.install_failure {why : Error} (bad : s.install result = .error why) :
    (∃ rest, result.2.outputs.toList.flatMap (·.failures) = why :: rest) ∨
    (result.2.outputs.toList.flatMap (·.failures) = [] ∧
      prepare s.pools (if result.1.reader.isNone then s.transfers.abandon else s.transfers)
        s.cfg.poolBudget result.1.session.operations result.2.display = .error why) := by
  simp only [install,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at bad
  split at bad
  · rename_i head
    cases bad
    exact .inl ⟨_,head⟩
  rename_i clean
  split at bad <;> cases bad
  refine .inr ⟨?_,by assumption⟩
  cases h : result.2.outputs.toList.flatMap (·.failures) with
  | nil => rfl
  | cons => exact False.elim (clean _ _ h)

/-- Invalid grants stop before startup. Once both checks pass, an error
comes from the actual backend launch or its own output preparation. -/
theorem start_failure {asks : ε → Bool} {held : Bool} {why : Error} (bad : (start p cfg mode asks held : Result (State σ μ ε ρ τ δ lim)) = .error why) :
    ((!cfg.path.startsWith "/" || cfg.path.utf8ByteSize > 107 || cfg.path.contains (Char.ofNat 0)) = true ∧
      why = .invalidArgument "invalid Wayland socket path") ∨
    ((cfg.poolBudget == 0 || cfg.poolBudget > 0xffffffff) = true ∧
      why = .invalidArgument "invalid Wayland pool budget") ∨
    Backend.start p {cfg.backend with clipboard := true} mode 0 asks held = .error why ∨
    (∃ result, Backend.start p {cfg.backend with clipboard := true} mode 0 asks held = .ok result ∧
      prepare (lim := lim) {} {} cfg.poolBudget result.1.session.operations result.2.display = .error why) := by
  simp only [start,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at bad
  split at bad
  · cases bad; exact .inl ⟨by assumption,rfl⟩
  split at bad
  · cases bad; exact .inr (.inl ⟨by assumption,rfl⟩)
  split at bad
  · cases bad; exact .inr (.inr (.inl (by assumption)))
  rename_i result launch
  split at bad <;> cases bad
  exact .inr (.inr (.inr ⟨result,launch,by assumption⟩))

/-- One projected scheduler turn. A turn that only performs transport
retains the entire pair. Staging a job, a clock sample or an incoming
packet before a callback also retains the entire preceding pair. -/
inductive Advance (s : State σ μ ε ρ τ δ lim) :
    Option (Call μ ρ) → State σ μ ε ρ τ δ lim → Prop where
  | keep {t : State σ μ ε ρ τ δ lim} : t.current = s.current → Advance s none t
  | invoke {u t : State σ μ ε ρ τ δ lim} {op : Call μ ρ} : u.current = s.current → Callback u op (.ok t) → Advance s (some op) t

/-- A successful invocation contributes one call even if no application
budget ran. The actual callback term supplies the argument and sample. -/
theorem Callback.advance (actual : Callback s op outcome) (ok : outcome = .ok t) :
    Advance s (some op) t := by
  subst outcome
  exact .invoke (u := s) rfl actual

/-- Staging the input to a planned action keeps the previous backend
result. Transport proofs supply this equality at each concrete branch. -/
theorem Advance.before {u : State σ μ ε ρ τ δ lim} {tag : Option (Call μ ρ)}
    (h : Advance u tag t) (same : u.current = s.current) : Advance s tag t := by
  cases h with
  | keep eq => exact .keep (eq.trans same)
  | invoke eq actual => exact .invoke (eq.trans same) actual

/-- Acknowledgements conserve the byte string and advance by just the
accepted count. Zero keeps even the descriptor at the current byte. -/
structure Batch.Accepted (b c : Batch) (seg : Segment) (n : UInt32) : Prop where
  range : b.Range seg
  bound : n.toNat ≤ seg.length.toNat
  valid : c.Valid
  same : c.bytes = b.bytes
  gap : c.gap = b.gap
  cursor : c.offset = b.offset + n.toNat
  blocked : n = 0 → c = b
  sent : n ≠ 0 → c.anchors = b.remaining seg.key

/-- All successful sends preserve validity. There is no success case
for acknowledgements beyond the actual offered length. -/
theorem Batch.accepted {b c : Batch} {seg : Segment} {n : UInt32}
    (valid : b.Valid) (offer : b.next = some seg) (ok : b.sent n = .ok c) :
    b.Accepted c seg n := by
  have range := Batch.next_range valid offer
  simp only [Batch.sent,offer,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  split at ok <;> try contradiction
  have bound : n.toNat ≤ seg.length.toNat := by rename_i small; simp at small; exact small
  split at ok <;> cases ok
  · rename_i zero
    cases beq_iff_eq.mp zero
    exact ⟨range,bound,valid,rfl,rfl,rfl,fun _ => rfl,fun h => absurd rfl h⟩
  have inside := range.inside
  exact ⟨range,bound,⟨valid.1,Nat.le_trans (Nat.add_le_add_left bound _) inside,range.after _ bound⟩,
    rfl,rfl,rfl,fun h => by simp [h] at *,fun _ => rfl⟩

/-- The pending display batch, including its cursor and descriptor marks. -/
def State.pending (s : State σ μ ε ρ τ δ lim) := s.batch

/-- Attachment points in the remaining batch, in send order. -/
def Batch.marks (b : Batch) := b.anchors

/-- All bytes of the batch, those that were sent included. -/
def Batch.data (b : Batch) := b.bytes

/-- How many bytes have been sent. -/
def Batch.cursor (b : Batch) := b.offset

/-- The range of the display output that was left out of the batch. -/
def Batch.omitted (b : Batch) := b.gap

private theorem ordered_cut {start stop size : Nat} (a : start < stop) (b : stop ≤ size) :
    ∀ {marks : List (Nat × UInt64)} {lower low : Nat}, Ordered size lower marks →
      (low ≤ lower ∧ low ≤ start ∨ stop ≤ lower ∧ low ≤ lower-(stop-start)) →
      (∀ x ∈ marks, ¬ (start ≤ x.1 ∧ x.1 < stop)) →
      Ordered (size-(stop-start)) low
        (marks.map fun x => if x.1 < start then x else (x.1-(stop-start),x.2))
  | [],_,_,_,_,_ => trivial
  | (i,key)::rest,lower,low,⟨p,q,nz,more⟩,here,free => by
    have out := free _ List.mem_cons_self
    have next := fun x m => free x (.tail _ m)
    dsimp only at out
    by_cases before : i < start
    · simp only [List.map_cons,before,ite_true]
      exact ⟨by omega,by omega,nz,ordered_cut a b more (.inl ⟨by omega,by omega⟩) next⟩
    · simp only [List.map_cons,before,ite_false]
      exact ⟨by omega,by omega,nz,ordered_cut a b more (.inr ⟨by omega,by omega⟩) next⟩

/-- Leaving a range out changes nothing that was sent before, and the rest is again a valid batch with the
same descriptors. It can happen once in a batch. -/
theorem Batch.cut_exact {b c : Batch} {start stop : Nat} (ok : b.cut start stop = .ok c) :
    b.omitted = none ∧ c.omitted = some (start,stop) ∧ b.cursor ≤ start ∧ start < stop ∧
      stop ≤ b.data.size ∧ c.data = DataDevice.without start stop b.data ∧ c.cursor = b.cursor ∧
      c.marks.map (·.2) = b.marks.map (·.2) ∧ (b.Valid → c.Valid) := by
  have keys := cut_keys ok
  simp only [Batch.cut,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  split at ok <;> cases ok
  rename_i fine
  simp only [Bool.or_eq_true,decide_eq_true_eq,not_or,List.any_eq_true,Bool.and_eq_true,not_exists,
    not_and,Bool.not_eq_true,Option.isSome_eq_false_iff,Option.isNone_iff_eq_none] at fine
  obtain ⟨⟨⟨⟨fresh,low⟩,order⟩,inside⟩,free⟩ := fine
  have low : b.offset ≤ start := by omega
  have order : start < stop := by omega
  have inside : stop ≤ b.bytes.size := by omega
  refine ⟨fresh,rfl,low,order,inside,rfl,rfl,keys,fun valid => ?_⟩
  have size : (DataDevice.without start stop b.bytes).size = b.bytes.size-(stop-start) := by
    simp only [DataDevice.without,ByteArray.size_append,ByteArray.size_extract]; omega
  refine ⟨?_,?_,?_⟩
  · show (DataDevice.without start stop b.bytes).size ≤ _
    have := valid.1; omega
  · show b.offset ≤ (DataDevice.without start stop b.bytes).size
    omega
  · show Ordered (DataDevice.without start stop b.bytes).size b.offset _
    rw [size]
    exact ordered_cut order inside valid.2.2 (.inl ⟨Nat.le_refl _,low⟩) fun x m both => free x m both.1 both.2

/-- The concrete socket callback retains the installed result, including
on a partial send. Only a positive count can start an incoming read. -/
theorem State.sent_exact {seg : Segment} {n : UInt32} {sample : Instant}
    (valid : s.pending.Valid) (offer : s.pending.next = some seg)
    (ok : s.sent n sample = .ok t) :
    Advance s none t ∧ s.pending.Accepted t.pending seg n ∧
    t.time = max s.time sample ∧
    t.transfers = if n = 0 then s.transfers else s.transfers.asked seg.key t.time := by
  simp only [State.sent,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> cases ok
  rename_i sent
  refine ⟨.keep rfl,Batch.accepted valid offer sent,rfl,?_⟩
  unfold State.pending at offer
  simp only [State.time,offer,Option.elim,beq_iff_eq]

/-- A response confined to transfer state, refusal counts and the
clock leaves the installed output and socket position untouched. -/
theorem Advance.counted {now : Instant} {why : List Error}
    (same : t.calm = s.calm.counted now why) :
    Advance s none t ∧ t.pending = s.pending ∧ t.time = now :=
  by
    have cur := congrArg State.current same
    have pend := congrArg State.pending same
    exact ⟨.keep cur,pend,congrArg State.time same⟩

/-- A discarded descriptor consumes one queue position. The subsequent
serve callback remains responsible for advancing the backend. -/
theorem State.discarded_exact (s : State σ μ ε ρ τ δ lim) (why : List Error) :
    let u := s.discarded why
    Advance s none u ∧ u.pending = s.pending ∧ u.queued = s.queued-1 ∧ u.handled = true ∧
    u.transfers = s.transfers :=
  ⟨.keep rfl,rfl,rfl,rfl,rfl⟩

/-- Converting an incoming descriptor into a sink uses the exact next
key and payload. A failed conversion consumes it without opening a sink. -/
theorem State.opened_exact {payload : Clipboard.Payload lim} {answer : Except UInt32 UInt32}
    {sample : Instant} (ok : s.opened payload answer sample = .ok t) :
    Advance s none t ∧ t.pending = s.pending ∧ t.queued = s.queued-1 ∧ t.handled = true ∧
    t.time = max s.time sample ∧ t.transfers = match answer with
      | .ok slot => (s.transfers.opened slot payload t.time s.backend.sinkGrant).1
      | .error _ => s.transfers := by
  cases answer with
  | error => cases ok; exact ⟨.keep rfl,rfl,rfl,rfl,rfl,rfl⟩
  | ok =>
    simp only [State.opened,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
    split at ok <;> cases ok
    exact ⟨.keep rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- A converted descriptor appends just the selected payload and its
original absolute deadline, even if the same data was offered earlier.
A refused transfer closes the descriptor without appending a write. -/
theorem State.opened_grant {payload : Clipboard.Payload lim} {slot : UInt32}
    {sample : Instant} (ok : s.opened payload (.ok slot) sample = .ok t) :
    let key := s.transfers.lastSink + 1
    t.transfers.lastSink = key ∧
    ((t.transfers.writes.entries = s.transfers.writes.entries ++
      [(key,{Transfer.Outgoing.start payload t.time with grant := s.program.sinkGrant})] ∧
      t.transfers.slots = s.transfers.slots ++ [(key,slot)]) ∨
      (t.transfers.writes = s.transfers.writes ∧
        t.transfers.closing = s.transfers.closing ++ [.sink key])) := by
  rw [(State.opened_exact ok).2.2.2.2.2]
  simp only [Transfers.opened]
  split
  · rename_i added
    unfold Transfer.Sinks.add at added
    split at added <;> try contradiction
    split at added <;> cases added
    exact ⟨rfl,.inl ⟨rfl,rfl⟩⟩
  · exact ⟨rfl,.inr ⟨rfl,rfl⟩⟩

/-- A backward clock sample does not weaken the planner’s handoff check. -/
theorem State.plan_max (s : State σ μ ε ρ τ δ lim) (sample : Instant) :
    s.plan (max s.time sample) = s.plan sample := by
  simp only [State.plan,State.time,← Nat.max_assoc,Nat.max_self]


/-! ## Following the scheduler (review/PLAN.md §3c) -/

/-- An action whose answer may advance or fail the loop. -/
abbrev Planned (σ μ ε ρ τ δ : Type) (lim : Limits) :=
  Action δ μ ε ρ τ (Result (State σ μ ε ρ τ δ lim))

/-- Only these response checks may reject an operation locally. A pool
preparation failure, for example, has a callback witness. -/
inductive ResponseFault : Error → Prop where
  | disconnect : ResponseFault (.protocol "Wayland transport" "disconnect with pending write")
  | truncated : ResponseFault (.protocol "Wayland transport" "truncated input or unmatched descriptors")
  | descriptors : ResponseFault (.protocol "Wayland transport" "invalid descriptor depth")
  | capacity : ResponseFault (.protocol "Wayland transport" "receive exceeded capacity")
  | sink : ResponseFault (.protocol "Wayland transport" "invalid sink")
  | poll : ResponseFault (.protocol "Wayland transport" "invalid poll response")
  | staged : ResponseFault (.protocol "Wayland transport" "staged input exhausted")
  | decoder : ResponseFault (.protocol "Wayland transport" "decoder exhausted")
  | count : ResponseFault (.protocol "Wayland transport" "invalid send count")
  | selection : ResponseFault (.protocol "Wayland transport" "misplaced selection request")


/-- Read identity independent of sink slots, readiness and queued closures. -/
def State.readerView (s : State σ μ ε ρ τ δ lim) := (s.transfers.lastPipe,s.transfers.reading)

/-- A paste callback can only take exactly the result of an ended read. -/
def ReadSource (reading : Reading lim) : Call μ ρ → Prop
  | .pasted result => reading = .ended result
  | _ => True

/-- A socket write starts the timer on a matching ancillary handoff only
when at least one byte is accepted. -/
def Reading.sent (r : Reading lim) (key : UInt64) (n : UInt32) (now : Instant) : Reading lim :=
  if n = 0 then r
  else match r with
    | .asked own => if key == own then .flowing own (.start lim now) else r
    | _ => r

/-- Only an expired flowing reader can change during deadline handling. -/
def Reading.expire (r : Reading lim) (now : Instant) : Reading lim :=
  match r with
  | .flowing _ data => if data.expired now then .ended (.error Transfer.late) else r
  | _ => r

/-- Exact local alternatives for a planned action. A transfer-only
turn can forget sinks, but only opening a descriptor can append one.
A write retains its actual response for projection by `plan_write`.
Callback failures retain the invocation that produced them. -/
inductive Projection (s : State σ μ ε ρ τ δ lim) :
    Planned σ μ ε ρ τ δ lim → Result (State σ μ ε ρ τ δ lim) → Prop where
  | quiet {a} {t : State σ μ ε ρ τ δ lim} (pair : t.current = s.current) (batch : t.pending = s.pending)
      (kept : t.transfers.writes.entries.Sublist s.transfers.writes.entries)
      (view : t.readerView = s.readerView) :
      Projection s a (.ok t)
  | expired {t : State σ μ ε ρ τ δ lim} (pair : t.current = s.current) (batch : t.pending = s.pending)
      (kept : t.transfers.writes.entries.Sublist s.transfers.writes.entries)
      (view : t.readerView = (s.transfers.lastPipe,s.transfers.reading.expire t.time)) :
      Projection s (.advance (.ok t)) (.ok t)
  /-- A selection request whose approval has ended is left out. -/
  | cut {t : State σ μ ε ρ τ δ lim} {c : Backend.SelectionClaim} (seen : c ∈ s.program.claims)
      (pair : t.current = s.current)
      (batch : s.pending.cut c.frame.start c.frame.stop = .ok t.pending)
      (kept : t.transfers.writes = s.transfers.writes) (view : t.readerView = s.readerView) :
      Projection s (.advance (.ok t)) (.ok t)
  | read {t : State σ μ ε ρ τ δ lim} {e key cap resume answer clock}
      (ok : resume answer clock = .ok t) : Projection s (.pipeRead e key cap resume) (.ok t)
  | sent {t : State σ μ ε ρ τ δ lim} {e segment resume n sample}
      (ok : resume n sample = .ok t)
      (pair : t.current = s.current) (kept : t.transfers.writes = s.transfers.writes)
      (range : s.pending.Valid → s.pending.Accepted t.pending segment n ∧
        t.readerView = (s.transfers.lastPipe,s.transfers.reading.sent segment.key n t.time)) :
      Projection s (.send e segment resume) (.ok t)
  | opened {t : State σ μ ε ρ τ δ lim} {e key resume slot sample payload}
      (ok : resume (.ok slot) sample = .ok t)
      (pair : t.current = s.current) (batch : t.pending = s.pending)
      (view : t.readerView = s.readerView)
      (selected : s.program.descriptor = some (.sink payload))
      (fresh : key = s.transfers.lastSink + 1)
      (added : t.transfers.writes.entries = s.transfers.writes.entries ++
        [(key,{Transfer.Outgoing.start payload t.time with grant := s.program.sinkGrant})]) :
      Projection s (.sink e key resume) (.ok t)
  | wrote {t : State σ μ ε ρ τ δ lim} {e key data offset length resume answer clock}
      (ok : resume answer clock = .ok t) : Projection s (.sinkWrite e key data offset length resume) (.ok t)
  | invoke {a op result} {u : State σ μ ε ρ τ δ lim} (pair : u.current = s.current)
      (kept : u.transfers.writes = s.transfers.writes)
      (view : u.readerView = s.readerView) (closing : u.transfers.closing = s.transfers.closing)
      (source : ReadSource s.transfers.reading op)
      (actual : Callback u op result) : Projection s a result
  | rejected {a why} : ResponseFault why → Projection s a (.error why)

variable {a : Planned σ μ ε ρ τ δ lim} {d desk : Desk}

private def Projects (s : State σ μ ε ρ τ δ lim) (a : Planned σ μ ε ρ τ δ lim) : Prop :=
  ∀ d desk result, Desk.Gives d a result desk → Projection s a result

private theorem Projects.before {u : State σ μ ε ρ τ δ lim} (h : Projects u a)
    (pair : u.current = s.current) (batch : u.pending = s.pending)
    (writes : u.transfers.writes = s.transfers.writes) (last : u.transfers.lastSink = s.transfers.lastSink)
    (view : u.readerView = s.readerView) (closing : u.transfers.closing = s.transfers.closing) :
    Projects s a := by
  have program : u.program = s.program := congrArg Prod.fst pair
  obtain ⟨pipe,reading⟩ := Prod.mk.inj view
  intro d desk result answer
  cases h d desk result answer with
  | quiet eq b subset v => exact .quiet (eq.trans pair) (b.trans batch) (writes ▸ subset) (v.trans view)
  | expired eq b subset v =>
    exact .expired (eq.trans pair) (b.trans batch) (writes ▸ subset) (by rw [← pipe,← reading]; exact v)
  | cut seen eq b kept v => exact .cut (program ▸ seen) (eq.trans pair) (batch ▸ b) (kept.trans writes) (v.trans view)
  | read ok => exact .read ok
  | sent ok eq kept range =>
    exact .sent ok (eq.trans pair) (kept.trans writes) (by rw [← batch,← pipe,← reading]; exact range)
  | opened ok eq b v selected fresh added =>
    exact .opened ok (eq.trans pair) (b.trans batch) (v.trans view) (program ▸ selected)
      (by rw [← last]; exact fresh) (by rw [← writes,← program]; exact added)
  | wrote ok => exact .wrote ok
  | invoke eq kept v close source actual =>
    exact .invoke (eq.trans pair) (kept.trans writes) (v.trans view) (close.trans closing) (reading ▸ source) actual
  | rejected why => exact .rejected why

private theorem project_step {u : State σ μ ε ρ τ δ lim} {i : HostInput μ ρ}
    (pair : u.current = s.current) (writes : u.transfers.writes = s.transfers.writes)
    (view : u.readerView = s.readerView) (closing : u.transfers.closing = s.transfers.closing) :
    Projection s a (u.step i) := .invoke pair writes view closing (by trivial) (.step i)

private theorem project_eof {u : State σ μ ε ρ τ δ lim}
    (pair : u.current = s.current) (writes : u.transfers.writes = s.transfers.writes)
    (view : u.readerView = s.readerView) (closing : u.transfers.closing = s.transfers.closing) :
    Projection s a u.eof := by
  simp only [State.eof,bind,Except.bind,throw,throwThe,MonadExceptOf.throw]
  split
  · (apply Projection.rejected; constructor)
  split
  · (apply Projection.rejected; constructor)
  apply project_step <;> assumption

private theorem project_clock (s : State σ μ ε ρ τ δ lim) (a : Planned σ μ ε ρ τ δ lim) :
    Projection s a s.clock := by
  simp only [State.clock,bind,Except.bind,throw,throwThe,MonadExceptOf.throw]
  repeat' split
  all_goals first | (apply Projection.rejected; constructor) | (apply project_step <;> rfl)



private theorem project_poll (s : State σ μ ε ρ τ δ lim) {endpoint : δ}
    {writing : Bool} {ms : UInt32} {wake job beat : Option Instant} :
    Projects s (.poll endpoint writing ms (s.polled wake job beat)) := by
  rintro d desk result ⟨⟩
  -- Keep the performed action opaque while analyzing the response.
  generalize Action.poll _ _ _ _ = a
  simp only [State.polled,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw]
  repeat' split
  all_goals first | (apply Projection.rejected; constructor) | (apply project_eof <;> rfl) |
    exact .quiet rfl rfl (.refl _) rfl

private theorem project_recv (s : State σ μ ε ρ τ δ lim) {endpoint : δ} {cap : UInt32} :
    Projects s (.recv endpoint cap s.recv) := by
  rintro d desk result ⟨⟩
  all_goals
    generalize Action.recv _ _ _ = a
    simp only [State.recv,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw]
    repeat' split
  all_goals first | (apply Projection.rejected; constructor) | (apply project_eof <;> rfl) |
    exact .quiet rfl rfl (.refl _) rfl

private theorem project_idle (s : State σ μ ε ρ τ δ lim) (endpoint : δ) (limits : List Instant) :
    Projects s (s.idle endpoint limits) := by
  unfold State.idle
  split
  · rintro _ _ _ ⟨⟩; apply project_step <;> rfl
  split
  · rintro _ _ _ ⟨⟩; exact .invoke rfl rfl rfl rfl (by exact ‹s.transfers.reading = .ended _›) (.paste _)
  split
  · rintro _ _ _ ⟨⟩; exact .invoke rfl rfl rfl rfl (by trivial) (.release _)
  split
  · rintro _ _ _ ⟨⟩; apply project_step <;> rfl
  split
  · rintro _ _ _ ⟨⟩; exact .invoke rfl rfl rfl rfl (by trivial) .again
  split
  · rintro _ _ _ ⟨⟩; apply project_step <;> rfl
  split
  · rintro _ _ _ ⟨⟩
    rename_i yields
    obtain ⟨_,rfl⟩ := probe_yields yields
    exact .quiet rfl rfl (.refl _) rfl
  split
  · rintro _ _ _ ⟨⟩
    rename_i yields
    obtain ⟨_,_,rfl⟩ := arrive_yields yields
    exact .quiet rfl rfl (.refl _) rfl
  split
  · rintro _ _ _ ⟨⟩; exact project_clock _ _
  · exact project_poll _



private theorem poured_keeps (x : Transfers lim) (reply : Result (Option ByteArray)) (now : Instant) :
    (x.poured reply now).writes = x.writes := by
  cases x with
  | mk reading writes slots due closing lastPipe lastSink =>
    cases reading <;> simp only [Transfers.poured] <;> first | rfl | (split <;> rfl)

private theorem drain_subset (x : Transfers lim) (key : UInt64) (now : Instant)
    (event : Transfer.Outgoing.Event) {o : Transfer.Outgoing lim}
    (found : x.writes.find key = some o)
    (stop : (∃ why, event = .failed why) ∨ (event = .wrote 0 ∧ o.remaining = 0)) :
    (x.drained key event now).1.writes.entries.Sublist x.writes.entries := by
  have ended : ∀ next, o.step now event ≠ .more next := by
    intro next
    rcases stop with ⟨why,rfl⟩ | ⟨rfl,empty⟩
    · unfold Transfer.Outgoing.step; split <;> nofun
    have size := o.inside
    have end_ : o.offset = o.payload.bytes.size := by unfold Transfer.Outgoing.remaining at empty; omega
    simp [Transfer.Outgoing.step,end_]
    split <;> nofun
  simp only [Transfers.drained,Transfer.Sinks.step,found,Option.map_some]
  cases eq : o.step now event with
  | more next => exact absurd eq (ended _)
  | done | refused => exact List.filter_sublist

private theorem drained_view (x : Transfers lim) (key : UInt64) (event : Transfer.Outgoing.Event)
    (now : Instant) :
    let u := (x.drained key event now).1
    (u.lastPipe,u.reading) = (x.lastPipe,x.reading) := by
  simp only [Transfers.drained]
  split <;> rfl

private theorem project_turn (s : State σ μ ε ρ τ δ lim) (endpoint : δ) (place : Place) :
    Projects s (s.turn endpoint place) := by
  cases place with
  | pipe key =>
    simp only [State.turn]
    split
    · split
      · rintro _ _ _ ⟨⟩
        rename_i answer clock
        exact .read (answer := answer) (clock := clock) rfl
      · rintro _ _ _ ⟨⟩; exact .quiet rfl rfl (.refl _) rfl
    · rintro _ _ _ ⟨⟩; exact .quiet rfl rfl (.refl _) rfl
  | sink key =>
    simp only [State.turn]
    split
    · rintro _ _ _ ⟨⟩; exact .quiet rfl rfl (.refl _) rfl
    rename_i o found
    split
    · rintro _ _ _ ⟨⟩
      exact .quiet rfl rfl (drain_subset _ key _ _ found (.inl ⟨_,rfl⟩))
        (drained_view s.transfers key _ _)
    split
    · rename_i empty
      rintro _ _ _ ⟨⟩
      exact .quiet rfl rfl (drain_subset s.transfers key (max s.now s.now) (.wrote 0) found (.inr ⟨rfl,by simpa using empty⟩))
        (drained_view s.transfers key _ _)
    split
    · rintro _ _ _ ⟨⟩
      exact .quiet rfl rfl (drain_subset _ key _ _ found (.inl ⟨_,rfl⟩))
        (drained_view s.transfers key _ _)
    · rintro _ _ _ ⟨⟩
      rename_i reply sample
      exact .wrote (answer := reply) (clock := sample) rfl

private theorem project_opened {e : δ} {payload : Clipboard.Payload lim}
    (selected : s.program.descriptor = some (.sink payload)) (slot : UInt32) (now : Instant) :
    Projection s (.sink e (s.transfers.lastSink+1) (s.opened payload)) (s.opened payload (.ok slot) now) := by
  cases ok : s.opened payload (.ok slot) now with
  | error why =>
    simp only [State.opened,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
    split at ok <;> cases ok
    (apply Projection.rejected; constructor)
  | ok u =>
    obtain ⟨adv,batch,_,_,_,post⟩ := State.opened_exact ok
    have view : u.readerView = s.readerView := by
      simp only [State.readerView,post,Transfers.opened]
      split <;> rfl
    cases adv with
    | keep pair =>
      rcases (State.opened_grant ok).2 with ⟨added,_⟩ | ⟨kept,_⟩
      · exact .opened ok pair batch view selected rfl added
      · exact .quiet pair batch (by rw [kept]; exact .refl _) view

private theorem project_answer (s : State σ μ ε ρ τ δ lim) (endpoint : δ) (payload : Clipboard.Payload lim)
    (selected : s.program.descriptor = some (.sink payload)) :
    Projects s (s.answer endpoint payload) := by
  unfold State.answer
  split
  · rintro _ _ _ ⟨⟩; exact .quiet rfl rfl (.refl _) rfl
  split
  · rintro _ _ _ ⟨⟩; exact .quiet rfl rfl (.refl _) rfl
  rintro _ _ _ ⟨⟩
  · exact project_opened selected _ _
  · exact .quiet rfl rfl (.refl _) rfl



private theorem project_send (s : State σ μ ε ρ τ δ lim) {endpoint : δ} {seg : Segment}
    (offer : s.batch.next = some seg) : Projects s (.send endpoint seg s.sent) := by
  rintro _ _ _ ⟨⟩
  rename_i n now
  cases ok : s.sent n now with
  | error why =>
    simp only [State.sent,Batch.sent,offer,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
    repeat' split at ok
    all_goals cases ok
    rename_i condition
    repeat' split at condition
    all_goals cases condition
    (apply Projection.rejected; constructor)
  | ok u =>
    refine .sent ok ?_ ?_ ?_
    case refine_3 =>
      intro valid
      obtain ⟨_,range,_,post⟩ := State.sent_exact valid offer ok
      refine ⟨range,?_⟩
      simp only [State.readerView,post,Reading.sent,Transfers.asked]
      repeat' split
      all_goals rfl
    all_goals
      simp only [State.sent,bind,Except.bind,pure,Except.pure] at ok
      split at ok <;> cases ok
    · rfl
    · simp only [offer,Option.elim]
      split
      · rfl
      simp only [Transfers.asked]
      repeat' split
      all_goals rfl

private theorem expire_subset (x : Transfers lim) (now : Instant) :
    (x.expire now).1.writes.entries.Sublist x.writes.entries := by
  simp only [Transfers.expire]
  repeat' split
  all_goals exact List.filter_sublist

private theorem plan_projects {sample : Instant} (ok : s.plan sample = .ok a) : Projects s a := by
  let x := {s with now := max s.now sample}
  have prior {act : Planned σ μ ε ρ τ δ lim} (h : Projects x act) : Projects s act :=
    h.before (s := s) rfl rfl rfl rfl rfl rfl
  simp only [State.plan,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  split at ok
  case h_2 => cases ok; rintro _ _ _ ⟨⟩; exact .quiet rfl rfl (.refl _) rfl
  split at ok; · cases ok
  split at ok; · cases ok; rintro _ _ _ ⟨⟩; exact .quiet rfl rfl (.refl _) rfl
  split at ok; · cases ok; rintro _ _ _ ⟨⟩; exact .quiet rfl rfl (.refl _) rfl
  split at ok
  · cases ok
    rintro _ _ _ ⟨⟩
    refine .expired rfl rfl (expire_subset s.transfers x.time) ?_
    change ((s.transfers.expire x.time).1.lastPipe,(s.transfers.expire x.time).1.reading) =
      (s.transfers.lastPipe,s.transfers.reading.expire x.time)
    simp only [Transfers.expire,Reading.expire]
    repeat' split
    all_goals rfl
  split at ok
  · cases ok
    rename_i place rest _
    exact (project_turn {x with transfers.due := rest} _ _).before (s := s) rfl rfl rfl rfl rfl rfl
  split at ok
  · cases ok
    exact prior (project_recv x)
  split at ok
  · rename_i segment found
    split at ok
    · split at ok <;> cases ok
      · rintro _ _ _ ⟨⟩
        rename_i c found _
        have seen : c ∈ s.program.claims := by
          unfold State.blocked at found
          split at found
          · cases found
          · exact List.mem_of_find?_eq_some found
        cases made : State.deny {s with now := max s.now sample} c with
        | error why =>
          simp only [State.deny,Batch.cut,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at made
          split at made <;> cases made
          rename_i condition
          split at condition <;> cases condition
          exact .rejected .selection
        | ok u =>
          simp only [State.deny,bind,Except.bind,pure,Except.pure] at made
          split at made <;> cases made
          rename_i cut
          exact .cut seen rfl cut rfl rfl
      · exact prior (project_send x found)
    · cases ok; exact prior (project_poll x)
  split at ok
  · split at ok <;> cases ok
    rename_i issued
    rintro _ _ _ ⟨⟩
    rename_i yields
    obtain ⟨_,rfl⟩ := issue_yields issued yields
    exact .quiet rfl rfl (.refl _) rfl
  split at ok; · cases ok; rintro _ _ _ ⟨⟩
  split at ok
  · rename_i what wanted
    split at ok
    · cases ok
      rintro _ _ _ ⟨⟩
      exact .invoke (u := x) rfl rfl rfl rfl (by trivial) .serve
    split at ok
    · split at ok; · cases ok
      split at ok <;> cases ok
      · exact prior (project_poll x)
      · rintro _ _ _ ⟨⟩
        exact .invoke (u := x) rfl rfl rfl rfl (by trivial) (.take _)
    · split at ok <;> cases ok
      · exact prior (project_poll x)
      · split
        · rintro _ _ _ ⟨⟩
          exact .invoke (u := x) rfl rfl rfl rfl (by trivial) (.take _)
        · rintro _ _ _ ⟨⟩; exact .quiet rfl rfl (.refl _) rfl
        · exact prior (project_answer x _ _ wanted)
  cases ok
  exact prior (project_idle x _ _)

/-- Every admitted answer has a projection, including local transport
errors and any failed callback or follow operation. Terminal statistics
have no successor in the desk semantics. -/
theorem plan_projection {sample : Instant} (ok : s.plan sample = .ok a)
    (answer : d.Gives a outcome desk) : Projection s a outcome :=
  plan_projects ok d desk outcome answer



/-! ## Driver boundary and completed reads (review/PLAN.md §3c) -/

private def continued (r : Result (State σ μ ε ρ τ δ lim)) :
    m (Result (Stats ⊕ State σ μ ε ρ τ δ lim)) :=
  pure r >>= fun next => pure (Sum.inr <$> next)

/-- The exact native calls requested by a plan. The equations keep
the answer, the subsequent clock sample, and the continuation in order.
They require no laws for the monad or assumptions about native answers. -/
def Dispatches (ops : Ops m μ ε ρ τ δ) (action : Result (Planned σ μ ε ρ τ δ lim))
    (work : m (Result (Stats ⊕ State σ μ ε ρ τ δ lim))) : Prop :=
  match action with
  | .error why => work = pure (.error why)
  | .ok (.done stats) => work = pure (.ok (.inl stats))
  | .ok (.advance next) => work = continued next
  | .ok (.job job) => work = (Jobs.perform ops.jobs job >>= fun r => pure (Sum.inr <$> r))
  | .ok (.connect path budget resume) => work = (ops.connect path budget >>= fun e => continued (resume e))
  | .ok (.mutate e op next) => match op with
    | .alloc key size => work = (ops.alloc e key size >>= fun _ => continued next)
    | .write key offset pixels => work = (ops.write e key offset pixels >>= fun _ => continued next)
    | .dispose key => work = (ops.dispose e key >>= fun _ => continued next)
    | .pipe key => work = (ops.pipe e key >>= fun _ => continued next)
  | .ok (.close e place next) => match place with
    | .pipe key => work = (ops.pipeDrop e key >>= fun _ => continued next)
    | .sink key => work = (ops.sinkClose e key >>= fun _ => continued next)
  | .ok (.pipeRead e key cap resume) =>
    work = (ops.pipeRead e key cap >>= fun x => ops.now >>= fun clock => continued (resume x clock))
  | .ok (.sink e key resume) =>
    work = (ops.sink e key >>= fun x => ops.now >>= fun clock => continued (resume x clock))
  | .ok (.sinkWrite e key data off len resume) =>
    work = (ops.sinkWrite e key data off len >>= fun x => ops.now >>= fun clock => continued (resume x clock))
  | .ok (.take e size resume) => work = (ops.take e size >>= fun x => continued (resume x))
  | .ok (.poll e writing ms resume) =>
    work = (ops.poll e writing ms >>= fun x => ops.now >>= fun clock => continued (resume x clock))
  | .ok (.recv e cap resume) =>
    work = (ops.recv e cap >>= fun x => ops.now >>= fun clock => continued (resume x clock))
  | .ok (.send e seg resume) =>
    work = (ops.send e seg.bytes seg.offset seg.length seg.key >>= fun x =>
      ops.now >>= fun clock => continued (resume x clock))

/-- The actual interpreter samples the clock and dispatches the exact
result of the scheduler. In particular every retry samples again. -/
theorem perform_dispatch (ops : Ops m μ ε ρ τ δ) (s : State σ μ ε ρ τ δ lim) :
    ∃ k, perform ops s = (ops.now >>= k) ∧ ∀ now, Dispatches ops (s.plan now) (k now) := by
  unfold perform
  refine ⟨_,rfl,fun now => ?_⟩
  cases s.plan now with
  | error => rfl
  | ok action =>
    cases action <;> try rfl
    case mutate op _ => cases op <;> rfl
    case close place _ => cases place <;> rfl

/-- Identify the endpoint and job cancellation action obtained from
the saved state without exporting its private handles as data. -/
def State.CleanupArgs (s : State σ μ ε ρ τ δ lim) (ops : Ops m μ ε ρ τ δ)
    (endpoint : δ) (jobs : m Unit) : Prop :=
  s.endpoint = some endpoint ∧ jobs = s.jobs.cleanup ops.jobs

/-- The driver retains the calm state while an action is running.
Removing the transfer buffers leaves exactly the same cleanup action. -/
theorem cleanup_calm [MonadFinally m] (ops : Ops m μ ε ρ τ δ) (s : State σ μ ε ρ τ δ lim) :
    cleanup ops s.calm = cleanup ops s := rfl

/-- If any modeled descriptor has been made, the saved state names a
connection and its cleanup installs that endpoint's close as finalizer.
The native effect of closing it remains the driver's responsibility. -/
theorem History.cleanup_endpoint [MonadFinally m] (ops : Ops m μ ε ρ τ δ)
    (run : History p cfg mode s d) (made : d.made ≠ []) :
    ∃ endpoint, s.endpoint = some endpoint ∧
      cleanup ops s.calm = (do
        try s.jobs.cleanup ops.jobs
        finally ops.close endpoint) := by
  have live := run.sound.2.2.2.2.2.1 made
  obtain ⟨endpoint,eq⟩ := Option.isSome_iff_exists.mp live
  refine ⟨endpoint,eq,?_⟩
  rw [cleanup_calm]
  simp only [cleanup,eq]

/-- Conditions at the front of the actual scheduler under which an
ended pipe becomes the next paste callback. Work ahead of it, including
queued descriptor closures and backend continuations, has drained. -/
def State.PasteReady (s : State σ μ ε ρ τ δ lim) (sample : Instant) (result : Result ByteArray) : Prop :=
  let now := max s.now sample
  s.endpoint.isSome ∧ [s.startup,s.writeUntil,s.fdUntil].reduceOption.any (· ≤ now) = false ∧
  s.transfers.closing = [] ∧ s.mutations = [] ∧ s.transfers.latest.any (· ≤ now) = false ∧
  s.transfers.due = [] ∧ s.ready ≠ .read ∧ s.batch.next = none ∧ s.work = [] ∧
  s.out.exit = none ∧ s.backend.descriptor = none ∧ s.out.more = false ∧
  s.transfers.reading = .ended result

/-- The only change before invoking paste at the front of the queue. -/
def State.sampled (s : State σ μ ε ρ τ δ lim) (sample : Instant) :=
  {s with now := max s.now sample}

/-- No timeout, unrelated work, or different result can intervene once
this reader is ready at the front of the scheduler. -/
theorem State.PasteReady.plan {sample : Instant} {result : Result ByteArray}
    (ready : s.PasteReady sample result) :
    s.plan sample = .ok (.advance ((s.sampled sample).paste result)) := by
  obtain ⟨live,timely,closing,work,early,due,read,pending,jobs,exit,desc,more,ended⟩ := ready
  obtain ⟨_,endpoint⟩ := Option.isSome_iff_exists.mp live
  simp only [State.plan,endpoint,timely,closing,work,early,due,read,pending,jobs,exit,desc,
    more,ended,State.idle,State.sampled,Bool.false_eq_true,ite_false]
  rfl



/-- The exact reader is open. Its writer has already been handed off
before the first read and every subsequent retry. -/
theorem History.pipe_reader {sample : Instant} {e : δ} {key cap resume}
    (run : History p cfg mode s d)
    (ok : s.plan sample = .ok (.pipeRead e key cap resume)) :
    d.pipe = some (key,false) := by
  obtain ⟨data,read,_⟩ := plan_bears ok
  have work := run.track.2.2
  simp only [State.plan,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  split at ok
  case h_2 => cases ok
  split at ok <;> try contradiction
  cases closing : s.transfers.closing with
  | cons place rest => simp only [closing] at ok; cases ok
  | nil =>
  simp only [closing] at ok
  cases mutations : s.mutations with
  | cons op rest => simp only [mutations] at ok; cases ok
  | nil =>
  rw [closing,mutations] at work
  have settled : Settled s.depth s.pools s.transfers s.batch.anchors d := work
  rw [settled.pipe,read]
  rfl



/-- A connection is present and the global timeout does not abort
the loop before the next descriptor operation. -/
def State.Connected (s : State σ μ ε ρ τ δ lim) (sample : Instant) : Prop :=
  s.endpoint.isSome ∧
    [s.startup,s.writeUntil,s.fdUntil].reduceOption.any (· ≤ max s.time sample) = false

/-- Once connected, closing the front descriptor takes priority over
all new work. The tail of the closure queue is retained unchanged. -/
theorem State.Connected.close {sample : Instant} {place rest}
    (ready : s.Connected sample) (head : s.transfers.closing = place :: rest) :
    ∃ e t, s.endpoint = some e ∧ s.plan sample = .ok (.close e place (.ok t)) ∧
      t.transfers = {s.transfers with closing := rest} ∧ Advance s none t ∧
      t.pending = s.pending ∧ t.time = max s.time sample := by
  obtain ⟨live,timely⟩ := ready
  obtain ⟨e,endpoint⟩ := Option.isSome_iff_exists.mp live
  unfold State.time at timely
  refine ⟨e,{s.sampled sample with transfers.closing := rest},endpoint,?_,rfl,.keep rfl,rfl,rfl⟩
  simp only [State.plan,State.sampled,endpoint,timely,head,Bool.false_eq_true,ite_false]
  rfl

/-- After descriptor mutations drain, expiration runs ahead of further
pipe work, even when a pipe was marked ready. -/
theorem State.Connected.expire {sample : Instant} (ready : s.Connected sample)
    (clean : s.transfers.closing = []) (empty : s.mutations = [])
    (late : s.transfers.latest.any (· ≤ max s.time sample) = true) :
    ∃ t, s.plan sample = .ok (.advance (.ok t)) ∧
      t.transfers = (s.transfers.expire (max s.time sample)).1 ∧ Advance s none t ∧
      t.pending = s.pending ∧ t.time = max s.time sample := by
  obtain ⟨live,timely⟩ := ready
  obtain ⟨e,endpoint⟩ := Option.isSome_iff_exists.mp live
  unfold State.time at timely late
  refine ⟨(s.sampled sample).settle (s.transfers.expire (max s.time sample)),?_,rfl,.keep rfl,rfl,rfl⟩
  simp only [State.plan,State.sampled,State.time,endpoint,timely,clean,empty,late,Bool.false_eq_true,ite_false,ite_true]
  rfl



/-- Once outstanding descriptor work drains, the earliest transfer is
due for expiration at the next sample. -/
def State.ExpirationReady (s : State σ μ ε ρ τ δ lim) (sample : Instant) : Prop :=
  s.Connected sample ∧ s.transfers.closing = [] ∧ s.mutations = [] ∧
    s.transfers.latest.any (· ≤ max s.time sample) = true

/-! ## The approval of a selection request at its first byte (review/PLAN.md §3c) -/

/-- The offered bytes contain the first byte of the selection request of this claim, and the batch is still
the whole output. -/
def State.Opens (s : State σ μ ε ρ τ δ lim) (segment : Segment) (c : Backend.SelectionClaim) : Prop :=
  s.pending.omitted = none ∧ c ∈ s.program.claims ∧ s.pending.cursor ≤ c.frame.start ∧
    c.frame.start < s.pending.cursor + segment.length.toNat

/-- The approval that came with the copy still holds at this time, in the clock of the loop. -/
def State.Approves (s : State σ μ ε ρ τ δ lim) (c : Backend.SelectionClaim) (now : Instant) : Prop :=
  ∃ g, s.program.claimGrant c = some g ∧ now ≤ g.deadline

private theorem blocked_none {x : State σ μ ε ρ τ δ lim} {segment : Segment}
    (free : x.blocked segment = none) {c : Backend.SelectionClaim} (opens : x.Opens segment c) :
    x.Approves c x.time := by
  obtain ⟨whole,mem,low,high⟩ := opens
  have whole : x.batch.gap = none := whole
  simp only [State.blocked,whole,Option.isSome_none,Bool.false_eq_true,ite_false] at free
  have := List.find?_eq_none.mp free c mem
  have low : x.batch.offset ≤ c.frame.start := low
  have high : c.frame.start < x.batch.offset + segment.length.toNat := high
  simp only [low,high,decide_true,Bool.true_and,Bool.not_eq_true',Bool.not_eq_false,Option.any_eq_true,
    decide_eq_true_eq] at this
  exact this

private theorem blocked_some {x : State σ μ ε ρ τ δ lim} {segment : Segment} {c : Backend.SelectionClaim}
    (found : x.blocked segment = some c) : x.Opens segment c ∧ ¬ x.Approves c x.time := by
  unfold State.blocked at found
  split at found
  · cases found
  rename_i whole
  have test := List.find?_some found
  have mem := List.mem_of_find?_eq_some found
  simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',Option.any_eq_false] at test
  refine ⟨⟨Option.not_isSome_iff_eq_none.mp whole,mem,test.1.1,test.1.2⟩,?_⟩
  rintro ⟨g,has,early⟩
  have early : x.now ≤ g.deadline := early
  exact absurd (test.2 g has) (by simpa using early)

/-- A range can always be left out if the claim names a frame ahead of the cursor of a whole batch and no
descriptor goes with a byte of it. -/
theorem Batch.cut_ok {b : Batch} {start stop : Nat} (whole : b.omitted = none) (low : b.cursor ≤ start)
    (order : start < stop) (inside : stop ≤ b.data.size)
    (free : ∀ m ∈ b.marks, ¬ (start ≤ m.1 ∧ m.1 < stop)) : ∃ c, b.cut start stop = .ok c := by
  have whole : b.gap = none := whole
  have low : ¬ start < b.offset := Nat.not_lt.mpr low
  have order : ¬ stop ≤ start := Nat.not_le.mpr order
  have inside : ¬ stop > b.bytes.size := Nat.not_lt.mpr inside
  have free : b.anchors.any (fun a => start ≤ a.1 && a.1 < stop) = false := by
    rw [List.any_eq_false]; intro a m
    simpa using free a m
  exact ⟨_,by simp only [Batch.cut,whole,low,order,inside,free,Option.isSome_none,decide_false,
    Bool.or_self,Bool.false_eq_true,ite_false]; rfl⟩

private theorem prepare_whole {pools : Pools} {t : Transfers lim} {budget : Nat} {ops : Array Operation}
    {display : ByteArray} {draft : Draft lim} {b : Batch}
    (ok : prepare pools t budget ops display = .ok (draft,b)) : b.gap = none := by
  simp only [prepare,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> cases ok
  rename_i made
  simp only [batch,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at made
  split at made <;> try contradiction
  split at made <;> cases made
  rfl

/-- A new batch is the whole output. -/
theorem State.install_whole (ok : s.install result = .ok t) :
    t.pending.omitted = none ∧ t.pending.data = t.current.2.display ∧ t.pending.cursor = 0 := by
  have h := (State.install_exact ok).prepared
  refine ⟨?_,h.1,h.2.1⟩
  simp only [install,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i made
  cases ok
  exact prepare_whole made

/-- So is the first one. -/
theorem start_whole {asks : ε → Bool} {held : Bool} (ok : start p cfg mode asks held = .ok s) :
    s.pending.omitted = none ∧ s.pending.data = s.current.2.display ∧ s.pending.cursor = 0 := by
  have h := (start_exact ok).2.1
  refine ⟨?_,h.1,h.2.1⟩
  simp only [start,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  repeat' split at ok <;> try contradiction
  rename_i made
  cases ok
  exact prepare_whole made

/-- Every send that is planned has passed the check: if the selection request of a claim begins in the
offered bytes, the time sampled for this very attempt is not after the deadline of the approval that came
with the copy. An attempt that took no byte is planned again, so it is checked again. -/
theorem State.plan_send {sample : Instant} {e : δ} {segment : Segment}
    {resume : UInt32 → Instant → Result (State σ μ ε ρ τ δ lim)}
    (ok : s.plan sample = .ok (.send e segment resume)) :
    s.pending.next = some segment ∧ resume = (s.sampled sample).sent ∧
    ∀ c, s.Opens segment c → s.Approves c (max s.time sample) := by
  simp only [State.plan,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  split at ok
  case h_2 => cases ok
  split at ok; · cases ok
  split at ok; · cases ok
  split at ok; · cases ok
  split at ok; · cases ok
  split at ok
  · rename_i place _ _
    cases place <;> simp only [State.turn] at ok <;> (repeat' split at ok) <;> cases ok
  split at ok; · cases ok
  split at ok
  · rename_i found
    split at ok
    · split at ok <;> cases ok
      rename_i free
      refine ⟨found,rfl,fun c opens => ?_⟩
      refine blocked_none (x := {s with now := max s.now sample}) (c := c) ?_ opens
      cases b : State.blocked {s with now := max s.now sample} segment with
      | none => rfl
      | some x => exact absurd b (free x)
    · cases ok
  split at ok
  · split at ok <;> cases ok
  split at ok; · cases ok
  split at ok
  · split at ok; · cases ok
    split at ok
    · split at ok; · cases ok
      split at ok <;> cases ok
    · split at ok; · cases ok
      split at ok <;> try cases ok
      simp only [State.answer] at ok
      repeat' split at ok
      all_goals cases ok
  simp only [State.idle] at ok
  repeat' split at ok
  all_goals cases ok

/-- Conditions under which the loop is about to send. -/
def State.SendReady (s : State σ μ ε ρ τ δ lim) (sample : Instant) (segment : Segment) : Prop :=
  s.Connected sample ∧ s.transfers.closing = [] ∧ s.mutations = [] ∧
    s.transfers.latest.any (· ≤ max s.time sample) = false ∧ s.transfers.due = [] ∧ s.ready = .write ∧
    s.pending.next = some segment

/-- With an approval that holds, or without a selection request in the segment, the loop offers exactly
this segment. So the check changes no byte and adds no call. -/
theorem State.SendReady.send {sample : Instant} {segment : Segment} (ready : s.SendReady sample segment)
    (approved : ∀ c, s.Opens segment c → s.Approves c (max s.time sample)) :
    ∃ e, s.endpoint = some e ∧ s.plan sample = .ok (.send e segment (s.sampled sample).sent) := by
  obtain ⟨⟨live,timely⟩,closing,work,early,due,read,pending⟩ := ready
  obtain ⟨e,endpoint⟩ := Option.isSome_iff_exists.mp live
  refine ⟨e,endpoint,?_⟩
  have pending : s.batch.next = some segment := pending
  unfold State.time at timely early
  have free : State.blocked {s with now := max s.now sample} segment = none := by
    cases b : State.blocked {s with now := max s.now sample} segment with
    | none => rfl
    | some c =>
      obtain ⟨opens,no⟩ := blocked_some b
      exact absurd (approved c opens) no
  simp only [endpoint,work,read] at free
  simp only [State.plan,endpoint,timely,closing,work,early,due,read,pending,free,State.sampled,
    Bool.false_eq_true,ite_false,ite_true,reduceCtorEq]
  rfl

/-- What a denial leaves behind: the request is gone from the batch, whole, and everything else waits to be
sent as before. The copy is counted as refused, and the backend is told next. -/
structure State.Denied (s : State σ μ ε ρ τ δ lim) (c : Backend.SelectionClaim)
    (t : State σ μ ε ρ τ δ lim) : Prop where
  current : t.current = s.current
  batch : s.pending.cut c.frame.start c.frame.stop = .ok t.pending
  transfers : t.transfers = s.transfers
  waits : t.denied = some c
  refused : t.stats.refused = s.stats.refused + 1
  reason : t.stats.refusal = (s.stats.refusal <|> some unapproved)
  later : t.beats = false

/-- Without an approval no send is planned. The loop leaves the request out instead, or ends with an error
if the claim does not name a frame of the batch. Either way none of its bytes is offered. -/
theorem State.SendReady.deny {sample : Instant} {segment : Segment} (ready : s.SendReady sample segment)
    {c : Backend.SelectionClaim} (opens : s.Opens segment c) (no : ¬ s.Approves c (max s.time sample)) :
    ∃ b next, s.Opens segment b ∧ ¬ s.Approves b (max s.time sample) ∧
      s.plan sample = .ok (.advance next) ∧
      ((∃ t, next = .ok t ∧ s.Denied b t) ∨
        next = .error (.protocol "Wayland transport" "misplaced selection request") ∧
          ∀ c, s.pending.cut b.frame.start b.frame.stop ≠ .ok c) := by
  obtain ⟨⟨live,timely⟩,closing,work,early,due,read,pending⟩ := ready
  obtain ⟨e,endpoint⟩ := Option.isSome_iff_exists.mp live
  have pending : s.batch.next = some segment := pending
  unfold State.time at timely early
  cases found : State.blocked {s with now := max s.now sample} segment with
  | none => exact absurd (blocked_none (x := {s with now := max s.now sample}) found opens) no
  | some b =>
    obtain ⟨here,stale⟩ := blocked_some found
    refine ⟨b,State.deny {s with now := max s.now sample} b,here,stale,?_,?_⟩
    · simp only [endpoint,work,read] at found
      simp only [State.plan,endpoint,timely,closing,work,early,due,read,pending,found,
        Bool.false_eq_true,ite_false,ite_true,reduceCtorEq]
      rfl
    · cases made : State.deny {s with now := max s.now sample} b with
      | error why =>
        simp only [State.deny,Batch.cut,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at made
        split at made <;> cases made
        rename_i condition
        refine .inr ⟨?_,fun c ok => ?_⟩
        · split at condition <;> cases condition
          rfl
        · have ok : Batch.cut s.batch b.frame.start b.frame.stop = .ok c := ok
          simp only [Batch.cut,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
          rw [ok] at condition
          cases condition
      | ok u =>
        simp only [State.deny,bind,Except.bind,pure,Except.pure] at made
        split at made <;> cases made
        rename_i cut
        exact .inl ⟨_,rfl,rfl,cut,rfl,rfl,rfl,rfl,rfl⟩

/-- The batch has gone, and the backend can be told that this request was left out. -/
def State.ReleaseReady (s : State σ μ ε ρ τ δ lim) (sample : Instant) (c : Backend.SelectionClaim) : Prop :=
  s.Connected sample ∧ s.transfers.closing = [] ∧ s.mutations = [] ∧
    s.transfers.latest.any (· ≤ max s.time sample) = false ∧ s.transfers.due = [] ∧ s.ready ≠ .read ∧
    s.pending.next = none ∧ s.work = [] ∧ s.out.exit = none ∧ s.program.descriptor = none ∧
    s.out.more = false ∧ (∀ result, s.transfers.reading ≠ .ended result) ∧ s.denied = some c

/-- Then nothing goes before it: no input, no task and no timer of the program. -/
theorem State.ReleaseReady.plan {sample : Instant} {c : Backend.SelectionClaim}
    (ready : s.ReleaseReady sample c) :
    s.plan sample = .ok (.advance ((s.sampled sample).release c)) ∧
      Callback (s.sampled sample) (.denied c.frame.source) ((s.sampled sample).release c) := by
  obtain ⟨⟨live,timely⟩,closing,work,early,due,read,pending,jobs,exit,desc,more,reading,denied⟩ := ready
  obtain ⟨_,endpoint⟩ := Option.isSome_iff_exists.mp live
  have pending : s.batch.next = none := pending
  have desc : s.backend.descriptor = none := desc
  unfold State.time at timely early
  refine ⟨?_,.release c⟩
  simp only [State.plan,endpoint,timely,closing,work,early,due,read,pending,jobs,exit,desc,Bool.false_eq_true,
    ite_false]
  cases state : s.transfers.reading with
  | ended result => exact absurd state (reading result)
  | _ =>
    simp only [State.idle,more,state,denied,Bool.false_eq_true,ite_false,State.sampled,endpoint,work]
    rfl

/-! ## Keymap and seat frames up to the driver (review/PLAN.md §8b) -/

private theorem bind_ok {α β : Type} {x : Result α} {g : α → Result β} {b : β} (ok : (x >>= g) = .ok b) :
    ∃ a, x = .ok a ∧ g a = .ok b := by
  cases x with
  | error => cases ok
  | ok a => exact ⟨a,rfl,ok⟩

/-- The backend takes the bytes of a keymap only for the frame that waits for them, with the size that this
frame announced, and only if the session accepts both. That holds before the first configure, too. -/
theorem keymap_accepted {s t : Backend.State σ μ ε ρ lim} {bytes : ByteArray} {out : Output μ ε}
    (ok : Backend.keymap s bytes = .ok (t,out)) : s.descriptor = some (.keymap bytes.size) ∧
      ∃ f u, s.session.clear.receive s.cfg.title s.cfg.appId f (some bytes) = .ok u := by
  simp only [Backend.keymap,bind,Except.bind] at ok
  split at ok <;> try contradiction
  rename_i f size held
  split at ok <;> try contradiction
  rename_i length
  have eq : bytes.size = size := by simpa using length
  refine ⟨?_,f,?_⟩
  · unfold Backend.State.descriptor
    rw [held,eq]
    rfl
  · obtain ⟨u,got,_⟩ := bind_ok ok
    exact ⟨u,got⟩

/-- Whatever the loop asks of the backend, the session takes the steps of a history, and after it closes
the window at most. -/
theorem invoke_history {s t : Backend.State σ μ ε ρ lim} {op : Call μ ρ} {out : Output μ ε}
    (ok : op.invoke s = .ok (t,out)) :
    ∃ xs u, Session.Run s.session xs u ∧ (t.session = u ∨ u.finish = .ok t.session) := by
  have all {texts} (h : Backend.Copied s.session t.session texts) :
      ∃ xs u, Session.Run s.session xs u ∧ (t.session = u ∨ u.finish = .ok t.session) := by
    obtain ⟨xs,u,run,_,last⟩ := h
    exact ⟨xs,u,run,last⟩
  cases op with
  | step input => exact all (Backend.step_ordinary ok).1
  | keymap bytes => exact all (Backend.keymap_ordinary ok).1
  | served => exact all (Backend.served_ordinary ok).1
  | pasted result => exact all (Backend.pasted_ends ok).1
  | repeated now => exact all (Backend.repeated_ordinary ok).1
  | denied source => exact all (Backend.denied_ordinary ok).1

/-- The loop asks the driver for exactly the bytes that the frame announced, and gives the answer to the
backend. -/
theorem State.plan_keymap {sample : Instant} {e : δ} {size : UInt32}
    {resume : ByteArray → Result (State σ μ ε ρ τ δ lim)} {n : Nat}
    (ok : s.plan sample = .ok (.take e size resume)) (what : s.program.descriptor = some (.keymap n)) :
    n ≤ 262144 ∧ size.toNat = n ∧
      ∀ bytes, Callback (s.sampled sample) (.keymap bytes) (resume bytes) := by
  have what : s.backend.descriptor = some (.keymap n) := what
  simp only [State.plan,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  split at ok
  case h_2 => cases ok
  split at ok; · cases ok
  split at ok; · cases ok
  split at ok; · cases ok
  split at ok; · cases ok
  split at ok
  · simp only [State.turn] at ok
    repeat' split at ok
    all_goals cases ok
  split at ok; · cases ok
  split at ok
  · repeat' split at ok
    all_goals cases ok
  split at ok
  · split at ok <;> cases ok
  split at ok; · cases ok
  simp only [what] at ok
  split at ok; · cases ok
  split at ok; · cases ok
  rename_i small
  split at ok <;> cases ok
  refine ⟨Nat.le_of_not_lt small,?_,fun bytes => .take bytes⟩
  simp only [Nat.toUInt32_eq,UInt32.toNat_ofNat']
  omega

/-! ## The clock reading before input (Plan.md §4.6 H-8, §4.10 B-7) -/

/-- The bytes of the display that the loop hands to the backend next. -/
def State.reading (s : State σ μ ε ρ τ δ lim) : Option ByteArray :=
  s.staged.bind fun | .display bytes => some bytes | _ => none

/-- The bytes that have arrived and wait for a clock reading. -/
def State.arrived (s : State σ μ ε ρ τ δ lim) : ByteArray := s.received

/-- What a turn does to the bytes that the backend gets next. They come from the bytes that had arrived,
together with a clock reading, and nothing else puts them there. -/
inductive Timing (s t : State σ μ ε ρ τ δ lim) : Option (Call μ ρ) → Prop where
  /-- Every other turn. -/
  | other {tag} : (∀ b, tag ≠ some (.step (.display b))) → (∀ n, tag ≠ some (.step (.clock n))) →
      (t.reading = s.reading ∨ t.reading = none) → Timing s t tag
  /-- The backend gets the time of the loop. Bytes may be chosen with it. -/
  | clock : s.reading = none → (∀ b, t.reading = some b → ∃ rest, s.arrived = b ++ rest) →
      Timing s t (some (.step (.clock t.time)))
  /-- The backend gets the chosen bytes. -/
  | display {b} : s.reading = some b → t.reading = none → Timing s t (some (.step (.display b)))

/-- No clock reading waits in the loop. A reading goes to the backend at once. -/
def State.Prompt (s : State σ μ ε ρ τ δ lim) : Prop := ∀ now, s.staged ≠ some (.clock now)

-- What one turn does, from a state in which no reading waits.
private def Turned (s t : State σ μ ε ρ τ δ lim) : Prop :=
  s.Prompt → t.Prompt ∧ s.time ≤ t.time ∧ ∃ tag, Advance s tag t ∧ Timing s t tag

private def Times (s : State σ μ ε ρ τ δ lim) (a : Planned σ μ ε ρ τ δ lim) : Prop :=
  ∀ (d : Desk) t e, d.Gives a (.ok t) e → Turned s t

private theorem install_staged {u t : State σ μ ε ρ τ δ lim} {r} (ok : u.install r = .ok t) :
    t.staged = u.staged ∧ t.now = u.now := by
  simp only [State.install,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  repeat' split at ok
  all_goals (cases ok; try exact ⟨rfl,rfl⟩)

private theorem follow_staged {u t : State σ μ ε ρ τ δ lim} {r} (ok : u.follow r = .ok t) :
    t.staged = u.staged ∧ t.now = u.now := install_staged (u := u.refuse r.1.refused) ok

private theorem step_staged {u t : State σ μ ε ρ τ δ lim} {i : HostInput μ ρ} (ok : u.step i = .ok t) :
    t.staged = u.staged ∧ t.now = u.now := by
  simp only [State.step,bind,Except.bind] at ok
  split at ok
  · cases ok
  · exact follow_staged ok

-- A step with an input that is neither time nor bytes.
private theorem step_timing {u t : State σ μ ε ρ τ δ lim} {i : HostInput μ ρ} (ok : u.step i = .ok t)
    (pair : u.current = s.current) (kept : u.staged = s.staged ∨ u.staged = none)
    (bytes : ∀ b, i ≠ .display b) (time : ∀ n, i ≠ .clock n)
    (later : s.now ≤ u.now := by first | exact Nat.le_refl _ | exact Nat.le_max_left ..) :
    Turned s t := by
  intro prompt
  have actual : Callback u (.step i) (.ok t) := by have := Callback.step (s := u) i; rwa [ok] at this
  refine ⟨?_,by unfold State.time; rw [(step_staged ok).2]; exact later,_,.invoke pair actual,
    .other (fun b no => bytes b (by cases no; rfl))
    (fun n no => time n (by cases no; rfl)) ?_⟩
  · unfold State.Prompt
    rw [(step_staged ok).1]
    exact kept.elim (fun h => by rw [h]; exact prompt) (fun h => by rw [h]; exact nofun)
  unfold State.reading
  rw [(step_staged ok).1]
  exact kept.imp (fun h => by rw [h]) (fun h => by rw [h]; rfl)

private theorem eof_timing {u t : State σ μ ε ρ τ δ lim} (ok : u.eof = .ok t)
    (pair : u.current = s.current) (kept : u.staged = s.staged)
    (later : s.now ≤ u.now := by first | exact Nat.le_refl _ | exact Nat.le_max_left ..) :
    Turned s t := by
  simp only [State.eof,bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at ok
  repeat' split at ok
  all_goals first | contradiction | exact step_timing ok pair (.inl kept) nofun nofun later

private theorem still_timing {t : State σ μ ε ρ τ δ lim} (pair : t.current = s.current)
    (kept : t.staged = s.staged)
    (later : s.now ≤ t.now := by first | exact Nat.le_refl _ | exact Nat.le_max_left ..) : Turned s t :=
  fun prompt => ⟨by unfold State.Prompt; rw [kept]; exact prompt,later,
    none,.keep pair,.other nofun nofun (.inl (by unfold State.reading; rw [kept]))⟩

private theorem call_timing {u t : State σ μ ε ρ τ δ lim} {op : Call μ ρ} (actual : Callback u op (.ok t))
    (other : ∀ i, op ≠ .step i) (pair : u.current = s.current) (kept : u.staged = s.staged)
    (time : u.now = s.now := by rfl) :
    Turned s t := by
  intro prompt
  obtain ⟨_,⟨w,staged,ok,_⟩,_,_,now,_⟩ := actual.success
  have same : w.staged = u.staged := by
    cases op <;> simp only [State.Staged] at staged <;>
      first | (subst w; rfl) | (obtain ⟨_,_,rfl⟩ := staged; rfl)
  have all : t.staged = s.staged := (install_staged ok).1.trans (same.trans kept)
  exact ⟨by unfold State.Prompt; rw [all]; exact prompt,Nat.le_of_eq (now.trans time).symm,
    some op,.invoke pair actual,.other (fun b no => other _ (Option.some.inj no))
      (fun n no => other _ (Option.some.inj no)) (.inl (by unfold State.reading; rw [all]))⟩

private theorem paste_timing {t : State σ μ ε ρ τ δ lim} {answer} (ok : s.paste answer = .ok t) : Turned s t := by
  have actual := Callback.paste (s := s) answer
  rw [ok] at actual
  exact call_timing actual (fun _ no => by cases no) rfl rfl

private theorem release_timing {t : State σ μ ε ρ τ δ lim} {claim} (ok : s.release claim = .ok t) :
    Turned s t := by
  have actual := Callback.release (s := s) claim
  rw [ok] at actual
  exact call_timing actual (fun _ no => by cases no) rfl rfl

private theorem again_timing {t : State σ μ ε ρ τ δ lim} (ok : s.again = .ok t) : Turned s t := by
  have actual := Callback.again (s := s)
  rw [ok] at actual
  exact call_timing actual (fun _ no => by cases no) rfl rfl

private theorem serve_timing {t : State σ μ ε ρ τ δ lim} (ok : s.serve = .ok t) : Turned s t := by
  have actual := Callback.serve (s := s)
  rw [ok] at actual
  exact call_timing actual (fun _ no => by cases no) rfl rfl

private theorem take_timing {t : State σ μ ε ρ τ δ lim} {bytes} (ok : s.take bytes = .ok t) : Turned s t := by
  have actual := Callback.take (s := s) bytes
  rw [ok] at actual
  exact call_timing actual (fun _ no => by cases no) rfl rfl

private theorem ready_timing {r : Result (State σ μ ε ρ τ δ lim)}
    (all : ∀ t, r = .ok t → Turned s t) : Times s (.advance r) := by
  intro d t e answer
  generalize made : (Except.ok t : Result (State σ μ ε ρ τ δ lim)) = r' at answer
  cases answer
  exact all t made.symm

private theorem parts (bytes : ByteArray) (n : Nat) :
    ∃ rest, bytes = bytes.extract 0 (min n bytes.size) ++ rest := by
  refine ⟨bytes.extract (min n bytes.size) bytes.size,?_⟩
  rw [ByteArray.extract_append_extract]
  simp [Nat.max_eq_right (Nat.min_le_right n bytes.size)]

private theorem clock_timing {t : State σ μ ε ρ τ δ lim} (ok : s.clock = .ok t) (free : s.staged = none) :
    Turned s t := by
  have none_ : s.reading = none := by unfold State.reading; rw [free]; rfl
  have run {u : State σ μ ε ρ τ δ lim} (ok : u.step (.clock s.now) = .ok t) (pair : u.current = s.current)
      (time : u.now = s.now) (calm : u.Prompt) (bytes : ∀ b, u.reading = some b → ∃ rest, s.arrived = b ++ rest) :
      Turned s t := by
    intro _
    obtain ⟨staged,now⟩ := step_staged ok
    have eq : t.time = s.now := now.trans time
    have actual : Callback u (.step (.clock s.now)) (.ok t) := by
      have := Callback.step (s := u) (.clock s.now : HostInput μ ρ); rwa [ok] at this
    refine ⟨by unfold State.Prompt; rw [staged]; exact calm,Nat.le_of_eq eq.symm,
      some (.step (.clock s.now)),.invoke pair actual,?_⟩
    rw [← eq]
    refine .clock none_ fun b has => bytes b ?_
    unfold State.reading at has ⊢
    rwa [staged] at has
  simp only [State.clock,bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at ok
  split at ok
  · split at ok
    · rename_i reply _ _
      refine run ok rfl rfl (fun n no => ?_) fun b has => ?_
      all_goals cases reply with
      | task => first | cases has | cases no
      | effect _ _ answer => cases answer <;> first | cases has | cases no
    · split at ok
      · split at ok
        · cases ok
        · refine run ok rfl rfl nofun fun b has => ?_
          cases has
          exact parts _ _
      · refine run ok rfl rfl (by unfold State.Prompt; rw [show State.staged _ = none from free]; exact nofun) fun b has => ?_
        unfold State.reading at has; rw [show State.staged _ = none from free] at has; cases has
  · split at ok
    · split at ok
      · cases ok
      · refine run ok rfl rfl nofun fun b has => ?_
        cases has
        exact parts _ _
    · refine run ok rfl rfl (by unfold State.Prompt; rw [show State.staged _ = none from free]; exact nofun) fun b has => ?_
      unfold State.reading at has; rw [show State.staged _ = none from free] at has; cases has

private theorem poll_timing {endpoint : δ} {writing : Bool} {ms : UInt32} {wake job beat : Option Instant} :
    Times s (.poll endpoint writing ms (s.polled wake job beat)) := by
  intro d t e answer
  generalize made : (Except.ok t : Result (State σ μ ε ρ τ δ lim)) = r at answer
  cases answer
  simp only [State.polled,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at made
  repeat' split at made
  all_goals first
    | contradiction
    | exact eof_timing made.symm rfl rfl
    | (cases made; exact still_timing rfl rfl)

private theorem recv_timing {endpoint : δ} {cap : UInt32} : Times s (.recv endpoint cap s.recv) := by
  intro d t e answer
  generalize made : (Except.ok t : Result (State σ μ ε ρ τ δ lim)) = r at answer
  cases answer
  all_goals
    simp only [State.recv,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at made
    repeat' split at made
  all_goals first
    | contradiction
    | exact eof_timing made.symm rfl rfl
    | (cases made; exact still_timing rfl rfl)

private theorem send_timing {endpoint : δ} {seg : Segment} : Times s (.send endpoint seg s.sent) := by
  intro d t e answer
  generalize made : (Except.ok t : Result (State σ μ ε ρ τ δ lim)) = r at answer
  cases answer
  simp only [State.sent,bind,Except.bind,pure,Except.pure] at made
  split at made <;> cases made
  exact still_timing rfl rfl

private theorem turn_timing (endpoint : δ) (place : Place) : Times s (s.turn endpoint place) := by
  cases place <;> simp only [State.turn]
  all_goals
    repeat' split
  all_goals
    rintro _ _ _ ⟨⟩
    exact still_timing rfl rfl

private theorem answer_timing (endpoint : δ) (payload : Clipboard.Payload lim) :
    Times s (s.answer endpoint payload) := by
  unfold State.answer
  repeat' split
  · rintro _ _ _ ⟨⟩; exact still_timing rfl rfl
  · rintro _ _ _ ⟨⟩; exact still_timing rfl rfl
  · intro d t e answer
    generalize made : (Except.ok t : Result (State σ μ ε ρ τ δ lim)) = r at answer
    cases answer
    all_goals
      simp only [State.opened,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at made
      repeat' split at made
    all_goals first | contradiction | (cases made; exact still_timing rfl rfl)

private theorem idle_timing (endpoint : δ) (limits : List Instant) : Times s (s.idle endpoint limits) := by
  unfold State.idle
  split
  · exact ready_timing fun t ok => step_timing ok rfl (.inl rfl) nofun nofun
  split
  · rename_i answer _
    exact ready_timing fun t ok => paste_timing ok
  split
  · rename_i claim _
    exact ready_timing fun t ok => release_timing ok
  split
  · exact ready_timing fun t ok => step_timing ok rfl (.inr rfl) nofun nofun
  split
  · exact ready_timing fun t ok => again_timing ok
  split
  · rename_i input staged
    refine ready_timing fun t ok => ?_
    intro prompt
    have gone : t.staged = none := (step_staged ok).1
    have actual : Callback {s with staged := none} (.step input) (.ok t) := by
      have := Callback.step (s := {s with staged := none}) input; rwa [ok] at this
    refine ⟨by unfold State.Prompt; rw [gone]; exact nofun,Nat.le_of_eq (step_staged ok).2.symm,
      some (.step input),.invoke (u := {s with staged := none}) rfl actual,?_⟩
    have gone : t.reading = none := by unfold State.reading; rw [gone]; rfl
    cases input with
    | display b => exact .display (by unfold State.reading; rw [staged]; rfl) gone
    | clock n => exact absurd staged (prompt n)
    | _ => exact .other nofun nofun (.inr gone)
  rename_i free
  split
  · intro d t e answer
    generalize made : (Except.ok t : Result (State σ μ ε ρ τ δ lim)) = r' at answer
    cases answer
    rename_i yields
    obtain ⟨_,rfl⟩ := probe_yields yields
    cases made
    exact still_timing rfl rfl
  split
  · intro d t e answer
    generalize made : (Except.ok t : Result (State σ μ ε ρ τ δ lim)) = r' at answer
    cases answer
    rename_i yields
    obtain ⟨_,_,rfl⟩ := arrive_yields yields
    cases made
    exact still_timing rfl rfl
  split
  · refine ready_timing fun t ok => clock_timing ok ?_
    cases h : s.staged with
    | none => rfl
    | some x => exact absurd h (free x)
  · exact poll_timing

/-- Every turn of the loop, for every answer. The backend gets bytes of the display only after a clock
reading that chose them. The time of the loop does not go back. -/
theorem plan_timing {sample : Instant} (ok : s.plan sample = .ok a) (answer : d.Gives a (.ok t) desk)
    (prompt : s.Prompt) : t.Prompt ∧ s.time ≤ t.time ∧ ∃ tag, Advance s tag t ∧ Timing s t tag := by
  have prior {y : State σ μ ε ρ τ δ lim} {act : Planned σ μ ε ρ τ δ lim} (h : Times y act)
      (pair : y.current = s.current) (staged : y.staged = s.staged) (bytes : y.received = s.received)
      (later : s.now ≤ y.now) (answer : d.Gives act (.ok t) desk) :
      t.Prompt ∧ s.time ≤ t.time ∧ ∃ tag, Advance s tag t ∧ Timing s t tag := by
    obtain ⟨prompt,time,tag,advance,timing⟩ := h d t desk answer (by unfold State.Prompt; rw [staged]; exact prompt)
    refine ⟨prompt,Nat.le_trans later time,tag,advance.before pair,?_⟩
    have same : y.reading = s.reading := by unfold State.reading; rw [staged]
    have here : y.arrived = s.arrived := bytes
    cases timing with
    | other a b c => exact .other a b (by rw [← same]; exact c)
    | clock a b => exact .clock (by rw [← same]; exact a) (by rw [← here]; exact b)
    | display a b => exact .display (by rw [← same]; exact a) b
  let x := {s with now := max s.now sample}
  simp only [State.plan,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  split at ok
  case h_2 => cases ok; cases answer; (refine (?_ : Turned s _) prompt; exact still_timing rfl rfl)
  split at ok; · cases ok
  split at ok; · cases ok; cases answer; (refine (?_ : Turned s _) prompt; exact still_timing rfl rfl)
  split at ok; · cases ok; cases answer; (refine (?_ : Turned s _) prompt; exact still_timing rfl rfl)
  split at ok; · cases ok; cases answer; (refine (?_ : Turned s _) prompt; exact still_timing rfl rfl)
  split at ok
  · cases ok
    rename_i place rest _
    exact prior (turn_timing (s := {x with transfers.due := rest}) _ _) rfl rfl rfl (Nat.le_max_left ..) answer
  split at ok
  · cases ok
    exact prior (recv_timing (s := x)) rfl rfl rfl (Nat.le_max_left ..) answer
  split at ok
  · split at ok
    · split at ok <;> cases ok
      · refine prior (y := x) (ready_timing fun t made => ?_) rfl rfl rfl (Nat.le_max_left ..) answer
        simp only [State.deny,bind,Except.bind,pure,Except.pure] at made
        split at made <;> cases made
        exact still_timing rfl rfl
      · exact prior (send_timing (s := x)) rfl rfl rfl (Nat.le_max_left ..) answer
    · cases ok; exact prior (poll_timing (s := x)) rfl rfl rfl (Nat.le_max_left ..) answer
  split at ok
  · split at ok <;> cases ok
    rename_i issued
    generalize made : (Except.ok t : Result (State σ μ ε ρ τ δ lim)) = r' at answer
    cases answer
    rename_i yields
    obtain ⟨_,rfl⟩ := issue_yields issued yields
    cases made
    (refine (?_ : Turned s _) prompt; exact still_timing rfl rfl)
  split at ok; · cases ok; cases answer
  split at ok
  · split at ok
    · cases ok
      exact prior (y := x) (ready_timing fun t made => serve_timing made) rfl rfl rfl (Nat.le_max_left ..) answer
    have take {n : UInt32} {e : δ} : Times x (.take e n x.take) := by
      intro d t e answer
      generalize made : (Except.ok t : Result (State σ μ ε ρ τ δ lim)) = r' at answer
      cases answer
      exact take_timing made.symm
    split at ok
    · split at ok; · cases ok
      split at ok <;> cases ok
      · exact prior (poll_timing (s := x)) rfl rfl rfl (Nat.le_max_left ..) answer
      · exact prior take rfl rfl rfl (Nat.le_max_left ..) answer
    · split at ok <;> cases ok
      · exact prior (poll_timing (s := x)) rfl rfl rfl (Nat.le_max_left ..) answer
      · split at answer
        · exact prior take rfl rfl rfl (Nat.le_max_left ..) answer
        · cases answer; (refine (?_ : Turned s _) prompt; exact still_timing rfl rfl)
        · exact prior (answer_timing (s := x) _ _) rfl rfl rfl (Nat.le_max_left ..) answer
  cases ok
  exact prior (idle_timing (s := x) _ _) rfl rfl rfl (Nat.le_max_left ..) answer

-- A loop with nothing else to do does not read the socket: `poll` comes first.
private theorem idle_receives {endpoint e : δ} {limits : List Instant} {cap : UInt32} {resume} :
    s.idle endpoint limits ≠ .recv e cap resume := by
  unfold State.idle
  repeat' split
  all_goals exact nofun

/-- Bytes that arrive wait for a clock reading. The time of the loop is then at least the time that was read
after they had arrived. -/
theorem plan_arrival {sample now : Instant} {e : δ} {cap depth : UInt32} {resume} {bytes : ByteArray}
    (ok : s.plan sample = .ok (.recv e cap resume)) (some_ : bytes.isEmpty = false)
    (made : resume (some (bytes,depth)) now = .ok t) :
    t.arrived = s.arrived ++ bytes ∧ now ≤ t.time ∧ t.current = s.current ∧ t.reading = s.reading := by
  simp only [State.plan,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  split at ok
  case h_2 => cases ok
  split at ok; · cases ok
  split at ok; · cases ok
  split at ok; · cases ok
  split at ok; · cases ok
  split at ok
  · simp only [State.turn] at ok
    repeat' split at ok
    all_goals cases ok
  split at ok
  · cases ok
    simp only [State.recv,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw,some_] at made
    repeat' split at made
    all_goals first | contradiction | (cases made; exact ⟨rfl,Nat.le_max_right ..,rfl,rfl⟩)
  split at ok
  · repeat' split at ok
    all_goals cases ok
  split at ok
  · split at ok <;> cases ok
  split at ok; · cases ok
  split at ok
  · simp only [State.answer] at ok
    repeat' split at ok
    all_goals first
      | contradiction
      | (have ok := Except.ok.inj ok; repeat' split at ok
         all_goals contradiction)
  · exact absurd (Except.ok.inj ok) idle_receives

/-- The loop starts without waiting bytes and without a waiting clock reading. -/
theorem start_reading {asks : ε → Bool} {held : Bool} (ok : start p cfg mode asks held = .ok s) : s.Prompt ∧ s.reading = none := by
  simp only [start,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  repeat' split at ok <;> try contradiction
  cases ok
  exact ⟨nofun,rfl⟩

/-! ## How much the loop keeps (Plan.md §4.1 S-7, review/PLAN.md §7b) -/

/-- The pixels that a piece of native work carries, in bytes. -/
def Mutation.pixels : Mutation → Nat
  | .write _ _ pixels => pixels.size
  | _ => 0

/-- The native work of this turn that has not been done. -/
def State.unfinished (s : State σ μ ε ρ τ δ lim) : List Mutation := s.mutations

/-- When the run fails if the compositor has not taken a byte until then. -/
def State.sendBy (s : State σ μ ε ρ τ δ lim) : Option Instant := s.writeUntil

/-- What the limits allow the loop to keep, whatever the compositor does. -/
structure State.Modest (s : State σ μ ε ρ τ δ lim) : Prop where
  program : s.program.Modest
  /-- The keymap, the keys and the buttons that the seat remembers. -/
  seat : ∀ seat, s.program.session.seat = some seat → seat.Small lim
  /-- The bytes for the compositor, those that were sent included. -/
  batch : s.pending.data.size ≤ lim.displayReply
  arrived : s.arrived.size ≤ lim.displayReply
  reading : ∀ bytes, s.reading = some bytes → bytes.size ≤ lim.displayReply
  /-- The loop asks for no more bytes than the decoder can take. -/
  window : s.current.2.readLimit + s.program.unread.1.size ≤ lim.displayReply
  queued : s.queued ≤ 28
  count : s.unfinished.length ≤ Session.mostChanges lim + 1
  pixels : (s.unfinished.map (·.pixels)).sum ≤ 4*(lim.side*lim.side)
  deadline : s.linked = true → s.pending.next.isSome = true → s.sendBy.isSome = true

-- At most two mappings, together within the budget.
private def Small (budget : Nat) (m : List (UInt64 × Nat)) : Prop :=
  m.length ≤ 2 ∧ (m.map (·.2)).sum ≤ budget

-- This work leads from the mappings `m` to `live`, and stays within the budget on the way.
private def Fills (budget : Nat) (live : List (UInt64 × Nat)) : List Mutation → List (UInt64 × Nat) → Prop
  | [],m => m = live ∧ Small budget m
  | op :: ops,m => Small budget m ∧ Fills budget live ops (Desk.remap m op)

private theorem Fills.push {budget : Nat} {live : List (UInt64 × Nat)} {op : Mutation}
    (small : Small budget (Desk.remap live op)) : ∀ {ops : List Mutation} {m : List (UInt64 × Nat)},
      Fills budget live ops m → Fills budget (Desk.remap live op) (ops ++ [op]) m
  | [],_,h => by obtain ⟨rfl,s⟩ := h; exact ⟨s,rfl,small⟩
  | _ :: _,_,h => ⟨h.1,Fills.push small h.2⟩

private theorem Fills.small {budget : Nat} {live : List (UInt64 × Nat)} :
    ∀ {ops : List Mutation} {m : List (UInt64 × Nat)}, Fills budget live ops m → Small budget m
  | [],_,h => h.2
  | _ :: _,_,h => h.1

private theorem sum_from (l : List (UInt64 × Nat)) (n : Nat) :
    l.foldl (fun n p => n+p.2) n = n + (l.map (·.2)).sum := by
  induction l generalizing n with
  | nil => rfl
  | cons x l ih => rw [List.foldl_cons,ih,List.map_cons,List.sum_cons,Nat.add_assoc]

private theorem Small.erase {budget : Nat} {m : List (UInt64 × Nat)} (h : Small budget m) (key : UInt64) :
    Small budget (m.eraseP (·.1 == key)) := by
  refine ⟨Nat.le_trans (List.length_eraseP_le ..) h.1,Nat.le_trans ?_ h.2⟩
  have less (l : List (UInt64 × Nat)) : ((l.eraseP (·.1 == key)).map (·.2)).sum ≤ (l.map (·.2)).sum := by
    induction l with
    | nil => exact Nat.le_refl _
    | cons x l ih =>
      rw [List.eraseP_cons]
      split
      · rw [List.map_cons,List.sum_cons]; exact Nat.le_add_left ..
      · rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]; exact Nat.add_le_add_left ih _
  exact less m

private theorem Draft.add_fills {budget : Nat} {a b : Draft lim} {op : Operation} {m : List (UInt64 × Nat)}
    (ok : a.add budget op = .ok b) (small : Small budget a.pools.live)
    (h : Fills budget a.pools.live a.actions.toList m) :
    Small budget b.pools.live ∧ Fills budget b.pools.live b.actions.toList m := by
  cases op with
  | allocate handle size offset =>
    simp only [Draft.add,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
    split at ok <;> try contradiction
    rename_i key named
    split at ok <;> try contradiction
    rename_i new
    split at ok <;> cases ok
    rename_i fits
    simp only [Bool.or_eq_true,decide_eq_true_eq,not_or,Nat.not_le] at new
    simp only [Bool.or_eq_true,decide_eq_true_eq,not_or,Nat.not_lt,sum_from] at fits
    have exact_ : size.toUInt32.toNat = size := by
      rw [Nat.toUInt32,UInt32.toNat_ofNat',Nat.mod_eq_of_lt (by omega)]
    have next : Desk.remap a.pools.live (.alloc key size.toUInt32) = (key,size) :: a.pools.live := by
      simp only [Desk.remap,exact_]
    have more : Small budget ((key,size) :: a.pools.live) :=
      ⟨by rw [List.length_cons]; omega,by rw [List.map_cons,List.sum_cons]; exact fits.2⟩
    refine ⟨more,?_⟩
    rw [Array.toList_push]
    have := Fills.push (op := .alloc key size.toUInt32) (by rw [next]; exact more) h
    rwa [next] at this
  | write handle offset pixels =>
    simp only [Draft.add,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    split at ok <;> cases ok
    refine ⟨small,?_⟩
    rw [Array.toList_push]
    exact Fills.push (op := .write ..) small h
  | dispose handle =>
    simp only [Draft.add,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
    split at ok <;> try contradiction
    rename_i key named
    split at ok <;> cases ok
    refine ⟨small.erase key,?_⟩
    rw [Array.toList_push]
    exact Fills.push (op := .dispose key) (small.erase key) h
  | receive offset =>
    simp only [Draft.add,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
    have idle : a.transfers.reading = .idle := by
      cases reading : a.transfers.reading with
      | idle => rfl
      | asked | flowing | ended => simp [reading] at ok
    have room : a.transfers.lastPipe ≠ 0xffffffffffffffff := fun e => by simp [e] at ok
    simp only [idle,beq_eq_false_iff_ne.mpr room,Bool.not_true,Bool.or_false,Bool.false_eq_true,
      ite_false,Except.ok.injEq] at ok
    subst ok
    refine ⟨small,?_⟩
    rw [Array.toList_push]
    exact Fills.push (op := .pipe _) small h

private theorem prepare_fills {pools : Pools} {x : Transfers lim} {budget : Nat} {ops : Array Operation}
    {display : ByteArray} {b : Draft lim} {bytes : Batch}
    (ok : prepare pools x budget ops display = .ok (b,bytes)) (small : Small budget pools.live) :
    Fills budget b.pools.live b.actions.toList pools.live := by
  have all : ∀ (ops : List Operation) {a b : Draft lim}, ops.foldlM (Draft.add budget) a = .ok b →
      Small budget a.pools.live → Fills budget a.pools.live a.actions.toList pools.live →
      Fills budget b.pools.live b.actions.toList pools.live := by
    intro ops
    induction ops with
    | nil => intro a b ok _ h; cases ok; exact h
    | cons op ops ih =>
      intro a b ok small h
      rw [List.foldlM_cons] at ok
      simp only [bind,Except.bind] at ok
      split at ok <;> try contradiction
      rename_i one
      have next := Draft.add_fills one small h
      exact ih ok next.1 next.2
  simp only [prepare,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i made
  split at ok <;> cases ok
  exact all _ made small ⟨rfl,small⟩

private theorem upto_one (c : Prop) [Decidable c] : (if c then 1 else 0) ≤ 1 := by split <;> decide

-- One turn asks for one pipe at most, and nothing is added to what the session asked for.
private theorem Assembly.weight {base next : Transfers lim} {ops work marks}
    (made : Assembly base ops work marks next) :
    work.length ≤ (ops.filter fun op => (Session.receiveOffset op).isNone).length +
        (if base.reading matches .idle then 1 else 0) ∧
      (work.map (·.pixels)).sum =
        ((ops.filter fun op => (Session.receiveOffset op).isNone).map (·.pixels)).sum := by
  induction made with
  | nil => exact ⟨Nat.zero_le _,rfl⟩
  | allocate _ _ _ _ _ _ _ ih | dispose _ _ _ _ _ ih =>
    rw [List.filter_cons_of_pos (by rfl)]
    refine ⟨by rw [List.length_cons,List.length_cons]; have := ih.1; omega,?_⟩
    exact congrArg (0 + ·) ih.2
  | write _ _ _ _ _ _ _ ih =>
    rw [List.filter_cons_of_pos (by rfl)]
    refine ⟨by rw [List.length_cons,List.length_cons]; have := ih.1; omega,?_⟩
    exact congrArg (_ + ·) ih.2
  | receive _ idle _ _ ih =>
    rw [List.filter_cons_of_neg (by simp [Session.receiveOffset])]
    refine ⟨?_,?_⟩
    · rw [List.length_cons,idle]
      exact Nat.succ_le_succ ih.1
    · exact (Nat.zero_add _).trans ih.2

-- The endpoint has the mappings that the loop thinks it has.
private structure Full (budget : Nat) (s : State σ μ ε ρ τ δ lim) (d : Desk) : Prop extends s.Modest where
  cap : s.cfg.poolBudget = budget
  maps : Fills s.cfg.poolBudget s.pools.live s.mutations d.mapped
  keys : d.pools = d.mapped.map (·.1)

variable {budget : Nat}

-- The parts of a state that only a turn of the backend changes.
private def State.core (s : State σ μ ε ρ τ δ lim) :=
  (s.cfg,s.endpoint,s.backend,s.out,s.pools,s.mutations,s.batch,s.writeUntil)

private def Stays (d e : Desk) : Prop := e.pools = d.pools ∧ e.mapped = d.mapped

private theorem Full.still {d e : Desk} (h : Full budget s d) (stays : Stays d e) (core : t.core = s.core)
    (arrived : t.received.size ≤ lim.displayReply := by exact h.arrived)
    (reading : ∀ bytes, t.reading = some bytes → bytes.size ≤ lim.displayReply := by exact h.reading)
    (queued : t.depth ≤ 28 := by exact h.queued) : Full budget t e := by
  simp only [State.core,Prod.mk.injEq] at core
  obtain ⟨a,b,c,o,p,m,k,w⟩ := core
  refine ⟨⟨?_,?_,?_,arrived,reading,?_,queued,?_,?_,?_⟩,a ▸ h.cap,?_,?_⟩
  · unfold State.program; rw [c]; exact h.program
  · unfold State.program; rw [c]; exact h.seat
  · unfold State.pending; rw [k]; exact h.batch
  · unfold State.program State.current; rw [c,o]; exact h.window
  · unfold State.unfinished; rw [m]; exact h.count
  · unfold State.unfinished; rw [m]; exact h.pixels
  · unfold State.linked State.pending State.sendBy; rw [b,k,w]; exact h.deadline
  · rw [a,p,m,stays.2]; exact h.maps
  · rw [stays.1,stays.2]; exact h.keys

private theorem install_full {u : State σ μ ε ρ τ δ lim} {r : Backend.State σ μ ε ρ lim × Output μ ε} {d : Desk}
    (h : Full budget u d) (calm : u.mutations = []) (program : r.1.Modest)
    (seat : ∀ seat, r.1.session.seat = some seat → seat.Small lim) (display : r.2.display = r.1.session.display)
    (window : r.2.readLimit + r.1.unread.1.size ≤ lim.displayReply) (ok : u.install r = .ok t) : Full budget t d := by
  have exact_ := State.install_exact ok
  obtain ⟨bytes,_,_,made⟩ := exact_.prepared
  have staged := (install_staged ok).1
  have pair : (t.backend,t.out) = r := exact_.current
  have back : t.backend = r.1 := congrArg Prod.fst pair
  have out : t.out = r.2 := congrArg Prod.snd pair
  have weight := made.weight
  rw [back] at weight
  have live : d.mapped = u.pools.live ∧ Small u.cfg.poolBudget d.mapped := by
    have := h.maps; rw [calm] at this; exact this
  refine ⟨⟨by unfold State.program; rw [back]; exact program,
    by unfold State.program; rw [back]; exact seat,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,h.keys⟩
  · show t.batch.bytes.size ≤ _
    rw [bytes,out,display]; exact program.session.display
  · unfold State.arrived; rw [exact_.received]; exact h.arrived
  · unfold State.reading; rw [staged]; exact h.reading
  · unfold State.program State.current; rw [back,out]; exact window
  · rw [exact_.depth]; exact h.queued
  · refine Nat.le_trans weight.1 ?_
    exact Nat.add_le_add program.session.count (upto_one _)
  · show (t.mutations.map _).sum ≤ _
    rw [weight.2]; exact program.session.bytes
  · intro _ some_
    unfold State.sendBy
    rw [exact_.sending]
    exact (congrArg Option.isSome (ite_eq_left (show t.batch.next.isSome = true from some_))).trans rfl
  · refine Eq.trans ?_ h.cap
    simp only [State.install,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    cases ok; rfl
  · simp only [State.install,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i prepared
    cases ok
    rw [live.1]
    exact prepare_fills prepared (live.1 ▸ live.2)

private theorem callback_full {u : State σ μ ε ρ τ δ lim} {d : Desk} {op : Call μ ρ} (h : Full budget u d)
    (calm : u.mutations = []) (actual : Callback u op (.ok t)) : Full budget t d := by
  obtain ⟨call,⟨w,staged,ok,_⟩,_⟩ := actual.success
  have here : Full budget w d ∧ w.mutations = [] := by
    cases op with
    | keymap =>
      simp only [State.Staged] at staged; subst w
      exact ⟨h.still ⟨rfl,rfl⟩ rfl h.arrived h.reading (Nat.le_trans (Nat.sub_le ..) h.queued),calm⟩
    | denied =>
      simp only [State.Staged] at staged; obtain ⟨_,_,rfl⟩ := staged
      exact ⟨h.still ⟨rfl,rfl⟩ rfl,calm⟩
    | step | served | pasted | repeated =>
      simp only [State.Staged] at staged; subst w
      exact ⟨h.still ⟨rfl,rfl⟩ rfl,calm⟩
  have shown : t.backend.Modest ∧ t.out.display = t.backend.session.display ∧
      t.out.readLimit + t.backend.unread.1.size ≤ lim.displayReply := by
    have all := Backend.History.invoke_modest (t := t.backend) (out := t.out) h.program
    cases op with
    | step input => exact all.1 input call
    | keymap bytes => exact all.2.1 bytes call
    | served => exact all.2.2.1 call
    | pasted result => exact all.2.2.2.1 result call
    | repeated now => exact all.2.2.2.2.1 now call
    | denied source => exact all.2.2.2.2.2 source call
  have seat : ∀ seat, t.backend.session.seat = some seat → seat.Small lim := by
    obtain ⟨_,_,run,rfl | last⟩ := invoke_history call
    · exact Session.run_seat run h.seat
    · intro _ has; rw [Session.finish_seat last] at has; cases has
  exact install_full here.1 here.2 shown.1 seat shown.2.1 shown.2.2 ok

-- What one turn does when no work on descriptors is left.
private def Passes (s t : State σ μ ε ρ τ δ lim) : Prop :=
  s.mutations = [] → ∀ (budget : Nat) d e, Stays d e → Full budget s d → Full budget t e

private def Passing (s : State σ μ ε ρ τ δ lim) (a : Planned σ μ ε ρ τ δ lim) : Prop :=
  ∀ (d : Desk) t e, d.Gives a (.ok t) e → Passes s t ∧ Stays d e

private theorem Full.onto {d e : Desk} (h : Full budget s d) (stays : Stays d e) : Full budget s e := h.still stays rfl

-- A callback from a state that differs from `s` in nothing that counts here.
private theorem call_passes {u : State σ μ ε ρ τ δ lim} {op : Call μ ρ} (actual : Callback u op (.ok t))
    (core : u.core = s.core := by rfl) (received : u.received = s.received := by rfl)
    (depth : u.depth = s.depth := by rfl) (staged : u.staged = s.staged ∨ u.staged = none := by exact .inl rfl) :
    Passes s t := by
  intro calm budget d e stays h
  refine callback_full (h.still stays core (by rw [received]; exact h.arrived) ?_ (by rw [depth]; exact h.queued))
    ?_ actual
  · intro bytes has
    unfold State.reading at has
    rcases staged with e | e <;> rw [e] at has
    · exact h.reading bytes has
    · cases has
  · simp only [State.core,Prod.mk.injEq] at core
    rw [core.2.2.2.2.2.1]; exact calm

private theorem step_passes {u : State σ μ ε ρ τ δ lim} {i : HostInput μ ρ} (ok : u.step i = .ok t)
    (core : u.core = s.core := by rfl) (received : u.received = s.received := by rfl)
    (depth : u.depth = s.depth := by rfl) (staged : u.staged = s.staged ∨ u.staged = none := by exact .inl rfl) :
    Passes s t := by
  have actual := Callback.step (s := u) i
  rw [ok] at actual
  exact call_passes actual core received depth staged

private theorem ready_passes {r : Result (State σ μ ε ρ τ δ lim)}
    (all : ∀ t, r = .ok t → Passes s t) : Passing s (.advance r) := by
  intro d t e answer
  generalize made : (Except.ok t : Result (State σ μ ε ρ τ δ lim)) = r' at answer
  cases answer
  exact ⟨all t made.symm,rfl,rfl⟩

private theorem still_passes (core : t.core = s.core) (received : t.received = s.received := by rfl)
    (depth : t.depth ≤ s.depth := by exact Nat.le_refl _) (staged : t.staged = s.staged := by rfl) :
    Passes s t := fun _ _ _ _ stays h =>
  h.still stays core (by rw [received]; exact h.arrived) (by unfold State.reading; rw [staged]; exact h.reading)
    (Nat.le_trans depth h.queued)

private theorem eof_passes {u : State σ μ ε ρ τ δ lim} (ok : u.eof = .ok t)
    (core : u.core = s.core) (received : u.received = s.received) (staged : u.staged = s.staged) :
    Passes s t := by
  simp only [State.eof,bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i empty
  simp only [Bool.or_eq_true,not_or,bne_iff_ne,ne_eq,Decidable.not_not] at empty
  have zero : u.depth = 0 := empty.1.2
  -- The queue of descriptors is empty then.
  intro calm budget d e stays h
  have actual := Callback.step (s := {u with stats.disconnected := true,startup := none})
    (.native (.window .disconnected) : HostInput μ ρ)
  rw [show State.step _ _ = _ from ok] at actual
  refine callback_full (h.still stays (by exact core) (by rw [show State.received _ = _ from received]; exact h.arrived)
    (by unfold State.reading; rw [show State.staged _ = _ from staged]; exact h.reading)
    (by rw [show State.depth _ = 0 from zero]; exact Nat.zero_le _)) ?_ actual
  simp only [State.core,Prod.mk.injEq] at core
  exact core.2.2.2.2.2.1.trans calm

private theorem clock_passes (ok : s.clock = .ok t) : Passes s t := by
  have run {u : State σ μ ε ρ τ δ lim} (ok : u.step (.clock s.now) = .ok t) (core : u.core = s.core)
      (depth : u.depth = s.depth) (less : u.received.size ≤ s.received.size)
      (bytes : ∀ b, u.reading = some b → s.reading = some b ∨ b.size ≤ s.received.size) : Passes s t := by
    intro calm budget d e stays h
    have actual := Callback.step (s := u) (.clock s.now : HostInput μ ρ)
    rw [ok] at actual
    refine callback_full (h.still stays core (Nat.le_trans less h.arrived) (fun b has => ?_)
      (by rw [depth]; exact h.queued)) ?_ actual
    · exact (bytes b has).elim (h.reading b) fun x => Nat.le_trans x h.arrived
    · simp only [State.core,Prod.mk.injEq] at core
      rw [core.2.2.2.2.2.1]; exact calm
  have cut (a b : Nat) : (s.received.extract a b).size ≤ s.received.size := by
    rw [ByteArray.size_extract]; omega
  simp only [State.clock,bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at ok
  split at ok
  · split at ok
    · rename_i reply _ _
      refine run ok rfl rfl (Nat.le_refl _) fun b has => ?_
      cases reply with
      | task => cases has
      | effect _ _ answer => cases answer <;> cases has
    · split at ok
      · split at ok
        · cases ok
        · refine run ok rfl rfl (cut ..) fun b has => ?_
          cases has; exact .inr (cut ..)
      · exact run ok rfl rfl (Nat.le_refl _) fun b has => .inl has
  · split at ok
    · split at ok
      · cases ok
      · refine run ok rfl rfl (cut ..) fun b has => ?_
        cases has; exact .inr (cut ..)
    · exact run ok rfl rfl (Nat.le_refl _) fun b has => .inl has

private theorem poll_passes {endpoint : δ} {writing : Bool} {ms : UInt32} {wake job beat : Option Instant} :
    Passing s (.poll endpoint writing ms (s.polled wake job beat)) := by
  intro d t e answer
  generalize made : (Except.ok t : Result (State σ μ ε ρ τ δ lim)) = r at answer
  cases answer
  refine ⟨?_,rfl,rfl⟩
  simp only [State.polled,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at made
  repeat' split at made
  all_goals first
    | contradiction
    | exact eof_passes made.symm rfl rfl rfl
    | (cases made; exact still_passes rfl)

private theorem capacity_room (h : s.Modest) : s.received.size + s.capacity ≤ lim.displayReply := by
  have a : s.received.size ≤ _ := h.arrived
  have b : s.out.readLimit + _ ≤ _ := h.window
  unfold State.capacity
  dsimp only
  split <;> omega

private theorem recv_passes {endpoint : δ} {cap : UInt32} : Passing s (.recv endpoint cap s.recv) := by
  intro d t e answer
  generalize made : (Except.ok t : Result (State σ μ ε ρ τ δ lim)) = r at answer
  cases answer
  all_goals
    refine ⟨?_,rfl,rfl⟩
    simp only [State.recv,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at made
  · cases made; exact still_passes rfl
  · split at made <;> try contradiction
    rename_i sane
    split at made
    · exact eof_passes made.symm rfl rfl rfl
    split at made <;> cases made
    rename_i fits
    simp only [Bool.or_eq_true,decide_eq_true_eq,not_or,UInt32.not_lt] at sane
    intro _ _ _ _ stays h
    refine h.still stays rfl ?_ h.reading (UInt32.le_iff_toNat_le.mp sane.1)
    show (s.received ++ _).size ≤ _
    rw [ByteArray.size_append]
    exact Nat.le_trans (Nat.add_le_add_left (Nat.not_lt.mp fits) _) (capacity_room h.toModest)

private theorem hand_stays (d : Desk) (key : UInt64) : Stays d (d.hand key) := by
  unfold Desk.hand
  repeat' split
  all_goals exact ⟨rfl,rfl⟩

private theorem send_passes {endpoint : δ} {seg : Segment} (some_ : s.batch.next.isSome = true) :
    Passing s (.send endpoint seg s.sent) := by
  intro d t e answer
  generalize made : (Except.ok t : Result (State σ μ ε ρ τ δ lim)) = r at answer
  cases answer
  rename_i n now
  refine ⟨?_,by split <;> first | exact ⟨rfl,rfl⟩ | exact hand_stays ..⟩
  simp only [State.sent,bind,Except.bind,pure,Except.pure] at made
  split at made <;> cases made
  rename_i b sent
  intro calm budget d e stays h
  have g := h.onto stays
  have bytes : b.bytes = s.batch.bytes := by
    simp only [Batch.sent,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at sent
    repeat' split at sent
    all_goals first | contradiction | (cases sent; rfl)
  refine ⟨⟨g.program,g.seat,by show b.bytes.size ≤ _; rw [bytes]; exact g.batch,g.arrived,g.reading,g.window,
    g.queued,g.count,g.pixels,fun live more => ?_⟩,g.cap,g.maps,g.keys⟩
  have more : b.next.isSome = true := more
  show (if b.next.isNone then none else if n == 0 then s.writeUntil else some _).isSome = true
  have : b.next.isNone = false := by cases x : b.next <;> simp_all
  rw [this]
  simp only [Bool.false_eq_true,ite_false]
  split
  · exact g.deadline live some_
  · rfl

private theorem deny_passes {c : Backend.SelectionClaim} (some_ : s.batch.next.isSome = true)
    (ok : s.deny c = .ok t) : Passes s t := by
  simp only [State.deny,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> cases ok
  rename_i b cut
  intro calm budget d e stays h
  have g := h.onto stays
  obtain ⟨_,_,_,_,_,bytes,_⟩ := Batch.cut_exact cut
  have less : b.bytes.size ≤ s.batch.bytes.size := by
    show b.data.size ≤ _
    rw [bytes]
    simp only [DataDevice.without,ByteArray.size_append,ByteArray.size_extract,Batch.data]
    omega
  refine ⟨⟨g.program,g.seat,Nat.le_trans less g.batch,g.arrived,g.reading,g.window,
    g.queued,g.count,g.pixels,fun live more => ?_⟩,g.cap,g.maps,g.keys⟩
  have more : b.next.isSome = true := more
  show (if b.next.isNone then none else s.writeUntil).isSome = true
  have : b.next.isNone = false := by cases x : b.next <;> simp_all
  rw [this]
  exact g.deadline live some_

private theorem turn_passes (endpoint : δ) (place : Place) : Passing s (s.turn endpoint place) := by
  cases place <;> simp only [State.turn]
  all_goals
    repeat' split
  all_goals
    rintro _ _ _ ⟨⟩
    exact ⟨still_passes rfl,rfl,rfl⟩

private theorem answer_passes (endpoint : δ) (payload : Clipboard.Payload lim) :
    Passing s (s.answer endpoint payload) := by
  unfold State.answer
  repeat' split
  · rintro _ _ _ ⟨⟩; exact ⟨still_passes rfl rfl (Nat.sub_le ..),rfl,rfl⟩
  · rintro _ _ _ ⟨⟩; exact ⟨still_passes rfl rfl (Nat.sub_le ..),rfl,rfl⟩
  · intro d t e answer
    generalize made : (Except.ok t : Result (State σ μ ε ρ τ δ lim)) = r at answer
    cases answer
    all_goals
      refine ⟨?_,rfl,rfl⟩
      simp only [State.opened,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at made
      repeat' split at made
    all_goals first | contradiction | (cases made; exact still_passes rfl rfl (Nat.sub_le ..))

private theorem idle_passes (endpoint : δ) (limits : List Instant) : Passing s (s.idle endpoint limits) := by
  unfold State.idle
  split
  · exact ready_passes fun t ok => step_passes ok
  split
  · rename_i answer _
    refine ready_passes fun t ok => ?_
    have actual := Callback.paste (s := s) answer
    rw [ok] at actual; exact call_passes actual
  split
  · rename_i claim _
    refine ready_passes fun t ok => ?_
    have actual := Callback.release (s := s) claim
    rw [ok] at actual; exact call_passes actual
  split
  · exact ready_passes fun t ok => step_passes ok (staged := .inr rfl)
  split
  · refine ready_passes fun t ok => ?_
    have actual := Callback.again (s := s)
    rw [ok] at actual; exact call_passes actual
  split
  · exact ready_passes fun t ok => step_passes ok (staged := .inr rfl)
  split
  · intro d t e answer
    generalize made : (Except.ok t : Result (State σ μ ε ρ τ δ lim)) = r' at answer
    cases answer
    rename_i yields
    obtain ⟨_,rfl⟩ := probe_yields yields
    cases made
    exact ⟨still_passes rfl,rfl,rfl⟩
  split
  · intro d t e answer
    generalize made : (Except.ok t : Result (State σ μ ε ρ τ δ lim)) = r' at answer
    cases answer
    rename_i yields
    obtain ⟨_,_,rfl⟩ := arrive_yields yields
    cases made
    exact ⟨still_passes rfl,rfl,rfl⟩
  split
  · exact ready_passes fun t ok => clock_passes ok
  · exact poll_passes

private theorem plan_full {sample : Instant} {desk : Desk} (h : Full budget s d) (ok : s.plan sample = .ok a)
    (answer : d.Gives a (.ok t) desk) : Full budget t desk := by
  let x := {s with now := max s.now sample}
  have here : Full budget x d := h.still ⟨rfl,rfl⟩ rfl
  simp only [State.plan,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  split at ok
  case h_2 =>
    cases ok; cases answer
    exact ⟨⟨h.program,h.seat,h.batch,h.arrived,h.reading,h.window,h.queued,h.count,h.pixels,fun _ _ => rfl⟩,
      h.cap,h.maps,h.keys⟩
  split at ok; · cases ok
  split at ok
  · rename_i place _ _
    cases ok; cases answer
    exact h.still (by cases place <;> exact ⟨rfl,rfl⟩) rfl
  split at ok
  · rename_i op rest work
    cases ok; cases answer
    have work : s.mutations = op :: rest := work
    have maps := h.maps
    have count := h.count
    have pixels := h.pixels
    unfold State.unfinished at count pixels
    rw [work] at maps count pixels
    refine ⟨⟨h.program,h.seat,h.batch,h.arrived,h.reading,h.window,h.queued,Nat.le_of_succ_le count,
      Nat.le_trans (Nat.le_add_left ..) pixels,h.deadline⟩,h.cap,?_,?_⟩
    · have : (d.mutate op).mapped = Desk.remap d.mapped op := by cases op <;> rfl
      rw [this]; exact maps.2
    · cases op with
      | alloc | write | pipe => simp [Desk.mutate,Desk.remap,h.keys]
      | dispose key => simp only [Desk.mutate,Desk.remap,erase_keys,h.keys]
  rename_i free
  have calm : s.mutations = [] := by
    cases work : s.mutations with
    | nil => rfl
    | cons op rest => exact absurd work (free op rest)
  have prior {y : State σ μ ε ρ τ δ lim} {act : Planned σ μ ε ρ τ δ lim} (g : Passing y act)
      (same : Full budget y d) (none_ : y.mutations = []) (answer : d.Gives act (.ok t) desk) : Full budget t desk := by
    obtain ⟨pass,stays⟩ := g d t desk answer
    exact pass none_ _ d desk stays same
  split at ok; · cases ok; cases answer; exact here.still ⟨rfl,rfl⟩ rfl
  split at ok
  · cases ok
    rename_i place rest _
    exact prior (turn_passes (s := {x with transfers.due := rest}) _ _) (here.still ⟨rfl,rfl⟩ rfl) calm answer
  split at ok
  · cases ok; exact prior (recv_passes (s := x)) here calm answer
  split at ok
  · rename_i seg next
    have some_ : x.batch.next.isSome = true := by rw [show x.batch.next = _ from next]; rfl
    split at ok
    · split at ok <;> cases ok
      · exact prior (y := x) (ready_passes fun t made => deny_passes some_ made) here calm answer
      · exact prior (send_passes (s := x) some_) here calm answer
    · cases ok; exact prior (poll_passes (s := x)) here calm answer
  split at ok
  · split at ok <;> cases ok
    rename_i issued
    generalize made : (Except.ok t : Result (State σ μ ε ρ τ δ lim)) = r' at answer
    cases answer
    rename_i yields
    obtain ⟨_,rfl⟩ := issue_yields issued yields
    cases made
    exact here.still ⟨rfl,rfl⟩ rfl
  split at ok; · cases ok; cases answer
  split at ok
  · split at ok
    · cases ok
      refine prior (y := x) (ready_passes fun t made => ?_) here calm answer
      have actual := Callback.serve (s := x)
      rw [show x.serve = _ from made] at actual; exact call_passes actual
    have take {n : UInt32} {e : δ} : Passing x (.take e n x.take) := by
      intro d t e answer
      generalize made : (Except.ok t : Result (State σ μ ε ρ τ δ lim)) = r' at answer
      cases answer
      rename_i bytes
      have actual := Callback.take (s := x) bytes
      rw [← made] at actual
      exact ⟨call_passes actual,rfl,rfl⟩
    split at ok
    · split at ok; · cases ok
      split at ok <;> cases ok
      · exact prior (poll_passes (s := x)) here calm answer
      · exact prior take here calm answer
    · split at ok <;> cases ok
      · exact prior (poll_passes (s := x)) here calm answer
      · split at answer
        · exact prior take here calm answer
        · cases answer; exact here.still ⟨rfl,rfl⟩ rfl here.arrived here.reading (Nat.le_trans (Nat.sub_le ..) h.queued)
        · exact prior (answer_passes (s := x) _ _) here calm answer
  cases ok
  exact prior (idle_passes (s := x) _ _) here calm answer

private theorem start_full {asks : ε → Bool} {held : Bool} (ok : start p cfg mode asks held = .ok s) : Full cfg.poolBudget s {} := by
  have boot := (start_exact ok).1
  obtain ⟨program,display,window⟩ := Backend.History.start_modest boot
  obtain ⟨bytes,_,_,made⟩ := (start_exact ok).2.1
  have weight := made.weight
  simp only [start,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  repeat' split at ok
  all_goals try contradiction
  rename_i prepared
  cases ok
  refine ⟨⟨program,Backend.History.start_seat boot,?_,Nat.zero_le _,nofun,window,Nat.zero_le _,?_,?_,nofun⟩,rfl,
    prepare_fills prepared ⟨Nat.zero_le _,Nat.zero_le _⟩,rfl⟩
  · exact Nat.le_trans (Nat.le_of_eq (congrArg ByteArray.size (bytes.trans display))) program.session.display
  · refine Nat.le_trans weight.1 ?_
    exact Nat.add_le_add program.session.count (upto_one _)
  · exact Nat.le_trans (Nat.le_of_eq weight.2) program.session.bytes

private theorem History.full (run : History p cfg mode s d) : Full cfg.poolBudget s d := by
  induction run with
  | start ok => exact start_full ok
  | step _ _ ok answer ih => exact plan_full ih ok answer

/-- In every run of the loop, with any answers of the system and the compositor, what the loop keeps stays
within the limits. -/
theorem History.modest (run : History p cfg mode s d) : s.Modest := run.full.toModest

/-- The mappings of the endpoint are those of its pools: at most two, together within the budget, also in
the middle of a turn. -/
theorem History.mapped (run : History p cfg mode s d) :
    d.mapped.map (·.1) = d.pools ∧ d.mapped.length ≤ 2 ∧ (d.mapped.map (·.2)).sum ≤ cfg.poolBudget := by
  have h := run.full
  have small := h.maps.small
  exact ⟨h.keys.symm,small.1,h.cap ▸ small.2⟩

/-- The loop asks for no more bytes than there is room for. -/
theorem State.Modest.recv {sample : Instant} {e : δ} {cap : UInt32}
    {resume : Option (ByteArray × UInt32) → Instant → Result (State σ μ ε ρ τ δ lim)}
    (h : s.Modest) (ok : s.plan sample = .ok (.recv e cap resume)) :
    s.arrived.size + cap.toNat ≤ lim.displayReply := by
  have room := capacity_room h
  have here : cap = s.capacity.toUInt32 := by
    simp only [State.plan,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
    repeat' split at ok
    all_goals first
      | contradiction
      | (cases ok; rfl)
      | (cases ok; done)
      | ((try simp only [State.turn,State.answer,State.idle] at ok)
         repeat' split at ok
         all_goals cases ok)
  have less : s.capacity.toUInt32.toNat ≤ s.capacity := by
    rw [Nat.toUInt32,UInt32.toNat_ofNat']; exact Nat.mod_le ..
  rw [here]
  exact Nat.le_trans (Nat.add_le_add_left less _) room

/-- At its deadline a write that waits ends the run, whatever else there is to do. -/
theorem State.plan_late {deadline sample : Instant} (live : s.linked = true) (has : s.sendBy = some deadline)
    (late : deadline ≤ sample) : ∃ e, s.plan sample = .error e := by
  obtain ⟨endpoint,here⟩ := Option.isSome_iff_exists.mp live
  have has : s.writeUntil = some deadline := has
  have over : ([s.startup,s.writeUntil,s.fdUntil].reduceOption.any (· ≤ max s.now sample)) = true := by
    rw [List.any_eq_true]
    refine ⟨deadline,?_,decide_eq_true (Nat.le_trans late (Nat.le_max_right ..))⟩
    simp [List.reduceOption,has]
  exact ⟨_,by
    simp only [State.plan,here,bind,Except.bind,throw,throwThe,MonadExceptOf.throw]
    rw [ite_eq_left over]⟩

/-- What a send does to the deadline while bytes are left. -/
theorem State.plan_sendBy {sample : Instant} {e : δ} {seg : Segment}
    {resume : UInt32 → Instant → Result (State σ μ ε ρ τ δ lim)}
    (ok : s.plan sample = .ok (.send e seg resume)) {n : UInt32} {clock : Instant}
    (reply : resume n clock = .ok t) (left : t.pending.next.isSome = true) :
    t.sendBy = if n = 0 then s.sendBy else some (max (max s.time sample) clock + 10000000000) := by
  rw [(State.plan_send ok).2.1] at reply
  simp only [State.sent,bind,Except.bind,pure,Except.pure] at reply
  split at reply <;> cases reply
  rename_i b _
  have more : b.next.isNone = false := by
    have : b.next.isSome = true := left
    cases x : b.next <;> simp_all
  show (if b.next.isNone then none else if n == 0 then s.writeUntil else some _) = _
  rw [more]
  by_cases zero : n = 0
  · subst zero; rfl
  · simp only [Bool.false_eq_true,ite_false,beq_eq_false_iff_ne.mpr zero,zero]
    rfl

private theorem Desk.Gives.readers {d e : Desk} {α : Type} {a : Action δ μ ε ρ τ α} {r : α}
    (g : d.Gives a r e) (can : d.Allows a) (h : d.sinks.length ≤ 8) : e.sinks.length ≤ 8 := by
  cases g with
  | mutate _ op => cases op <;> exact h
  | close _ place =>
    cases place with
    | pipe => exact h
    | sink => exact Nat.le_trans (List.length_filter_le ..) h
  | sink _ key =>
    have room := can.2.1
    show (d.sinks ++ d.queue.head?.toList.map _).length ≤ 8
    rw [List.length_append,List.length_map]
    have : d.queue.head?.toList.length ≤ 1 := by cases d.queue.head? <;> simp
    omega
  | send _ segment _ n =>
    split
    · exact h
    · unfold Desk.hand
      repeat' split
      all_goals exact h
  | _ => exact h

/-- How many descriptors are open, by kind and together. -/
theorem History.few (run : History p cfg mode s d) :
    d.queue.length ≤ 28 ∧ d.pools.length ≤ 2 ∧ d.sinks.length ≤ 8 ∧ d.held.length ≤ 40 := by
  have queue : d.queue.length ≤ 28 := by
    rw [run.sound.2.2.2.2.2.2.1]; exact run.modest.queued
  have pools : d.pools.length ≤ 2 := by
    have h := run.mapped
    rw [← h.1,List.length_map]; exact h.2.1
  have sinks : d.sinks.length ≤ 8 := by
    clear queue pools
    induction run with
    | start => exact Nat.zero_le _
    | step run _ ok answer ih => exact answer.readers (run.sound.1 _ _ ok) ih
  refine ⟨queue,pools,sinks,?_⟩
  have pipe : (Desk.ends d.pipe).length ≤ 2 := by
    unfold Desk.ends; split <;> simp
  simp only [Desk.held,List.length_append,List.length_map]
  omega

end LeanGtk.Wayland.Loop
