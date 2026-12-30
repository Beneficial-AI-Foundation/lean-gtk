import LeanGtk.Backend.X11.NativeRequest
import LeanGtk.Backend.X11.Portal
import LeanGtk.Backend.Jobs

/-! # Typed host operations for X11 (Plan.md §3.4, §3.7, §4.10–11)

Each iteration consumes one bounded Multi turn, or continues writing the
same output. Keep the latest task registry in the caller's cleanup scope.
The optional second descriptor belongs to one service or to the input
method. For IBus, save readiness only until a clock has run, then check the
current transport state again. Never perform service work during a settings
grab. The first-byte permit function must run under the descriptor lock.

**Claims of the clipboard.** A batch may end with the request that makes a window the owner of the
clipboard (`Output.claim`). Its first byte needs a permit for a fresh sample of the clock
(`Ops.claimReport`); a write before the frame stops at the frame, and a write that sends nothing
asks again. After the first byte the same frame is finished without another check. The sequence
number of the request is already used, so a denied claim is replaced by NoOperation of the same
length (`Output.withdraw`), and the backend then ends the transaction. A batch without a claim is
written as before.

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
  /-- Read the file of a checked plan and select the name and the password for the setup. -/
  credentials : X11.Native.AuthorityRead → m (ByteArray × ByteArray)
  startupFonts : Option FontDirectory → m (LayoutFonts .default)
  /-- Connect to the display of a checked plan, and close the connection at the end. -/
  display : X11.Native.DisplayConnect → (φ → m Stats) → m Stats
  clock : m Instant
  entropy : m ByteArray
  read : φ → Nat → m (Option ByteArray)
  write : φ → ByteArray → Nat → m Nat
  /-- Count-only serviceIO compatibility operation. -/
  checkedWrite : φ → ByteArray → Nat → (Instant → Bool) → m Nat
  /-- Actual service turns require a report. An abstract host without
  this operation cannot acknowledge service writes. -/
  checkedReport : φ → (data : ByteArray) → (offset : Nat) → (permit : Instant → Bool) →
    m (WriteReport data offset permit) := fun _ _ _ _ =>
      checked (.error (.unsupported "missing checked service writer"))
  /-- Write a claim of the clipboard. An abstract host without this operation cannot send one. -/
  claimReport : φ → (data : ByteArray) → (offset : Nat) → (permit : Instant → Bool) →
    m (ClaimReport data offset permit) := fun _ _ _ _ =>
      checked (.error (.unsupported "missing checked clipboard writer"))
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
  /-- What the environment says about the authority file. It is asked only when the settings name
  none. Without this operation nothing is found. -/
  authorityEnvironment : Option (m X11.Native.Environment) := none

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

/-- Two loop states with the same optional service and the same messages for the program. The second one has no more
bytes of the display server, and little beside them if the first one has little. -/
structure Kept (s next : Loop.State β σ μ ε ρ) : Prop where
  service : next.service = s.service
  notices : next.notices = s.notices
  waiting : next.waiting ≤ s.waiting
  slight : s.Slight → next.Slight

/-- One such step after another. -/
theorem Kept.trans {a b c : Loop.State β σ μ ε ρ} (first : Kept a b) (rest : Kept b c) : Kept a c :=
  ⟨rest.service.trans first.service,rest.notices.trans first.notices,Nat.le_trans rest.waiting first.waiting,
    rest.slight ∘ first.slight⟩

/-- Two states with the same service, messages and inputs. -/
theorem Kept.same {s next : Loop.State β σ μ ε ρ} (service : next.service = s.service)
    (notices : next.notices = s.notices) (buf : next.buf = s.buf) (staged : next.staged = s.staged)
    (replies : next.replies = s.replies) : Kept s next :=
  ⟨service,notices,by unfold Loop.State.waiting; rw [buf,staged,replies]; exact Nat.le_refl _,
    by unfold Loop.State.Slight Loop.State.typed; rw [staged,replies]; exact id⟩

/-- Nothing changed. -/
theorem Kept.refl (s : Loop.State β σ μ ε ρ) : Kept s s := .same rfl rfl rfl rfl rfl

/-- Other fields were set before. -/
theorem Kept.after {s mid next : Loop.State β σ μ ε ρ} (h : Kept mid next) (service : mid.service = s.service)
    (notices : mid.notices = s.notices) (buf : mid.buf = s.buf) (staged : mid.staged = s.staged)
    (replies : mid.replies = s.replies) : Kept s next := (Kept.same service notices buf staged replies).trans h

/-- Other fields were set afterwards. -/
theorem Kept.set {s mid next : Loop.State β σ μ ε ρ} (h : Kept s mid) (service : next.service = mid.service)
    (notices : next.notices = mid.notices) (buf : next.buf = mid.buf) (staged : next.staged = mid.staged)
    (replies : next.replies = mid.replies) : Kept s next := h.trans (.same service notices buf staged replies)

/-- One small read of the input method is ready for the next turn. -/
theorem Kept.input {s next : Loop.State β σ μ ε ρ} {i : X11.InputMethod.Input} (service : next.service = s.service)
    (notices : next.notices = s.notices) (buf : next.buf = s.buf) (staged : next.staged = some (.inputMethod i))
    (replies : next.replies = s.replies) (small : (X11.Multi.Input.inputMethod (μ := μ) (ρ := ρ) i).typed ≤ 65536) :
    Kept s next := by
  refine ⟨service,notices,?_,fun few => ⟨?_,by rw [replies]; exact few.2⟩⟩
  · unfold Loop.State.waiting
    rw [buf,staged,replies]
    simp only [Option.map_some,Option.getD_some,X11.Multi.Input.arrived]
    omega
  · unfold Loop.State.typed
    rw [staged]
    exact small

/-- One reply of a task or of an effect is ready, in the place of all others. -/
theorem Kept.reply {s next : Loop.State β σ μ ε ρ} {i : X11.Multi.Input μ ρ} (service : next.service = s.service)
    (notices : next.notices = s.notices) (buf : next.buf = s.buf) (staged : next.staged = s.staged)
    (replies : next.replies = [i]) (none : i.arrived = 0) (plain : i.typed = 0) : Kept s next := by
  refine ⟨service,notices,?_,fun few => ⟨?_,by rw [replies]; exact Nat.le_refl _,fun j mem => ?_⟩⟩
  · unfold Loop.State.waiting
    rw [buf,staged,replies]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,none]
    omega
  · have h := few.1
    unfold Loop.State.typed at h ⊢
    rw [staged]
    exact h
  · rw [replies] at mem
    exact List.mem_singleton.mp mem ▸ plain

/-- Closing a peer keeps all of this. -/
theorem peerClosed_kept (s : Loop.State β σ μ ε ρ) (result : Result Unit) : Kept s (peerClosed s result) := by
  cases result <;> exact .same rfl rfl rfl rfl rfl

/-- The same after a read of the display server, which `x` has room for together with what waited. -/
structure Fed (x : X11.Multi.State σ μ ε ρ .default) (s next : Loop.State β σ μ ε ρ) : Prop where
  service : next.service = s.service
  notices : next.notices = s.notices
  waiting : next.waiting ≤ s.waiting ∨ next.waiting + x.buffered ≤ Limits.default.displayReply
  slight : s.Slight → next.Slight

/-- A state that kept everything was fed nothing. -/
theorem Kept.fed {s next : Loop.State β σ μ ε ρ} (x : X11.Multi.State σ μ ε ρ .default) (h : Kept s next) :
    Fed x s next := ⟨h.service,h.notices,.inl h.waiting,h.slight⟩

/-- A step that keeps everything, and then one that reads. -/
theorem Kept.feeds {x : X11.Multi.State σ μ ε ρ .default} {a b c : Loop.State β σ μ ε ρ} (first : Kept a b)
    (rest : Fed x b c) : Fed x a c :=
  ⟨rest.service.trans first.service,rest.notices.trans first.notices,
    rest.waiting.imp_left (Nat.le_trans · first.waiting),rest.slight ∘ first.slight⟩

/-- A step that reads, and then one that keeps everything. -/
theorem Fed.keeps {x : X11.Multi.State σ μ ε ρ .default} {a b c : Loop.State β σ μ ε ρ} (first : Fed x a b)
    (rest : Kept b c) : Fed x a c :=
  ⟨rest.service.trans first.service,rest.notices.trans first.notices,
    first.waiting.imp (Nat.le_trans rest.waiting) (Nat.le_trans (Nat.add_le_add_right rest.waiting _)),
    rest.slight ∘ first.slight⟩

/-- Other fields were set after a read. -/
theorem Fed.set {x : X11.Multi.State σ μ ε ρ .default} {s mid next : Loop.State β σ μ ε ρ} (h : Fed x s mid)
    (service : next.service = mid.service) (notices : next.notices = mid.notices) (buf : next.buf = mid.buf)
    (staged : next.staged = mid.staged) (replies : next.replies = mid.replies) : Fed x s next :=
  h.keeps (.same service notices buf staged replies)

/-- An actual returned loop state with an unchanged optional service and unchanged messages.
The evidence is erased. No field of the returned state is replaced. -/
abbrev Stable (s : Loop.State β σ μ ε ρ) :=
  {next : Loop.State β σ μ ε ρ // Kept s next}

private def closePeer (ops : Ops m φ μ ε ρ τ) (bus : φ) (s : State β σ μ ε ρ) :
    m {next : State β σ μ ε ρ // ∃ result, next = peerClosed s result} := do
  let result ← ops.attempt (ops.close bus)
  return ⟨peerClosed s result,result,rfl⟩

/-- The host can supply only the response for the selected operation.
No callback can substitute a new application update or pump input. -/
def ServiceReply : Result (Loop.Work σ μ ε) → Type
  | .ok (.step (.application _)) => ByteArray
  | .ok (.write ..) => Nat
  | .ok (.read _) => Option ByteArray
  | _ => Unit

/-- Count-only compatibility API. The service loop uses serviceCall below. A checked write carries the permit
for this display state and output, evaluated at the transport sample. -/
def serviceIO (ops : Ops m φ μ ε ρ τ) (bus : φ) (s : Loop.State β σ μ ε ρ)
    (x : X11.Multi.State σ μ ε ρ .default) (out : X11.Multi.Output μ ε) :
    (work : Result (Loop.Work σ μ ε)) → m (ServiceReply work)
  | .ok (.step (.application u)) => if u.needsToken then ops.entropy else pure .empty
  | .ok (.write bytes offset) => ops.checkedWrite bus bytes offset (s.permit x out)
  | .ok (.read n) => ops.read bus n
  | .ok (.step .pump) | .ok (.step .eof) | .ok (.step (.read _)) | .ok (.step (.written _))
  | .ok .idle | .error _ => pure ()

/-- Actual service responses retain the checked write sample and count.
The other operations have their original typed responses. -/
def ReportedReply (permit : Instant → Bool) : Result (Loop.Work σ μ ε) → Type
  | .ok (.write bytes off) => WriteReport bytes off permit
  | work => ServiceReply work

/-- Only a certified write may introduce a count. The remaining calls
reuse the compatibility interpreter without changing their payload. -/
def serviceCall (ops : Ops m φ μ ε ρ τ) (bus : φ) (s : Loop.State β σ μ ε ρ)
    (x : X11.Multi.State σ μ ε ρ .default) (out : X11.Multi.Output μ ε) :
    (work : Result (Loop.Work σ μ ε)) → m (ReportedReply (s.permit x out) work)
  | .ok (.write bytes offset) => ops.checkedReport bus bytes offset (s.permit x out)
  | .ok (.read n) => serviceIO ops bus s x out (.ok (.read n))
  | .ok (.step i) => serviceIO ops bus s x out (.ok (.step i))
  | .ok .idle => serviceIO ops bus s x out (.ok .idle)
  | .error e => serviceIO ops bus s x out (.error e)

/-- Forget transport evidence only at the original pure decision. -/
def plain (permit : Instant → Bool) : (work : Result (Loop.Work σ μ ε)) →
    Result (ReportedReply permit work) → Result (ServiceReply work)
  | .ok (.write ..), .ok report => .ok report.count
  | .ok (.write ..), .error e => .error e
  | .ok (.read _), reply => reply
  | .ok (.step _), reply => reply
  | .ok .idle, reply => reply
  | .error _, reply => reply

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

/-- Evidence of the actual typed response and close path. -/
def Serviced (s : Loop.State β σ μ ε ρ) (r : Ready)
    (x : X11.Multi.State σ μ ε ρ .default) (out : X11.Multi.Output μ ε)
    (next : Loop.State β σ μ ε ρ) : Prop :=
  ∃ t reply closed,
    let sent := serviceResult s t (s.work x out r t) (plain (s.permit x out) (s.work x out r t) reply)
    next = if sent.service.isNone then peerClosed sent closed else sent

/-- A turn of the service leaves the inputs of the loop alone. -/
theorem Serviced.inputs {s next : Loop.State β σ μ ε ρ} {r : Ready} {x : X11.Multi.State σ μ ε ρ .default}
    {out : X11.Multi.Output μ ε} (served : Serviced s r x out next) :
    next.buf = s.buf ∧ next.staged = s.staged ∧ next.replies = s.replies := by
  obtain ⟨time,reply,closed,eq⟩ := served
  have core (work : Result (Loop.Work σ μ ε)) reply : (serviceResult s time work reply).buf = s.buf ∧
      (serviceResult s time work reply).staged = s.staged ∧
      (serviceResult s time work reply).replies = s.replies := by
    unfold serviceResult
    split
    · exact s.failed_waiting _
    · exact ⟨rfl,rfl,rfl⟩
    · exact s.serviceStep_waiting _ _
  rw [eq]
  split
  · cases closed <;> exact core _ _
  · exact core _ _

/-- So as many bytes wait as before. -/
theorem Serviced.waiting {s next : Loop.State β σ μ ε ρ} {r : Ready} {x : X11.Multi.State σ μ ε ρ .default}
    {out : X11.Multi.Output μ ε} (served : Serviced s r x out next) : next.waiting = s.waiting := by
  obtain ⟨buf,staged,replies⟩ := served.inputs
  unfold Loop.State.waiting
  rw [buf,staged,replies]

private def serviceTurn (ops : Ops m φ μ ε ρ τ) (s : State β σ μ ε ρ) (bus : φ) (r : Ready)
    (x : Display σ μ ε ρ) (out : Output μ ε) : m {next // Serviced s r x out next} := do
  let t ← ops.clock
  let work := s.work x out r t
  let reply ← ops.attempt (serviceCall ops bus s x out work)
  let next := serviceResult s t work (plain (s.permit x out) work reply)
  if gone : next.service.isNone then
    let closed ← closePeer ops bus next
    return ⟨closed.val,t,reply,by
      obtain ⟨result,eq⟩ := closed.property
      exact ⟨result,eq.trans (ite_eq_left gone).symm⟩⟩
  return ⟨next,t,reply,.ok (),by dsimp only; split <;> rfl⟩

private def incoming (r : Ready) := r.readable || r.hangup || r.error

private def inputTurn (ops : Ops m φ μ ε ρ τ) (s : State β σ μ ε ρ) (bus : φ)
    (x : Display σ μ ε ρ) (ready : Result Ready) : m (Stable s) := do
  let s := {s with inputReady := none,preferInput := false}
  let result ← ops.attempt (α := Stable s) do
    let r ← ops.checked ready
    let read := x.inputReadLimit > 0 && incoming r
    if let some (bytes,offset) := x.inputWrite? then
      if r.writable && (s.preferInputWrite || !read) then
        let n ← ops.write bus bytes offset
        return ⟨{s with staged := some (.inputMethod (.written n)),preferInputWrite := false},.input rfl rfl rfl rfl rfl (Nat.zero_le _)⟩
    if read then
      let some bytes ← ops.read bus x.inputReadLimit | return ⟨s,.refl s⟩
      if fits : bytes.size ≤ x.inputReadLimit then
        let next := {s with preferInputWrite := true}
        if bytes.isEmpty then
          return ⟨{next with staged := some (.inputMethod .eof)},.input rfl rfl rfl rfl rfl (Nat.zero_le _)⟩
        return ⟨{next with staged := some (.inputMethod (.read bytes))},
          .input rfl rfl rfl rfl rfl (Nat.le_trans fits x.inputReadLimit_le)⟩
      else ops.checked (.error (.protocol "IBus" "read passed its limit"))
    if incoming r && x.inputReadLimit == 0 then
      return ⟨{s with staged := some (.inputMethod (.failed (.protocol "IBus" "input budget")))},.input rfl rfl rfl rfl rfl (Nat.zero_le _)⟩
    return ⟨s,.refl s⟩
  match result with
  | .ok next => return ⟨next.val,next.property.after rfl rfl rfl rfl rfl⟩
  | .error e => return ⟨{s with staged := some (.inputMethod (.failed e))},.input rfl rfl rfl rfl rfl (Nat.zero_le _)⟩

/- Read at most what the plan allows. A host that returns more ends the run, so nothing is kept beyond the room of
the decoder and nothing of the stream is dropped. -/
private def readDisplay (ops : Ops m φ μ ε ρ τ) (s : State β σ μ ε ρ) (x : Display σ μ ε ρ) (socket : φ)
    (p : Loop.Plan) (r : Ready) {P : State β σ μ ε ρ → Prop}
    (room : p.readLimit = 0 ∨ p.readLimit + x.buffered + s.waiting ≤ Limits.default.displayReply)
    (keep : ∀ next, Fed x s next → P next) : m {next // P next} := do
  if incoming r then
    if p.writing && p.readLimit == 0 && !r.writable then
      return ← ops.checked (.error (.protocol "X11" "display input budget"))
    if p.readLimit > 0 then
      if let some b ← ops.read socket p.readLimit then
        if p.writing && b.isEmpty then
          return ← ops.checked (.error (.protocol "X11" "display closed during upload"))
        if fits : b.size ≤ p.readLimit then
          return ⟨{s with lost := b.isEmpty,buf := s.buf ++ b},keep _ ⟨rfl,rfl,by
            simp only [Loop.State.waiting,ByteArray.size_append] at room ⊢
            omega,id⟩⟩
        else return ← ops.checked (.error (.protocol "X11" "display read passed its limit"))
  return ⟨s,keep _ ((Kept.refl s).fed x)⟩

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

/-- One exchange either preserves the service or runs one typed service
turn. The intermediate state includes any newly heard wake-up. A display
read can change the buffer after service processing. -/
inductive Exchanged (s : Loop.State β σ μ ε ρ) (x : X11.Multi.State σ μ ε ρ .default)
    (out : X11.Multi.Output μ ε) (next : Loop.State β σ μ ε ρ) : Prop where
  | stable (kept : Fed x s next)
  | call (before : Loop.State β σ μ ε ρ) (ready : Ready) (after : Loop.State β σ μ ε ρ)
      (same : Kept s before) (step : Serviced before ready x out after) (kept : Fed x after next)

private def exchange (ops : Ops m φ μ ε ρ τ) (initial : State β σ μ ε ρ) (socket : φ)
    (peer : Option φ) (x : Display σ μ ε ρ) (out : Output μ ε) (jobs : Bool) :
    m {next // Exchanged initial x out next} := do
  let s := initial
  -- A clock can start new display work. Re-poll after any such
  -- interruption so stale readiness cannot hold up a display fence.
  let input := s.inputOpen && !x.inputRetired && !x.critical && !out.more &&
    s.off == out.display.size && s.staged.isNone && (x.inputReadLimit > 0 || x.inputWrite?.isSome)
  let s := if input then s else {s with inputReady := none}
  have same : Kept initial s := by unfold s; split <;> exact .same rfl rfl rfl rfl rfl
  let now ← ops.clock
  let p := s.plan x out jobs now
  have room := s.plan_room x out jobs now
  if let some bus := peer then
    if p.bus then
      let ((display,service),woken) ← if p.retryWrite then do
          let (display,woken) ← wait ops socket p.writing p.waitNs
          pure ((display,Ready.decode 2),woken)
        else waitPair ops socket bus p.writing p.busWriting p.waitNs
      let next ← serviceTurn ops (s.hear woken) bus service x out
      return ← readDisplay ops next.val x socket p display (by rw [next.property.waiting]; exact room)
        fun _ kept => .call (s.hear woken) service next.val (same.set rfl rfl rfl rfl rfl) next.property kept
    if input then
      if let some ready := s.inputReady then
        let next ← inputTurn ops s bus x ready
        return ⟨next.val,.stable ((same.trans next.property).fed x)⟩
      -- During key backpressure the X socket may remain readable indefinitely.
      -- Only wait for the IME or the deadline that releases the held key.
      let polled ← ops.attempt <| if x.inputWaiting then do
          let (ready,woken) ← wait ops bus x.inputWrite?.isSome p.waitNs
          pure ((Ready.decode 0,ready),woken)
        else waitPair ops socket bus false x.inputWrite?.isSome p.waitNs
      let .ok ((display,ready),woken) := polled
        | return ⟨{s with inputReady := some (polled.map (·.1.2))},.stable ((same.fed x).set rfl rfl rfl rfl rfl)⟩
      let s := s.hear woken
      have same : Kept initial s := same.set rfl rfl rfl rfl rfl
      let next : {next // Fed x s next} ← readDisplay ops s x socket p display room fun _ eq => eq
      let localWork := !next.val.buf.isEmpty || !s.replies.isEmpty
      if (incoming ready || ready.writable) && (x.inputWaiting || !localWork || s.preferInput) then
        return ⟨{next.val with inputReady := some (.ok ready)},.stable (.set (same.feeds next.property) rfl rfl rfl rfl rfl)⟩
      return ⟨{next.val with preferInput := true},.stable (.set (same.feeds next.property) rfl rfl rfl rfl rfl)⟩
  if p.readLimit == 0 && !p.writing && p.waitNs == some 0 then return ⟨s,.stable (same.fed x)⟩
  let (ready,woken) ← wait ops socket p.writing p.waitNs
  readDisplay ops (s.hear woken) x socket p ready room fun _ kept =>
    .stable (Kept.feeds (same.set (next := s.hear woken) rfl rfl rfl rfl rfl) kept)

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

/-- The input for the reply of a task or of an effect. -/
def answer : Jobs.Reply Owner μ ρ → X11.Multi.Input μ ρ
  | .effect o i response => response.elim (.acknowledge o i) (.effectDone o i)
  | .task o i msg => .taskDone o i msg

/-- It has no bytes of a socket. -/
theorem answer_plain (reply : Jobs.Reply Owner μ ρ) : (answer reply).arrived = 0 ∧ (answer reply).typed = 0 := by
  cases reply with
  | effect o i response => cases response <;> exact ⟨rfl,rfl⟩
  | task => exact ⟨rfl,rfl⟩

private def replies (ops : Ops m φ μ ε ρ τ) (s : State β σ μ ε ρ) (x : Display σ μ ε ρ)
    (out : Output μ ε) : m (Stable s) := do
  if !s.checkJobs x out || !s.replies.isEmpty then return ⟨s,.refl s⟩
  let jobs ← ops.get
  let ask := s.rung || (ops.bell.isNone && ops.jobs.arrived.isSome)
  let (jobs,loop) ← if ask then do
      let (jobs,more) ← Jobs.perform ops.jobs (jobs.arrive Prod.mk)
      pure (jobs,(⟨s.asked more,.same rfl rfl rfl rfl rfl⟩ : Stable s))
    else pure (jobs,(⟨s,.refl s⟩ : Stable s))
  let jobs ← if jobs.pending then pure jobs else Jobs.perform ops.jobs (jobs.probe id)
  ops.save jobs
  let some (reply,rest) := jobs.pop | return loop
  ops.save rest
  return ⟨{loop.val with replies := [answer reply]},loop.property.trans (.reply rfl rfl rfl rfl rfl
    (answer_plain reply).1 (answer_plain reply).2)⟩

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

/-- The frame of a claim, which is the end of its batch. -/
def Batch.packet (b : Batch β σ μ ε ρ) (f : X11.Multi.ClaimFrame) : ByteArray :=
  b.out.display.extract f.offset b.out.display.size

/-- The same transfer with NoOperation in the place of a denied claim. -/
def Batch.withdraw (b : Batch β σ μ ε ρ) (f : X11.Multi.ClaimFrame) : Batch β σ μ ε ρ :=
  {b with out := b.out.withdraw f}

/-- How the count of one display write came about. Within a claim it comes only from a report,
which at the first byte holds an approved sample. -/
inductive Batch.Wrote (b : Batch β σ μ ε ρ) : Nat → Prop where
  /-- Everything was sent before. -/
  | done (all : b.out.display.size ≤ b.loop.off) : Batch.Wrote b 0
  /-- The batch has no claim. -/
  | plain {n} (none : b.out.claim = none) : Batch.Wrote b n
  /-- The write ended before the claim, or at it. -/
  | before {n f} (mark : b.out.claim = some f) (outside : b.loop.off < f.offset)
      (stop : b.loop.off + n ≤ f.offset) : Batch.Wrote b n
  /-- The write began at the claim or within it. -/
  | claim {f} (mark : b.out.claim = some f) (within : f.offset ≤ b.loop.off)
      (report : WriteReport (b.packet f) (b.loop.off-f.offset) (b.display.permitClaim f)) :
      Batch.Wrote b report.count

/-- One attempt to send. A refused claim sent nothing. -/
private inductive Sent (b : Batch β σ μ ε ρ) where
  | count (n : Nat) (wrote : b.Wrote n)
  | refused (f : X11.Multi.ClaimFrame) (sample : Instant) (mark : b.out.claim = some f)
      (inside : b.loop.off < b.out.display.size) (start : b.loop.off = f.offset)
      (denied : b.display.permitClaim f sample = false)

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

/-- Check one write, including the zero-byte case. The write cursor and its
deadline belong to the display transfer, independently of service activity. -/
def Batch.write (b : Batch β σ μ ε ρ) (n : Nat) (stop : Option Duration)
    (time : Instant) : Result (Transfer β σ μ ε ρ) := do
  let s ← b.loop.sent b.out n stop time b.display.critical
  if s.off < b.out.display.size then
    return .retry s fun ready => {b with loop := {ready with off := s.off,stallAt := s.stallAt}}
  return .complete s b.out.outputs.toList (match b.out.exit with
    | some code => .inl code
    | none => .inr b.advance)

/-- Each returning host turn either resumes a short transfer or advances
a completed batch. In both cases the returned exchange state is used
directly. Cleanup and reply staging preserve the collected service. -/
inductive Batch.Returned (stop : Option Duration) (b : Batch β σ μ ε ρ) :
    Batch β σ μ ε ρ → Prop where
  | short {n time sent keep ready : _} (wrote : b.Wrote n)
      (write : b.write n stop time = .ok (.retry sent keep))
      (exchange : Exchanged sent b.display b.out ready) : Batch.Returned stop b (keep ready)
  | step {n time sent reports advance prepared ready clock next : _} (wrote : b.Wrote n)
      (write : b.write n stop time = .ok (.complete sent reports (.inr advance)))
      (stable : Kept sent prepared)
      (exchange : Exchanged prepared b.display b.out ready)
      (go : advance ready clock = .ok next) : Batch.Returned stop b next
  /-- The permit was denied at the first byte of a claim. Nothing was sent, and the transfer goes
  on with a harmless request in the same place. -/
  | withdraw {f sample} (mark : b.out.claim = some f) (inside : b.loop.off < b.out.display.size)
      (start : b.loop.off = f.offset) (denied : b.display.permitClaim f sample = false) :
      Batch.Returned stop b (b.withdraw f)

/-- The driver carries this prefix as erased evidence, including in
the callback passed to the abstract drive operation. -/
inductive Batch.Reached (stop : Option Duration) (initial : Batch β σ μ ε ρ) :
    Batch β σ μ ε ρ → Prop where
  | start : Batch.Reached stop initial initial
  | more {b next} (prior : Batch.Reached stop initial b) (edge : Batch.Returned stop b next) :
      Batch.Reached stop initial next

private structure Turn (m : Type → Type) (φ : Type) (initial : Batch β σ μ ε ρ)
    (stop : Option Duration) where
  batch : Batch β σ μ ε ρ
  memory : List (UInt32 × Memory m φ)
  history : Batch.Reached stop initial batch

private def Turn.first (initial : Batch β σ μ ε ρ) {stop : Option Duration} :
    Turn m φ initial stop := ⟨initial,[],.start⟩

/-- Retain the equality through the abstract checked operation. An
error is forwarded unchanged. -/
private def certified {α : Type} : (result : Result α) → Result {v // result = .ok v}
  | .error e => .error e
  | .ok v => .ok ⟨v,rfl⟩

/-- Give these bytes to the writer without a check, from `start` on. The descriptor of a new segment goes
with the first byte. A handover that fails on this side is sent as an ordinary packet. The server then
refuses it, and the backend goes on without shared memory. -/
def offered (ops : Ops m φ μ ε ρ τ) (socket : φ) (memory : List (UInt32 × Memory m φ))
    (bytes : ByteArray) (start : Nat) (block : Option X11.Shm.Block) :
    m (Nat × List (UInt32 × Memory m φ)) := do
  let some block := block | return (← ops.write socket bytes start,memory)
  let some reserve := ops.reserve | return (← ops.write socket bytes start,memory)
  let made ← match memory.lookup block.segment with
    | some x => pure (.ok x)
    | none => ops.attempt (reserve block.size)
  let .ok x := made | return (← ops.write socket bytes start,memory)
  match ← ops.attempt (x.attach socket bytes) with
  | .ok n => return (n,(block.segment,x) :: memory.filter (·.1 != block.segment))
  | .error _ => return (← ops.write socket bytes start,memory)

/-- The display write of the loop without a check. The writer gets only what `Output.offer` names. -/
def displayCall (ops : Ops m φ μ ε ρ τ) (socket : φ) (memory : List (UInt32 × Memory m φ))
    (out : Output μ ε) (off : Nat) : m (Nat × List (UInt32 × Memory m φ)) :=
  let (bytes,start) := out.offer off
  offered ops socket memory bytes start (out.piece off).2

/- Send the next piece, with a check at the first byte of a claim. A write before the claim that
reports more than it was given ends the run. -/
private def transmit (ops : Ops m φ μ ε ρ τ) (socket : φ) (memory : List (UInt32 × Memory m φ))
    (b : Batch β σ μ ε ρ) : m (Sent b × List (UInt32 × Memory m φ)) := do
  if inside : b.loop.off < b.out.display.size then
    match mark : b.out.claim with
    | none =>
      let (n,memory) ← displayCall ops socket memory b.out b.loop.off
      return (.count n (.plain mark),memory)
    | some f =>
      if outside : b.loop.off < f.offset then
        let (n,memory) ← displayCall ops socket memory b.out b.loop.off
        if stop : b.loop.off + n ≤ f.offset then
          return (.count n (.before mark outside stop),memory)
        else ops.checked (.error (.protocol "X11" "display write passed its end"))
      else
        have within := Nat.le_of_not_lt outside
        match ← ops.claimReport socket (b.packet f) (b.loop.off-f.offset) (b.display.permitClaim f) with
        | .sent report => return (.count report.count (.claim mark within report),memory)
        | .refused sample start denied =>
          return (.refused f sample mark inside (Nat.le_antisymm (Nat.sub_eq_zero_iff_le.mp start) within)
            denied,memory)
  else return (.count 0 (.done (Nat.le_of_not_lt inside)),memory)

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
    (stop : Option Duration) {initial : Batch β σ μ ε ρ} (current : Turn m φ initial stop) :
    m (Sum Stats (Turn m φ initial stop)) := do
  let ⟨batch,memory,history⟩ := current
  let x := batch.display
  let out := batch.out
  let (result,memory) ← transmit ops socket memory batch
  match result with
  | .refused f _ mark inside start denied =>
    return .inr ⟨batch.withdraw f,memory,.more history (.withdraw mark inside start denied)⟩
  | .count n wrote =>
  let time ← ops.clock
  let transfer ← ops.checked (certified (batch.write n stop time))
  match transfer with
  | ⟨.retry sent keep,write⟩ =>
    let ready ← exchange ops sent socket peer x out false
    return .inr ⟨keep ready.val,memory,.more history (.short wrote write ready.property)⟩
  | ⟨.complete sent reports finish,write⟩ =>
    let mut prepared : Stable sent := ⟨sent,.refl sent⟩
    let memory := if out.released.isEmpty then memory
      else memory.filter fun x => !out.released.contains x.1
    if !out.fills.isEmpty then
      prepared := ⟨{prepared.val with filled := some (← copies ops memory out.fills.toList)},prepared.property.trans (.same rfl rfl rfl rfl rfl)⟩
    if prepared.val.inputOpen && x.inputRetired && !x.critical then
      prepared := ⟨{prepared.val with inputReady := none,inputOpen := false},prepared.property.trans (.same rfl rfl rfl rfl rfl)⟩
      if let some e := x.inputError then prepared := ⟨diagnostic prepared.val e,prepared.property.trans (.same rfl rfl rfl rfl rfl)⟩
      if let some bus := peer then
        let closed ← closePeer ops bus prepared.val
        prepared := ⟨closed.val,by
          obtain ⟨result,eq⟩ := closed.property
          rw [eq]
          exact prepared.property.trans (peerClosed_kept _ _)⟩
    commands ops reports
    let s := prepared.val
    let s := {s with stats := s.stats.refuse (unserved s.serves reports ++ out.refused)}
    let gone := reports.flatMap (·.removed)
    if !gone.isEmpty then ops.save ((← ops.get).forget gone.contains)
    match finish,write with
    | .inl code,_ =>
      if let some bus := peer then farewell ops bus s.parting 4 0
      let jobs ← ops.get
      return .inl {s.stats with
        code,refused := s.stats.refused + jobs.refused,refusal := s.stats.refusal <|> jobs.refusal}
    | .inr advance,completed =>
      let staged ← replies ops s x out
      let ready ← exchange ops staged.val socket peer x out (← ops.get).running
      let clock ← ops.clock
      let next ← ops.checked (certified (advance ready.val clock))
      return .inr ⟨next.val,memory,.more history
        (.step wrote completed (prepared.property.trans (staged.property.after rfl rfl rfl rfl rfl)) ready.property next.property)⟩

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
    ops.drive (Turn.first (β := Unit) ⟨{},x,out⟩) (turn ops socket none stop)
  | .desktop b => ops.peer b.config.address fun result => do
    let (peer,uid) ← ops.checked result
    let t ← ops.clock
    let service ← ops.checked (Loop.start b.config uid t b.hooks)
    let (x,out) ← ops.checked (ordinary t)
    ops.drive (Turn.first ⟨{service := some service,unserved := b.hooks.unserved},x,out⟩) (turn ops socket (some peer) stop)
  | .ibus address timeout => ops.peer address fun result => do
    let t ← ops.clock
    match result with
    | .error e =>
      let (x,out) ← ops.checked (ordinary t)
      ops.drive (Turn.first (β := Unit) ⟨{stats.busError := some e},x,out⟩) (turn ops socket none stop)
    | .ok (peer,uid) =>
      let (x,out) ← ops.checked
        (shared <$> X11.Multi.startWithInputMethod p cfg address uid name token mode t timeout)
      ops.drive (Turn.first (β := Unit) ⟨{inputOpen := true},x,out⟩) (turn ops socket (some peer) stop)

/-- Carry out a decision about the display and its authority file. A refusal is the whole action.
Otherwise the two operations get exactly what the plan of the request holds. -/
def acquire (ops : Ops m φ μ ε ρ τ) (cfg : Config) {grant : X11.Native.Grant}
    (decision : Except X11.Native.Refusal (X11.Native.Request grant))
    (launch : φ → X11.Backend.Config μ .default → ByteArray → ByteArray → m Stats) : m Stats := do
  match decision with
  | .error e => ops.checked (.error e.error)
  | .ok request =>
  let plan := request.plan
  let (name,token) ← match plan.authority with
    | none => pure (.empty,.empty)
    | some read => ops.credentials read
  let startup := {screen := plan.screen,size := cfg.size,scale := cfg.scale,xsettings := true,xkb := true,title := ""
                  wm := {instanceName := "lean-gtk",className := cfg.windowClass}
                  icons := cfg.icons : X11.Startup.Config}
  let backend := {startup,fonts := ← ops.startupFonts cfg.fontDirectory,background := cfg.background,
                  host.interval := cfg.interval,applicationName := cfg.applicationName : X11.Backend.Config μ .default}
  ops.display plan.connect fun socket => launch socket backend name token

/-- Find the names of the display and of the authority file, decide about both and open them. The
settings come before the environment, which is not read for what they name. -/
def withDisplay (ops : Ops m φ μ ε ρ τ) (cfg : Config) (grant : X11.Native.Grant)
    (launch : φ → X11.Backend.Config μ .default → ByteArray → ByteArray → m Stats) : m Stats := do
  let address ← match cfg.display with
    | some d => pure d
    | none => ops.defaultDisplay
  let env ← match cfg.authority,ops.authorityEnvironment with
    | none,some find => find
    | _,_ => pure {}
  acquire ops cfg (X11.Native.request grant address cfg.authority env) launch

/-- Resolve the display and load only the selected startup grants. An ordinary launch may open any
local display and any authority file. -/
def connect (ops : Ops m φ μ ε ρ τ) (p : Program σ μ ε ρ) (cfg : Config)
    (mode : Runtime.Mode μ) (bus : Channel σ μ ε) : m Stats :=
  withDisplay ops cfg .ordinary fun socket backend name token =>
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
budget. The concrete driver checks the OS before supplying its operations.
Every clipboard transfer has its own grant, unless `access` is `.classOnly`. `native` limits the
display and the authority file, and a launch outside it ends before either is opened. -/
def connectRestricted (ops : Ops m φ μ Empty ρ τ) (profile : Windows.Restricted.Profile)
    (p : Program σ μ Empty ρ) (cfg : Config)
    (access : Windows.Restricted.Scoped.Access μ := .scoped (.standard profile))
    (native : X11.Native.Grant := .ordinary) : m Stats := do
  match checkRestricted profile cfg with
  | .error e => ops.checked (.error e)
  | .ok () => withDisplay ops cfg native fun socket backend name token => do
    let (x,out) ← ops.checked
      (X11.Multi.startProfile profile access p backend name token .ordinary (← ops.clock))
    let x := ((x.share false).pace cfg.vsync).latch cfg.latching
    ops.drive (Turn.first (β := Unit) ⟨{},x,out⟩) (turn ops socket none cfg.stopAfter)

/-! ## The loop opens nothing

After `acquire` the two operations that open the authority file and the display are not used again. So a
start depends on them only at the place where `acquire` calls them. -/

/-- The same host with other operations for the authority file and the display. -/
abbrev Ops.reopen (ops : Ops m φ μ ε ρ τ)
    (read : X11.Native.AuthorityRead → m (ByteArray × ByteArray))
    (display : X11.Native.DisplayConnect → (φ → m Stats) → m Stats) : Ops m φ μ ε ρ τ :=
  {ops with credentials := read,display}

section
variable (ops : Ops m φ μ ε ρ τ) (read : X11.Native.AuthorityRead → m (ByteArray × ByteArray))
    (display : X11.Native.DisplayConnect → (φ → m Stats) → m Stats)

private theorem commands_reopen (outs : List (Windows.Output μ ε)) :
    commands (ops.reopen read display) outs = commands ops outs := by
  induction outs with
  | nil => rfl
  | cons o rest ih =>
    unfold commands
    rw [ih]
    rfl

private theorem farewell_reopen (bus : φ) (bytes : ByteArray) (tries offset : Nat) :
    farewell (ops.reopen read display) bus bytes tries offset = farewell ops bus bytes tries offset := by
  induction tries generalizing offset with
  | zero => rfl
  | succ n ih =>
    unfold farewell
    simp only [ih]
    rfl

private theorem copies_reopen (memory : List (UInt32 × Memory m φ)) (fills : List X11.Shm.Fill) :
    copies (ops.reopen read display) memory fills = copies ops memory fills := by
  induction fills with
  | nil => rfl
  | cons f rest ih =>
    unfold copies
    rw [ih]

private theorem turn_reopen (socket : φ) (peer : Option φ) (stop : Option Duration)
    {initial : Batch β σ μ ε ρ} :
    turn (ops.reopen read display) socket peer stop (initial := initial) =
      turn ops socket peer stop := by
  funext current
  unfold turn
  simp only [commands_reopen,farewell_reopen,copies_reopen]
  rfl

/-- The loop is the same loop for every way to open the display and the file. -/
theorem run_reopen (socket : φ) (p : Program σ μ ε ρ) (cfg : X11.Backend.Config μ .default)
    (name token : ByteArray) (mode : Runtime.Mode μ) (stop : Option Duration) (channel : Channel σ μ ε)
    (sharedMemory vsync latching : Bool) :
    run (ops.reopen read display) socket p cfg name token mode stop channel sharedMemory vsync latching =
      run ops socket p cfg name token mode stop channel sharedMemory vsync latching := by
  unfold run
  simp only [turn_reopen]
end

/-- An ordinary start is `withDisplay` with a part that opens neither. -/
theorem connect_reopen (ops : Ops m φ μ ε ρ τ) (p : Program σ μ ε ρ) (cfg : Config)
    (mode : Runtime.Mode μ) (bus : Channel σ μ ε) :
    ∃ launch, ∀ read display, connect (ops.reopen read display) p cfg mode bus =
      withDisplay (ops.reopen read display) cfg .ordinary launch :=
  ⟨fun socket backend name token =>
    run ops socket p backend name token mode cfg.stopAfter bus cfg.sharedMemory cfg.vsync cfg.latching,
    fun read display => by simp only [connect,run_reopen]⟩

/-- So is a restricted start whose settings are accepted, with the limits of its own grant. -/
theorem connectRestricted_reopen (ops : Ops m φ μ Empty ρ τ) (profile : Windows.Restricted.Profile)
    (p : Program σ μ Empty ρ) (cfg : Config) (access : Windows.Restricted.Scoped.Access μ)
    (native : X11.Native.Grant) :
    ∃ launch, ∀ read display, connectRestricted (ops.reopen read display) profile p cfg access native =
      match checkRestricted profile cfg with
      | .error e => ops.checked (.error e)
      | .ok () => withDisplay (ops.reopen read display) cfg native launch :=
  ⟨fun socket backend name token => do
    let (x,out) ← ops.checked
      (X11.Multi.startProfile profile access p backend name token .ordinary (← ops.clock))
    let x := ((x.share false).pace cfg.vsync).latch cfg.latching
    ops.drive (Turn.first (β := Unit) ⟨{},x,out⟩) (turn ops socket none cfg.stopAfter),
    fun read display => by simp only [connectRestricted,turn_reopen]⟩

end LeanGtk.Driver.XHost
