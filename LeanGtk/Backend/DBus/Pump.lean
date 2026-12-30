import LeanGtk.Backend.DBus.Session

/-! # Bounded desktop bus scheduling (Plan.md §3.4, §3.7, §4.9–10)

One step accepts a transport result, an application update, or one drain
request. Commit the state and deliver its messages exactly once. When
`more` is set, schedule `.pump` before blocking. Otherwise poll for reads
up to `readLimit` AND for writes whenever `write?` is present. Acknowledge
only the bytes written. Zero means wait for readiness. Alternate ready
directions and yield to the display between turns. Reads under pressure
fill at most the remaining input budget. Once full, only write progress
can release it. The driver must enforce its own stall deadline.

The single write batch stays immutable through short writes. Finishing
it enables draining any staged input without waiting for a new read.
EOF closes the read side, then drains staged input and queued replies.
A hard transport error or a failed step terminates this session.
-/

namespace LeanGtk.DBus.Pump

/-- Only Session can construct wire traffic. The service supplies typed
requests and receives the serial assigned to each one in order. -/
inductive Request where
  | call (method : Client.Call)
  | resolve (name : String)
  | subscribe (rule : Session.Rule)
  | unsubscribe (rule : Session.Rule)
  | signal (path interface member signature : String) (body : List Wire.Value)
      (destination : Option String := none)

/-- Ordered service work. Tags are local bookkeeping for the issued callback. -/
inductive Command where
  | send (tag : UInt32) (request : Request)
  | cancel (serial : UInt32)
  | expose (methods : List Export.Method)

/-- Application-defined state plus one bounded batch of commands and notifications. -/
structure Decision (σ μ : Type) where
  model : σ
  commands : Array Command := #[]
  messages : Array μ := #[]

/-- Explicit startup grant and pure service handlers. Startup runs once on
successful Hello. Application updates can refresh immutable export snapshots.
Only checked live events reach receive. The service owns its model limits. -/
structure Config (σ α μ : Type) where
  address : Address
  initial : σ
  startup : σ → String → Result (Decision σ μ)
  receive : σ → Session.Event → Result (Decision σ μ)
  application : σ → α → Result (Decision σ μ)
  issued : σ → UInt32 → UInt32 → σ := fun s _ _ => s
  disconnected : σ → Array μ := fun _ => #[]
  /-- What to send when the host ends the session by itself. No reply to it is read. -/
  farewell : σ → Array Command := fun _ => #[]

/-- An opaque authenticated-session pump. The write offset is relative to
the original, unmodified batch. Any staged input follows the session slice. -/
structure State (σ α μ : Type) (lim : Limits) where
  private mk ::
  private cfg : Config σ α μ
  model : σ
  private session : Session.State lim
  private authPrefix : Option Nat := some 0
  private staged : ByteArray := .empty
  private inspect : Bool := false
  private bytes : ByteArray := .empty
  private offset : Nat := 0
  private ending : Bool := false
  closed : Bool := false

/-- A nonempty read, write acknowledgment, read-side EOF, internal drain,
or a live application update. A would-block read requires no transition. -/
inductive Input (α : Type) where
  | read (chunk : ByteArray)
  | written (count : Nat)
  | eof
  | pump
  | application (value : α)

/-- Replace the previous state and consume this batch of messages in order. -/
structure Output (σ α μ : Type) (lim : Limits) where
  state : State σ α μ lim
  messages : Array μ := #[]

variable {σ α μ : Type} {lim : Limits}

/-- Begin on the configured connected endpoint with an explicit effective UID. -/
def start (lim : Limits) (cfg : Config σ α μ) (uid : UInt32) :
    Result (State σ α μ lim) := do
  lim.check .eventQueue 1
  let (session,bytes) ← Session.start lim cfg.address uid
  return {cfg,session,bytes,model := cfg.initial}

/-- Registered identity of this live connection. -/
def State.uniqueName (s : State σ α μ lim) : Option String :=
  if s.closed then none else s.session.uniqueName

/-- The nonempty outstanding suffix as a buffer and a starting offset.
The transport can send directly from the original storage. -/
def State.write? (s : State σ α μ lim) : Option (ByteArray × Nat) :=
  if s.offset < s.bytes.size then some (s.bytes,s.offset) else none

/-- Exact pending byte count including partial authentication and staged reads. -/
def State.buffered (s : State σ α μ lim) : Nat :=
  s.session.buffered + s.authPrefix.getD 0 + s.staged.size

/-- A drain turn is runnable without waiting for the socket. -/
def State.more (s : State σ α μ lim) : Bool :=
  !s.closed && s.write?.isNone && (s.inspect || !s.staged.isEmpty || s.ending)

/-- Poll the read side under write pressure while input capacity remains. -/
def State.readLimit (s : State σ α μ lim) : Nat :=
  if s.more || s.ending || s.closed then 0 else min 65536 (lim.displayReply - s.buffered)

/-- Keep application updates with their producer until ready. -/
def State.canSubmit (s : State σ α μ lim) : Bool :=
  !s.ending && !s.more && s.write?.isNone && s.uniqueName.isSome

private def send (s : Session.State lim) : Request → Result (Session.Write lim)
  | .call c => s.call c
  | .resolve name => s.resolve name
  | .subscribe r => s.subscribe r
  | .unsubscribe r => s.unsubscribe r
  | .signal p i m sig body dest => s.emit p i m sig body dest

-- A protocol-generated method reply precedes the service's follow-up
-- traffic. Failure admits neither the callback's new state nor its output.
private def decideBatch (s : State σ α μ lim) (d : Decision σ μ)
    (reply : ByteArray := .empty) : Result (Output σ α μ lim) := do
  lim.check .eventQueue d.commands.size
  lim.check .eventQueue d.messages.size
  lim.check .displayReply reply.size
  let mut bytes := reply
  let mut session := s.session
  let mut model := d.model
  for cmd in d.commands do
    match cmd with
    | .cancel serial => session ← session.cancel serial
    | .expose methods => session ← session.expose methods
    | .send tag req =>
      let w ← send session req
      lim.check .displayReply (bytes.size + w.bytes.size)
      bytes := bytes ++ w.bytes
      session := w.state
      model := s.cfg.issued model tag w.serial
  return ⟨{s with session,model,bytes,offset := 0},d.messages⟩

/-- The last bytes of a session that the host is about to close: the rest of a batch that was begun,
and then what the service still has to say. A batch of which nothing was sent is dropped, so a call
that needs a check at its first byte cannot leave here without it. Empty if there is nothing to say or
the session cannot say it. -/
def State.parting (s : State σ α μ lim) : ByteArray :=
  if s.uniqueName.isNone || (s.cfg.farewell s.model).isEmpty then .empty
  else match decideBatch s {model := s.model,commands := s.cfg.farewell s.model} with
    | .ok out =>
      let rest := if s.offset == 0 then ByteArray.empty else s.bytes.extract s.offset s.bytes.size
      rest ++ out.state.bytes
    | .error _ => .empty

private def feed (s : State σ α μ lim) (chunk : ByteArray) :
    Result (Output σ α μ lim) := do
  let r ← s.session.feed chunk
  let waiting := r.event matches .need
  let authPrefix := if waiting then s.authPrefix.map (· + chunk.size) else none
  let state := {s with session := r.state,authPrefix,staged := .empty,
                        inspect := !waiting && r.state.buffered != 0}
  if waiting then
    if s.ending then
      r.state.eof
      let messages := s.cfg.disconnected s.model
      lim.check .eventQueue messages.size
      return ⟨{state with closed := true},messages⟩
    if state.readLimit == 0 then throw (.protocol "D-Bus" "incomplete frame exhausted input budget")
    return {state}
  match r.event with
  | .registered name => decideBatch state (← s.cfg.startup s.model name) r.send
  | .authenticated _ | .ignored | .need =>
    lim.check .displayReply r.send.size
    return {state := {state with bytes := r.send}}
  | event =>
    if r.state.uniqueName.isNone then throw (.protocol "D-Bus" "Hello failed")
    decideBatch state (← s.cfg.receive s.model event) r.send

/-- Drive no more than one authentication or message transition. A final
write acknowledgment only schedules work, so it cannot consume a second
input budget or rerun a service callback. -/
def step (s : State σ α μ lim) (input : Input α) : Result (Output σ α μ lim) := do
  if s.closed then throw (.invalidArgument "D-Bus pump closed")
  match input with
  | .written count =>
    let some (bytes,offset) := s.write? | throw (.invalidArgument "no pending D-Bus write")
    if count > bytes.size - offset then throw (.invalidArgument "excess D-Bus acknowledgment")
    let state := if offset + count == bytes.size then {s with bytes := .empty,offset := 0}
      else {s with offset := offset + count}
    return {state}
  | .read chunk =>
    if chunk.isEmpty || chunk.size > s.readLimit then throw (.invalidArgument "D-Bus read budget")
    if s.write?.isSome then return {state := {s with staged := s.staged ++ chunk}}
    feed s chunk
  | .pump =>
    if !s.more then throw (.invalidArgument "no D-Bus work to drain")
    feed s s.staged
  | .application value =>
    if !s.canSubmit then throw (.invalidArgument "D-Bus service busy")
    decideBatch s (← s.cfg.application s.model value)
  | .eof =>
    if s.ending then throw (.invalidArgument "repeated D-Bus EOF")
    return {state := {s with ending := true}}

/-! ## Proof interface for the opaque pump -/

/-- The handler configuration installed for this connection. No executable
accessor is needed to invoke or replace a handler from outside the pump. -/
def State.Configured (s : State σ α μ lim) (cfg : Config σ α μ) : Prop :=
  s.cfg = cfg

/-- The exact immutable batch, cursor and bytes awaiting a drain. -/
def State.Storage (s : State σ α μ lim) (bytes : ByteArray) (offset : Nat)
    (staged : ByteArray) (ending : Bool) : Prop :=
  s.bytes = bytes ∧ s.offset = offset ∧ s.staged = staged ∧ s.ending = ending

/-- A particular read prefix is waiting for a drain. -/
def State.Staged (s : State σ α μ lim) (chunk : ByteArray) : Prop := s.staged = chunk

/-- The read side has already received EOF. -/
def State.Ending (s : State σ α μ lim) : Prop := s.ending = true

/-- An actual invocation of the private batch serializer, including failures. -/
def Batch (s : State σ α μ lim) (d : Decision σ μ) (reply : ByteArray)
    (result : Result (Output σ α μ lim)) : Prop := decideBatch s d reply = result

/-- An actual invocation of the private session handler, including failures. -/
def Feed (s : State σ α μ lim) (chunk : ByteArray)
    (result : Result (Output σ α μ lim)) : Prop := feed s chunk = result

/-- Acknowledging a byte count changes only the write cursor and, at completion,
releases the buffer. No callbacks or delivery occur. -/
def Written (s : State σ α μ lim) (bytes : ByteArray) (offset count : Nat)
    (out : Output σ α μ lim) : Prop :=
  out = {state := if offset + count = bytes.size then {s with bytes := .empty,offset := 0}
    else {s with offset := offset + count}}

/-- Read under write pressure. Only staged input grows. -/
def Stage (s : State σ α μ lim) (chunk : ByteArray) (out : Output σ α μ lim) : Prop :=
  out = {state := {s with staged := s.staged ++ chunk}}

/-- Read-side EOF schedules a drain without closing the session yet. -/
def EndRead (s : State σ α μ lim) (out : Output σ α μ lim) : Prop :=
  out = {state := {s with ending := true}}

variable {s : State σ α μ lim} {cfg : Config σ α μ} {out : Output σ α μ lim}

/-- Startup installs the exact session's initial bytes without a prefix
already acknowledged. No input has been staged yet. -/
theorem start_ok {uid : UInt32} (ok : start lim cfg uid = .ok s) :
    s.Configured cfg ∧ s.model = cfg.initial ∧ s.closed = false ∧
    ∃ session bytes, Session.start lim cfg.address uid = .ok (session,bytes) ∧
      s.Storage bytes 0 .empty false := by
  simp only [start,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i pair eq
  obtain ⟨session,bytes⟩ := pair
  cases ok
  exact ⟨rfl,rfl,rfl,session,bytes,eq,rfl,rfl,rfl,rfl⟩

/-- The configured handlers survive the serializer, even when it invokes
several issued callbacks while building one immutable batch. -/
theorem Batch.configured {d : Decision σ μ} {reply : ByteArray}
    (ok : Batch s d reply (.ok out)) (installed : s.Configured cfg) :
    out.state.Configured cfg := by
  simp only [Batch,decideBatch,bind,Except.bind,pure,Except.pure] at ok
  repeat' first | contradiction | split at ok
  all_goals cases ok; exact installed

/-- Session callbacks and EOF handling retain the same configuration. -/
theorem Feed.configured {chunk : ByteArray} (ok : Feed s chunk (.ok out))
    (installed : s.Configured cfg) : out.state.Configured cfg := by
  simp only [Feed,feed,bind,Except.bind,pure,Except.pure] at ok
  repeat' first | contradiction | split at ok
  all_goals first
    | exact Batch.configured ok installed
    | cases ok; exact installed

/-- Exhaustive successful write acknowledgment, including the nonempty suffix
precondition and the precise upper bound on the acknowledged count. -/
theorem written_iff (count : Nat) :
    step s (.written count) = .ok out ↔
      s.closed = false ∧ ∃ bytes offset, s.write? = some (bytes,offset) ∧
        count ≤ bytes.size - offset ∧ Written s bytes offset count out := by
  cases h : s.closed
  · cases w : s.write? with
    | none => simp [step,h,w]
    | some pair =>
      obtain ⟨bytes,offset⟩ := pair
      by_cases excess : count > bytes.size - offset
      · simp [step,h,w,excess,Nat.not_le_of_lt excess,Functor.map,Except.map]
      · simp [step,h,w,excess,Written,pure,Except.pure]
        constructor
        · intro eq
          exact ⟨_,_,⟨rfl,rfl⟩,Nat.le_of_not_gt excess,eq.symm⟩
        · rintro ⟨_,_,⟨rfl,rfl⟩,_,eq⟩
          exact eq.symm
  · simp [step,h,bind,Except.bind]

/-- A bounded nonempty read is staged if and only if a write is pending.
The other path invokes the session handler on this very chunk. -/
theorem read_iff (chunk : ByteArray) :
    step s (.read chunk) = .ok out ↔
      s.closed = false ∧ chunk.isEmpty = false ∧ chunk.size ≤ s.readLimit ∧
        (if s.write?.isSome then Stage s chunk out else Feed s chunk (.ok out)) := by
  simp only [step,Stage,Feed,bind,Except.bind,pure,Except.pure]
  repeat' split
  all_goals simp_all <;> first | exact eq_comm | grind

/-- Only a runnable pump consumes the entire staged input. -/
theorem pump_iff :
    step s .pump = .ok out ↔
      s.closed = false ∧ s.more = true ∧ ∃ chunk, s.Staged chunk ∧ Feed s chunk (.ok out) := by
  simp only [step,State.Staged,Feed,bind,Except.bind]
  repeat' split
  all_goals simp_all

/-- Applications pass through the installed handler and serialize its exact
decision, with no protocol-generated prefix. -/
theorem application_iff (installed : s.Configured cfg) (value : α) :
    step s (.application value) = .ok out ↔
      s.closed = false ∧ s.canSubmit = true ∧
        ∃ d, cfg.application s.model value = .ok d ∧ Batch s d .empty (.ok out) := by
  unfold State.Configured at installed
  cases a : cfg.application s.model value <;>
    simp only [step,installed,a,bind,Except.bind,Batch] <;>
    repeat' split
  all_goals simp_all

/-- No second EOF is accepted and a successful EOF changes only the ending flag. -/
theorem eof_iff :
    step s .eof = .ok out ↔ s.closed = false ∧ ¬ s.Ending ∧ EndRead s out := by
  simp only [step,EndRead,State.Ending,bind,Except.bind,pure,Except.pure]
  repeat' split
  all_goals simp_all <;> first | exact eq_comm | grind

/-- Whenever the current batch is exhausted, its cursor has been cleared.
This matters for authentication replies, where feed replaces just the bytes. -/
def State.Normalized (s : State σ α μ lim) : Prop :=
  s.offset = 0 ∨ s.offset < s.bytes.size

/-- The private cursor and batch determine the entire transport view. -/
theorem State.Storage.write {bytes staged : ByteArray} {offset : Nat} {ending : Bool}
    (h : s.Storage bytes offset staged ending) :
    s.write? = if offset < bytes.size then some (bytes,offset) else none := by
  rw [State.write?,h.1,h.2.1]

/-- Every state has a private transport view. -/
theorem State.storage (s : State σ α μ lim) :
    ∃ bytes offset staged ending, s.Storage bytes offset staged ending :=
  ⟨_,_,_,_,rfl,rfl,rfl,rfl⟩

/-- The write view always points at a nonempty suffix. -/
theorem State.pending {bytes : ByteArray} {offset : Nat}
    (h : s.write? = some (bytes,offset)) :
    offset < bytes.size ∧ ∃ staged ending, s.Storage bytes offset staged ending := by
  unfold State.write? at h
  split at h <;> try contradiction
  cases h
  exact ⟨by assumption,_,_,rfl,rfl,rfl,rfl⟩

/-- An idle normalized pump has no residual offset. -/
theorem State.Normalized.idle (h : s.Normalized) (free : s.write? = none) :
    ∃ staged ending, s.Storage .empty 0 staged ending := by
  simp only [State.write?,ite_eq_right_iff,reduceCtorEq,imp_false] at free
  have zero := h.resolve_right free
  rw [zero] at free
  have empty : s.bytes.size = 0 := by omega
  exact ⟨_,_,ByteArray.size_eq_zero_iff.mp empty,zero,rfl,rfl⟩

/-- Startup always starts at cursor zero. -/
theorem start_normalized {uid : UInt32} (ok : start lim cfg uid = .ok s) : s.Normalized := by
  obtain ⟨_,_,_,_,_,_,storage⟩ := start_ok ok
  exact .inl storage.2.1

/-- Exact frame replacement by the service serializer. -/
theorem Batch.fresh {d : Decision σ μ} {reply : ByteArray}
    (ok : Batch s d reply (.ok out)) :
    out.messages = d.messages ∧ out.state.closed = s.closed ∧
    ∀ bytes offset staged ending, s.Storage bytes offset staged ending →
      ∃ batch, out.state.Storage batch 0 staged ending := by
  simp only [Batch,decideBatch,bind,Except.bind,pure,Except.pure] at ok
  repeat' first | contradiction | split at ok
  all_goals
    cases ok
    exact ⟨rfl,rfl,fun _ _ _ _ h => ⟨_,rfl,rfl,h.2.2⟩⟩

/-- A serializer result always has a fresh cursor. -/
theorem Batch.normalized {d : Decision σ μ} {reply : ByteArray}
    (ok : Batch s d reply (.ok out)) : out.state.Normalized := by
  obtain ⟨_,_,_,_,h⟩ := s.storage
  obtain ⟨_,storage⟩ := ok.fresh.2.2 _ _ _ _ h
  exact .inl storage.2.1

/-- Feeding an idle pump can only install a batch at offset zero. -/
theorem Feed.fresh {chunk : ByteArray} (ok : Feed s chunk (.ok out))
    (norm : s.Normalized) (free : s.write? = none) :
    ∃ batch ending, out.state.Storage batch 0 .empty ending := by
  obtain ⟨_,_,_,clear,_⟩ := norm.idle free
  have serialized {prior : State σ α μ lim} {d : Decision σ μ} {reply : ByteArray}
      (h : Batch prior d reply (.ok out)) (empty : prior.staged = .empty) :
      ∃ batch ending, out.state.Storage batch 0 .empty ending := by
    obtain ⟨bytes,view⟩ := h.fresh.2.2 prior.bytes prior.offset .empty prior.ending
      ⟨rfl,rfl,empty,rfl⟩
    exact ⟨bytes,prior.ending,view⟩
  simp only [Feed,feed,bind,Except.bind,pure,Except.pure] at ok
  repeat' first | contradiction | split at ok
  all_goals first
    | exact serialized ok rfl
    | cases ok; exact ⟨_,_,rfl,clear,rfl,rfl⟩

/-- A transport-only step preserves the entire underlying session and service
state and emits no messages. Changes to cursors, staging and EOF are separate. -/
def Quiet (s : State σ α μ lim) (out : Output σ α μ lim) : Prop :=
  out.state.session = s.session ∧ out.state.cfg = s.cfg ∧ out.state.model = s.model ∧
  out.state.closed = s.closed ∧ out.messages = #[]

/-- Public projections of a transport-only step. -/
theorem Quiet.keeps (h : Quiet s out) :
    out.state.model = s.model ∧ out.state.closed = s.closed ∧
    out.state.uniqueName = s.uniqueName ∧ out.messages = #[] ∧
    ∀ cfg, s.Configured cfg → out.state.Configured cfg := by
  refine ⟨h.2.2.1,h.2.2.2.1,?_,h.2.2.2.2,fun _ installed => h.2.1.trans installed⟩
  rw [State.uniqueName,State.uniqueName,h.1,h.2.2.2.1]

variable {bytes staged chunk : ByteArray} {offset count : Nat} {ending : Bool}

/-- A partial or final acknowledgment cannot change the session or model. -/
theorem Written.quiet (h : Written s bytes offset count out) : Quiet s out := by
  unfold Written at h
  rw [h]
  split <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- No progress leaves the entire pump unchanged. This includes an offset
of zero, where a later attempt will still start a new frame. -/
theorem Written.zero (h : Written s bytes offset 0 out)
    (pending : s.write? = some (bytes,offset)) : out = {state := s} := by
  obtain ⟨lt,_,_,storage⟩ := State.pending pending
  unfold Written at h
  rw [Nat.add_zero,ite_eq_right (Nat.ne_of_lt lt),← storage.2.1] at h
  exact h

/-- The same original buffer remains at the exact advanced offset. -/
theorem Written.short (h : Written s bytes offset count out)
    (storage : s.Storage bytes offset staged ending) (lt : offset + count < bytes.size) :
    out.state.Storage bytes (offset+count) staged ending := by
  unfold Written at h
  rw [ite_eq_right (Nat.ne_of_lt lt)] at h
  rw [h]
  exact ⟨storage.1,rfl,storage.2.2⟩

/-- Completion releases the buffer and preserves all pending read work. -/
theorem Written.complete (h : Written s bytes offset count out)
    (storage : s.Storage bytes offset staged ending) (done : offset + count = bytes.size) :
    out.state.Storage .empty 0 staged ending := by
  unfold Written at h
  rw [ite_eq_left done] at h
  rw [h]
  exact ⟨rfl,rfl,storage.2.2⟩

/-- Staging appends exactly this chunk and preserves the pending write. -/
theorem Stage.keeps (h : Stage s chunk out) :
    Quiet s out ∧ out.state.write? = s.write? ∧
    out.state.buffered = s.buffered + chunk.size ∧
    ∀ bytes offset staged ending, s.Storage bytes offset staged ending →
      out.state.Storage bytes offset (staged ++ chunk) ending := by
  unfold Stage at h
  rw [h]
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,?_,fun _ _ _ _ old =>
    ⟨old.1,old.2.1,congrArg (· ++ chunk) old.2.2.1,old.2.2.2⟩⟩
  simp [State.buffered,Nat.add_assoc]

/-- EOF blocks new reads and applications while preserving the pending suffix. -/
theorem EndRead.keeps (h : EndRead s out) :
    Quiet s out ∧ out.state.write? = s.write? ∧ out.state.readLimit = 0 ∧
    out.state.canSubmit = false ∧ out.state.Ending ∧
    ∀ bytes offset staged ending, s.Storage bytes offset staged ending →
      out.state.Storage bytes offset staged true := by
  unfold EndRead at h
  rw [h]
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,?_,?_,rfl,
    fun _ _ _ _ old => ⟨old.1,old.2.1,old.2.2.1,rfl⟩⟩
  · simp [State.readLimit]
  · simp [State.canSubmit]

/-- The installed configuration always exists even for an arbitrary
starting state. Only its equality predicate is exposed. -/
theorem State.configured (s : State σ α μ lim) : ∃ cfg, s.Configured cfg := ⟨s.cfg,rfl⟩

/-- Pure transport updates and every callback path preserve the handlers. -/
theorem step_configured {input : Input α} (ok : step s input = .ok out)
    (installed : s.Configured cfg) : out.state.Configured cfg := by
  cases input with
  | written count =>
    obtain ⟨_,_,_,_,_,h⟩ := (written_iff count).mp ok
    exact h.quiet.keeps.2.2.2.2 cfg installed
  | read chunk =>
    have h := ((read_iff chunk).mp ok).2.2.2
    split at h
    · exact h.keeps.1.keeps.2.2.2.2 cfg installed
    · exact h.configured installed
  | pump =>
    obtain ⟨_,_,_,_,h⟩ := pump_iff.mp ok
    exact h.configured installed
  | eof => exact (eof_iff.mp ok).2.2.keeps.1.keeps.2.2.2.2 cfg installed
  | application value =>
    obtain ⟨_,_,_,_,h⟩ := (application_iff installed value).mp ok
    exact h.configured installed

/-- The cursor invariant is preserved without assuming any application or
session behavior beyond success of this step. -/
theorem step_normalized {input : Input α} (ok : step s input = .ok out)
    (norm : s.Normalized) : out.state.Normalized := by
  have feeding {chunk : ByteArray} (h : Feed s chunk (.ok out)) (free : s.write? = none) :
      out.state.Normalized := by
    obtain ⟨_,_,storage⟩ := h.fresh norm free
    exact .inl storage.2.1
  cases input with
  | written count =>
    obtain ⟨_,bytes,offset,pending,le,h⟩ := (written_iff count).mp ok
    obtain ⟨lt,_,_,storage⟩ := State.pending pending
    by_cases done : offset + count = bytes.size
    · exact .inl (h.complete storage done).2.1
    · have short : offset + count < bytes.size := by omega
      have w := h.short storage short
      exact .inr (by rw [w.1,w.2.1]; exact short)
  | read chunk =>
    have h := ((read_iff chunk).mp ok).2.2.2
    split at h
    · unfold Stage at h
      rw [h]
      exact norm
    · exact feeding h (by simpa using ‹¬s.write?.isSome = true›)
  | pump =>
    obtain ⟨_,more,_,_,h⟩ := pump_iff.mp ok
    exact feeding h (by simp [State.more] at more; exact more.1.2)
  | eof =>
    have h := (eof_iff.mp ok).2.2
    unfold EndRead at h
    rw [h]
    exact norm
  | application value =>
    obtain ⟨_,installed⟩ := s.configured
    obtain ⟨_,_,_,_,h⟩ := (application_iff installed value).mp ok
    exact h.normalized

/-- The bytes selected by a later drain and the EOF marker are exactly
the corresponding fields of this transport view. -/
theorem State.Storage.read_side (storage : s.Storage bytes offset staged ending) :
    s.Staged staged ∧ (s.Ending ↔ ending = true) := by
  exact ⟨storage.2.2.1,by rw [Ending,storage.2.2.2]⟩

/-- Every in-range acknowledgment is executable, including zero and the
last byte. -/
theorem written_exists (open_ : s.closed = false) (pending : s.write? = some (bytes,offset))
    (le : count ≤ bytes.size - offset) :
    ∃ result, step s (.written count) = .ok result := by
  exact ⟨_,(written_iff count).mpr ⟨open_,bytes,offset,pending,le,rfl⟩⟩

/-- Exact failures for the same five input paths. A handler or serializer
failure is propagated without installing any of its provisional output. -/
theorem step_failure (installed : s.Configured cfg) (input : Input α) (err : Error) :
    step s input = .error err ↔
    if s.closed then err = .invalidArgument "D-Bus pump closed" else
      match input with
      | .written n =>
        match s.write? with
        | none => err = .invalidArgument "no pending D-Bus write"
        | some (bytes,offset) => bytes.size - offset < n ∧
            err = .invalidArgument "excess D-Bus acknowledgment"
      | .read chunk =>
        if chunk.isEmpty || chunk.size > s.readLimit then
          err = .invalidArgument "D-Bus read budget"
        else s.write? = none ∧ Feed s chunk (.error err)
      | .pump =>
        if s.more then ∃ chunk, s.Staged chunk ∧ Feed s chunk (.error err)
        else err = .invalidArgument "no D-Bus work to drain"
      | .application value =>
        if s.canSubmit then cfg.application s.model value = .error err ∨
          ∃ d, cfg.application s.model value = .ok d ∧ Batch s d .empty (.error err)
        else err = .invalidArgument "D-Bus service busy"
      | .eof => s.Ending ∧ err = .invalidArgument "repeated D-Bus EOF" := by
  unfold State.Configured at installed
  have thrown (β : Type) (e : Error) : (throw e : Result β) = .error e := rfl
  cases closed : s.closed with
  | true =>
    cases input <;> simp [step,closed,thrown,bind,Except.bind] <;> exact eq_comm
  | false =>
    cases input with
    | written n =>
      cases w : s.write? with
      | none => simp [step,closed,w,thrown]; exact eq_comm
      | some pair =>
        obtain ⟨bytes,offset⟩ := pair
        by_cases over : bytes.size - offset < n <;>
          simp [step,closed,w,over,thrown,bind,Except.bind,pure,Except.pure]
        exact eq_comm
    | read chunk =>
      cases w : s.write? <;> by_cases budget : (chunk.isEmpty || chunk.size > s.readLimit) = true <;>
        simp only [step,closed,w,Feed,thrown,bind,Except.bind,pure,Except.pure,budget] <;>
        simp_all <;> exact eq_comm
    | pump =>
      cases more : s.more <;> simp [step,closed,more,Feed,State.Staged,thrown,bind,Except.bind]
      exact eq_comm
    | application value =>
      cases ready : s.canSubmit <;> cases a : cfg.application s.model value <;>
        simp [step,closed,ready,installed,a,Batch,thrown,bind,Except.bind] <;> exact eq_comm
    | eof =>
      cases e : s.ending <;> simp [step,closed,e,State.Ending,thrown,bind,Except.bind,pure,Except.pure]
      exact eq_comm

/-! ## Exact batch serialization -/

/-- Proof-only identification of the wire session, shared with the feed proofs. -/
def State.SessionIs (s : State σ α μ lim) (wire : Session.State lim) : Prop := s.session = wire

/-- The actual session operation named by one send request. -/
def Request.Runs (req : Request) (wire : Session.State lim) (r : Result (Session.Write lim)) : Prop :=
  match req with
  | .call c => wire.call c = r
  | .resolve name => wire.resolve name = r
  | .subscribe rule => wire.subscribe rule = r
  | .unsubscribe rule => wire.unsubscribe rule = r
  | .signal path interface member signature body dest =>
    wire.emit path interface member signature body dest = r

private theorem send_eq (wire : Session.State lim) (req : Request) (r : Result (Session.Write lim)) :
    send wire req = r ↔ req.Runs wire r := by
  cases req <;> exact Iff.rfl

/-- One serialized send, its original command and session, and its starting
byte index in the batch including any protocol response. -/
structure Frame (lim : Limits) where
  offset : Nat
  prior : Session.State lim
  tag : UInt32
  request : Request
  write : Session.Write lim

/-- Concatenation in send order, starting with the mandatory reply prefix. -/
def frameBytes (reply : ByteArray) (frames : List (Frame lim)) : ByteArray :=
  frames.foldl (fun bytes f => bytes ++ f.write.bytes) reply

/-- One issued callback per serialized send, in order, starting at the
service's proposed model. No callback for replies, cancellations or exports. -/
def frameModel (cfg : Config σ α μ) (model : σ) (frames : List (Frame lim)) : σ :=
  frames.foldl (fun m f => cfg.issued m f.tag f.write.serial) model

/-- The command transcript between wire sessions. Session changes for
cancellation and exposure remain in place without generating bytes.
A later cancellation does not erase any bytes already in the batch. -/
inductive Serialized {lim : Limits} :
    Session.State lim → ByteArray → List Command → List (Frame lim) → Session.State lim → Prop where
  | nil {wire bytes} : Serialized wire bytes [] [] wire
  | cancel {wire bytes serial next cmds frames final} :
      wire.cancel serial = .ok next → Serialized next bytes cmds frames final →
      Serialized wire bytes (.cancel serial :: cmds) frames final
  | expose {wire bytes methods next cmds frames final} :
      wire.expose methods = .ok next → Serialized next bytes cmds frames final →
      Serialized wire bytes (.expose methods :: cmds) frames final
  | send {wire bytes tag req w cmds frames final} :
      req.Runs wire (.ok w) →
      lim.check .displayReply (bytes.size + w.bytes.size) = .ok () →
      Serialized w.state (bytes ++ w.bytes) cmds frames final →
      Serialized wire bytes (.send tag req :: cmds) (⟨bytes.size,wire,tag,req,w⟩ :: frames) final

/-- Exact proposed result including the session and model. The cursor resets
to zero and only the proposed messages are returned. -/
def Installed (s : State σ α μ lim) (d : Decision σ μ) (reply : ByteArray)
    (frames : List (Frame lim)) (final : Session.State lim) (out : Output σ α μ lim) : Prop :=
  out = ⟨{s with
    session := final,model := frameModel s.cfg d.model frames
    bytes := frameBytes reply frames,offset := 0},d.messages⟩

-- The body passed by decideBatch to Array.forIn. Its use on the command
-- list below is tied to the production code by Array.forIn_toList.
private def runCommands (cfg : Config σ α μ) (wire : Session.State lim) (bytes : ByteArray)
    (model : σ) (cmds : List Command) : Result (ByteArray × Session.State lim × σ) :=
  forIn cmds (bytes,wire,model) fun cmd acc => do
    let bytes := acc.1
    let session := acc.2.1
    let model := acc.2.2
    match cmd with
    | .cancel serial => return .yield (bytes,← session.cancel serial,model)
    | .expose methods => return .yield (bytes,← session.expose methods,model)
    | .send tag req =>
      let w ← send session req
      lim.check .displayReply (bytes.size + w.bytes.size)
      return .yield (bytes ++ w.bytes,w.state,cfg.issued model tag w.serial)

private theorem decideBatch_eq (s : State σ α μ lim) (d : Decision σ μ) (reply : ByteArray) :
    decideBatch s d reply = (do
      lim.check .eventQueue d.commands.size
      lim.check .eventQueue d.messages.size
      lim.check .displayReply reply.size
      let acc ← runCommands s.cfg s.session reply d.model d.commands.toList
      return ⟨{s with session := acc.2.1,model := acc.2.2,bytes := acc.1,offset := 0},d.messages⟩) := by
  unfold decideBatch runCommands
  simp only [← Array.forIn_toList]

private theorem run_cons (cfg : Config σ α μ) (wire : Session.State lim) (bytes : ByteArray)
    (model : σ) (cmd : Command) (cmds : List Command) :
    runCommands cfg wire bytes model (cmd :: cmds) = (do
      match cmd with
      | .cancel serial => runCommands cfg (← wire.cancel serial) bytes model cmds
      | .expose methods => runCommands cfg (← wire.expose methods) bytes model cmds
      | .send tag req =>
        let w ← send wire req
        lim.check .displayReply (bytes.size + w.bytes.size)
        runCommands cfg w.state (bytes ++ w.bytes) (cfg.issued model tag w.serial) cmds) := by
  cases cmd with
  | cancel serial =>
    cases ok : wire.cancel serial <;>
      simp only [runCommands,List.forIn_cons,bind,Except.bind,pure,Except.pure,ok]
  | expose methods =>
    cases ok : wire.expose methods <;>
      simp only [runCommands,List.forIn_cons,bind,Except.bind,pure,Except.pure,ok]
  | send tag req =>
    cases ok : send wire req with
    | error => simp only [runCommands,List.forIn_cons,bind,Except.bind,pure,Except.pure,ok]
    | ok w =>
      cases fits : lim.check .displayReply (bytes.size + w.bytes.size) <;>
        simp only [runCommands,List.forIn_cons,bind,Except.bind,pure,Except.pure,ok,fits]

private theorem Serialized.runs {wire final : Session.State lim} {reply : ByteArray}
    {cmds : List Command} {frames : List (Frame lim)}
    (h : Serialized wire reply cmds frames final) (cfg : Config σ α μ) (model : σ) :
    runCommands cfg wire reply model cmds =
      .ok (frameBytes reply frames,final,frameModel cfg model frames) := by
  induction h generalizing model with
  | nil => rfl
  | cancel ok _ ih | expose ok _ ih =>
    simp only [run_cons,ok,bind,Except.bind]
    exact ih _
  | send ok fits _ ih =>
    simp only [run_cons,(send_eq _ _ _).mpr ok,fits,bind,Except.bind]
    exact ih _

private theorem run_ok {wire final : Session.State lim} {reply bytes : ByteArray}
    {cmds : List Command} {model result : σ}
    (ok : runCommands cfg wire reply model cmds = .ok (bytes,final,result)) :
    ∃ frames, Serialized wire reply cmds frames final ∧ bytes = frameBytes reply frames ∧
      result = frameModel cfg model frames := by
  induction cmds generalizing wire reply model with
  | nil =>
    change Except.ok _ = Except.ok _ at ok
    cases ok
    exact ⟨[],.nil,rfl,rfl⟩
  | cons cmd cmds ih =>
    rw [run_cons] at ok
    cases cmd <;> simp only [bind,Except.bind] at ok
    · split at ok <;> try contradiction
      rename_i w sent
      split at ok <;> try contradiction
      rename_i checked fits
      cases checked
      obtain ⟨frames,steps,bytes,model⟩ := ih ok
      exact ⟨_ :: frames,.send ((send_eq _ _ _).mp sent) fits steps,bytes,model⟩
    · split at ok <;> try contradiction
      obtain ⟨frames,steps,bytes,model⟩ := ih ok
      exact ⟨frames,.cancel (by assumption) steps,bytes,model⟩
    · split at ok <;> try contradiction
      obtain ⟨frames,steps,bytes,model⟩ := ih ok
      exact ⟨frames,.expose (by assumption) steps,bytes,model⟩

/-- The three limits checked before the first command. -/
def Fits (lim : Limits) (d : Decision σ μ) (reply : ByteArray) : Prop :=
  lim.check .eventQueue d.commands.size = .ok () ∧
  lim.check .eventQueue d.messages.size = .ok () ∧
  lim.check .displayReply reply.size = .ok ()

/-- Exact success criterion. Every serialized list determines an actual
successful batch, including the zero-send case. -/
theorem batch_iff {d : Decision σ μ} {reply : ByteArray} :
    Batch s d reply (.ok out) ↔ Fits lim d reply ∧
      ∃ wire frames final, s.SessionIs wire ∧ Serialized wire reply d.commands.toList frames final ∧
        Installed s d reply frames final out := by
  constructor
  · intro h
    simp only [Batch,decideBatch_eq,bind,Except.bind,pure,Except.pure] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i acc ok
    obtain ⟨bytes,final,model⟩ := acc
    obtain ⟨frames,steps,rfl,rfl⟩ := run_ok ok
    cases h
    refine ⟨?_,_,frames,final,rfl,steps,rfl⟩
    unfold Fits
    grind
  · rintro ⟨⟨a,b,c⟩,wire,frames,final,prior,steps,installed⟩
    unfold State.SessionIs at prior
    unfold Installed at installed
    simp only [Batch,decideBatch_eq,a,b,c,prior,steps.runs,bind,Except.bind,pure,Except.pure,installed]

/-- The precise failing operation. A successful send can still exceed the
cumulative byte budget, in which case its issued callback is not committed. -/
def Fault (wire : Session.State lim) (bytes : ByteArray) (cmd : Command) (err : Error) : Prop :=
  match cmd with
  | .cancel serial => wire.cancel serial = .error err
  | .expose methods => wire.expose methods = .error err
  | .send _ req => req.Runs wire (.error err) ∨
    ∃ w, req.Runs wire (.ok w) ∧
      lim.check .displayReply (bytes.size + w.bytes.size) = .error err

/-- A successful provisional prefix followed immediately by the failing
command. No suffix command is needed to reach the error. -/
def Blocked (wire : Session.State lim) (reply : ByteArray) (cmds : List Command)
    (err : Error) : Prop :=
  ∃ pre cmd rest frames middle, cmds = pre ++ cmd :: rest ∧
    Serialized wire reply pre frames middle ∧ Fault middle (frameBytes reply frames) cmd err

private theorem run_failed {wire : Session.State lim} {reply : ByteArray}
    {cmds : List Command} {model : σ} {err : Error}
    (bad : runCommands cfg wire reply model cmds = .error err) :
    Blocked wire reply cmds err := by
  induction cmds generalizing wire reply model with
  | nil => cases bad
  | cons cmd cmds ih =>
    have first (h : Fault wire reply cmd err) : Blocked wire reply (cmd :: cmds) err :=
      ⟨[],cmd,cmds,[],wire,rfl,.nil,h⟩
    rw [run_cons] at bad
    cases cmd <;> simp only [bind,Except.bind] at bad
    · split at bad
      · cases bad
        exact first (.inl ((send_eq _ _ _).mp (by assumption)))
      rename_i w sent
      split at bad
      · cases bad
        exact first (.inr ⟨w,(send_eq _ _ _).mp sent,by assumption⟩)
      rename_i checked fits
      cases checked
      obtain ⟨pre,c,rest,frames,middle,rfl,steps,fault⟩ := ih bad
      exact ⟨_ :: pre,c,rest,_ :: frames,middle,rfl,
        .send ((send_eq _ _ _).mp sent) fits steps,fault⟩
    · split at bad
      · cases bad; exact first (by assumption)
      obtain ⟨pre,c,rest,frames,middle,rfl,steps,fault⟩ := ih bad
      exact ⟨_ :: pre,c,rest,frames,middle,rfl,.cancel (by assumption) steps,fault⟩
    · split at bad
      · cases bad; exact first (by assumption)
      obtain ⟨pre,c,rest,frames,middle,rfl,steps,fault⟩ := ih bad
      exact ⟨_ :: pre,c,rest,frames,middle,rfl,.expose (by assumption) steps,fault⟩

private theorem Blocked.error {wire : Session.State lim} {reply : ByteArray}
    {cmds : List Command} {err : Error} (h : Blocked wire reply cmds err)
    (cfg : Config σ α μ) (model : σ) :
    runCommands cfg wire reply model cmds = .error err := by
  obtain ⟨pre,cmd,rest,frames,middle,rfl,steps,fault⟩ := h
  induction steps generalizing model with
  | nil =>
    rw [List.nil_append,run_cons]
    cases cmd <;> simp only [Fault,frameBytes,List.foldl_nil] at fault
    · rcases fault with bad | ⟨w,sent,bad⟩
      · simp only [bind,Except.bind,(send_eq _ _ _).mpr bad]
      · simp only [bind,Except.bind,(send_eq _ _ _).mpr sent,bad]
    all_goals simp only [bind,Except.bind,fault]
  | cancel ok _ ih | expose ok _ ih =>
    simp only [List.cons_append,run_cons,ok,bind,Except.bind]
    exact ih _ fault
  | send ok fits _ ih =>
    simp only [List.cons_append,run_cons,(send_eq _ _ _).mpr ok,fits,bind,Except.bind]
    exact ih _ fault

/-- Every failure is precisely the first failing size check or the first
failing operation of an otherwise well-sized batch. -/
theorem batch_failure {d : Decision σ μ} {reply : ByteArray} {err : Error} :
    Batch s d reply (.error err) ↔
      lim.check .eventQueue d.commands.size = .error err ∨
      (lim.check .eventQueue d.commands.size = .ok () ∧
        (lim.check .eventQueue d.messages.size = .error err ∨
        (lim.check .eventQueue d.messages.size = .ok () ∧
          (lim.check .displayReply reply.size = .error err ∨
          (lim.check .displayReply reply.size = .ok () ∧
            ∃ wire, s.SessionIs wire ∧ Blocked wire reply d.commands.toList err))))) := by
  simp only [Batch,decideBatch_eq,State.SessionIs,bind,Except.bind,pure,Except.pure]
  split <;> simp_all
  split <;> simp_all
  split <;> simp_all
  split
  · rename_i e bad
    exact ⟨fun eq => by cases eq; exact run_failed bad,
      fun blocked => by cases bad.symm.trans (blocked.error _ _); rfl⟩
  · rename_i acc ok
    exact ⟨nofun,fun blocked => by rw [blocked.error _ _] at ok; contradiction⟩

/-- Public consequences of an installation. The original batch bytes remain
intact in the state, even if the first offset is not yet exposed by a driver. -/
theorem Installed.result {d : Decision σ μ} {reply : ByteArray} {frames : List (Frame lim)}
    {final : Session.State lim} (h : Installed s d reply frames final out)
    (configured : s.Configured cfg) :
    out.state.SessionIs final ∧ out.state.model = frameModel cfg d.model frames ∧
    out.messages = d.messages ∧
    ∀ bytes offset staged ending, s.Storage bytes offset staged ending →
      out.state.Storage (frameBytes reply frames) 0 staged ending := by
  unfold Installed at h
  unfold State.Configured at configured
  rw [h,configured]
  exact ⟨rfl,rfl,rfl,fun _ _ _ _ storage => ⟨rfl,rfl,storage.2.2⟩⟩

/-- All commands proposed by the configured service on voluntary shutdown. -/
def farewell (cfg : Config σ α μ) (model : σ) : Decision σ μ :=
  {model,commands := cfg.farewell model}

/-- Byte-accurate parting behavior. Without a live name, without farewell
commands, or on serializer failure, even a partial old batch is discarded.
Otherwise only an already started batch contributes its unsent suffix. -/
theorem parting_eq (configured : s.Configured cfg)
    (storage : s.Storage bytes offset staged ending) :
    if s.uniqueName.isNone || (cfg.farewell s.model).isEmpty then s.parting = .empty else
      (∃ err, Batch s (farewell cfg s.model) .empty (.error err) ∧ s.parting = .empty) ∨
      ∃ out wire frames final, Batch s (farewell cfg s.model) .empty (.ok out) ∧
        s.SessionIs wire ∧ Serialized wire .empty (cfg.farewell s.model).toList frames final ∧
        Installed s (farewell cfg s.model) .empty frames final out ∧
        s.parting = (if offset = 0 then ByteArray.empty else bytes.extract offset bytes.size) ++
          frameBytes .empty frames := by
  have equal : s.parting =
      if s.uniqueName.isNone || (cfg.farewell s.model).isEmpty then .empty else
        match decideBatch s (farewell cfg s.model) .empty with
        | .ok out =>
          (if offset = 0 then ByteArray.empty else bytes.extract offset bytes.size) ++ out.state.bytes
        | .error _ => .empty := by
    unfold State.Configured at configured
    simp only [State.parting,configured,storage.1,storage.2.1,beq_iff_eq,farewell]
  rw [equal]
  split
  · rfl
  cases ok : decideBatch s (farewell cfg s.model) .empty with
  | error err => exact .inl ⟨err,ok,rfl⟩
  | ok out =>
    have batch : Batch s (farewell cfg s.model) .empty (.ok out) := ok
    obtain ⟨_,wire,frames,final,prior,steps,installed⟩ := batch_iff.mp batch
    exact .inr ⟨out,wire,frames,final,batch,prior,steps,installed,
      congrArg (_ ++ ·) ((installed.result configured).2.2.2 _ _ _ _ storage).1⟩

/-! ## Session input and service dispatch -/

/-- Before authentication the launch installs exactly the new wire session. -/
theorem start_session {uid : UInt32} (ok : start lim cfg uid = .ok s) :
    ∃ wire bytes, Session.start lim cfg.address uid = .ok (wire,bytes) ∧ s.SessionIs wire := by
  simp only [start,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i pair eq
  obtain ⟨wire,bytes⟩ := pair
  cases ok
  exact ⟨wire,bytes,eq,rfl⟩

/-- The registered name visible to a pump with an open connection. -/
theorem State.SessionIs.name {wire : Session.State lim} (h : s.SessionIs wire)
    (live : s.closed = false) : s.uniqueName = wire.uniqueName := by
  unfold State.SessionIs at h
  simp [State.uniqueName,live,h]

/-- One wire session, even when identified through different observations. -/
theorem State.SessionIs.unique {a b : Session.State lim}
    (ha : s.SessionIs a) (hb : s.SessionIs b) : a = b := Eq.trans (Eq.symm ha) hb

/-- The state between the session transition and callback. Staging has been
consumed, and the authentication prefix counts only consecutive need events. -/
def Prepared (s : State σ α μ lim) (chunk : ByteArray) (r : Session.Step lim)
    (t : State σ α μ lim) : Prop :=
  let waiting := r.event matches .need
  t = {s with
    session := r.state
    authPrefix := if waiting then s.authPrefix.map (· + chunk.size) else none
    staged := .empty
    inspect := !waiting && r.state.buffered != 0}

/-- A callback can fail itself or pass its exact result to the batch serializer.
No proposal becomes visible when serialization fails. -/
def Callback (t : State σ α μ lim) (decision : Result (Decision σ μ))
    (reply : ByteArray) (result : Result (Output σ α μ lim)) : Prop :=
  match decision with
  | .error err => result = .error err
  | .ok d => Batch t d reply result

/-- Exact service response, including the two explicit protocol failures
and callback and size failures. No public function can run a private handler. -/
def Response (cfg : Config σ α μ) (t : State σ α μ lim) (r : Session.Step lim)
    (result : Result (Output σ α μ lim)) : Prop :=
  match r.event with
  | .need =>
    if t.ending then
      match r.state.eof with
      | .error err => result = .error err
      | .ok () =>
        let messages := cfg.disconnected t.model
        match lim.check .eventQueue messages.size with
        | .error err => result = .error err
        | .ok () => result = .ok ⟨{t with closed := true},messages⟩
    else if t.readLimit == 0 then
      result = .error (.protocol "D-Bus" "incomplete frame exhausted input budget")
    else result = .ok {state := t}
  | .authenticated _ | .ignored =>
    match lim.check .displayReply r.send.size with
    | .error err => result = .error err
    | .ok () => result = .ok {state := {t with bytes := r.send}}
  | .registered name => Callback t (cfg.startup t.model name) r.send result
  | event =>
    if r.state.uniqueName.isNone then result = .error (.protocol "D-Bus" "Hello failed")
    else Callback t (cfg.receive t.model event) r.send result

/-- Exact feed path including session failures. A response is produced from
the unique wire event and reply, before any other batch can start. -/
theorem feed_iff (installed : s.Configured cfg) {result : Result (Output σ α μ lim)} :
    Feed s chunk result ↔ ∃ wire, s.SessionIs wire ∧
      ((∃ err, wire.feed chunk = .error err ∧ result = .error err) ∨
       ∃ r t, wire.feed chunk = .ok r ∧ Prepared s chunk r t ∧ Response cfg t r result) := by
  unfold State.Configured at installed
  subst cfg
  simp only [Feed,feed,State.SessionIs,Prepared]
  cases fed : s.session.feed chunk with
  | error err =>
    simp [fed,bind,Except.bind]
    exact eq_comm
  | ok r =>
    have thrown (β : Type) (err : Error) : (throw err : Result β) = .error err := rfl
    cases r with
    | mk wire event reply =>
      cases event <;> simp [fed,Response,Callback,Batch,thrown,bind,Except.bind,pure,Except.pure]
      all_goals repeat' first | exact eq_comm | exact Iff.rfl | split
      all_goals grind

/-- The prepared state keeps configuration and model. It has consumed all
staged input, while the session may still hold additional frames. -/
theorem Prepared.keeps {t : State σ α μ lim} {r : Session.Step lim}
    (h : Prepared s chunk r t) (installed : s.Configured cfg) :
    t.Configured cfg ∧ t.model = s.model ∧ t.closed = s.closed ∧ t.SessionIs r.state ∧
    ∀ bytes offset staged ending, s.Storage bytes offset staged ending →
      t.Storage bytes offset .empty ending := by
  unfold Prepared at h
  dsimp only at h
  rw [h]
  exact ⟨installed,rfl,rfl,rfl,fun _ _ _ _ view => ⟨view.1,view.2.1,rfl,view.2.2.2⟩⟩

/-- Events that can reach the service's receive callback. -/
def ServiceEvent : Session.Event → Prop
  | .need | .authenticated _ | .ignored | .registered _ => False
  | _ => True

/-- The five successful dispatch paths on a prepared pump. The service
can supply traffic only on registration and live event callbacks. -/
inductive Delivered (cfg : Config σ α μ) (t : State σ α μ lim)
    (r : Session.Step lim) (out : Output σ α μ lim) : Prop where
  | waiting : r.event = .need → ¬ t.Ending → t.readLimit ≠ 0 → out = {state := t} →
      Delivered cfg t r out
  | retired : r.event = .need → t.Ending → r.state.eof = .ok () →
      lim.check .eventQueue (cfg.disconnected t.model).size = .ok () →
      out = ⟨{t with closed := true},cfg.disconnected t.model⟩ → Delivered cfg t r out
  | protocol : (r.event = .ignored ∨ ∃ guid, r.event = .authenticated guid) →
      lim.check .displayReply r.send.size = .ok () →
      out = {state := {t with bytes := r.send}} → Delivered cfg t r out
  | startup {name : String} {d : Decision σ μ} :
      r.event = .registered name → cfg.startup t.model name = .ok d →
      Batch t d r.send (.ok out) → Delivered cfg t r out
  | receive {d : Decision σ μ} : ServiceEvent r.event → r.state.uniqueName.isSome →
      cfg.receive t.model r.event = .ok d → Batch t d r.send (.ok out) → Delivered cfg t r out

private theorem Callback.success {t : State σ α μ lim} {decision : Result (Decision σ μ)}
    (ok : Callback t decision bytes (.ok out)) :
    ∃ d, decision = .ok d ∧ Batch t d bytes (.ok out) := by
  unfold Callback at ok
  split at ok <;> try contradiction
  exact ⟨_,rfl,ok⟩

/-- Successful responses select exactly the handler appropriate to the wire event. -/
theorem Response.delivered {r : Session.Step lim} {t : State σ α μ lim}
    (ok : Response cfg t r (.ok out)) : Delivered cfg t r out := by
  cases r with
  | mk wire event reply =>
    cases event <;> simp only [Response] at ok
    case need =>
      split at ok
      · rename_i endRead
        split at ok <;> try contradiction
        split at ok <;> try contradiction
        exact .retired rfl endRead (by assumption) (by assumption) (Except.ok.inj ok)
      · rename_i open_
        split at ok <;> try contradiction
        exact .waiting rfl open_ (by simpa using ‹¬(t.readLimit == 0) = true›) (Except.ok.inj ok)
    case registered =>
      obtain ⟨_,called,batch⟩ := ok.success
      exact .startup rfl called batch
    case ignored =>
      split at ok <;> try contradiction
      exact .protocol (.inl rfl) (by assumption) (Except.ok.inj ok)
    case authenticated =>
      split at ok <;> try contradiction
      exact .protocol (.inr ⟨_,rfl⟩) (by assumption) (Except.ok.inj ok)
    all_goals
      split at ok <;> try contradiction
      rename_i live
      obtain ⟨_,called,batch⟩ := ok.success
      exact .receive True.intro (by cases eq : wire.uniqueName <;> simp_all) called batch

/-- Extract the original session input, its one transition and the selected
response from an actual successful feed. -/
theorem Feed.delivered (h : Feed s chunk (.ok out)) (installed : s.Configured cfg) :
    ∃ wire r t, s.SessionIs wire ∧ wire.feed chunk = .ok r ∧ Prepared s chunk r t ∧
      Delivered cfg t r out := by
  obtain ⟨wire,prior,bad | ⟨r,t,step,prepared,response⟩⟩ := (feed_iff installed).mp h
  · obtain ⟨_,_,eq⟩ := bad
    contradiction
  exact ⟨wire,r,t,prior,step,prepared,response.delivered⟩

/-! ## What a connection keeps (Plan.md §4.1 S-6) -/

/-- The session is small, and so are the batch that is being written and the bytes that were read during it. -/
structure State.Small (s : State σ α μ lim) : Prop where
  private mk ::
  private session : s.session.Small
  private batch : s.bytes.size ≤ lim.displayReply
  private staged : s.staged.size ≤ lim.displayReply

/-- The bounds in terms of the proof interface. -/
theorem State.Small.bounds (h : s.Small) :
    (∀ wire, s.SessionIs wire → wire.Small) ∧
      ∀ bytes offset staged ending, s.Storage bytes offset staged ending →
        bytes.size ≤ lim.displayReply ∧ staged.size ≤ lim.displayReply :=
  ⟨fun _ same => same ▸ h.session,fun _ _ _ _ view => ⟨view.1 ▸ h.batch,view.2.2.1 ▸ h.staged⟩⟩

/-- A new connection. -/
theorem start_small {uid : UInt32} (ok : start lim cfg uid = .ok s) : s.Small := by
  simp only [start,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i first
  cases ok
  exact ⟨(Session.start_small first).1,(Session.start_small first).2,Nat.zero_le _⟩

private theorem send_small {wire : Session.State lim} {req : Request} {w : Session.Write lim} (h : wire.Small)
    (ok : send wire req = .ok w) : w.state.Small := by
  cases req with
  | call => exact Session.State.call_small h ok
  | resolve => exact Session.State.resolve_small h ok
  | subscribe => exact Session.State.subscribe_small h ok
  | unsubscribe => exact Session.State.unsubscribe_small h ok
  | signal => exact Session.State.emit_small h ok

private theorem batch_small {d : Decision σ μ} {reply : ByteArray} (h : s.Small)
    (ok : decideBatch s d reply = .ok out) : out.state.Small := by
  rw [decideBatch_eq] at ok
  simp only [bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i first
  split at ok <;> try contradiction
  rename_i loop
  cases ok
  have done := Nested.loop_ok (fun _ (a : ByteArray × Session.State lim × σ) =>
      a.1.size ≤ lim.displayReply ∧ a.2.1.Small)
    (by exact ⟨(Limits.check_eq_ok_iff ..).mp first,h.session⟩) (by
      intro front cmd a t _ h step
      simp only [bind,Except.bind,pure,Except.pure] at step
      repeat' first | contradiction | split at step
      all_goals
        cases step
        refine ⟨_,rfl,?_⟩
      · exact ⟨h.1,Session.State.cancel_small h.2 (by assumption)⟩
      · exact ⟨h.1,Session.State.expose_small h.2 (by assumption)⟩
      · rename_i sent _ _ room
        have room : _ ≤ lim.displayReply := (Limits.check_eq_ok_iff ..).mp room
        exact ⟨by rw [ByteArray.size_append]; exact room,send_small h.2 sent⟩) loop
  exact ⟨done.2,done.1,h.staged⟩

private theorem fed_small {chunk : ByteArray} (h : s.Small) (ok : feed s chunk = .ok out) : out.state.Small := by
  simp only [feed,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i r fed
  have wire := Session.State.feed_small h.session fed
  repeat' first | contradiction | split at ok
  all_goals first
    | (refine batch_small ?_ ok; exact ⟨wire,h.batch,Nat.zero_le _⟩)
    | (cases ok; exact ⟨wire,h.batch,Nat.zero_le _⟩)
    | (cases ok; exact ⟨wire,(Limits.check_eq_ok_iff ..).mp (by assumption),Nat.zero_le _⟩)

/-- Every step of the pump. -/
theorem step_small {i : Input α} (h : s.Small) (ok : step s i = .ok out) : out.state.Small := by
  simp only [step,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  cases i with
  | written =>
    simp only at ok
    repeat' first | contradiction | split at ok
    all_goals cases ok
    · exact ⟨h.session,Nat.zero_le _,h.staged⟩
    · exact {h with}
  | read chunk =>
    simp only at ok
    split at ok <;> try contradiction
    rename_i fits
    split at ok
    · cases ok
      refine ⟨h.session,h.batch,?_⟩
      have few : chunk.size ≤ s.readLimit := by
        simp only [Bool.or_eq_true,decide_eq_true_eq,not_or] at fits
        omega
      have own := h.staged
      have total : s.staged.size ≤ s.buffered := Nat.le_add_left ..
      have limit : s.readLimit ≤ lim.displayReply - s.buffered := by
        unfold State.readLimit
        split
        · exact Nat.zero_le _
        · exact Nat.min_le_right ..
      dsimp only
      rw [ByteArray.size_append]
      omega
    · exact fed_small h ok
  | pump =>
    simp only at ok
    split at ok <;> try contradiction
    exact fed_small h ok
  | application =>
    simp only at ok
    repeat' first | contradiction | split at ok
    exact batch_small h ok
  | eof =>
    simp only at ok
    split at ok <;> try contradiction
    cases ok
    exact {h with}

end LeanGtk.DBus.Pump
