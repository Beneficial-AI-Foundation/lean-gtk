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

end LeanGtk.DBus.Pump
