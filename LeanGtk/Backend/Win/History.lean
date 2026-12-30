import LeanGtk.App.NativeHistory
import LeanGtk.App.SingleHistory
import LeanGtk.Backend.Win.Backend

/-! # Win32 runtime history links (Plan.md §4.10–11, review/PLAN.md §3c)

A platform call can stage geometry, change focus or enqueue a delivered
message before a budget, then restore the old drawing target afterwards.
Record the actual runtime entry between these boundaries. The unchanged
host projections suffice for replay across both boundaries.
-/
namespace LeanGtk.Win.Backend.History

open LeanGtk.Backend Runtime.History

variable {σ μ ε ρ : Type} {lim : Limits}

/-- The induction hypotheses for a launched Win32 session. The ordered
command identity counts the private retry suffix exactly once. -/
structure Ready (p : Program σ μ ε ρ) (mode : Runtime.Mode μ) (epoch : Instant)
    (s : State σ μ ε ρ lim) (last : HostOutput μ ε)
    (entries : List (Entry σ μ ε ρ lim)) : Prop where
  configured : Configured p mode epoch s
  stored : Stored s last
  buffered : Buffered s
  aligned : Aligned s.runtime (entries.flatMap Entry.actions)
  actual : ∀ entry ∈ entries, entry.Actual mode p
  ordered : entries.flatMap Entry.decided ++ last.retryCommands =
    p.init.2 ++ entries.flatMap (Entry.created mode p)

/-- The original report and the backend-visible projection share one
runtime call. Record its exact input source and any geometry rollback. -/
structure Edge (p : Program σ μ ε ρ) (mode : Runtime.Mode μ)
    (s : State σ μ ε ρ lim) (last : HostOutput μ ε)
    (op : Operation μ ρ) (r : State σ μ ε ρ lim × Output μ ε)
    (entry : Entry σ μ ε ρ lim) : Prop where
  result : op.run s = .ok r
  call : entry.Actual mode p
  suffix : entry.commands = last.retryCommands
  continuation : Runtime.continuation (ρ := ρ) s.runtime last = none ∨
    op = .step .pump ∧ Runtime.continuation s.runtime last = some entry.input
  staged : ∃ b, Admitted s op b entry.input ∧ entry.prior = b.runtime ∧
    Committed b entry.result entry.output r ∧ Restored b entry.result entry.output r.1.runtime
  native : ∀ raw, entry.input = .native raw → Source lim op raw
  route : entry.prior.host.route.activation = s.runtime.host.route.activation
  clock : entry.prior.host.clock = s.runtime.host.clock
  installed : r.1.runtime.host = entry.result.host
  exported : Exported entry.output r.2

variable {s : State σ μ ε ρ lim} {p : Program σ μ ε ρ} {mode : Runtime.Mode μ}
  {epoch : Instant} {last out : HostOutput μ ε} {r : State σ μ ε ρ lim × Output μ ε}
  {cfg : Config μ lim} {bytes : ByteArray} {op : Operation μ ρ}
  {entries : List (Entry σ μ ε ρ lim)} {entry : Entry σ μ ε ρ lim}

/-- Initialize directly from the program's start budget and the decoded
geometry. The resulting singleton is a runtime run even if later platform
staging prevents the full backend trace from being one. -/
theorem Ready.start (ok : Backend.start p cfg bytes mode epoch = .ok r) :
    ∃ config decoder out, Geometry cfg bytes decoder config ∧
      Exported out r.2 ∧
      let first : Entry σ μ ε ρ lim := ⟨seed config p.init.1,.pump,p.init.2,r.1.runtime,out⟩
      Run p config mode p.init.1 p.init.2 r.1.runtime out [first] ∧
      Ready p mode epoch r.1 out [first] := by
  obtain ⟨config,b,rt,out,geometry,init,_,clean,commit,installed,stored,post,report⟩ := launch ok
  obtain ⟨same,buffered⟩ := clean.initial commit post
  rw [← same] at init
  have run := Run.startWith p config mode init
  exact ⟨config,b.decoder,out,geometry,report,run,installed,stored,buffered,
    run.aligned,fun _ mem => run.actual mem,run.ordered⟩

/-- Lift every successful operation to an actual runtime entry and preserve
activation replay, synchronization and ordered command accounting. -/
theorem Ready.step (prior : Ready p mode epoch s last entries) (ok : op.run s = .ok r) :
    ∃ entry, Edge p mode s last op r entry ∧
      Ready p mode epoch r.1 entry.output (entries ++ [entry]) := by
  obtain ⟨b,i,rt,out,admission,work,route,clock,call,commit,cfg,saved,post,report⟩ :=
    Operation.budget ok prior.configured prior.stored
  obtain ⟨buffered,native⟩ := admission.events prior.stored prior.buffered
  let entry : Entry σ μ ε ρ lim := ⟨b.runtime,i,last.retryCommands,rt,out⟩
  have actual : entry.Actual mode p := call
  have aligned : Aligned b.runtime (entries.flatMap Entry.actions) := by
    constructor
    · rw [route,prior.aligned.ledger]
    · rw [route,clock,prior.aligned.sync]
  have updated := aligned.step call
  refine ⟨entry,⟨ok,actual,rfl,work,⟨b,admission,rfl,commit,post⟩,
    native,route,clock,post.host,report⟩,cfg,saved,commit.buffered buffered,?_,?_,?_⟩
  · simp only [List.flatMap_append,List.flatMap_singleton]
    constructor
    · rw [post.host]; exact updated.ledger
    · rw [post.host]; exact updated.sync
  · intro e mem
    rcases List.mem_append.mp mem with old | here
    · exact prior.actual _ old
    cases List.mem_singleton.mp here
    exact actual
  · simp only [List.flatMap_append,List.flatMap_singleton]
    rw [List.append_assoc,actual.commands,← List.append_assoc]
    change (entries.flatMap Entry.decided ++ last.retryCommands) ++ _ = _
    rw [prior.ordered,List.append_assoc]

/-- The host used by the actual step sees the same history as the backend
immediately before staging. -/
theorem Edge.aligned (edge : Edge p mode s last op r entry)
    (prior : Ready p mode epoch s last entries) :
    Aligned entry.prior (entries.flatMap Entry.actions) := by
  constructor
  · rw [edge.route,prior.aligned.ledger]
  · rw [edge.route,edge.clock,prior.aligned.sync]

/-- The loop receives the original ordered records and validated events,
including repeated identical commands. -/
theorem Exported.records {report : Output μ ε} (h : Exported out report) :
    ∃ visible, report.outputs = #[visible] ∧ visible.records = out.records ∧
      visible.events = out.events ∧ visible.cancelTasks = out.cancelTasks ∧
      visible.retryCommands = [] ∧ visible.retry = [] := by
  obtain ⟨_,one,_⟩ := h
  exact ⟨_,one,rfl,rfl,rfl,rfl,rfl⟩

/-- A decoded source consumed an entire Win32 record and lies in the
range allowed by the backend limits. This says nothing about its physical origin. -/
theorem Decoded.valid {raw : RawEvent} (source : Decoded lim raw) :
    raw.InRange lim ∧ ∃ b, b.size = 136 ∧ b.size ≤ lim.displayReply ∧ Event.Consumed b ∧
      ∃ before result, Event.decode lim before b = .ok result ∧ raw ∈ result.events := by
  obtain ⟨before,b,result,h,mem⟩ := source
  obtain ⟨size,bound,consumed,_,_,valid,_⟩ := Event.decode_ok h
  exact ⟨valid _ mem,b,size,bound,consumed,before,result,h,mem⟩

/-- The current permission ledger is replay of the exact runtime budgets
followed by the checked clock conversion. A rollback, overflow or
inactive window cannot pass this check. -/
theorem Ready.permission (prior : Ready p mode epoch s last entries)
    {sample : Instant} {clock : Mac.Transfer.Clock lim}
    (ok : s.permission sample = .ok clock) :
    s.runtime.closed = false ∧ s.runtime.closing = false ∧
    epoch + s.runtime.host.clock.now ≤ sample ∧ sample ≤ 0xffffffffffffffff ∧
    clock.epoch = epoch ∧ clock.ledger = Activation.Trace.replay lim
      (entries.flatMap Entry.actions ++ [.clock (sample - epoch)]) := by
  rw [prior.configured.permission] at ok
  simp only [Mac.Transfer.clock,Mac.Transfer.sample,bind,Except.bind,pure,Except.pure,
    throw,throwThe,MonadExceptOf.throw] at ok
  split at ok
  · contradiction
  rename_i active
  split at ok
  · contradiction
  rename_i valid
  cases ok
  simp only [Bool.or_eq_true,not_or,Bool.not_eq_true,decide_eq_true_eq] at active valid
  refine ⟨active.1.1,active.1.2,Nat.le_of_not_lt active.2,Nat.le_of_not_lt valid.2,rfl,?_⟩
  rw [Activation.Trace.append,← prior.aligned.ledger]
  rfl

/-! ## Initialized executions and their runtime transcripts -/

/-- Actual backend executions. The first error is terminal, including
failure of the initial geometry. -/
inductive Execution (p : Program σ μ ε ρ) (cfg : Config μ lim) (mode : Runtime.Mode μ)
    (epoch : Instant) (bytes : ByteArray) : List (Operation μ ρ) →
    Result (State σ μ ε ρ lim × Output μ ε) → Prop where
  | start {result} : Backend.start p cfg bytes mode epoch = result →
      Execution p cfg mode epoch bytes [] result
  | next {ops previous op result} :
      Execution p cfg mode epoch bytes ops (.ok previous) → Operation.run previous.1 op = result →
      Execution p cfg mode epoch bytes (ops ++ [op]) result

/-- Evidence retained for successful calls, including the pre-redaction
output, exact intermediate state, and predecessor of every noninitial step. -/
inductive Recorded (p : Program σ μ ε ρ) (cfg : Config μ lim) (mode : Runtime.Mode μ)
    (epoch : Instant) (bytes : ByteArray) : List (Operation μ ρ) →
    State σ μ ε ρ lim × Output μ ε → List (Entry σ μ ε ρ lim) → HostOutput μ ε → Prop where
  | start {config decoder r out} :
      Backend.start p cfg bytes mode epoch = .ok r → Geometry cfg bytes decoder config →
      Exported out r.2 →
      Run p config mode p.init.1 p.init.2 r.1.runtime out
        [⟨seed config p.init.1,.pump,p.init.2,r.1.runtime,out⟩] →
      Ready p mode epoch r.1 out [⟨seed config p.init.1,.pump,p.init.2,r.1.runtime,out⟩] →
      Recorded p cfg mode epoch bytes [] r [⟨seed config p.init.1,.pump,p.init.2,r.1.runtime,out⟩] out
  | next {ops previous entries last op r entry} :
      Recorded p cfg mode epoch bytes ops previous entries last →
      Edge p mode previous.1 last op r entry →
      Ready p mode epoch r.1 entry.output (entries ++ [entry]) →
      Recorded p cfg mode epoch bytes (ops ++ [op]) r (entries ++ [entry]) entry.output

variable {ops : List (Operation μ ρ)} {previous : State σ μ ε ρ lim × Output μ ε}

/-- Recover the private work, command history and synchronized activation ledger. -/
theorem Recorded.ready (run : Recorded p cfg mode epoch bytes ops r entries out) :
    Ready p mode epoch r.1 out entries := by
  cases run <;> assumption

/-- The final output is always the exported projection of the final runtime turn. -/
theorem Recorded.exported (run : Recorded p cfg mode epoch bytes ops r entries out) :
    Exported out r.2 := by
  cases run with
  | start _ _ h _ _ => exact h
  | next _ edge _ => exact edge.exported

/-- Recorded evidence projects to an execution of the real backend. -/
theorem Recorded.execution (run : Recorded p cfg mode epoch bytes ops r entries out) :
    Execution p cfg mode epoch bytes ops (.ok r) := by
  induction run with
  | start ok _ _ _ _ => exact .start ok
  | next _ edge _ ih => exact .next ih edge.result

/-- Incremental projection for drivers that interleave backend calls and
external work. The caller supplies only a successful production return. -/
theorem Recorded.extend (run : Recorded p cfg mode epoch bytes ops previous entries last)
    (ok : op.run previous.1 = .ok r) :
    ∃ entry, Edge p mode previous.1 last op r entry ∧
      Recorded p cfg mode epoch bytes (ops ++ [op]) r (entries ++ [entry]) entry.output := by
  obtain ⟨e,h,next⟩ := run.ready.step ok
  exact ⟨e,h,.next run h next⟩

/-- Every successful execution has this transcript. -/
theorem Execution.record (run : Execution p cfg mode epoch bytes ops (.ok r)) :
    ∃ entries out, Recorded p cfg mode epoch bytes ops r entries out := by
  generalize eq : Except.ok r = result at run
  induction run generalizing r with
  | start ok =>
    obtain ⟨_,_,_,geometry,report,first,ready⟩ := Ready.start (ok.trans eq.symm)
    exact ⟨_,_,.start (ok.trans eq.symm) geometry report first ready⟩
  | next _ ok ih =>
    obtain ⟨_,_,prior⟩ := ih rfl
    obtain ⟨_,_,after⟩ := prior.extend (ok.trans eq.symm)
    exact ⟨_,_,after⟩

/-- A failing operation contributes no runtime output or new handoff.
Its last successful prefix retains a complete replay. -/
theorem Execution.failure {err : Error} (run : Execution p cfg mode epoch bytes ops (.error err)) :
    (ops = [] ∧ Backend.start p cfg bytes mode epoch = .error err) ∨
    ∃ pre previous entries last op, ops = pre ++ [op] ∧
      Recorded p cfg mode epoch bytes pre previous entries last ∧
      Operation.run previous.1 op = .error err := by
  cases run with
  | start h => exact .inl ⟨rfl,h⟩
  | next prior h =>
    obtain ⟨_,_,recorded⟩ := prior.record
    exact .inr ⟨_,_,_,_,_,rfl,recorded,h⟩

/-- Identify the exact earlier prefix, input bytes and pre-decode state.
Repeated identical byte records need not be unique. -/
def FromRecord (p : Program σ μ ε ρ) (cfg : Config μ lim) (mode : Runtime.Mode μ)
    (epoch : Instant) (bytes : ByteArray) (ops : List (Operation μ ρ)) (raw : RawEvent) : Prop :=
  ∃ pre b post before result, ops = pre ++ .step (.display b) :: post ∧
    Execution p cfg mode epoch bytes pre (.ok before) ∧
    Event.decode lim before.1.decoder b = .ok result ∧ raw ∈ result.events

private def Origin (p : Program σ μ ε ρ) (cfg : Config μ lim) (mode : Runtime.Mode μ)
    (epoch : Instant) (bytes : ByteArray) (ops : List (Operation μ ρ)) (raw : RawEvent) : Prop :=
  (∃ event, raw = .window event) ∨ (∃ text, raw = .text text) ∨
    FromRecord p cfg mode epoch bytes ops raw

private theorem Origin.extend {raw : RawEvent}
    (h : Origin p cfg mode epoch bytes ops raw) (op : Operation μ ρ) :
    Origin p cfg mode epoch bytes (ops ++ [op]) raw := by
  rcases h with window | text | ⟨pre,b,post,s,d,rfl,prior,decoded,mem⟩
  · exact .inl window
  · exact .inr (.inl text)
  exact .inr (.inr ⟨pre,b,post ++ [op],s,d,by simp,prior,decoded,mem⟩)

private theorem Recorded.origin (run : Recorded p cfg mode epoch bytes ops r entries out) :
    Tail r.1 (Origin p cfg mode epoch bytes ops) ∧
    ∀ e ∈ entries, ∀ raw, e.input = .native raw → Origin p cfg mode epoch bytes ops raw := by
  induction run with
  | start ok _ _ _ _ =>
    obtain ⟨_,_,_,_,_,_,_,clean,commit,_⟩ := launch ok
    refine ⟨commit.tail (clean.tail _),?_⟩
    intro e mem raw native
    cases List.mem_singleton.mp mem
    contradiction
  | @next earlier prev past last action next entry prior edge _ ih =>
    obtain ⟨b,admitted,_,commit,_⟩ := edge.staged
    have extended := ih.1.map (fun _ source => source.extend action)
    have decoded : ∀ record result, action = .step (.display record) →
        Event.decode lim prev.1.decoder record = .ok result →
        ∀ raw ∈ result.events, Origin p cfg mode epoch bytes (earlier ++ [action]) raw := by
      rintro record result rfl h raw mem
      exact .inr (.inr ⟨earlier,record,[],prev,result,rfl,prior.execution,h,mem⟩)
    obtain ⟨queue,now⟩ := admitted.tail prior.ready.stored extended
      (fun x => .inl ⟨x,rfl⟩) (fun x => .inr (.inl ⟨x,rfl⟩)) decoded
    refine ⟨commit.tail queue,?_⟩
    intro e mem raw native
    rcases List.mem_append.mp mem with old | here
    · exact (ih.2 e old raw native).extend _
    cases List.mem_singleton.mp here
    exact now raw native

/-- No event of a pointer that this backend gives to the program has a stamp (`Event.decode_unstamped`), also
none that waits. So the clock of Windows measures no tap and no gesture. -/
def Unstamped (raw : RawEvent) : Prop := ∀ q, raw = .pointer q → q.gestureTimeMs = none

theorem Recorded.unstamped (run : Recorded p cfg mode epoch bytes ops r entries out) :
    Tail r.1 Unstamped ∧ ∀ e ∈ entries, ∀ raw, e.input = .native raw → Unstamped raw := by
  induction run with
  | start ok _ _ _ _ =>
    obtain ⟨_,_,_,_,_,_,_,clean,commit,_⟩ := launch ok
    refine ⟨commit.tail (clean.tail _),fun e mem raw native => ?_⟩
    cases List.mem_singleton.mp mem
    contradiction
  | @next earlier prev past last action next entry prior edge _ ih =>
    obtain ⟨b,admitted,_,commit,_⟩ := edge.staged
    obtain ⟨queue,now⟩ := admitted.tail prior.ready.stored ih.1 (fun _ _ no => by cases no) (fun _ _ no => by cases no)
      fun _ result _ read raw mem q eq => Event.decode_unstamped read q (eq ▸ mem)
    refine ⟨commit.tail queue,fun e mem raw native => ?_⟩
    rcases List.mem_append.mp mem with old | here
    · exact ih.2 e old raw native
    cases List.mem_singleton.mp here
    exact now raw native

private theorem genuine_raw {stream : Validator.State} {raw : RawEvent} {event : Event}
    (mem : event ∈ (Validator.run lim stream [raw]).events)
    (genuine : Activation.genuine event = true) : event.raw = raw.clamp lim := by
  change event ∈ (Validator.step lim stream raw).events.reverse.reverse at mem
  rw [List.reverse_reverse] at mem
  have cancel (h : event ∈ Validator.cancelPinch lim stream) : False := by
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    simp [Activation.genuine] at genuine
  have repair (h : event ∈ Validator.repairs lim stream) : False := by
    simp only [Validator.repairs,List.mem_append] at h
    rcases h with (left | middle) | right
    · exact cancel left
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp middle
      simp [Activation.genuine,Validator.repair] at genuine
    split at right
    · cases List.mem_singleton.mp right
      simp [Activation.genuine,Validator.repair] at genuine
    cases right
  unfold Validator.step at mem
  dsimp only at mem
  split at mem
  · rcases List.mem_append.mp mem with synthetic | h
    · exact (repair synthetic).elim
    cases List.mem_singleton.mp h
    rfl
  split at mem
  · cases List.mem_singleton.mp mem
    rfl
  unfold Validator.State.refuse at mem
  repeat' split at mem
  all_goals first | cases mem | skip
  rcases List.mem_append.mp mem with synthetic | h
  · exact (cancel synthetic).elim
  cases List.mem_singleton.mp h
  rfl

variable {pre post : List (Entry σ μ ε ρ lim)} {token : UserActivation} {time : Instant}

/-- The last entry is the actual runtime call between its staged input and
the final committed host. The initial entry has the empty action prefix. -/
theorem Recorded.latest (run : Recorded p cfg mode epoch bytes ops r entries out) :
    ∃ pre e, entries = pre ++ [e] ∧ e.output = out ∧ r.1.runtime.host = e.result.host ∧
      Aligned e.prior (pre.flatMap Entry.actions) ∧ e.Actual mode p := by
  cases run with
  | start _ _ _ first _ => exact ⟨[],_,rfl,rfl,rfl,Aligned.seed _ _,first.actual (by simp)⟩
  | next prior edge _ =>
    exact ⟨_,_,rfl,rfl,edge.installed,edge.aligned prior.ready,edge.call⟩

/-- Cut back to the exact output position, preserving all operation indices.
The initial budget has no preceding operation. -/
theorem Recorded.position (run : Recorded p cfg mode epoch bytes ops r entries out)
    (split : entries = pre ++ entry :: post) :
    ∃ left right current, ops = left ++ right ∧ right.length = post.length ∧
      Recorded p cfg mode epoch bytes left current (pre ++ [entry]) entry.output ∧
      current.1.runtime.host = entry.result.host := by
  induction run generalizing post with
  | @start config decoder start out ok geometry report first ready =>
    have single := List.append_eq_singleton_iff.mp split.symm
    rcases single with ⟨rfl,same⟩ | ⟨_,bad⟩
    rotate_left
    · cases bad
    obtain ⟨rfl,rfl⟩ := List.cons.inj same
    exact ⟨[],[],start,rfl,rfl,.start ok geometry report first ready,rfl⟩
  | @next earlier prev past last action next e prior edge ready ih =>
    rcases List.eq_nil_or_concat post with rfl | ⟨rest,k,rfl⟩
    · obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp split
      exact ⟨_,[],next,(List.append_nil _).symm,rfl,.next prior edge ready,edge.installed⟩
    rw [List.concat_eq_append,← List.cons_append,← List.append_assoc] at split
    obtain ⟨earlierEq,rfl⟩ := List.append_singleton_inj.mp split
    obtain ⟨left,right,current,rfl,len,before,host⟩ := ih earlierEq
    exact ⟨left,right ++ [action],current,by simp,by simp [len],before,host⟩

/-- A mint with a specific validated batch and the earlier decoder call
that supplied its raw event, even across buffered tails and retries. -/
def Gesture (p : Program σ μ ε ρ) (cfg : Config μ lim) (mode : Runtime.Mode μ)
    (epoch : Instant) (bytes : ByteArray) (ops : List (Operation μ ρ))
    (entries : List (Entry σ μ ε ρ lim)) (token : UserActivation) (time : Instant) : Prop :=
  ∃ pre e post raw before event after, entries = pre ++ e :: post ∧
    e.input = .native raw ∧ e.output.events = (Validator.run lim e.prior.host.route.stream [raw]).events ∧
    Validator.Valid lim e.prior.host.route.stream e.output.events
      (Runtime.receiveInput p e.prior e.input).state.route.stream ∧
    e.output.events = before ++ event :: after ∧ Activation.genuine event = true ∧
    event.raw = raw.clamp lim ∧
    (∃ left right current, ops = left ++ right ∧ right.length = post.length ∧
      Recorded p cfg mode epoch bytes left current (pre ++ [e]) e.output ∧
      FromRecord p cfg mode epoch bytes left raw) ∧
    let prior := Activation.Trace.replay lim (pre.flatMap Entry.actions ++
      .clock e.prior.host.clock.now :: before.map Activation.Trace.Action.input)
    (prior.observe event).2 = some token ∧ prior.now = time

/-- Forget decoder details to recover the single-runtime validation statement. -/
theorem Gesture.validated (g : Gesture p cfg mode epoch bytes ops entries token time) :
    ValidatedMint p entries token time := by
  obtain ⟨a,b,c,d,e,f,h,pos,native,events,valid,batch,real,_,_,mint⟩ := g
  exact ⟨a,b,c,d,e,f,h,pos,native,events,valid,batch,real,mint⟩

/-- An issued gesture requires a decoded record at or before its own
position. Synthetic repairs, IME text and direct terminal events cannot mint. -/
theorem Recorded.gesture (run : Recorded p cfg mode epoch bytes ops r entries out)
    (mint : Activation.Trace.Mint lim (entries.flatMap Entry.actions) token time) :
    Gesture p cfg mode epoch bytes ops entries token time := by
  obtain ⟨left,event,right,whole,genuine,hit,stamp⟩ := mint
  obtain ⟨pre,e,post,front,back,split,localEq,before,_⟩ :=
    Activation.Trace.split_occurrence Entry.actions entries left right (.input event) whole
  have ok := run.ready.actual e (by rw [split]; simp)
  unfold Entry.Actual at ok
  have eq := step_position mode p e.prior e.input e.commands
    (pre := front) (post := back) (e := event)
  rw [ok] at eq
  obtain ⟨raw,batch,after,native,events,valid,pos,head,_⟩ := eq localEq
  rw [before,head] at hit stamp
  have actual := genuine_raw (lim := lim) (stream := e.prior.host.route.stream)
    (raw := raw) (by rw [← events,pos]; simp) genuine
  refine ⟨pre,e,post,raw,batch,event,after,split,native,events,valid,pos,genuine,actual,?_,hit,stamp⟩
  obtain ⟨earlier,later,current,order,len,prior,_⟩ := run.position split
  refine ⟨_,_,_,order,len,prior,?_⟩
  rcases prior.origin.2 e (by simp) raw native with ⟨window,rfl⟩ | ⟨text,rfl⟩ | source
  · cases window <;> simp [Activation.genuine,actual,RawEvent.clamp] at genuine
  · simp [Activation.genuine,actual,RawEvent.clamp] at genuine
  exact source

variable {receipt : Commands.Receipt μ ε} {request : Privileged}
  {before after : List (Commands.Receipt μ ε)} {visible : HostOutput μ ε}

/-- Exact acceptance at any backend boundary. The right side requires
a decoder witness and a genuine validated event in this execution. -/
theorem Recorded.accepts_iff (run : Recorded p cfg mode epoch bytes ops r entries out)
    (token : UserActivation) :
    r.1.runtime.host.route.activation.accepts lim token = true ↔
      ∃ t, Gesture p cfg mode epoch bytes ops entries token t ∧
        t ≤ r.1.runtime.host.clock.now ∧ r.1.runtime.host.clock.now ≤ t + lim.activationWindow := by
  rw [← run.ready.aligned.sync,run.ready.aligned.ledger,Activation.Trace.accepts_iff_mint]
  exact ⟨fun ⟨t,mint,live⟩ => ⟨t,run.gesture mint,live⟩,
    fun ⟨t,gesture,live⟩ => ⟨t,gesture.validated.mint,live⟩⟩

/-- Position of an exported privileged command, counting previous refusals
and excluding field tickets. No later activity is used to justify this output. -/
theorem Recorded.privileged (run : Recorded p cfg mode epoch bytes ops r entries out)
    (report : r.2.outputs = #[visible]) (pos : visible.records = before ++ receipt :: after)
    (req : receipt.request = .privileged token request) :
    receipt.command = Cmd.guarded token request ∧ receipt.command.check = .ok () ∧
    r.1.runtime.host.route.activation.accepts lim token = true ∧
    (∃ t, Gesture p cfg mode epoch bytes ops entries token t ∧
      t ≤ r.1.runtime.host.clock.now ∧ r.1.runtime.host.clock.now ≤ t + lim.activationWindow) ∧
    ∃ pre e, entries = pre ++ [e] ∧ e.output = out ∧ out.records = before ++ receipt :: after ∧
      (issueLedger e.prior e.input).accepts lim token = true ∧
      p.init.2 ++ entries.flatMap (Entry.created mode p) =
        (pre.flatMap Entry.decided ++ (Commands.commanded before).map Commands.Receipt.command) ++
        Cmd.guarded token request ::
          ((Commands.commanded after).map Commands.Receipt.command ++ out.retryCommands) := by
  obtain ⟨o,one,records,_⟩ := run.exported.records
  rw [report] at one
  cases one
  obtain ⟨earlier,e,split,output,host,aligned,actual⟩ := run.latest
  have localPos := (congrArg HostOutput.records output).trans (records.symm.trans pos)
  unfold Entry.Actual at actual
  have issued := step_privileged mode p e.prior e.input e.commands receipt
  have sync := step_sync mode p e.prior e.input e.commands aligned.sync
  rw [actual] at issued sync
  obtain ⟨cmd,checked,live,_⟩ := issued (by rw [localPos]; simp) req
  have accepted : r.1.runtime.host.route.activation.accepts lim token = true := by
    rw [host]
    exact (sync.2 token).mpr live
  refine ⟨cmd,checked,accepted,(run.accepts_iff token).mp accepted,
    earlier,e,split,output,records.symm.trans pos,live,?_⟩
  have localEq : e.decided = (Commands.commanded before).map Commands.Receipt.command ++
      Cmd.guarded token request :: (Commands.commanded after).map Commands.Receipt.command := by
    simp [Entry.decided,Commands.commanded,localPos,List.filter_append,req,Commands.Request.ticket?,cmd]
  rw [← run.ready.ordered,split,List.flatMap_append,List.flatMap_singleton,localEq]
  simp only [List.append_assoc,List.cons_append]

/-- A successful recheck recovers the same original mint without treating
the clock sample as a new event. The native deadline is absolute and inclusive. -/
theorem Recorded.authorize (run : Recorded p cfg mode epoch bytes ops r entries out)
    {sample : Instant} {clock : Mac.Transfer.Clock lim} {expires : UInt64}
    (permission : r.1.permission sample = .ok clock)
    (checked : clock.authorize receipt token request = .ok expires) :
    ∃ time, Gesture p cfg mode epoch bytes ops entries token time ∧
      epoch + time ≤ sample ∧ sample ≤ expires.toNat ∧
      expires.toNat = epoch + (time + lim.activationWindow) := by
  obtain ⟨_,_,active,_,epochEq,ledger⟩ := run.ready.permission permission
  obtain ⟨t,stored,lower,upper,deadline⟩ := clock.authorize_recorded _ _ _ _ checked
  rw [epochEq] at deadline
  rw [ledger] at stored lower upper
  have h := Activation.Trace.clock lim (entries.flatMap Entry.actions) (sample - epoch)
  have mint := Activation.Trace.recorded (h.2.2 _ _ stored)
  rw [h.1,← run.ready.aligned.ledger,run.ready.aligned.sync] at lower upper
  have bound : r.1.runtime.host.clock.now ≤ sample - epoch := by
    exact Nat.le_sub_of_add_le (Nat.add_comm _ _ ▸ active)
  rw [Nat.max_eq_right bound] at lower upper
  have start : epoch + t ≤ sample := by
    rw [Nat.add_comm]
    exact Nat.add_le_of_le_sub (Nat.le_trans (Nat.le_add_right _ _) active) lower
  have stop : sample ≤ expires.toNat := by
    rw [deadline,Nat.add_comm]
    exact Nat.sub_le_iff_le_add.mp upper
  exact ⟨t,run.gesture mint,start,stop,deadline⟩

/-- Public end-to-end backend consequence for a command at its native
recheck. A caller supplies observations of the actual calls and their outputs. -/
theorem Execution.handoff (run : Execution p cfg mode epoch bytes ops (.ok r))
    (report : r.2.outputs = #[visible]) (pos : visible.records = before ++ receipt :: after)
    (req : receipt.request = .privileged token request)
    {sample : Instant} {clock : Mac.Transfer.Clock lim} {expires : UInt64}
    (permission : r.1.permission sample = .ok clock)
    (checked : clock.authorize receipt token request = .ok expires) :
    receipt.command = Cmd.guarded token request ∧ receipt.command.check = .ok () ∧
    ∃ entries out time, Recorded p cfg mode epoch bytes ops r entries out ∧
      Gesture p cfg mode epoch bytes ops entries token time ∧
      time ≤ r.1.runtime.host.clock.now ∧ r.1.runtime.host.clock.now ≤ time + lim.activationWindow ∧
      epoch + time ≤ sample ∧ sample ≤ expires.toNat ∧
      expires.toNat = epoch + (time + lim.activationWindow) := by
  obtain ⟨_,_,history⟩ := run.record
  obtain ⟨cmd,payload,_,⟨t,g,lo,hi⟩,_⟩ := history.privileged report pos req
  obtain ⟨time,gesture,live⟩ := history.authorize permission checked
  cases g.validated.mint.same_time gesture.validated.mint
  exact ⟨cmd,payload,_,_,t,history,g,lo,hi,live⟩

/-- Invert any occurrence in the history, even after expiry or shutdown.
The command sequence includes the exact later decisions and the remaining
retry suffix. Only the prefix up to the receipt can supply the gesture. -/
theorem Recorded.receipt_position (run : Recorded p cfg mode epoch bytes ops r entries out)
    (split : entries = pre ++ entry :: post)
    (position : entry.output.records = before ++ receipt :: after)
    (req : receipt.request = .privileged token request) :
    receipt.command = Cmd.guarded token request ∧ receipt.command.check = .ok () ∧
    p.init.2 ++ entries.flatMap (Entry.created mode p) =
      (pre.flatMap Entry.decided ++ (Commands.commanded before).map Commands.Receipt.command) ++
      Cmd.guarded token request ::
        ((Commands.commanded after).map Commands.Receipt.command ++
          post.flatMap Entry.decided ++ out.retryCommands) ∧
    ∃ left right current time, ops = left ++ right ∧ right.length = post.length ∧
      Recorded p cfg mode epoch bytes left current (pre ++ [entry]) entry.output ∧
      Gesture p cfg mode epoch bytes left (pre ++ [entry]) token time ∧
      time ≤ entry.result.host.clock.now ∧
      entry.result.host.clock.now ≤ time + lim.activationWindow := by
  obtain ⟨left,right,current,order,len,earlier,host⟩ := run.position split
  obtain ⟨_,report,records,_⟩ := earlier.exported.records
  obtain ⟨cmd,checked,_,⟨time,gesture,lo,hi⟩,_⟩ :=
    earlier.privileged report (records.trans position) req
  rw [host] at lo hi
  refine ⟨cmd,checked,?_,left,right,current,time,order,len,earlier,gesture,lo,hi⟩
  have localEq : entry.decided = (Commands.commanded before).map Commands.Receipt.command ++
      Cmd.guarded token request :: (Commands.commanded after).map Commands.Receipt.command := by
    simp [Entry.decided,Commands.commanded,position,List.filter_append,req,Commands.Request.ticket?,cmd]
  rw [← run.ready.ordered,split,List.flatMap_append,List.flatMap_cons,localEq]
  simp only [List.append_assoc,List.cons_append]

/-- Positive direction. Every genuine event in the exported batch actually
issues fresh, usable authority, regardless of later events in that batch. -/
theorem Execution.genuine (run : Execution p cfg mode epoch bytes ops (.ok r))
    (report : r.2.outputs = #[visible]) {front back : List Event} {event : Event}
    (pos : visible.events = front ++ event :: back) (real : Activation.genuine event = true) :
    ∃ entries out e raw token time, Recorded p cfg mode epoch bytes ops r entries out ∧
      entries.getLast? = some e ∧ e.input = .native raw ∧ event.raw = raw.clamp lim ∧
      e.prior.host.route.activation.issued ≤ token.serial ∧
      (((front.map Activation.Trace.Action.input).foldl (Activation.Trace.advance lim)
        (e.prior.host.route.activation.tick lim e.prior.host.clock.now)).observe event).2 = some token ∧
      r.1.runtime.host.route.activation.accepts lim token = true ∧
      Gesture p cfg mode epoch bytes ops entries token time := by
  obtain ⟨entries,out,history⟩ := run.record
  obtain ⟨_,one,_,events,_⟩ := history.exported.records
  rw [report] at one
  cases one
  obtain ⟨past,e,split,output,host,aligned,actual⟩ := history.latest
  unfold Entry.Actual at actual
  have step := step_actions mode p e.prior e.input e.commands
  have sync := step_sync mode p e.prior e.input e.commands aligned.sync
  rw [actual] at step sync
  have inputPos := step.2.1.symm.trans ((congrArg HostOutput.events output).trans (events.symm.trans pos))
  have nat : ∃ raw, e.input = .native raw := by
    cases h : e.input <;> simp [h,inputEvents] at inputPos ⊢
  obtain ⟨raw,native⟩ := nat
  rw [native] at sync inputPos
  have presented := (receive_events p e.prior (.native raw)).trans inputPos
  obtain ⟨tok,hit,_,lo,_,_,live,_⟩ := native_mint p e.prior raw front event back presented real
  rw [receive_actions] at live
  have accepted : r.1.runtime.host.route.activation.accepts lim tok = true := by
    rw [host]
    exact (sync.2 tok).mpr live
  have occurrence : event ∈ (Validator.run lim e.prior.host.route.stream [raw]).events := by
    change event ∈ inputEvents e.prior (HostInput.native (ρ := ρ) raw)
    rw [inputPos]
    simp
  obtain ⟨time,gesture,_⟩ := (history.accepts_iff tok).mp accepted
  exact ⟨entries,out,e,raw,tok,time,history,by simp [split],native,
    genuine_raw occurrence real,lo,hit,accepted,gesture⟩

/-! ## What a program can make the window keep (Plan.md §4.1 S-7, review/PLAN.md §7b) -/

/-- After every successful call of a run, what a window in use keeps is within the limits. -/
theorem Execution.fits (run : Execution p cfg mode epoch bytes ops (.ok r)) (use : r.1.running = true) :
    Runtime.Fits r.1.runtime r.1.deferred r.1.leftover := by
  obtain ⟨_,_,recorded⟩ := run.record
  cases recorded with
  | start ok _ _ _ ready =>
    obtain ⟨_,_,_,_,_,_,_,_,commit,_,stored,moved,_⟩ := launch ok
    exact commit.fits stored moved use
  | next _ edge ready =>
    obtain ⟨_,_,_,commit,moved⟩ := edge.staged
    exact commit.fits ready.stored moved use

/-- Every successful operation of a run moves the queue: `Runtime.Native.Feed.Moves`. -/
theorem Execution.moves (run : Execution p cfg mode epoch bytes ops (.ok previous))
    (ok : op.run previous.1 = .ok r) :
    ∃ b i, Admitted previous.1 op b i ∧
      (Runtime.Native.Feed.input i).Moves mode p b.runtime previous.1.deferred r.1.deferred := by
  obtain ⟨_,last,recorded⟩ := run.record
  have ready := recorded.ready
  obtain ⟨b,i,rt,out,admitted,_,_,_,call,_,_,stored,_⟩ := Operation.budget ok ready.configured ready.stored
  refine ⟨b,i,admitted,?_⟩
  have h := Runtime.Native.Feed.run_progress mode p b.runtime previous.1.deferred (.input i)
  have waited : previous.1.deferred = last.retryCommands := ready.stored.1
  have waits : r.1.deferred = out.retryCommands := stored.1
  rw [Runtime.Native.Feed.run_input,waited,call] at h
  rw [waited,waits]
  exact h

end LeanGtk.Win.Backend.History
