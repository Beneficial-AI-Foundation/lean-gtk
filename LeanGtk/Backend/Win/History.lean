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
  route : entry.prior.host.route = s.runtime.host.route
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
    raw.InRange lim ∧ ∃ b, b.size = 128 ∧ b.size ≤ lim.displayReply ∧ Event.Consumed b ∧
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

end LeanGtk.Win.Backend.History
