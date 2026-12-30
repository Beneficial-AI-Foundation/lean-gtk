import LeanGtk.Backend.Win.History
import LeanGtk.Backend.Win.Loop

/-! # Planned Win32 copies and dialogs (Plan.md §4.11 C-1, review/PLAN.md §3c)

The transfer turn selects a receipt, resamples permission at the monotone
scheduler time and prepares the exact native action. The shim receives the
absolute deadline. Physical completion and timing remain external.
-/
namespace LeanGtk.Win.Loop.Transfer
open Backend.History

variable {σ μ ε ρ τ : Type} {lim : Limits}
  {s tail : State σ μ ε ρ τ lim} {b : Backend.State σ μ ε ρ lim} {t : Instant}
  {r : Commands.Receipt μ ε} {token : UserActivation} {request : Privileged}
  {clock : Mac.Transfer.Clock lim} {deadline : UInt64} {d : DialogRequest}
  {value : String} {units : ByteArray}

/-- The exact check shared by both transfer kinds. -/
structure Checked (s : State σ μ ε ρ τ lim) (t : Instant) (b : Backend.State σ μ ε ρ lim)
    (r : Commands.Receipt μ ε) (tail : State σ μ ε ρ τ lim)
    (token : UserActivation) (request : Privileged)
    (clock : Mac.Transfer.Clock lim) (deadline : UInt64) : Prop where
  turn : s.TransferTurn t b r tail
  asked : r.request = .privileged token request
  permission : b.permission (max s.time t) = .ok clock
  authorized : clock.authorize r token request = .ok deadline

/-- Recover the exact guarded command and the recheck's live ledger
directly from the production authorizer. -/
theorem Checked.command (check : Checked s t b r tail token request clock deadline) :
    r.command = Cmd.guarded token request ∧ clock.ledger.accepts lim token = true := by
  have ok := check.authorized
  simp only [Mac.Transfer.Clock.authorize,bind,Except.bind] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i original payload issued
  split at ok <;> try contradiction
  rename_i same
  simp at same
  obtain ⟨rfl,rfl⟩ := same
  exact Cmd.execute_checked _ _ _ _ _ issued

/-- Successful copy preparation preserves both the exact UTF-16 payload
and the result of the final recheck. -/
theorem clipboard_auth (ok : Clipboard.prepare clock r token value = .ok (units,deadline)) :
    units = Clipboard.bytes value ∧ value.contains (Char.ofNat 0) = false ∧
      clock.authorize r token (.clipboardWrite value) = .ok deadline := by
  simp only [Clipboard.prepare,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i clean
  split at ok <;> try contradiction
  cases ok
  exact ⟨rfl,Bool.eq_false_iff.mpr clean,by assumption⟩

/-- Successful dialog preparation passes the title and type checks and
uses this exact request in the final recheck. -/
theorem dialog_auth (ok : Dialog.prepare clock r token d = .ok deadline) :
    d.title.utf8ByteSize ≤ 4096 ∧ d.title.contains (Char.ofNat 0) = false ∧
    d.validTypes = true ∧ clock.authorize r token (.openDialog d) = .ok deadline := by
  have types := Dialog.prepare_types _ _ _ _ _ ok
  simp only [Dialog.prepare,bind,Except.bind] at ok
  split at ok <;> try contradiction
  rename_i title
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  simp only [Bool.or_eq_true,not_or,decide_eq_true_eq,Bool.not_eq_true] at title
  exact ⟨Nat.le_of_not_lt title.1,title.2,types,ok⟩

private theorem same_head {r' : Commands.Receipt μ ε} {b' : Backend.State σ μ ε ρ lim}
    {rest : List (Commands.Receipt μ ε)} (turn : s.TransferTurn t b r tail)
    (backend : s.backend? = some b') (queue : s.transfers = r' :: rest) :
    b' = b ∧ r' = r :=
  ⟨Option.some.inj (backend.symm.trans turn.fields.1),
    (List.cons.inj (queue.symm.trans turn.fields.2.2.1)).1⟩

/-- A planned native copy comes from the exact transfer turn. Its callback
either consumes just that receipt or records failure after consuming it. -/
theorem plan_copy {resume : Bool → Result (State σ μ ε ρ τ lim)}
    (ok : s.plan t = .ok (.copy units deadline resume)) :
    ∃ b r tail token value clock, Checked s t b r tail token (.clipboardWrite value) clock deadline ∧
      Clipboard.prepare clock r token value = .ok (units,deadline) ∧
      units = Clipboard.bytes value ∧ value.contains (Char.ofNat 0) = false ∧
      resume true = .ok tail ∧ resume false = .ok (tail.refuse (.unsupported "clipboard in use")) := by
  obtain ⟨b,r,tail,turn,_⟩ := s.plan_issuing t _ ok (.inl ⟨_,_,_,rfl⟩)
  obtain ⟨_,_,_,clock,token,value,backend,queue,req,permission,prepared⟩ :=
    (s.plan_transfer t).1 _ _ _ ok
  obtain ⟨sameB,sameR⟩ := same_head turn backend queue
  cases sameB.symm
  cases sameR.symm
  obtain ⟨payload,clean,auth⟩ := clipboard_auth prepared
  refine ⟨_,_,_,_,_,_,⟨turn,req,permission,auth⟩,prepared,payload,clean,?_⟩
  cases active : (b.runtime.closed || b.runtime.closing) with
  | true => rw [turn.inactive active] at ok; cases ok
  | false =>
    change b.permission (max s.time t) = .ok clock at permission
    rw [turn.copy active req] at ok
    simp only [permission,bind,Except.bind,prepared] at ok
    cases ok
    exact ⟨rfl,rfl⟩

/-- A planned dialog is uniquely registered for this serial. The title,
types and payload are those authorized by the active backend. -/
theorem plan_dialog {serial : UInt32} {next : Result (State σ μ ε ρ τ lim)}
    (ok : s.plan t = .ok (.dialog serial d deadline next)) :
    ∃ b r tail token clock, Checked s t b r tail token (.openDialog d) clock deadline ∧
      Dialog.prepare clock r token d = .ok deadline ∧
      d.title.utf8ByteSize ≤ 4096 ∧ d.title.contains (Char.ofNat 0) = false ∧ d.validTypes = true ∧
      s.tells.isSome = true ∧ s.asked = none ∧ serial = State.TransferTurn.nextSerial s ∧
      ∃ n, next = .ok n ∧ n.asked = some (serial,d) ∧
        n.backend? = some b ∧ n.transfers = tail.transfers ∧ n.answers = s.answers := by
  obtain ⟨b,r,tail,turn,_⟩ := s.plan_issuing t _ ok (.inr (.inr ⟨_,_,_,_,rfl⟩))
  obtain ⟨_,_,_,clock,token,backend,queue,req,permission,prepared,_⟩ :=
    (s.plan_transfer t).2.2 _ _ _ _ ok
  obtain ⟨sameB,sameR⟩ := same_head turn backend queue
  cases sameB.symm
  cases sameR.symm
  obtain ⟨size,clean,types,auth⟩ := dialog_auth prepared
  exact ⟨_,_,_,_,_,⟨turn,req,permission,auth⟩,prepared,size,clean,types,turn.opened ok req⟩

/-- An installed report with its exact consumed prefix. The scheduler
can have nontransfer jobs interleaved with these receipts. -/
structure Queue (p : Program σ μ ε ρ) (cfg : Backend.Config μ lim) (mode : Runtime.Mode μ)
    (epoch : Instant) (geometry : ByteArray) (ops : List (Operation μ ρ))
    (session : Backend.State σ μ ε ρ lim × LeanGtk.Backend.Output μ ε)
    (visible : HostOutput μ ε) (done : List (Commands.Receipt μ ε))
    (s : State σ μ ε ρ τ lim) : Prop where
  execution : Execution p cfg mode epoch geometry ops (.ok session)
  backend : s.backend? = some session.1
  report : session.2.outputs = #[visible]
  ordered : (visible.records.filter fun r => serviced r.request) = done ++ s.transfers

variable {p : Program σ μ ε ρ} {cfg : Backend.Config μ lim} {mode : Runtime.Mode μ}
  {epoch : Instant} {geometry : ByteArray} {ops : List (Operation μ ρ)}
  {session : Backend.State σ μ ε ρ lim × LeanGtk.Backend.Output μ ε}
  {visible : HostOutput μ ε} {done : List (Commands.Receipt μ ε)}
  {n : State σ μ ε ρ τ lim}

/-- Install starts the next report at its first serviced receipt.
The caller need not provide the runtime report or any ledger equality. -/
theorem Queue.install (execution : Execution p cfg mode epoch geometry ops (.ok session))
    (installed : s.install session = .ok n) :
    ∃ visible, Queue p cfg mode epoch geometry ops session visible [] n := by
  obtain ⟨_,_,run⟩ := execution.record
  obtain ⟨visible,one,_⟩ := run.exported.records
  exact ⟨visible,execution,State.install_backend installed,one,
    (s.install_transfers n _ _ visible one installed).symm⟩

/-- One transfer, including an attempted transfer that is refused, leaves
the suffix attached to the original output. -/
theorem Queue.consume (queue : Queue p cfg mode epoch geometry ops session visible done s)
    (turn : s.TransferTurn t b r tail) :
    Queue p cfg mode epoch geometry ops session visible (done ++ [r]) tail := by
  obtain ⟨backend,kept,head,_⟩ := turn.fields
  refine ⟨queue.execution,kept.trans (backend.symm.trans queue.backend),queue.report,?_⟩
  rw [queue.ordered,head,List.append_assoc,List.singleton_append]

/-- A scheduler update that leaves the window and transfer projection
unchanged preserves the attachment to the same runtime output. -/
theorem Queue.keep (queue : Queue p cfg mode epoch geometry ops session visible done s)
    (backend : n.backend? = s.backend?) (same : n.transfers = s.transfers) :
    Queue p cfg mode epoch geometry ops session visible done n :=
  ⟨queue.execution,backend.trans queue.backend,queue.report,by rw [same,queue.ordered]⟩

/-- The receipt split counts only previously processed transfers, while
keeping the positions of all other records in the original report. -/
theorem Queue.position (queue : Queue p cfg mode epoch geometry ops session visible done s)
    (turn : s.TransferTurn t b r tail) :
    b = session.1 ∧ ∃ before after, visible.records = before ++ r :: after ∧
      (before.filter fun x => serviced x.request) = done ∧ serviced r.request = true ∧
      (after.filter fun x => serviced x.request) = tail.transfers := by
  obtain ⟨backend,_,head,_⟩ := turn.fields
  have all := queue.ordered
  rw [head] at all
  obtain ⟨left,right,split,first,last⟩ := List.filter_eq_append_iff.mp all
  obtain ⟨skip,rest,pos,none_,service,kept⟩ := List.filter_eq_cons_iff.mp last
  exact ⟨Option.some.inj (backend.symm.trans queue.backend),left ++ skip,rest,
    by rw [split,pos,List.append_assoc],by rw [List.filter_append,first,
      List.filter_eq_nil_iff.mpr none_,List.append_nil],service,kept⟩

/-- At the planner boundary a transfer has its exact position in the
installed output, the original validated activation and the absolute
deadline supplied to the shim. Native side effects are a separate boundary. -/
theorem Queue.handoff (queue : Queue p cfg mode epoch geometry ops session visible done s)
    (check : Checked s t b r tail token request clock deadline) :
    b = session.1 ∧ r.command = Cmd.guarded token request ∧ r.command.check = .ok () ∧
    (∃ before after, visible.records = before ++ r :: after ∧
      (before.filter fun x => serviced x.request) = done ∧
      (after.filter fun x => serviced x.request) = tail.transfers) ∧
    ∃ entries out time, Recorded p cfg mode epoch geometry ops session entries out ∧
      Gesture p cfg mode epoch geometry ops entries token time ∧
      time ≤ b.runtime.host.clock.now ∧ b.runtime.host.clock.now ≤ time + lim.activationWindow ∧
      epoch + time ≤ max s.time t ∧ max s.time t ≤ deadline.toNat ∧
      deadline.toNat = epoch + (time + lim.activationWindow) := by
  obtain ⟨rfl,before,after,position,prior,_,rest⟩ := queue.position check.turn
  obtain ⟨cmd,payload,witness⟩ := queue.execution.handoff queue.report position
    check.asked check.permission check.authorized
  exact ⟨rfl,cmd,payload,⟨before,after,position,prior,rest⟩,witness⟩

/-- No live clock and exact accepted authorization for this request at
the planner's sample. This also covers invalid and overflowing samples. -/
def Denied (b : Backend.State σ μ ε ρ lim) (now : Instant) (r : Commands.Receipt μ ε)
    (token : UserActivation) (request : Privileged) : Prop :=
  ∀ clock deadline, b.permission now = .ok clock → clock.authorize r token request ≠ .ok deadline

/-- Even if an earlier issue check passed, a failed recheck at the head
of the queue consumes the receipt without offering any bytes to the shim. -/
theorem denied_copy (turn : s.TransferTurn t b r tail)
    (request : r.request = .privileged token (.clipboardWrite value))
    (deny : Denied b (max s.time t) r token (.clipboardWrite value)) :
    ∃ n, s.plan t = .ok (.advance (.ok n)) ∧ n.backend? = some b ∧
      n.transfers = tail.transfers ∧ n.answers = s.answers ∧
      (n = tail ∨ n.stats.refused = s.stats.refused + 1) := by
  obtain ⟨_,backend,_,_,_,_,answers,stats⟩ := turn.fields
  cases live : (b.runtime.closed || b.runtime.closing) with
  | true => exact ⟨tail,turn.inactive live,backend,rfl,answers,.inl rfl⟩
  | false =>
    rw [turn.copy live request]
    split
    · exact ⟨_,rfl,backend,rfl,answers,.inr (congrArg (fun st => st.refused + 1) stats)⟩
    rename_i units deadline ok
    simp only [bind,Except.bind] at ok
    split at ok
    · contradiction
    rename_i c h
    exact (deny c deadline h (clipboard_auth ok).2.2).elim

/-- On a denied dialog no native dialog is opened, and no outstanding
dialog is displaced. A live handler gets the failure message. -/
theorem denied_dialog (turn : s.TransferTurn t b r tail)
    (request : r.request = .privileged token (.openDialog d))
    (deny : Denied b (max s.time t) r token (.openDialog d)) :
    ∃ n, s.plan t = .ok (.advance (.ok n)) ∧ n.backend? = some b ∧
      n.transfers = tail.transfers ∧ n.asked = s.asked ∧
      (n = tail ∨ (n.stats.refused = s.stats.refused + 1 ∧
        n.answers = s.answers ++ (s.tells.map (· (.failed d))).toList)) := by
  obtain ⟨_,backend,_,_,asked,_,answers,stats⟩ := turn.fields
  cases active : (b.runtime.closed || b.runtime.closing) with
  | true => exact ⟨tail,turn.inactive active,backend,rfl,asked,.inl rfl⟩
  | false =>
    cases notify : s.tells with
    | none =>
      rw [turn.dialog active request,notify]
      exact ⟨_,rfl,backend,rfl,asked,.inr ⟨congrArg (fun st => st.refused + 1) stats,
        by simp; exact answers⟩⟩
    | some f =>
      have failed : ∃ e, (do Dialog.prepare (← b.permission (max s.time t)) r token d) =
          .error e := by
        simp only [bind,Except.bind]
        split
        · exact ⟨_,rfl⟩
        rename_i c h
        cases ok : Dialog.prepare c r token d with
        | error => exact ⟨_,rfl⟩
        | ok deadline => exact (deny c deadline h (dialog_auth ok).2.2.2).elim
      obtain ⟨n,planned,kept,rest,count,same,reply⟩ :=
        turn.refused_dialog active request (by simp [notify]) (.inr failed)
      exact ⟨n,planned,kept,rest,same,.inr ⟨count,by rw [notify] at reply; exact reply⟩⟩

/-! ## Preservation under scheduler turns -/

/-- Logical snapshot of the current installation. No operation list or
command transcript is stored in the running scheduler. -/
structure Snapshot (σ μ ε ρ : Type) (lim : Limits) where
  look : Option Appearance
  epoch : Instant
  geometry : ByteArray
  ops : List (Operation μ ρ)
  session : Backend.State σ μ ε ρ lim × LeanGtk.Backend.Output μ ε
  entries : List (Runtime.History.Entry σ μ ε ρ lim)
  last : HostOutput μ ε
  visible : HostOutput μ ε
  done : List (Commands.Receipt μ ε)

/-- The current scheduler phase contains both the actual backend state
and the report of the most recent successful call. Before launch there is
no backend and the program and mode are fixed. -/
inductive Current (p : Program σ μ ε ρ) (cfg : Config μ lim) (mode : Runtime.Mode μ)
    (s : State σ μ ε ρ τ lim) : Option (Snapshot σ μ ε ρ lim) → Prop where
  | waiting : Waiting p cfg mode s → Current p cfg mode s none
  | running (snap : Snapshot σ μ ε ρ lim) :
      s.session? = some snap.session →
      Recorded p (config cfg snap.look) mode snap.epoch snap.geometry snap.ops
        snap.session snap.entries snap.last →
      Queue p (config cfg snap.look) mode snap.epoch snap.geometry snap.ops
        snap.session snap.visible snap.done s →
      Current p cfg mode s (some snap)

/-- A callback either leaves the history intact, starts the window,
consumes the head of the work queue or appends a single runtime entry.
Only a fully consumed report can be replaced. -/
inductive Progress (p : Program σ μ ε ρ) (mode : Runtime.Mode μ) (lim : Limits) :
    Option (Snapshot σ μ ε ρ lim) → Option (Snapshot σ μ ε ρ lim) → Prop where
  | same (old) : Progress p mode lim old old
  | launch (snap : Snapshot σ μ ε ρ lim) :
      snap.ops = [] → snap.done = [] → Progress p mode lim none (some snap)
  | consume (old : Snapshot σ μ ε ρ lim) (receipt : Commands.Receipt μ ε) :
      Progress p mode lim (some old) (some {old with done := old.done ++ [receipt]})
  | advance (old : Snapshot σ μ ε ρ lim) (op : Operation μ ρ)
      (session : Backend.State σ μ ε ρ lim × LeanGtk.Backend.Output μ ε)
      (entry : Runtime.History.Entry σ μ ε ρ lim) (visible : HostOutput μ ε) :
      old.visible.records.filter (fun r => serviced r.request) = old.done →
      Edge p mode old.session.1 old.last op session entry →
      Progress p mode lim (some old) (some {old with
        ops := old.ops ++ [op], session, entries := old.entries ++ [entry]
        last := entry.output, visible, done := []})

variable {settings : Config μ lim} {view : Option (Snapshot σ μ ε ρ lim)}
  {act : Action μ ε ρ τ (Result (State σ μ ε ρ τ lim))}

/-- A successful loop start has no preexisting activation or receipt source. -/
theorem Current.start (ok : Loop.start p settings mode = .ok s) :
    Current p settings mode s none :=
  .waiting (Waiting.start ok)

/-- An unchanged session and queue permit arbitrary intervening work on
unrelated scheduler state, including the late-answer flag. -/
theorem Current.keep (prior : Current p settings mode s view) (change : Same s n) :
    Current p settings mode n view := by
  cases prior with
  | waiting before => exact .waiting (before.keep change)
  | running snap stored run queue =>
    have backend : n.backend? = s.backend? := by
      rw [session_backend,session_backend,change.session]
    exact .running snap (change.session.trans stored) run (queue.keep backend change.transfers)

/-- Initial geometry and ordinary installations both recover the exact
visible report. Every subsequent budget extends this same launch. -/
theorem Current.change (prior : Current p settings mode s view) (transition : Change s n) :
    ∃ next, Progress p mode lim view next ∧ Current p settings mode n next := by
  cases transition with
  | keep same => exact ⟨_,.same _,prior.keep same⟩
  | @consume tail t b r turn kept =>
    obtain ⟨⟨o,phase⟩,same⟩ := transfer_session turn
    cases prior with
    | waiting before => rw [before.absent] at phase; contradiction
    | running snap stored run queue =>
      exact ⟨_,.consume snap r,(Current.running {snap with done := snap.done ++ [r]} (same.trans stored) run
        (queue.consume turn)).keep kept⟩
  | @launch base bytes epoch session empty launched installed =>
    cases prior with
    | running snap stored => rw [empty] at stored; contradiction
    | waiting before =>
      have initial := Execution.start (before.launched launched)
      obtain ⟨entries,out,run⟩ := initial.record
      obtain ⟨visible,queue⟩ := Queue.install initial installed
      let snap : Snapshot σ μ ε ρ lim := ⟨s.look,epoch,bytes,[],session,entries,out,visible,[]⟩
      exact ⟨_,.launch snap rfl rfl,.running snap (install_session installed) run queue⟩
  | @advance base b o op session stored empty called installed =>
    cases prior with
    | waiting before => rw [before.absent] at stored; contradiction
    | running snap phase run queue =>
      have eq := Option.some.inj (phase.symm.trans stored)
      have ok : op.run snap.session.1 = .ok session := by rw [eq]; exact called
      obtain ⟨entry,edge,after⟩ := run.extend ok
      obtain ⟨visible,newQueue⟩ := Queue.install after.execution installed
      have drained := queue.ordered
      rw [empty,List.append_nil] at drained
      exact ⟨_,.advance snap op session entry visible drained edge,
        .running _ (install_session installed) after newQueue⟩

/-- Inductive step for the production turn. All job responses, cancellations,
poll callbacks and the optional mark after a wait use the same rule. -/
theorem Current.turn (prior : Current p settings mode s view) (h : Turn s n act) :
    ∃ next, Progress p mode lim view next ∧ Current p settings mode n next := by
  obtain ⟨_,transition,kept⟩ := Transfer.turn h
  obtain ⟨_,advanced,current⟩ := prior.change transition
  exact ⟨_,advanced,current.keep kept⟩

/-- Once initialized, no scheduler callback can relaunch the window or
change its program settings, epoch or original geometry. The runtime
can perform at most one new budget in a turn. -/
theorem Progress.predecessor {old : Snapshot σ μ ε ρ lim}
    (h : Progress p mode lim (some old) view) :
    ∃ next, view = some next ∧ next.look = old.look ∧ next.epoch = old.epoch ∧
      next.geometry = old.geometry ∧
      ((next.ops = old.ops ∧ next.entries = old.entries ∧ next.session = old.session) ∨
       (∃ op entry, next.ops = old.ops ++ [op] ∧ next.entries = old.entries ++ [entry] ∧
         Edge p mode old.session.1 old.last op next.session entry)) := by
  cases h with
  | same | consume => exact ⟨_,rfl,rfl,rfl,rfl,.inl ⟨rfl,rfl,rfl⟩⟩
  | advance _ _ _ _ _ _ edge => exact ⟨_,rfl,rfl,rfl,rfl,.inr ⟨_,_,rfl,rfl,edge⟩⟩

/-- When a planner sees an active backend, the actual execution and the
ordered transfer prefix refer to that same backend and output. -/
theorem Current.installed (prior : Current p settings mode s view) (found : s.backend? = some b) :
    ∃ snap, view = some snap ∧ snap.session.1 = b ∧
      Recorded p (config settings snap.look) mode snap.epoch snap.geometry snap.ops
        snap.session snap.entries snap.last ∧
      Queue p (config settings snap.look) mode snap.epoch snap.geometry snap.ops
        snap.session snap.visible snap.done s := by
  cases prior with
  | waiting before =>
    rw [session_backend,before.absent] at found
    contradiction
  | running snap stored run queue =>
    exact ⟨snap,rfl,Option.some.inj (queue.backend.symm.trans found),run,queue⟩

/-- A successful continuing call of the driver, including all host callbacks
and the post-wait mark, induces this same single-turn refinement. -/
theorem Current.perform {ω : Type} {driver : Ops (EStateM Error ω) μ ε ρ τ} {start finish : ω}
    (prior : Current p settings mode s view)
    (ok : (Loop.perform driver s).run start = .ok (.ok (.inr n)) finish) :
    ∃ act next, Turn s n act ∧ Progress p mode lim view next ∧ Current p settings mode n next := by
  obtain ⟨t,act,after,plan,leads,same⟩ := perform_turn _ _ _ _ _ ok
  have step : Turn s n act := ⟨t,after,plan,leads,same.imp_right fun h => ⟨_,h⟩⟩
  obtain ⟨next,progress,current⟩ := prior.turn step
  exact ⟨act,next,step,progress,current⟩

/-! ## Observing the real driver calls

The extra state is a proof device. Only the two privileged callback wrappers
write it. The correspondence below includes a failure returned by the
operation itself, so no successful continuation is required to see the call.
-/

open LeanGtk.Backend

/-- Arguments at a protected operation boundary. -/
inductive Attempt where
  | copy (units : ByteArray) (deadline : UInt64)
  | dialog (serial : UInt32) (request : DialogRequest) (deadline : UInt64)

variable {ω α κ : Type}

/-- Attach the observation to either outcome, including a host error. -/
def attach (tag : Option Attempt) :
    EStateM.Result Error ω α → EStateM.Result Error (ω × Option Attempt) α
  | .ok value world => .ok value (world,tag)
  | .error e world => .error e (world,tag)

private def lift (m : EStateM Error ω α) : EStateM Error (ω × Option Attempt) α :=
  fun w => attach w.2 (m w.1)

private def liftJobs (jobs : Jobs.Ops (EStateM Error ω) μ ε ρ τ) :
    Jobs.Ops (EStateM Error (ω × Option Attempt)) μ ε ρ τ where
  effect e := lift (jobs.effect e)
  launch j := lift (jobs.launch j)
  check t := lift (jobs.check t)
  cancel t := lift (jobs.cancel t)
  defer := jobs.defer.map fun f id e => lift (f id e)
  arrived := jobs.arrived.map lift

/-- Instrument just the two transfer operations. Pass the actual callback
its original arguments and world, retaining the attempt on either outcome. -/
def observe (driver : Ops (EStateM Error ω) μ ε ρ τ) :
    Ops (EStateM Error (ω × Option Attempt)) μ ε ρ τ where
  now := lift driver.now
  openWindow x y title := lift (driver.openWindow x y title)
  configure settings := lift (driver.configure settings)
  closeWindow := lift driver.closeWindow
  next ns := lift (driver.next ns)
  present x y row data := lift (driver.present x y row data)
  readback x y := lift (driver.readback x y)
  copy u d w := attach (some (.copy u d)) (driver.copy u d w.1)
  paste limit := lift (driver.paste limit)
  files id := lift (driver.files id)
  dialog serial req d w := attach (some (.dialog serial req d)) (driver.dialog serial req d w.1)
  chosen := lift driver.chosen
  appearance := lift driver.appearance
  ime ask := lift (driver.ime ask)
  publish rev rows := lift (driver.publish rev rows)
  request := lift driver.request
  jobs := liftJobs driver.jobs
  pointer := driver.pointer.map fun f shape => lift (f shape)

private theorem jobs_lift (jobs : Jobs.Ops (EStateM Error ω) μ ε ρ τ)
    (work : Jobs.Work κ μ ε ρ τ α) (w : ω) (tag : Option Attempt) :
    Jobs.perform (liftJobs jobs) work (w,tag) = attach tag (Jobs.perform jobs work w) := by
  cases work with
  | probe active resume =>
    induction active generalizing w with
    | nil => rfl
    | cons a rest ih =>
      simp only [Jobs.perform,List.forIn_cons,bind,EStateM.bind,liftJobs,lift] at ih ⊢
      cases c : jobs.check a.2 w with
      | error => rfl
      | ok msg w' =>
        cases msg with
        | some => rfl
        | none => exact ih w'
  | arrived resume =>
    cases h : jobs.arrived with
    | none => simp [Jobs.perform,liftJobs,h]; rfl
    | some f => simp only [Jobs.perform,liftJobs,h,Option.map,bind,EStateM.bind,lift]; cases f w <;> rfl
  | effect e resume =>
    rename_i late
    cases h : jobs.defer <;> cases late <;>
      simp only [Jobs.perform,liftJobs,h,Option.map,bind,EStateM.bind,lift]
    all_goals first | (cases jobs.effect e w <;> rfl) | skip
    rename_i f x
    cases f x.1 e w with
    | error => rfl
    | ok a => cases a <;> rfl
  | launch j => simp only [Jobs.perform,liftJobs,bind,EStateM.bind,lift]; cases jobs.launch j.run w <;> rfl
  | cancel h => simp only [Jobs.perform,liftJobs,bind,EStateM.bind,lift]; cases jobs.cancel h w <;> rfl
  | ready => rfl

/-- A planned action need not advance the loop. -/
def selected : Action μ ε ρ τ α → Option Attempt
  | .copy u d _ => some (.copy u d)
  | .dialog serial req d _ => some (.dialog serial req d)
  | _ => none

/-- The planner projection uses the same real clock call as the driver. -/
def expected (driver : Ops (EStateM Error ω) μ ε ρ τ) (s : State σ μ ε ρ τ lim)
    (w : ω) : Option Attempt :=
  match driver.now w with
  | .error .. => none
  | .ok t _ => match s.plan t with
    | .ok a => selected a
    | .error .. => none

/-- Instrumenting one actual driver call preserves its entire result and
world and observes exactly the protected action selected at this call.
This includes clock failure, protocol errors and throwing host callbacks. -/
theorem perform_observe (driver : Ops (EStateM Error ω) μ ε ρ τ)
    (s : State σ μ ε ρ τ lim) (w : ω) :
    Loop.perform (observe driver) s (w,none) =
      attach (expected driver s w) (Loop.perform driver s w) := by
  simp only [Loop.perform,expected,bind,EStateM.bind,observe,lift]
  cases h : driver.now w with
  | error => rfl
  | ok t u =>
    simp only [attach]
    cases chosen : s.plan t with
    | error => rfl
    | ok action =>
      cases action <;> simp only [EStateM.bind,pure,EStateM.pure,selected,lift]
      case job work =>
        rw [jobs_lift]
        cases Jobs.perform driver.jobs work u <;> rfl
      case pointer shape resume =>
        cases driver.pointer with
        | none => rfl
        | some f => simp only [Option.map,EStateM.bind,lift]; cases f shape u <;> rfl
      case openWindow x y title _ => cases driver.openWindow x y title u <;> rfl
      case configure settings _ => cases driver.configure settings u <;> rfl
      case readback f _ => cases driver.readback f.image.w.toUInt32 f.image.h.toUInt32 u <;> rfl
      case copy units deadline _ => cases driver.copy units deadline u <;> rfl
      case paste limit _ => cases driver.paste limit u <;> rfl
      case files serial _ => cases driver.files serial u <;> rfl
      case dialog serial d deadline _ => cases driver.dialog serial d deadline u <;> rfl
      case chosen => cases driver.chosen u <;> rfl
      case follow => cases driver.appearance u <;> rfl
      case ime ask _ => cases driver.ime ask u <;> rfl
      case publish tree _ => cases driver.publish tree.revision tree.rows u <;> rfl
      case request => cases driver.request u <;> rfl
      case present f _ =>
        cases driver.present f.image.w.toUInt32 f.image.h.toUInt32 f.row.toUInt32 f.rows u with
        | error => rfl
        | ok _ v => simp only [attach]; cases driver.now v <;> rfl
      case poll ns _ =>
        have same : (liftJobs driver.jobs).arrived.isSome = driver.jobs.arrived.isSome := by
          simp [liftJobs]
        rw [same]
        cases driver.next ns u with
        | error => rfl
        | ok _ v => simp only [attach]; cases driver.now v <;> rfl
      all_goals rfl

/-- The original driver outcome, including the outer host error and the
inner protocol error. -/
abbrev Outcome (ω σ μ ε ρ τ : Type) (lim : Limits) :=
  EStateM.Result Error ω (Result (Sum Stats (State σ μ ε ρ τ lim)))

variable {driver : Ops (EStateM Error ω) μ ε ρ τ} {w v initial : ω}
  {result : Outcome ω σ μ ε ρ τ lim} {tag : Option Attempt}

/-- Recover both the uninstrumented return and the action projection.
The world is threaded through exactly once and the tag starts empty. -/
theorem observation (ok : Loop.perform (observe driver) s (w,none) = attach tag result) :
    Loop.perform driver s w = result ∧ expected driver s w = tag := by
  rw [perform_observe] at ok
  cases h : Loop.perform driver s w <;> rw [h] at ok <;> cases result <;>
    simp [attach] at ok ⊢ <;> grind

/-- All continuing driver calls, from actual initialization, in order.
A blank position is retained for every call without a protected attempt. -/
inductive Steps (p : Program σ μ ε ρ) (settings : Config μ lim) (mode : Runtime.Mode μ)
    (driver : Ops (EStateM Error ω) μ ε ρ τ) (initial : ω) :
    List (Option Attempt) → State σ μ ε ρ τ lim → ω → Prop where
  | start {s : _} : Loop.start p settings mode = .ok s →
      Steps p settings mode driver initial [] s initial
  | more {past s w next v tag : _} : Steps p settings mode driver initial past s w →
      Loop.perform (observe driver) s (w,none) = .ok (.ok (.inr next)) (v,tag) →
      Steps p settings mode driver initial (past ++ [tag]) next v

/-- The final attempted call can have *any* outcome. In particular no
continuation, reply or successful service connection is assumed. -/
inductive Trace (p : Program σ μ ε ρ) (settings : Config μ lim) (mode : Runtime.Mode μ)
    (driver : Ops (EStateM Error ω) μ ε ρ τ) (initial : ω) :
    List (Option Attempt) → Outcome ω σ μ ε ρ τ lim → Prop where
  | call {past s w tag result : _} : Steps p settings mode driver initial past s w →
      Loop.perform (observe driver) s (w,none) = attach tag result →
      Trace p settings mode driver initial (past ++ [tag]) result

variable {past log earlier later : List (Option Attempt)} {attempt : Attempt}

/-- Any ordinary continuing return has an instrumented successor. -/
theorem Steps.extend (run : Steps p settings mode driver initial past s w)
    (ok : Loop.perform driver s w = .ok (.ok (.inr n)) v) :
    Steps p settings mode driver initial (past ++ [expected driver s w]) n v :=
  .more run (by rw [perform_observe,ok]; rfl)

/-- Every actual final call admits an observation, independent of success. -/
theorem Steps.finish (run : Steps p settings mode driver initial past s w) :
    Trace p settings mode driver initial (past ++ [expected driver s w]) (Loop.perform driver s w) :=
  .call run (perform_observe driver s w)

/-- No scheduler or backend invariants need be supplied by the caller. -/
theorem Steps.current (run : Steps p settings mode driver initial past s w) :
    ∃ view, Current p settings mode s view := by
  induction run with
  | start ok => exact ⟨none,.start ok⟩
  | @more past s w next v tag prior observed ih =>
    obtain ⟨_,current⟩ := ih
    obtain ⟨actual,_⟩ := observation (tag := tag) (result := .ok (.ok (.inr next)) v) observed
    obtain ⟨_,_,_,_,installed⟩ := current.perform actual
    exact ⟨_,installed⟩

private theorem Steps.position (run : Steps p settings mode driver initial log n v)
    (split : log = earlier ++ some attempt :: later) :
    ∃ s w result, Steps p settings mode driver initial earlier s w ∧
      Loop.perform (observe driver) s (w,none) = attach (some attempt) result := by
  induction run generalizing later with
  | start => simp at split
  | @more past s w next v tag prior observed ih =>
    rcases List.eq_nil_or_concat later with rfl | ⟨rest,k,rfl⟩
    · obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp split
      exact ⟨s,w,.ok (.ok (.inr next)) v,prior,observed⟩
    rw [List.concat_eq_append,← List.cons_append,← List.append_assoc] at split
    exact ih (List.append_singleton_inj.mp split).1

/-- Select the exact observation position, distinguishing duplicate calls
and keeping the uninstrumented return of the selected call. -/
theorem Trace.position (run : Trace p settings mode driver initial log result)
    (split : log = earlier ++ some attempt :: later) :
    ∃ s w, Steps p settings mode driver initial earlier s w ∧
      expected driver s w = some attempt ∧ (later = [] → Loop.perform driver s w = result) := by
  cases run with
  | call prior observed =>
    rcases List.eq_nil_or_concat later with rfl | ⟨rest,k,rfl⟩
    · obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp split
      obtain ⟨actual,found⟩ := observation observed
      exact ⟨_,_,prior,found,fun _ => actual⟩
    rw [List.concat_eq_append,← List.cons_append,← List.append_assoc] at split
    obtain ⟨_,_,_,prefixRun,seen⟩ := prior.position (List.append_singleton_inj.mp split).1
    exact ⟨_,_,prefixRun,(observation seen).2,by simp⟩

/-- The receipt is tied to an exact command position, the installed
report and the earlier decoded gesture. The deadline is inclusive in
the native clock domain. -/
def Authorized (p : Program σ μ ε ρ) (settings : Config μ lim) (mode : Runtime.Mode μ)
    (s : State σ μ ε ρ τ lim) (sample : Instant) (tail : State σ μ ε ρ τ lim)
    (request : Privileged) (deadline : UInt64) : Prop :=
  ∃ snap : Snapshot σ μ ε ρ lim, ∃ receipt token clock time before after,
    Current p settings mode s (some snap) ∧
    Checked s sample snap.session.1 receipt tail token request clock deadline ∧
    receipt.command = Cmd.guarded token request ∧ receipt.command.check = .ok () ∧
    snap.visible.records = before ++ receipt :: after ∧
    (before.filter fun x => serviced x.request) = snap.done ∧
    (after.filter fun x => serviced x.request) = tail.transfers ∧
    (∃ pre entry, snap.entries = pre ++ [entry] ∧ entry.output = snap.last ∧
      snap.last.records = before ++ receipt :: after ∧
      (Runtime.History.issueLedger entry.prior entry.input).accepts lim token = true ∧
      p.init.2 ++ snap.entries.flatMap (Runtime.History.Entry.created mode p) =
        (pre.flatMap Runtime.History.Entry.decided ++ (Commands.commanded before).map Commands.Receipt.command) ++
        Cmd.guarded token request ::
          ((Commands.commanded after).map Commands.Receipt.command ++ snap.last.retryCommands)) ∧
    Gesture p (config settings snap.look) mode snap.epoch snap.geometry snap.ops
      snap.entries token time ∧
    time ≤ snap.session.1.runtime.host.clock.now ∧
    snap.session.1.runtime.host.clock.now ≤ time + lim.activationWindow ∧
    snap.epoch + time ≤ max s.time sample ∧ max s.time sample ≤ deadline.toNat ∧
    deadline.toNat = snap.epoch + (time + lim.activationWindow)

/-- The same token and time justify issue and handoff, even if delivery
to the shim happened many scheduler calls after command issue. -/
theorem Current.authorized (current : Current p settings mode s view)
    (check : Checked s t b r tail token request clock deadline) :
    Authorized p settings mode s t tail request deadline := by
  obtain ⟨snap,rfl,eq,run,queue⟩ := current.installed check.turn.fields.1
  subst b
  obtain ⟨_,cmd,payload,⟨before,after,pos,first,remaining⟩,_⟩ := queue.handoff check
  obtain ⟨_,_,_,⟨time,mint,lo,hi⟩,position⟩ := run.privileged queue.report pos check.asked
  obtain ⟨atTime,found,valid⟩ := run.authorize check.permission check.authorized
  cases mint.validated.mint.same_time found.validated.mint
  exact ⟨snap,r,token,clock,time,before,after,current,check,cmd,payload,pos,
    first,remaining,position,mint,lo,hi,valid⟩

/-- Invert a callback observation into the same sample and plan. The
host state at the callback is the state returned by that clock operation. -/
theorem Trace.planned (run : Trace p settings mode driver initial log result)
    (split : log = earlier ++ some attempt :: later) :
    ∃ s w t u act, Steps p settings mode driver initial earlier s w ∧
      driver.now w = .ok t u ∧ s.plan t = .ok act ∧ selected act = some attempt ∧
      (later = [] → Loop.perform driver s w = result) := by
  obtain ⟨s,w,prior,observed,last⟩ := run.position split
  unfold expected at observed
  split at observed
  · contradiction
  rename_i sample u read
  split at observed
  · rename_i act planned
    exact ⟨s,w,sample,u,act,prior,read,planned,observed,last⟩
  contradiction

private theorem perform_copy {resume : Bool → Result (State σ μ ε ρ τ lim)}
    (now : driver.now w = .ok t v)
    (plan : s.plan t = .ok (.copy units deadline resume)) :
    Loop.perform driver s w =
      match driver.copy units deadline v with
      | .error err world => .error err world
      | .ok done world => .ok (Sum.inr <$> resume done) world := by
  simp only [Loop.perform,bind,EStateM.bind,pure,EStateM.pure,now,plan]
  cases driver.copy units deadline v <;> rfl

private theorem perform_dialog {serial : UInt32}
    (now : driver.now w = .ok t v)
    (plan : s.plan t = .ok (.dialog serial d deadline (.ok n))) :
    Loop.perform driver s w =
      match driver.dialog serial d deadline v with
      | .error err world => .error err world
      | .ok _ world => .ok (.ok (.inr n)) world := by
  simp only [Loop.perform,bind,EStateM.bind,pure,EStateM.pure,now,plan]
  cases driver.dialog serial d deadline v <;> rfl

/-- Every observed copy has an exact original payload and a validated
gesture. The call can throw, be refused by the clipboard, or succeed.
The statement applies to any position, including a throwing final call. -/
theorem Trace.copy (run : Trace p settings mode driver initial log result)
    (split : log = earlier ++ some (.copy units deadline) :: later) :
    ∃ s w sample u tail value, Steps p settings mode driver initial earlier s w ∧
      driver.now w = .ok sample u ∧ units = Clipboard.bytes value ∧
      value.contains (Char.ofNat 0) = false ∧
      Authorized p settings mode s sample tail (.clipboardWrite value) deadline ∧
      (later = [] → Loop.perform driver s w = result) ∧
      Loop.perform driver s w =
        match driver.copy units deadline u with
        | .error err world => .error err world
        | .ok done world => .ok (.ok (.inr (if done then tail
            else tail.refuse (.unsupported "clipboard in use")))) world := by
  obtain ⟨s,w,sample,u,act,prior,now,planned,seen,last⟩ := run.planned split
  cases act <;> simp only [selected,Option.some.injEq,Attempt.copy.injEq] at seen <;> try contradiction
  obtain ⟨rfl,rfl⟩ := seen
  obtain ⟨_,_,tail,_,value,_,check,_,payload,clean,success,failure⟩ := plan_copy planned
  obtain ⟨_,current⟩ := prior.current
  refine ⟨s,w,sample,u,tail,value,prior,now,payload,clean,current.authorized check,last,?_⟩
  rw [perform_copy now planned]
  split
  · rfl
  rename_i done _ _
  cases done <;> simp [success,failure] <;> rfl

/-- Every observed dialog is the authorized request at this position,
including its serial, checked title, file types and deadline. A throwing
submission returns the error without installing a successful continuation. -/
theorem Trace.dialog {serial : UInt32} (run : Trace p settings mode driver initial log result)
    (split : log = earlier ++ some (.dialog serial d deadline) :: later) :
    ∃ s w sample u tail n, Steps p settings mode driver initial earlier s w ∧
      driver.now w = .ok sample u ∧ d.title.utf8ByteSize ≤ 4096 ∧
      d.title.contains (Char.ofNat 0) = false ∧ d.validTypes = true ∧
      s.tells.isSome = true ∧ s.asked = none ∧ serial = State.TransferTurn.nextSerial s ∧
      n.asked = some (serial,d) ∧ n.transfers = tail.transfers ∧ n.answers = s.answers ∧
      Authorized p settings mode s sample tail (.openDialog d) deadline ∧
      (later = [] → Loop.perform driver s w = result) ∧
      Loop.perform driver s w =
        match driver.dialog serial d deadline u with
        | .error err world => .error err world
        | .ok _ world => .ok (.ok (.inr n)) world := by
  obtain ⟨s,w,sample,u,act,prior,now,planned,seen,last⟩ := run.planned split
  cases act <;> simp only [selected,Option.some.injEq,Attempt.dialog.injEq] at seen <;> try contradiction
  obtain ⟨rfl,rfl,rfl⟩ := seen
  obtain ⟨_,_,tail,_,_,check,_,size,clean,types,notify,free,number,n,rfl,asked,_,queue,answers⟩ :=
    plan_dialog planned
  obtain ⟨_,current⟩ := prior.current
  exact ⟨s,w,sample,u,tail,n,prior,now,size,clean,types,notify,free,number,
    asked,queue,answers,current.authorized check,last,perform_dialog now planned⟩

/-- The ordinary uninstrumented driver. Only a successful continuation
can start another call. A terminal outcome can be observed but cannot be
followed by an operation in this execution. -/
inductive Executed (p : Program σ μ ε ρ) (settings : Config μ lim) (mode : Runtime.Mode μ)
    (driver : Ops (EStateM Error ω) μ ε ρ τ) (initial : ω) :
    Nat → Outcome ω σ μ ε ρ τ lim → Prop where
  | first {s : _} : Loop.start p settings mode = .ok s →
      Executed p settings mode driver initial 1 (Loop.perform driver s initial)
  | next {count s w : _} : Executed p settings mode driver initial count (.ok (.ok (.inr s)) w) →
      Executed p settings mode driver initial (count+1) (Loop.perform driver s w)

/-- A continuing observed call preserves its tag and produces the exact
world and state for the next clock sample. -/
theorem Trace.continues (run : Trace p settings mode driver initial log (.ok (.ok (.inr s)) w)) :
    Steps p settings mode driver initial log s w := by
  cases run with
  | call prior observed => exact .more prior observed

/-- Erasing the tags recovers each ordinary call with no skipped budget. -/
theorem Trace.executed (run : Trace p settings mode driver initial log result) :
    Executed p settings mode driver initial log.length result := by
  cases run with
  | @call past s w tag result prior observed =>
    obtain ⟨rfl,rfl⟩ := observation observed
    rw [List.length_append,List.length_singleton]
    clear observed
    induction prior with
    | start ok => exact .first ok
    | @more past s w n v tag before step ih =>
      obtain ⟨actual,_⟩ := observation (tag := tag) (result := .ok (.ok (.inr n)) v) step
      rw [actual] at ih
      rw [List.length_append,List.length_singleton]
      exact .next ih

/-- Complete coverage of finite executions, including the last callback
on service loss. The count includes turns without transfers. -/
theorem Executed.iff_trace {count : Nat} :
    Executed p settings mode driver initial count result ↔
      ∃ log, Trace p settings mode driver initial log result ∧ log.length = count := by
  constructor
  · intro execution
    induction execution with
    | first ok =>
      exact ⟨_,(Steps.start (driver := driver) (initial := initial) ok).finish,rfl⟩
    | next _ ih =>
      obtain ⟨_,trace,rfl⟩ := ih
      exact ⟨_,trace.continues.finish,by simp⟩
  · rintro ⟨_,trace,rfl⟩
    exact trace.executed

/-- When the observed final operation fails, the error and host state
come from that exact callback. The gesture proofs still apply. -/
theorem Trace.service_loss {err : Error}
    (run : Trace p settings mode driver initial (earlier ++ [some attempt]) (.error err v)) :
    ∃ s w t u, Steps p settings mode driver initial earlier s w ∧ driver.now w = .ok t u ∧
      match attempt with
      | .copy units deadline => driver.copy units deadline u = .error err v
      | .dialog serial d deadline => driver.dialog serial d deadline u = .error err v := by
  cases attempt with
  | copy units deadline =>
    obtain ⟨s,w,t,u,_,_,prior,now,_,_,_,last,call⟩ :=
      run.copy (earlier := earlier) (later := []) rfl
    rw [last rfl] at call
    refine ⟨s,w,t,u,prior,now,?_⟩
    cases h : driver.copy units deadline u <;> rw [h] at call <;> cases call
    exact h
  | dialog serial d deadline =>
    obtain ⟨s,w,t,u,_,_,prior,now,_,_,_,_,_,_,_,_,_,_,last,call⟩ :=
      run.dialog (earlier := earlier) (later := []) rfl
    rw [last rfl] at call
    refine ⟨s,w,t,u,prior,now,?_⟩
    cases h : driver.dialog serial d deadline u <;> rw [h] at call <;> cases call
    exact h

end LeanGtk.Win.Loop.Transfer
