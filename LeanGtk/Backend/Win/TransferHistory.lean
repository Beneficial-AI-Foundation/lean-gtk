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

end LeanGtk.Win.Loop.Transfer
