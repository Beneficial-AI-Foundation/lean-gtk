import LeanGtk.Backend.Mac.Loop
import LeanGtk.Backend.Mac.History

/-! # AppKit transfers at the planner boundary (review/PLAN.md §3c)

Keep the packet, exact head receipt, absolute clock sample and
continuation together. Authorization is rechecked here. The native
main-thread recheck and the actual operation remain external.
-/

namespace LeanGtk.Mac.Loop.Dispatch

variable {σ μ ε ρ τ : Type} {lim : Limits}
  {s n tail : State σ μ ε ρ τ lim} {b : Backend.State σ μ ε ρ lim}
  {out : LeanGtk.Backend.Output μ ε} {sample : Instant}
  {r : Commands.Receipt μ ε} {packet : Transfer.Packet} {cap : UInt32}
  {resume : ByteArray → Result (State σ μ ε ρ τ lim)}
  {clock : Transfer.Clock lim} {token : UserActivation} {op : Privileged} {expires : UInt64}

theorem session_program (installed : s.session? = some (b,out)) : s.program = some b := by
  unfold State.session? at installed
  split at installed
  · rename_i phase
    cases installed
    simp [State.program,phase]
  · contradiction

private theorem panel_submit {panels next : Panels.State lim}
    (ok : panels.dispatch clock r = .ok (next,packet)) :
    Transfer.submit clock panels.serial r = .ok packet ∧ next.serial = packet.serial := by
  simp only [Panels.State.dispatch,bind,Except.bind,pure,Except.pure] at ok
  repeat' first | contradiction | split at ok
  all_goals cases ok; exact ⟨by assumption,rfl⟩

/-- Both protected operations recheck the exact payload of the original
command. This is separate from its earlier admission to the worker. -/
theorem command (auth : clock.authorize r token op = .ok expires) :
    r.request = .privileged token op ∧ r.command = Cmd.guarded token op ∧
      clock.ledger.accepts lim token = true := by
  simp only [Transfer.Clock.authorize,bind,Except.bind] at auth
  split at auth <;> try contradiction
  rename_i t request req
  split at auth <;> try contradiction
  rename_i eq
  simp at eq
  obtain ⟨rfl,rfl⟩ := eq
  split at auth <;> try contradiction
  rename_i original payload issued
  split at auth <;> try contradiction
  rename_i same
  simp at same
  obtain ⟨rfl,rfl⟩ := same
  exact ⟨req,Cmd.execute_checked _ _ _ _ _ issued⟩

/-- The only two protected wire operations, with the exact data the ABI
receives. Ordinary clipboard reads carry neither payload nor deadline. -/
inductive Protected (packet : Transfer.Packet) : Privileged → Prop where
  | write (text : String) (kind : packet.op = .write)
      (bytes : packet.bytes.extract 32 packet.bytes.size = text.toUTF8) :
      Protected packet (.clipboardWrite text)
  | panel (dialog : DialogRequest) (kind : packet.op = .panel dialog.mode)
      (types : dialog.validTypes = true) (title : dialog.title.contains (Char.ofNat 0) = false)
      (bytes : packet.bytes.extract 32 packet.bytes.size = (Transfer.panelText dialog).toUTF8) :
      Protected packet (.openDialog dialog)

theorem packet_cases (submitted : Transfer.Submitted clock r packet) :
    (((∃ f, r.request = .clipboardRead f) ∨ ∃ ticket, r.request = .fieldPaste ticket) ∧
      packet.op = .read ∧ packet.deadline = none ∧ packet.bytes.extract 32 packet.bytes.size = .empty) ∨
    ∃ token op expires, Protected packet op ∧ packet.deadline = some expires ∧
      r.request = .privileged token op ∧ r.command = Cmd.guarded token op ∧
      clock.authorize r token op = .ok expires ∧ clock.ledger.accepts lim token = true := by
  cases submitted with
  | read kind op deadline bytes => exact .inl ⟨kind,op,deadline,bytes⟩
  | write token text expires req auth op deadline payload =>
    exact .inr ⟨_,_,_,.write text op payload,deadline,req,(command auth).2.1,auth,(command auth).2.2⟩
  | panel token dialog expires req auth types title op deadline payload =>
    exact .inr ⟨_,_,_,.panel dialog op types title payload,deadline,req,(command auth).2.1,
      auth,(command auth).2.2⟩

/-- A real submit must be produced at the head of the queue by its own
service. An oversized answer fails before reply handling. Every successful
answer retains the installed session and the queue suffix. -/
theorem plan_submit (h : s.plan sample = .ok (.transfer (.submit packet) cap resume)) :
    cap = (Service.TransferCall.submit packet).budget lim ∧
    (∀ bytes, cap.toNat < bytes.size → resume bytes = .error (.protocol "AppKit" "oversized transfer reply")) ∧
    ∃ b r tail clock previous, s.TransferTurn sample b r tail ∧
      b.transferClock (s.time sample) = .ok clock ∧
      ((b.services.panel.isSome = true ∧ previous = s.dialogs.serial ∧
        ∃ next, s.dialogs.dispatch clock r = .ok (next,packet) ∧ next.serial = packet.serial) ∨
       (b.services.pasteboard = true ∧ previous = s.pasteboard.serial ∧
        ∃ next, s.pasteboard.dispatch clock r = .ok (next,packet) ∧
          next.serial = packet.serial ∧ next.busy = true)) ∧
      previous ≠ 0xffffffffffffffff ∧ packet.serial = previous + 1 ∧
      Transfer.Submitted clock r packet ∧ ∀ bytes, Retained tail (resume bytes) := by
  obtain ⟨b,r,tail,turn,_⟩ := State.plan_submit h
  obtain ⟨size,limit,c,read,delivery⟩ := turn.dispatched h
  refine ⟨size,limit,b,r,tail,c,?_⟩
  rcases delivery with ⟨on,next,ok⟩ | ⟨on,next,ok⟩
  · obtain ⟨send,serial⟩ := panel_submit ok
    obtain ⟨room,address,checked⟩ := Transfer.submit_checked send
    exact ⟨_,turn,read,.inl ⟨on,rfl,next,ok,serial⟩,room,address,checked,turn.kept h⟩
  · obtain ⟨send,serial,busy⟩ := Pasteboard.State.dispatch_submit ok
    obtain ⟨room,address,checked⟩ := Transfer.submit_checked send
    exact ⟨_,turn,read,.inr ⟨on,rfl,next,ok,serial,busy⟩,room,address,checked,turn.kept h⟩


variable {p : Program σ μ ε ρ} {cfg : Backend.Config μ lim} {mode : Runtime.Mode μ}
  {epoch : Instant} {services : Service.Config σ μ}
  {pre : List (Backend.Record σ μ ε ρ lim)} {item : Backend.Record σ μ ε ρ lim}
  {visible : HostOutput μ ε} {done : List (Commands.Receipt μ ε)}

/-- The remaining transfers are a suffix of the last installed report.
The session identity includes the full output as well as the backend. -/
structure Queue (p : Program σ μ ε ρ) (cfg : Backend.Config μ lim) (mode : Runtime.Mode μ)
    (epoch : Instant) (services : Service.Config σ μ)
    (pre : List (Backend.Record σ μ ε ρ lim)) (item : Backend.Record σ μ ε ρ lim)
    (visible : HostOutput μ ε) (done : List (Commands.Receipt μ ε))
    (s : State σ μ ε ρ τ lim) : Prop where
  path : Backend.Path p cfg mode epoch services item.result.1 (pre ++ [item])
  installed : s.session? = some item.result
  report : item.result.2.outputs = #[visible]
  order : visible.records.filter transferable = done ++ s.transfers

theorem Queue.install (path : Backend.Path p cfg mode epoch services item.result.1 (pre ++ [item]))
    (installed : s.install item.result = .ok n) :
    ∃ visible, Queue p cfg mode epoch services pre item visible [] n := by
  obtain ⟨same,report,one,work⟩ := State.install_transfers
    (b := item.result.1) (out := item.result.2) installed
  exact ⟨report,path,same,one,work.symm⟩

theorem Queue.keep (q : Queue p cfg mode epoch services pre item visible done s)
    (same : n.session? = s.session?) (work : n.transfers = s.transfers) :
    Queue p cfg mode epoch services pre item visible done n :=
  ⟨q.path,same.trans q.installed,q.report,by rw [work,q.order]⟩

theorem Queue.consume (q : Queue p cfg mode epoch services pre item visible done s)
    (turn : s.TransferTurn sample b r tail) :
    Queue p cfg mode epoch services pre item visible (done ++ [r]) tail := by
  obtain ⟨_,head,_,same,_⟩ := turn.head
  exact ⟨q.path,same.trans q.installed,q.report,by rw [q.order,head,List.append_assoc,List.singleton_append]⟩

theorem Queue.continue (q : Queue p cfg mode epoch services pre item visible done s)
    (turn : s.TransferTurn sample b r tail)
    {act : Action μ ε ρ τ (Result (State σ μ ε ρ τ lim))} (ok : s.plan sample = .ok act) :
    act.Every (fun result => ∀ n, result = .ok n →
      Queue p cfg mode epoch services pre item visible (done ++ [r]) n) := by
  apply Action.Every.imp _ (turn.kept ok)
  intro result kept n next
  exact (q.consume turn).keep (kept n next).1 (kept n next).2

theorem Queue.position (q : Queue p cfg mode epoch services pre item visible done s)
    (turn : s.TransferTurn sample b r tail) :
    b = item.result.1 ∧ ∃ before after, item.entry.output.records = before ++ r :: after ∧
      visible.records = before ++ r :: after ∧
      before.filter transferable = done ∧ after.filter transferable = tail.transfers := by
  obtain ⟨backend,head,_⟩ := turn.head
  have same := session_program (b := item.result.1) (out := item.result.2) q.installed
  have emitted := (q.path.last (item := item) (pre := pre) rfl).2.1.reported
  have seen := (emitted.records (report := visible) (by simp [q.report])).1
  have order := q.order
  rw [head] at order
  obtain ⟨front,rest,split,first,second⟩ := List.filter_eq_append_iff.mp order
  obtain ⟨skip,after,pos,none_,_,last⟩ := List.filter_eq_cons_iff.mp second
  have at_ : visible.records = front ++ skip ++ r :: after := by rw [split,pos,List.append_assoc]
  exact ⟨Option.some.inj (backend.symm.trans same),front ++ skip,after,seen.symm.trans at_,at_,
    by rw [List.filter_append,first,List.filter_eq_nil_iff.mpr none_,List.append_nil],last⟩


/-- Exact protected handoff, including the earlier authorization in
the producing budget and the absolute deadline on this fresh sample. -/
theorem Queue.handoff (q : Queue p cfg mode epoch services pre item visible done s)
    (plan : s.plan sample = .ok (.transfer (.submit packet) cap resume))
    (protectedOp : packet.op ≠ .read) :
    ∃ r tail clock token op expires before after time,
      s.TransferTurn sample item.result.1 r tail ∧
      item.result.1.transferClock (s.time sample) = .ok clock ∧
      Protected packet op ∧ packet.deadline = some expires ∧
      clock.authorize r token op = .ok expires ∧
      visible.records = before ++ r :: after ∧ before.filter transferable = done ∧
      after.filter transferable = tail.transfers ∧
      Backend.Authorized p mode pre item before r after token op ∧
      Backend.Issued p (pre ++ [item]) token time ∧
      epoch + time ≤ s.time sample ∧ s.time sample ≤ expires.toNat ∧
      expires.toNat = epoch + (time + lim.activationWindow) ∧
      ∀ bytes n, resume bytes = .ok n → Queue p cfg mode epoch services pre item visible (done ++ [r]) n := by
  obtain ⟨_,_,b,r,tail,c,_,turn,read,_,_,_,submitted,_⟩ := plan_submit plan
  obtain ⟨rfl,before,after,pos,seen,front,last⟩ := q.position turn
  rcases packet_cases submitted with plain | ⟨token,op,expires,payload,deadline,req,_,auth,_⟩
  · exact False.elim (protectedOp plain.2.1)
  have checked := q.path.authorized pos req
  obtain ⟨_,_,lo,_,origin,ledger,stamp⟩ := q.path.sample read
  obtain ⟨time,stored,low,high,expiry⟩ := c.authorize_recorded r token op expires auth
  rw [ledger] at stored
  have issuance := q.path.recorded (Activation.State.tick_recorded _ _ _ stored)
  rw [stamp] at low high
  rw [origin] at expiry
  have enough : epoch ≤ s.time sample := Nat.le_trans (Nat.le_add_right _ _) lo
  unfold Instant at *
  exact ⟨r,tail,c,token,op,expires,before,after,time,turn,read,payload,deadline,auth,seen,
    front,last,checked,issuance,by omega,by omega,expiry,q.continue turn plan⟩

/-- Only the specified operation number, service serial, checked
deadline and payload reach the typed ABI callback. -/
theorem Protected.abi {m : Type → Type}
    (native : UInt32 → UInt64 → UInt64 → ByteArray → UInt32 → m ByteArray)
    (protectedOp : Protected packet op) (deadline : packet.deadline = some expires)
    (budget : UInt32) :
    let action := Service.transfer native (.submit packet) budget
      match op with
      | .clipboardWrite text => action = native 2 packet.serial expires text.toUTF8 budget
      | .openDialog d =>
        let code : UInt32 := match d.mode with
          | .openFile => 3
          | .saveFile => 4
          | .directory => 5
        action = native code packet.serial expires (Transfer.panelText d).toUTF8 budget
      | _ => False := by
  cases protectedOp with
  | write text kind bytes => simp only [Service.transfer,kind,deadline,bytes]; rfl
  | panel d kind _ _ bytes =>
    simp only [Service.transfer,kind,deadline,bytes]
    cases d.mode <;> rfl

/-- Before geometry, the launch closure still belongs to this program.
After geometry, the queue comes from its initialized backend history. -/
def Attached (p : Program σ μ ε ρ) (cfg : Backend.Config μ lim) (mode : Runtime.Mode μ)
    (services : Service.Config σ μ) (s : State σ μ ε ρ τ lim) : Prop :=
  (s.session? = none ∧ s.transfers = [] ∧
    s.launching = fun bytes time => Backend.start p cfg bytes mode time services) ∨
  ∃ epoch pre item visible done, Queue p cfg mode epoch services pre item visible done s

theorem Attached.keep (a : Attached p cfg mode services s)
    (same : n.session? = s.session?) (order : n.transfers = s.transfers) (bind : n.launching = s.launching) :
    Attached p cfg mode services n := by
  rcases a with ⟨empty,none_,init⟩ | ⟨_,_,_,_,_,q⟩
  · exact .inl ⟨same.trans empty,order.trans none_,bind.trans init⟩
  · exact .inr ⟨_,_,_,_,_,q.keep same order⟩

private theorem attach_install (path : Backend.Path p cfg mode epoch services item.result.1 (pre ++ [item]))
    (installed : s.install item.result = .ok n) : Attached p cfg mode services n := by
  obtain ⟨_,q⟩ := Queue.install path installed
  exact .inr ⟨_,_,_,_,_,q⟩

theorem Queue.advance (q : Queue p cfg mode epoch services pre item visible done s)
    (phase : s.session? = some (b,out)) (progress : Progress b out s.transfers n) :
    Attached p cfg mode services n := by
  have session := Option.some.inj (phase.symm.trans q.installed)
  cases progress with
  | same eq rest => exact .inr ⟨_,_,_,_,_,q.keep (eq.trans phase.symm) rest⟩
  | @consume r eq head =>
    refine .inr ⟨epoch,pre,item,visible,done ++ [r],q.path,eq.trans phase.symm |>.trans q.installed,
      q.report,?_⟩
    rw [q.order,head,List.append_assoc,List.singleton_append]
  | @turn base receiver result _ change cmd ok installed =>
    have path : Backend.Path p cfg mode epoch services b (pre ++ [item]) := by
      rw [show b = item.result.1 from congrArg Prod.fst session]
      exact q.path
    have adjusted : Backend.Path p cfg mode epoch services receiver (pre ++ [item]) := by
      rcases change with rfl | rfl
      · exact path
      · exact path.adjust .interrupted
    obtain ⟨_,h⟩ := adjusted.boundary
    obtain ⟨prior,i,next,report,src,enters,actual,c⟩ := Backend.Call.budget ok h.bound
    rw [h.time] at c
    let x : Runtime.History.Entry σ μ ε ρ lim := ⟨prior,i,receiver.deferred,next,report⟩
    exact attach_install (pre := pre ++ [item]) (item := ⟨some (receiver,cmd),x,result⟩)
      (.turn (x := x) adjusted ok src enters rfl actual c) installed

theorem Attached.move (a : Attached p cfg mode services s) (h : Movement s n) :
    Attached p cfg mode services n := by
  cases h with
  | stay same order init => exact a.keep same order init
  | @launch base bytes time result empty ok installed =>
    rcases a with ⟨_,_,init⟩ | ⟨_,_,_,_,_,q⟩
    · rw [init] at ok
      obtain ⟨conf,initial,report,actual,_,done,_⟩ := Backend.mac_initial ok
      let x : Runtime.History.Entry σ μ ε ρ lim :=
        ⟨Runtime.History.seed conf p.init.1,.pump,p.init.2,initial,report⟩
      exact attach_install (epoch := time) (pre := []) (item := ⟨none,x,result⟩)
        (.start ok actual done) installed
    · exact False.elim (by have := q.installed; rw [empty] at this; contradiction)
  | active running progress =>
    rcases a with ⟨empty,_⟩ | ⟨_,_,_,_,_,q⟩
    · rw [empty] at running
      contradiction
    · exact q.advance running progress


/-- Every nonterminal return of the scheduler is a prefix. Failure and
shutdown stop at the last such state, whose plan still determines any
outbound handoff, even when its reply fails. -/
inductive Reachable (p : Program σ μ ε ρ) (config : Config μ lim) (mode : Runtime.Mode μ)
    (services : Service.Config σ μ) : State σ μ ε ρ τ lim → Prop where
  | initial {next} (ok : start p config mode services = .ok next) : Reachable p config mode services next
  | step {prior next act} (old : Reachable p config mode services prior) (turn : OneTurn prior next act) :
      Reachable p config mode services next

variable {config : Config μ lim}

theorem Reachable.perform_next {ω : Type} (run : Reachable p config mode services s)
    (ops : Ops (EStateM Error ω) μ ε ρ τ)
    (service : Option (Service.Request → EStateM Error ω ByteArray))
    (transfer : Option (Service.TransferCall → UInt32 → EStateM Error ω ByteArray))
    (accessibility : Option (UInt64 → Ax.Rows → EStateM Error ω Unit))
    (surfaces : Option (Surfaces.Ops (EStateM Error ω))) (w v : ω)
    (h : (perform ops s service transfer accessibility surfaces).run w = .ok (.ok (.inr n)) v) :
    Reachable p config mode services n := by
  obtain ⟨_,turn⟩ := perform_turn ops service transfer accessibility surfaces s n w v h
  exact .step run turn

theorem Reachable.attached (run : Reachable p config mode services s) :
    Attached p config.backend mode services s := by
  induction run with
  | initial ok => exact .inl (start_launch ok)
  | step _ turn ih =>
    obtain ⟨_,move,noted⟩ := turn.movement
    obtain ⟨session,order,bind⟩ := noted.same
    exact (ih.move move).keep session order bind

theorem Reachable.submission (run : Reachable p config mode services s)
    (plan : s.plan sample = .ok (.transfer (.submit packet) cap resume)) :
    ∃ epoch pre item visible done, Queue p config.backend mode epoch services pre item visible done s := by
  rcases run.attached with ⟨_,empty,_⟩ | valid
  · obtain ⟨_,_,_,turn,_⟩ := State.plan_submit plan
    have eq := turn.head.2.1
    rw [empty] at eq
    contradiction
  · exact valid

/-- Protected submission from the actual loop, with no assumed backend
history, activation ledger, session identity or queue discipline. -/
theorem mac_transfer_history (run : Reachable p config mode services s)
    (plan : s.plan sample = .ok (.transfer (.submit packet) cap resume))
    (protectedOp : packet.op ≠ .read) :
    ∃ epoch pre item visible done, Queue p config.backend mode epoch services pre item visible done s ∧
    ∃ r tail clock token op expires before after time,
      s.TransferTurn sample item.result.1 r tail ∧
      item.result.1.transferClock (s.time sample) = .ok clock ∧
      Protected packet op ∧ packet.deadline = some expires ∧
      clock.authorize r token op = .ok expires ∧
      visible.records = before ++ r :: after ∧ before.filter transferable = done ∧
      after.filter transferable = tail.transfers ∧
      Backend.Authorized p mode pre item before r after token op ∧
      Backend.Issued p (pre ++ [item]) token time ∧
      epoch + time ≤ s.time sample ∧ s.time sample ≤ expires.toNat ∧
      expires.toNat = epoch + (time + lim.activationWindow) ∧
      ∀ bytes n, resume bytes = .ok n →
        Queue p config.backend mode epoch services pre item visible (done ++ [r]) n := by
  obtain ⟨_,_,_,_,_,q⟩ := run.submission plan
  exact ⟨_,_,_,_,_,q,q.handoff plan protectedOp⟩


/-! ## Instrumented transfer histories

Keep one position per real turn, even on failures. The trace only exists
in the proof. No production log records sensitive callback arguments. -/

open Observation

variable {ω : Type} {settings : Config μ lim}

/-- The original driver outcome, including the outer host error and the
inner protocol error. -/
abbrev Outcome (ω σ μ ε ρ τ : Type) (lim : Limits) :=
  EStateM.Result Error ω (Result (Sum Stats (State σ μ ε ρ τ lim)))

variable {driver : Driver ω μ ε ρ τ} {w v initial : ω}
  {result : Outcome ω σ μ ε ρ τ lim} {tag : Option Attempt}

/-- Recover both the uninstrumented return and the action projection.
The world is threaded through exactly once and the tag starts empty. -/
theorem observation (ok : driver.observe.perform s (w,none) = attach tag result) :
    driver.perform s w = result ∧ driver.expected s w = tag := by
  rw [Driver.perform_observe] at ok
  cases h : driver.perform s w <;> rw [h] at ok <;> cases result <;>
    simp [attach] at ok ⊢ <;> grind

/-- All continuing driver calls, from actual initialization, in order.
A blank position is retained for every call without a transfer attempt. -/
inductive Steps (p : Program σ μ ε ρ) (settings : Config μ lim) (mode : Runtime.Mode μ)
    (services : Service.Config σ μ) (driver : Driver ω μ ε ρ τ) (initial : ω) :
    List (Option Attempt) → State σ μ ε ρ τ lim → ω → Prop where
  | start {s : _} : Loop.start p settings mode services = .ok s →
      Steps p settings mode services driver initial [] s initial
  | more {past s w next v tag : _} : Steps p settings mode services driver initial past s w →
      driver.observe.perform s (w,none) = .ok (.ok (.inr next)) (v,tag) →
      Steps p settings mode services driver initial (past ++ [tag]) next v

/-- The final attempted call can have *any* outcome. In particular no
continuation, reply or successful service connection is assumed. -/
inductive Trace (p : Program σ μ ε ρ) (settings : Config μ lim) (mode : Runtime.Mode μ)
    (services : Service.Config σ μ) (driver : Driver ω μ ε ρ τ) (initial : ω) :
    List (Option Attempt) → Outcome ω σ μ ε ρ τ lim → Prop where
  | call {past s w tag result : _} : Steps p settings mode services driver initial past s w →
      driver.observe.perform s (w,none) = attach tag result →
      Trace p settings mode services driver initial (past ++ [tag]) result

variable {past log earlier later : List (Option Attempt)} {attempt : Attempt}

/-- Any ordinary continuing return has an instrumented successor. -/
theorem Steps.extend (run : Steps p settings mode services driver initial past s w)
    (ok : driver.perform s w = .ok (.ok (.inr n)) v) :
    Steps p settings mode services driver initial (past ++ [driver.expected s w]) n v :=
  .more run (by rw [Driver.perform_observe,ok]; rfl)

/-- Every actual final call admits an observation, independent of success. -/
theorem Steps.finish (run : Steps p settings mode services driver initial past s w) :
    Trace p settings mode services driver initial (past ++ [driver.expected s w]) (driver.perform s w) :=
  .call run (driver.perform_observe s w)

theorem Steps.current (run : Steps p settings mode services driver initial past s w) :
    Reachable p settings mode services s := by
  induction run with
  | start ok => exact .initial ok
  | @more _ _ _ next v tag _ seen ih =>
    exact ih.perform_next driver.ops driver.service driver.transfer driver.accessibility driver.surfaces _ _
      (observation (tag := tag) (result := .ok (.ok (.inr next)) v) seen).1

private theorem Steps.position (run : Steps p settings mode services driver initial log n v)
    (split : log = earlier ++ some attempt :: later) :
    ∃ s w result, Steps p settings mode services driver initial earlier s w ∧
      driver.observe.perform s (w,none) = attach (some attempt) result := by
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
theorem Trace.position (run : Trace p settings mode services driver initial log result)
    (split : log = earlier ++ some attempt :: later) :
    ∃ s w, Steps p settings mode services driver initial earlier s w ∧
      driver.expected s w = some attempt ∧ (later = [] → driver.perform s w = result) := by
  cases run with
  | call prior observed =>
    rcases List.eq_nil_or_concat later with rfl | ⟨rest,k,rfl⟩
    · obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp split
      obtain ⟨actual,found⟩ := observation observed
      exact ⟨_,_,prior,found,fun _ => actual⟩
    rw [List.concat_eq_append,← List.cons_append,← List.append_assoc] at split
    obtain ⟨_,_,_,prefixRun,seen⟩ := prior.position (List.append_singleton_inj.mp split).1
    exact ⟨_,_,prefixRun,(observation seen).2,by simp⟩

inductive Executed (p : Program σ μ ε ρ) (settings : Config μ lim) (mode : Runtime.Mode μ)
    (services : Service.Config σ μ) (driver : Driver ω μ ε ρ τ) (initial : ω) :
    Nat → Outcome ω σ μ ε ρ τ lim → Prop where
  | first {s : _} : Loop.start p settings mode services = .ok s →
      Executed p settings mode services driver initial 1 (driver.perform s initial)
  | next {count s w : _} : Executed p settings mode services driver initial count (.ok (.ok (.inr s)) w) →
      Executed p settings mode services driver initial (count+1) (driver.perform s w)

/-- A continuing observed call preserves its tag and produces the exact
world and state for the next clock sample. -/
theorem Trace.continues (run : Trace p settings mode services driver initial log (.ok (.ok (.inr s)) w)) :
    Steps p settings mode services driver initial log s w := by
  cases run with
  | call prior observed => exact .more prior observed

/-- Erasing the tags recovers each ordinary call with no skipped budget. -/
theorem Trace.executed (run : Trace p settings mode services driver initial log result) :
    Executed p settings mode services driver initial log.length result := by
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
    Executed p settings mode services driver initial count result ↔
      ∃ log, Trace p settings mode services driver initial log result ∧ log.length = count := by
  constructor
  · intro execution
    induction execution with
    | first ok =>
      exact ⟨_,(Steps.start (driver := driver) (initial := initial) (services := services) ok).finish,rfl⟩
    | next _ ih =>
      obtain ⟨_,trace,rfl⟩ := ih
      exact ⟨_,trace.continues.finish,by simp⟩
  · rintro ⟨_,trace,rfl⟩
    exact trace.executed


/-- The exact continuation for a submitted transfer or a file reply. -/
inductive Chosen (s : State σ μ ε ρ τ lim) (time : Instant) :
    Attempt → (ByteArray → Result (State σ μ ε ρ τ lim)) → Prop where
  | transfer {req budget k} (plan : s.plan time = .ok (.transfer req budget k)) :
      Chosen s time ⟨req,budget⟩ k
  | files {serial budget k} (plan : s.plan time = .ok (.files serial budget k)) :
      Chosen s time ⟨.files serial,budget⟩ (fun bytes => k (some bytes))
  | opened {serial budget k} (plan : s.plan time = .ok (.opened serial budget k)) :
      Chosen s time ⟨.files serial,budget⟩ (fun bytes => k (some bytes))

theorem Chosen.perform {send} {u : ω} (selected : Chosen s sample attempt resume)
    (now : driver.ops.now w = .ok sample u) (enabled : driver.transfer = some send) :
    driver.perform s w =
      match send attempt.request attempt.budget u with
      | .error err v => .error err v
      | .ok bytes v => .ok (Sum.inr <$> resume bytes) v := by
  cases selected with
  | transfer plan | files plan | opened plan =>
    simp only [Driver.perform,perform,performWith,bind,EStateM.bind,pure,EStateM.pure,now,plan,enabled]
    split <;> rename_i eq <;> rw [eq]

theorem Trace.call_at (run : Trace p settings mode services driver initial log result)
    (split : log = earlier ++ some attempt :: later) :
    ∃ s w t u send k, Steps p settings mode services driver initial earlier s w ∧
      driver.ops.now w = .ok t u ∧ driver.transfer = some send ∧ Chosen s t attempt k ∧
      (later = [] → driver.perform s w = result) := by
  obtain ⟨s,w,before,found,last⟩ := run.position split
  unfold Driver.expected at found
  split at found
  · contradiction
  rename_i t u now
  split at found
  all_goals try contradiction
  rename_i act plan
  cases enabled : driver.transfer with
  | none => rw [enabled] at found; contradiction
  | some send =>
    rw [enabled] at found
    cases act <;> simp only [Option.bind,selected] at found <;> cases found
    all_goals first
      | exact ⟨s,w,t,u,send,_,before,now,rfl,.transfer plan,last⟩
      | exact ⟨s,w,t,u,send,_,before,now,rfl,.files plan,last⟩
      | exact ⟨s,w,t,u,send,_,before,now,rfl,.opened plan,last⟩

/-- A failed last service call is still observed. The state and error
are precisely those returned by the matching transfer binding. -/
theorem Trace.service_loss {err : Error}
    (run : Trace p settings mode services driver initial (earlier ++ [some attempt]) (.error err v)) :
    ∃ s w t u send k, Steps p settings mode services driver initial earlier s w ∧
      driver.ops.now w = .ok t u ∧ driver.transfer = some send ∧ Chosen s t attempt k ∧
      send attempt.request attempt.budget u = .error err v := by
  obtain ⟨s,w,t,u,send,k,before,now,enabled,chosen,last⟩ := run.call_at (later := []) rfl
  have failed := last rfl
  rw [chosen.perform now enabled] at failed
  split at failed
  · cases failed
    exact ⟨_,_,_,_,_,_,before,now,enabled,chosen,by assumption⟩
  · contradiction


/-- The unbound transfer path emits nothing and fails in the driver,
even if the planner already authorized the submission. -/
theorem missing_binding {u : ω} {request}
    (now : driver.ops.now w = .ok sample u) (missing : driver.transfer = none)
    (plan : s.plan sample = .ok (.transfer request cap resume)) :
    driver.expected s w = none ∧ driver.perform s w =
      .ok (.error (.unsupported "missing AppKit transfer binding")) u := by
  simp only [Driver.expected,Driver.perform,perform,performWith,bind,EStateM.bind,pure,EStateM.pure,
    now,plan,missing]
  exact ⟨rfl,trivial⟩

/-- Every observed transfer outside the distinct file service uses the
exact checked budget and continuation. This also classifies panel polling
and cancellation by the serial pending at that call. -/
theorem Trace.bound {req : Service.TransferCall}
    (run : Trace p settings mode services driver initial log result)
    (split : log = earlier ++ some ⟨req,cap⟩ :: later)
    (notFiles : ∀ serial, req ≠ .files serial) :
    ∃ s w t u send k, Steps p settings mode services driver initial earlier s w ∧
      driver.ops.now w = .ok t u ∧ driver.transfer = some send ∧
      s.plan t = .ok (.transfer req cap k) ∧ CheckedCall s req cap k ∧
      (later = [] → driver.perform s w = result) ∧
      driver.perform s w =
        match send req cap u with
        | .error err v => .error err v
        | .ok bytes v => .ok (Sum.inr <$> k bytes) v := by
  obtain ⟨s,w,t,u,send,k,before,now,enabled,chosen,last⟩ := run.call_at split
  have actual := chosen.perform now enabled
  cases chosen with
  | transfer plan => exact ⟨s,w,t,u,send,k,before,now,enabled,plan,State.plan_checked plan,last,actual⟩
  | files | opened => exact False.elim (notFiles _ rfl)

abbrev Native (ω : Type) :=
  UInt32 → UInt64 → UInt64 → ByteArray → UInt32 → EStateM Error ω ByteArray

/-- Exact native arguments on every observed protected call, including
the last call when the binding throws. No promise of execution by AppKit. -/
theorem Trace.protected_abi {native : Native ω}
    (run : Trace p settings mode services driver initial log result)
    (split : log = earlier ++ some ⟨.submit packet,cap⟩ :: later)
    (bound : driver.transfer = some (Service.transfer native))
    (kind : packet.op ≠ .read) :
    ∃ s w t u k epoch pre item visible done r tail clock token op expires before after time,
      Steps p settings mode services driver initial earlier s w ∧ driver.ops.now w = .ok t u ∧
      s.plan t = .ok (.transfer (.submit packet) cap k) ∧ cap = (Service.TransferCall.submit packet).budget lim ∧
      Queue p settings.backend mode epoch services pre item visible done s ∧
      s.TransferTurn t item.result.1 r tail ∧ item.result.1.transferClock (s.time t) = .ok clock ∧
      Protected packet op ∧ packet.deadline = some expires ∧ clock.authorize r token op = .ok expires ∧
      visible.records = before ++ r :: after ∧ before.filter transferable = done ∧
      after.filter transferable = tail.transfers ∧
      Backend.Authorized p mode pre item before r after token op ∧
      Backend.Issued p (pre ++ [item]) token time ∧
      epoch + time ≤ s.time t ∧ s.time t ≤ expires.toNat ∧
      expires.toNat = epoch + (time + lim.activationWindow) ∧
      (later = [] → driver.perform s w = result) ∧
      let finish := fun reply : EStateM.Result Error ω ByteArray =>
        match reply with
        | .error err v => EStateM.Result.error err v
        | .ok bytes v => EStateM.Result.ok (Sum.inr (α := Stats) <$> k bytes) v
      match op with
      | .clipboardWrite text => driver.perform s w = finish (native 2 packet.serial expires text.toUTF8 cap u)
      | .openDialog d =>
        let code : UInt32 := match d.mode with
          | .openFile => 3
          | .saveFile => 4
          | .directory => 5
        driver.perform s w = finish (native code packet.serial expires (Transfer.panelText d).toUTF8 cap u)
      | _ => False := by
  obtain ⟨s,w,t,u,send,k,steps,now,enabled,plan,checked,last,actual⟩ :=
    run.bound split (by intro serial bad; cases bad)
  obtain ⟨epoch,pre,item,visible,done,q,r,tail,clock,token,op,expires,before,after,time,
    turn,read,payload,deadline,authorized,order,front,rest,allowed,issued,low,high,expiry,_⟩ :=
      mac_transfer_history steps.current plan kind
  have eq := Option.some.inj (enabled.symm.trans bound)
  subst send
  refine ⟨s,w,t,u,k,epoch,pre,item,visible,done,r,tail,clock,token,op,expires,before,after,time,
    steps,now,plan,checked.1,q,turn,read,payload,deadline,authorized,order,front,rest,allowed,issued,
    low,high,expiry,last,?_⟩
  have abi := Protected.abi native payload deadline cap
  cases op <;> cases payload <;> dsimp only at abi ⊢ <;> rw [abi] at actual <;> exact actual


/-- A panel submission takes the next non-wrapping serial of this dialog
service. Successful replies cannot replace the pending dialog or its
handler. They preserve it or settle the matching serial. -/
theorem Trace.panel {dialogMode : DialogMode}
    (run : Trace p settings mode services driver initial log result)
    (split : log = earlier ++ some ⟨.submit packet,cap⟩ :: later)
    (kind : packet.op = .panel dialogMode) :
    ∃ s w t k b r tail token d clock pending notify,
      Steps p settings mode services driver initial earlier s w ∧
      s.plan t = .ok (.transfer (.submit packet) cap k) ∧
      s.TransferTurn t b r tail ∧ r.request = .privileged token (.openDialog d) ∧ d.mode = dialogMode ∧
      b.transferClock (s.time t) = .ok clock ∧ b.services.panel = some notify ∧
      s.dialogs.dispatch clock r = .ok (pending,packet) ∧
      s.dialogs.serial ≠ 0xffffffffffffffff ∧ packet.serial = s.dialogs.serial + 1 ∧
      pending.serial = packet.serial ∧ pending.pending = some d ∧
      ∀ bytes n, k bytes = .ok n → PanelReply pending s.queued notify bytes n := by
  obtain ⟨s,w,t,_,_,k,steps,_,_,plan,_⟩ := run.bound split (by intro serial bad; cases bad)
  obtain ⟨_,_,b,r,tail,_,_,turn,_,_,_,_,submitted,_⟩ := plan_submit plan
  cases submitted with
  | read _ op | write _ _ _ _ _ op => rw [kind] at op; contradiction
  | panel token d _ req _ _ _ op =>
    obtain ⟨clock,pending,notify,service,read,dispatch,replies⟩ := turn.panel_response req plan
    obtain ⟨send,same⟩ := panel_submit dispatch
    obtain ⟨room,serial,_⟩ := Transfer.submit_checked send
    obtain ⟨_,_,actual,waiting,_⟩ := Panels.State.dispatch_types dispatch
    rw [req] at actual
    cases actual
    exact ⟨s,w,t,k,b,r,tail,token,d,clock,pending,notify,steps,plan,turn,req,
      Transfer.Op.panel.inj (op.symm.trans kind),read,service,dispatch,room,serial,same,waiting,replies⟩

theorem Trace.read_abi {native : Native ω}
    (run : Trace p settings mode services driver initial log result)
    (split : log = earlier ++ some ⟨.submit packet,cap⟩ :: later)
    (bound : driver.transfer = some (Service.transfer native)) (kind : packet.op = .read) :
    ∃ s w t u k b r tail,
      Steps p settings mode services driver initial earlier s w ∧ driver.ops.now w = .ok t u ∧
      s.plan t = .ok (.transfer (.submit packet) cap k) ∧ s.TransferTurn t b r tail ∧
      ((∃ reply, r.request = .clipboardRead reply) ∨ ∃ ticket, r.request = .fieldPaste ticket) ∧
      packet.deadline = none ∧ packet.bytes.extract 32 packet.bytes.size = .empty ∧
      driver.perform s w =
        match native 1 packet.serial 0 .empty cap u with
        | .error err v => .error err v
        | .ok bytes v => .ok (Sum.inr <$> k bytes) v := by
  obtain ⟨s,w,t,u,send,k,steps,now,enabled,plan,_,_,actual⟩ :=
    run.bound split (by intro serial bad; cases bad)
  obtain ⟨_,_,b,r,tail,_,_,turn,_,_,_,_,submitted,_⟩ := plan_submit plan
  cases submitted with
  | panel _ _ _ _ _ _ _ op | write _ _ _ _ _ op => rw [kind] at op; contradiction
  | read req _ deadline bytes =>
    rw [Option.some.inj (enabled.symm.trans bound)] at actual
    simp only [Service.transfer,kind,deadline,Option.getD,bytes] at actual
    exact ⟨s,w,t,u,k,b,r,tail,steps,now,plan,turn,req,deadline,bytes,actual⟩


/-- Only polling and revocation can use the panel control operations.
Neither transmits a deadline or payload. A successful revocation clears
the pending panel and the reply queue. -/
theorem Trace.control_abi {native : Native ω} {req : Service.TransferCall}
    (run : Trace p settings mode services driver initial log result)
    (split : log = earlier ++ some ⟨req,cap⟩ :: later)
    (bound : driver.transfer = some (Service.transfer native))
    (control : (∃ serial, req = .pollPanel serial) ∨ ∃ packet, req = .revoke packet) :
    ∃ s w t u k code, Steps p settings mode services driver initial earlier s w ∧
      driver.ops.now w = .ok t u ∧ s.plan t = .ok (.transfer req cap k) ∧ CheckedCall s req cap k ∧
      s.dialogs.pending.isSome ∧
      ((req = .pollPanel s.dialogs.serial ∧ code = 6) ∨
        (∃ d, s.dialogs.pending = some d ∧
          req = .revoke (Transfer.revoke (.panel d.mode) s.dialogs.serial) ∧ code = 7 ∧ cap = 0 ∧
          ∀ bytes n, k bytes = .ok n → n.dialogs.pending = none ∧ n.queued = [])) ∧
      driver.perform s w =
        match native code s.dialogs.serial 0 .empty cap u with
        | .error err v => .error err v
        | .ok bytes v => .ok (Sum.inr <$> k bytes) v := by
  obtain ⟨s,w,t,u,send,k,steps,now,enabled,plan,checked,_,actual⟩ :=
    run.bound split (by intro serial bad; rcases control with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> contradiction)
  rw [Option.some.inj (enabled.symm.trans bound)] at actual
  rcases control with ⟨serial,rfl⟩ | ⟨packet,rfl⟩
  · obtain ⟨rfl,pending,_⟩ := checked.2.2
    exact ⟨s,w,t,u,k,6,steps,now,plan,checked,pending,.inl ⟨rfl,rfl⟩,actual⟩
  · obtain ⟨d,pending,rfl,clean⟩ := checked.2.2
    refine ⟨s,w,t,u,k,7,steps,now,plan,checked,by simp [pending],.inr
      ⟨d,pending,rfl,rfl,checked.1,?_⟩,actual⟩
    exact fun bytes n ok => ⟨(clean bytes n ok).1,(clean bytes n ok).2.2⟩

end LeanGtk.Mac.Loop.Dispatch
