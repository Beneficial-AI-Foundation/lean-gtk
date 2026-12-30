import LeanGtk.Backend.X11.History
import LeanGtk.Backend.X11.Portal
import LeanGtk.Backend.Portal.History

/-! # X11 service collection (review/PLAN.md §3c)

A completed ordinary display batch appends the selected records in report
order. Overflow freezes charging while preserving selected records for
failure notices. The portal skips denial records, including the ones
inserted or sanitized by the clipboard adapter.
-/

namespace LeanGtk.Driver.Loop
open WindowRoster (Owner)
open Commands (Receipt)

variable {β σ μ ε ρ : Type} {lim : Limits}

/-- The exact selected subsequence, retaining owner generations and repeated
occurrences. No decision depends on the contents of the current queue. -/
def Hooks.selected (hooks : Hooks β σ μ ε) (reports : List (Windows.Output μ ε)) :=
  (reports.flatMap (·.records.toList)).filter (fun item => (hooks.capture item.2).isSome)

private theorem Service.record_queue (b : Service β σ μ ε) (item : Owner × Receipt μ ε) :
    (b.record item).hooks = b.hooks ∧ (b.record item).pump = b.pump ∧
    (b.record item).queue.toList = b.queue.toList ++
      [item].filter (fun i => (b.hooks.capture i.2).isSome) := by
  unfold record
  cases cap : b.hooks.capture item.2 with
  | none => simp [cap]
  | some n =>
    dsimp only
    split
    · simp [cap]
    split
    · simp [cap]
    split <;> simp [cap]

private theorem Service.fold_queue (b : Service β σ μ ε) (items : List (Owner × Receipt μ ε)) :
    let next := items.foldl Service.record b
    next.hooks = b.hooks ∧ next.pump = b.pump ∧
    next.queue.toList = b.queue.toList ++ items.filter (fun i => (b.hooks.capture i.2).isSome) := by
  induction items generalizing b with
  | nil => simp
  | cons item items ih =>
    obtain ⟨hooks,pump,queue⟩ := b.record_queue item
    obtain ⟨same,kept,appended⟩ := ih (b.record item)
    refine ⟨same.trans hooks,kept.trans pump,appended.trans ?_⟩
    rw [hooks,queue,List.append_assoc,← List.filter_append]
    rfl

/-- Completion preserves the pump and appends exactly the selected sequence
even if a charge failed in it. If one failed in an earlier batch, nothing is
appended, and `State.orphans` has the answers. The queue alone does not authorize transmission. -/
theorem Service.gather_queue (b : Service β σ μ ε) (out : X11.Multi.Output μ ε) :
    (b.gather out).hooks = b.hooks ∧ (b.gather out).pump = b.pump ∧
    (b.gather out).queue.toList = b.queue.toList ++
      if b.excess.isSome then [] else b.hooks.selected out.outputs.toList := by
  unfold gather
  dsimp only
  split
  · exact ⟨rfl,rfl,(List.append_nil _).symm⟩
  · exact b.fold_queue _

/-- If a charge has already failed, every suffix keeps the first error
and leaves the cost frozen at the last successfully charged prefix. -/
theorem Service.excess_suffix (b : Service β σ μ ε) (items : List (Owner × Receipt μ ε))
    {err : Error} (failed : b.excess = some err) :
    let next := items.foldl Service.record b
    next.excess = some err ∧ next.cost = b.cost := by
  induction items generalizing b with
  | nil => exact ⟨failed,rfl⟩
  | cons item items ih =>
    have one : (b.record item).excess = some err ∧ (b.record item).cost = b.cost := by
      unfold record
      cases b.hooks.capture item.2 <;> simp [failed]
    exact ⟨(ih _ one.1).1,(ih _ one.1).2.trans one.2⟩

/-- Successful writes expose exactly the prior queue or one ordered append.
No service can appear or disappear in this call. -/
theorem State.sent_queue {s next : State β σ μ ε ρ} {out : X11.Multi.Output μ ε} {n : Nat}
    {stopAfter : Option Duration} {t : Instant} {critical : Bool}
    (ok : s.sent out n stopAfter t critical = .ok next) :
    next.service.map (·.queue.toList) = s.service.map fun b =>
      b.queue.toList ++ if s.off+n < out.display.size ∨ critical ∨ b.excess.isSome then []
        else b.hooks.selected out.outputs.toList := by
  have result := (sent_service ok).2.2
  split at result
  · rename_i short
    rw [result.1]
    cases s.service with
    | none => rfl
    | some b =>
      have skip : s.off+n < out.display.size ∨ critical ∨ b.excess.isSome :=
        short.elim .inl fun h => .inr (.inl h)
      simp [skip]
  · rename_i done
    rw [result.1]
    cases s.service with
    | none => rfl
    | some b =>
      rw [not_or] at done
      simp [done,(b.gather_queue out).2.2]

/-! ## What a service keeps (Plan.md §4.14 S-7, review/PLAN.md §7b) -/

/-- Without an excess the queue of a service is within `eventQueue` commands and `displayReply` bytes. -/
def Service.Charged (b : Service β σ μ ε) : Prop :=
  b.excess = none → b.queue.size ≤ Limits.default.eventQueue ∧ b.cost ≤ Limits.default.displayReply

private theorem Service.record_charged {b : Service β σ μ ε} (h : b.Charged) (item : Owner × Receipt μ ε) :
    (b.record item).Charged ∧ (b.record item).queue.size ≤ b.queue.size + 1 := by
  unfold record
  cases b.hooks.capture item.2 with
  | none => exact ⟨h,Nat.le_succ _⟩
  | some n =>
    dsimp only
    split
    · rename_i over
      refine ⟨fun none => ?_,by simp⟩
      have none : b.excess = Option.none := none
      rw [none] at over
      contradiction
    cases count : Limits.default.check .eventQueue (b.queue.size+1) with
    | error e => refine ⟨fun none => ?_,?_⟩ <;> first | contradiction | simp
    | ok _ =>
      dsimp only
      cases size : Limits.default.check .displayReply (b.cost+n) with
      | error e => refine ⟨fun none => ?_,?_⟩ <;> first | contradiction | simp
      | ok _ =>
        exact ⟨fun _ => ⟨by simpa [Limits.get] using (Limits.check_eq_ok_iff ..).mp count,
          (Limits.check_eq_ok_iff ..).mp size⟩,by simp⟩

private theorem Service.fold_charged {b : Service β σ μ ε} (h : b.Charged)
    (items : List (Owner × Receipt μ ε)) :
    (items.foldl Service.record b).Charged ∧
      (items.foldl Service.record b).queue.size ≤ b.queue.size + items.length := by
  induction items generalizing b with
  | nil => exact ⟨h,Nat.le_refl _⟩
  | cons item items ih =>
    obtain ⟨one,size⟩ := record_charged h item
    obtain ⟨all,more⟩ := ih one
    exact ⟨all,by rw [List.foldl_cons,List.length_cons]; omega⟩

/-- Collecting a batch keeps the budget, or marks the excess. The queue grows by the commands of one batch
at most, and by nothing once there is an excess. So it never has more than the limit and one batch. -/
theorem Service.gather_charged {b : Service β σ μ ε} (h : b.Charged) (out : X11.Multi.Output μ ε) :
    (b.gather out).Charged ∧ (b.gather out).queue.size ≤
      b.queue.size + if b.excess.isSome then 0
        else (out.outputs.toList.flatMap (·.records.toList)).length := by
  unfold gather
  dsimp only
  split
  · exact ⟨h,Nat.le_refl _⟩
  · exact fold_charged h _

/-- Consuming the head of the queue releases its charge. -/
theorem Service.Charged.step {b next : Service β σ μ ε} {i : DBus.Pump.Input (Update σ μ ε)} {n : Nat}
    (h : b.Charged) (fifo : b.queue.toList = (supplied i).toList ++ next.queue.toList)
    (excess : next.excess = b.excess) (cost : next.cost = b.cost - n) : next.Charged := by
  intro none
  obtain ⟨size,bytes⟩ := h (excess ▸ none)
  have len := congrArg List.length fifo
  simp only [Array.length_toList,List.length_append] at len
  exact ⟨by omega,by omega⟩

/-- The same for the service of a loop, if it has one. -/
def State.Charged (s : State β σ μ ε ρ) : Prop := ∀ b, s.service = some b → b.Charged

/-- A display write keeps it. -/
theorem State.Charged.sent {s next : State β σ μ ε ρ} {out : X11.Multi.Output μ ε} {n stop t critical}
    (h : s.Charged) (ok : s.sent out n stop t critical = .ok next) : next.Charged := by
  have effect := (State.sent_service ok).2.2
  intro b link
  split at effect
  · exact h b (effect.1 ▸ link)
  · rw [effect.1] at link
    obtain ⟨old,had,rfl⟩ := Option.map_eq_some_iff.mp link
    exact (Service.gather_charged (h old had) out).1

open X11.Multi

/-- The only extra records the scheduler may insert are refusals. A
service ignoring denials therefore selects the same ordered sequence
from visible and original reports, for either profile. -/
theorem Hooks.selected_aligned (hooks : Hooks β σ μ ε)
    (skip : ∀ cmd err, hooks.capture ⟨cmd,.denied err⟩ = none)
    {profile : Option Windows.Restricted.Profile} {edges : List (Edge σ μ ε ρ lim)}
    {raw seen : List (Windows.Output μ ε)} (aligned : Iteration.Aligned profile edges raw seen) :
    hooks.selected seen = hooks.selected raw := by
  have scrub (xs : List (Owner × Receipt μ ε)) :
      (xs.map SlotTransfer.publicReceipt).filter (fun i => (hooks.capture i.2).isSome) =
      xs.filter (fun i => (hooks.capture i.2).isSome) := by
    induction xs with
    | nil => rfl
    | cons item xs ih =>
      obtain ⟨o,cmd,req⟩ := item
      rw [List.map_cons,List.filter_cons,List.filter_cons,ih]
      cases req <;> first | rfl | simp [SlotTransfer.publicReceipt,Windows.Restricted.denial,skip]
  unfold selected
  induction aligned with
  | empty => rfl
  | more head _ ih =>
    simp only [List.flatMap_append,List.filter_append,ih]
    rcases head.records with eq | ⟨_,_,o,r,_,_,_,_,failure,report,_,rfl,eq⟩
    · rw [eq]
    rw [eq]
    split
    · cases failure <;> simp [skip]
    · rw [List.filter_append,scrub]
      cases failure <;> simp [Windows.Restricted.denial,skip]

/-- The actual portal grant ignores all denials. This applies even to
the additional backend failures from a clipboard completion. -/
theorem portals_selected_aligned (address : DBus.Address)
    (complete : Portal.Dispatch.Completion → Option μ)
    {profile : Option Windows.Restricted.Profile} {edges : List (Edge σ μ ε ρ lim)}
    {raw seen : List (Windows.Output μ ε)} (aligned : Iteration.Aligned profile edges raw seen) :
    let hooks := (portals σ μ ε address complete).hooks
    hooks.selected seen = hooks.selected raw :=
  Hooks.selected_aligned _ (fun _ _ => rfl) aligned

/-- Every new excess has an exact first failing position. Queue capacity
takes precedence over the byte budget. The final charge is the amount
already accumulated at that position, independent of later items. -/
theorem Service.first_excess (b : Service β σ μ ε) (items : List (Owner × Receipt μ ε))
    (clear : b.excess = none) {err : Error}
    (failed : (items.foldl Service.record b).excess = some err) :
    ∃ pre item post n, items = pre ++ item :: post ∧
      let prior := pre.foldl Service.record b
      prior.excess = none ∧ prior.hooks.capture item.2 = some n ∧
      (items.foldl Service.record b).cost = prior.cost ∧
      (Limits.default.check .eventQueue (prior.queue.size+1) = .error err ∨
        (Limits.default.check .eventQueue (prior.queue.size+1) = .ok () ∧
          Limits.default.check .displayReply (prior.cost+n) = .error err)) := by
  induction items generalizing b with
  | nil => simp [clear] at failed
  | cons item items ih =>
    cases one : (b.record item).excess with
    | none =>
      obtain ⟨pre,x,post,n,eq,rest⟩ := ih _ one failed
      exact ⟨item :: pre,x,post,n,by rw [eq]; rfl,rest⟩
    | some e =>
      obtain ⟨first,cost⟩ := (b.record item).excess_suffix items one
      cases Option.some.inj (first.symm.trans failed)
      cases cap : b.hooks.capture item.2 with
      | none => simp [record,cap,clear] at one
      | some n =>
        refine ⟨[],item,items,n,rfl,clear,cap,?_⟩
        dsimp only [List.foldl_cons,List.foldl_nil]
        rw [cost]
        cases queue : Limits.default.check .eventQueue (b.queue.size+1) <;>
          cases bytes : Limits.default.check .displayReply (b.cost+n) <;>
          simp [record,cap,clear,queue,bytes] at one ⊢ <;> exact one

/-! ## Service updates and protected starts -/

variable {x : X11.Multi.State σ μ ε ρ .default} {out : X11.Multi.Output μ ε}
  {t : Instant} {r : Posix.Ready} {s : Loop.State β σ μ ε ρ} {b : Service β σ μ ε}

/-- Before the entropy request, service updates use the current settled
machine and the exact first queue item. A blocked start leaves the source
empty even if a dirty snapshot or a recheck causes an application step. -/
theorem State.work_source {u : Update σ μ ε} (link : s.service = some b)
    (work : s.work x out r t = .ok (.step (.application u))) :
    b.Submits r t ∧ (∃ m, Settled x out m ∧ u.windows = m.state) ∧
    u.now = t-x.epoch ∧ u.entropy = .empty ∧
    (∀ item, u.source = some item ↔
      b.hooks.canStart b.pump.model = true ∧ b.queue[0]? = some item) ∧
    (u.source = none ↔ b.hooks.canStart b.pump.model = false ∨ b.queue[0]? = none) ∧
    u.needsToken = (u.source.any fun i => b.hooks.needsToken i.2) ∧
    u.window = ((u.source.bind fun i => x.session.bind (·.windowOf i.1)).map (·.id)).getD 0 := by
  obtain ⟨other,m,found,submit,settled,rfl⟩ := State.work_application_iff.mp work
  cases Option.some.inj (found.symm.trans link)
  refine ⟨submit,⟨m,settled,rfl⟩,rfl,rfl,?_,?_,rfl,rfl⟩
  all_goals cases flag : b.hooks.canStart b.pump.model <;> simp [Service.updateFor,flag]

/-- Every attempt under a protected service requires a fresh successful
check on the settled machine, even with a previously approved queue head. -/
theorem State.protected_permit_iff (link : s.service = some b)
    (protectedWrite : b.hooks.protectedWrite b.pump.model = true) :
    s.permit x out t = true ↔
      ∃ m, Settled x out m ∧ b.hooks.permit b.pump.model m.state (t-x.epoch) = true := by
  rw [State.permit_iff]
  simp [link,protectedWrite]

/-- Without a completed budget the loop can neither start a protected
write nor grant a permit. Partial continuations are separate. -/
theorem State.unsettled_blocked (link : s.service = some b)
    (protectedWrite : b.hooks.protectedWrite b.pump.model = true)
    (unsettled : ¬ ∃ m, Settled x out m) :
    s.permit x out t = false ∧
    ∀ bytes, s.work x out r t ≠ .ok (.write bytes 0) := by
  constructor
  · apply Bool.eq_false_iff.mpr
    intro ok
    obtain ⟨m,ready,_⟩ := (State.protected_permit_iff link protectedWrite).mp ok
    exact unsettled ⟨m,ready⟩
  intro bytes ok
  obtain ⟨other,found,_,_,protectedStart,_⟩ := State.work_write_iff.mp ok
  cases Option.some.inj (found.symm.trans link)
  exact unsettled (protectedStart rfl protectedWrite).2.2

variable {bus : Loop.State (Portal.Dispatch.State μ ε .default) σ μ ε ρ}
  {service : Service (Portal.Dispatch.State μ ε .default) σ μ ε}
  {address : DBus.Address} {complete : Portal.Dispatch.Completion → Option μ}
  {profile : Option Windows.Restricted.Profile} {p : Program σ μ ε ρ}
  {mode : Runtime.Mode μ} {cfg : Option (Runtime.Config μ .default)}
  {entries : List (Windows.History.Entry σ μ ε ρ .default)}

/-- The actual portal grant at the separately sampled attempt time.
This links the pure permit to a validated event in the installed history.
It says nothing about elapsed time between checking and native I/O. -/
theorem portals_permit_validated (link : bus.service = some service)
    (hooks : service.hooks = (portals σ μ ε address complete).hooks)
    (pending : service.pump.model.callPending = true)
    (history : Installation.Recorded profile p mode cfg x.runtime entries)
    (ok : bus.permit x out t = true) :
    ∃ m settings j w req issued,
      Settled x out m ∧ cfg = some settings ∧
      Windows.History.Run profile p settings mode true m entries ∧
      service.pump.model.firstByte m.state (t-x.epoch) = true ∧
      service.pump.model.job = some j ∧ Portal.Dispatch.live m.state j.owner = some w ∧
      Portal.Commands.prepare .default (Portal.Dispatch.ledger m.state (t-x.epoch) w)
        j.peer j.receipt = .ok req ∧
      j.receipt.command = Cmd.guarded req.token req.operation ∧
      j.receipt.request = .privileged req.token req.operation ∧
      req.Matches .default j.peer ∧ service.pump.model.active = Portal.Dispatch.ruleFor req.payload ∧
      Windows.History.ValidatedMint profile mode p settings true entries j.owner req.token issued ∧
      issued ≤ (Portal.Dispatch.ledger m.state (t-x.epoch) w).now ∧
      (Portal.Dispatch.ledger m.state (t-x.epoch) w).now ≤ issued + Limits.default.activationWindow ∧
      t-x.epoch ≤ issued + Limits.default.activationWindow := by
  obtain ⟨m,ready,permit⟩ :=
    (State.protected_permit_iff link (by rw [hooks]; exact pending)).mp ok
  rw [hooks] at permit
  change service.pump.model.firstByte m.state (t-x.epoch) = true at permit
  obtain ⟨settings,eq,run⟩ := RuntimeBudget.recorded_run history ready.2.2.1
  obtain ⟨j,w,req,issued,job,live,prepare,command,request,matchesReq,rule,valid,_,bounds⟩ :=
    Portal.Dispatch.History.first_byte_validated run _ _ permit
  exact ⟨m,settings,j,w,req,issued,ready,eq,run,permit,job,live,prepare,command,request,
    matchesReq,rule,valid,bounds⟩

/-- A lost or replaced owner cannot be substituted by another live window
of the same key. This denial does not depend on the transport clock. -/
theorem portals_stale_owner (link : bus.service = some service)
    (hooks : service.hooks = (portals σ μ ε address complete).hooks)
    (pending : service.pump.model.callPending = true)
    {j : Portal.Dispatch.Job μ ε} (job : service.pump.model.job = some j)
    (gone : ∀ m, Settled x out m → m.state.roster.live j.owner = false) :
    bus.permit x out t = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨m,ready,permit⟩ :=
    (State.protected_permit_iff link (by rw [hooks]; exact pending)).mp ok
  rw [hooks] at permit
  obtain ⟨other,w,_,found,live,_⟩ := service.pump.model.rechecked m.state (t-x.epoch) permit
  cases Option.some.inj (found.symm.trans job)
  have current := (Portal.Dispatch.History.live_stored live).2.1
  rw [gone m ready] at current
  contradiction

/-- A stale retry fails at the new permit sample regardless of a successful
earlier scheduling decision or an intervening gesture. -/
theorem portals_expired (link : bus.service = some service)
    (hooks : service.hooks = (portals σ μ ε address complete).hooks)
    (pending : service.pump.model.callPending = true)
    {settings : Runtime.Config μ .default}
    (history : Installation.Recorded profile p mode (some settings) x.runtime entries)
    {j : Portal.Dispatch.Job μ ε} (job : service.pump.model.job = some j)
    {token : UserActivation} {op : Privileged} (request : j.receipt.request = .privileged token op)
    {issued : Instant}
    (valid : Windows.History.ValidatedMint profile mode p settings true entries j.owner token issued)
    (late : issued + Limits.default.activationWindow < t-x.epoch) :
    bus.permit x out t = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨m,ready,permit⟩ :=
    (State.protected_permit_iff link (by rw [hooks]; exact pending)).mp ok
  rw [hooks] at permit
  change service.pump.model.firstByte m.state (t-x.epoch) = true at permit
  obtain ⟨_,eq,run⟩ := RuntimeBudget.recorded_run history ready.2.2.1
  cases Option.some.inj eq
  rw [Portal.Dispatch.History.expired_first_byte run job request valid late] at permit
  contradiction

/-! ## Ordered submission and retirement -/

open DBus

variable {i : Pump.Input (Update σ μ ε)} {next : Service β σ μ ε}
  {item : Owner × Receipt μ ε} {err : Error}

/-- A new grant starts with no receipts or inherited charges. -/
theorem start_queue {config : Pump.Config β (Update σ μ ε) (Notice μ)} {uid : UInt32}
    {hooks : Hooks β σ μ ε} (ok : start config uid t hooks = .ok b) :
    b.hooks = hooks ∧ b.queue = #[] ∧ b.excess = none ∧ b.cost = 0 ∧
      b.disconnect = config.disconnected ∧ Pump.start .default config uid = .ok b.pump := by
  simp only [start,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  rename_i pump
  cases ok
  exact ⟨rfl,rfl,rfl,rfl,rfl,pump⟩

/-- The successful service inputs in `XHost.serviceTurn`. A read that
would block supplies no input. The entropy operation can only fill the
entropy field of the already selected application update. -/
inductive State.Scheduled (s : Loop.State β σ μ ε ρ) (x : X11.Multi.State σ μ ε ρ .default)
    (out : X11.Multi.Output μ ε) (r : Posix.Ready) (t : Instant) :
    Pump.Input (Update σ μ ε) → Prop where
  | application {u : Update σ μ ε} (entropy : ByteArray)
      (work : s.work x out r t = .ok (.step (.application u))) :
      s.Scheduled x out r t (.application {u with entropy := if u.needsToken then entropy else .empty})
  | direct {i : Pump.Input (Update σ μ ε)} (work : s.work x out r t = .ok (.step i))
      (other : ∀ u, i ≠ .application u) : s.Scheduled x out r t i
  | written {bytes off : _} (n : Nat) (work : s.work x out r t = .ok (.write bytes off)) :
      s.Scheduled x out r t (.written n)
  | read {budget : Nat} (bytes : ByteArray) (work : s.work x out r t = .ok (.read budget)) :
      s.Scheduled x out r t (if bytes.isEmpty then .eof else .read bytes)

/-- The exact owner and receipt selected before any entropy was supplied,
with the matching settled windows and relative time. -/
theorem State.Scheduled.source (scheduled : s.Scheduled x out r t i) (link : s.service = some b)
    (selected : supplied i = some item) :
    b.Submits r t ∧ b.hooks.canStart b.pump.model = true ∧ b.queue[0]? = some item ∧
    ∃ m u entropy, Settled x out m ∧ u = b.updateFor x m.state t ∧
      s.work x out r t = .ok (.step (.application u)) ∧ u.source = some item ∧
      i = .application {u with entropy := if u.needsToken then entropy else .empty} := by
  cases scheduled with
  | direct work other => cases i <;> first | contradiction | exact absurd rfl (other _)
  | read bytes work => split at selected <;> contradiction
  | written => contradiction
  | @application u entropy work =>
    obtain ⟨other,m,found,submit,settled,update⟩ := State.work_application_iff.mp work
    cases Option.some.inj (found.symm.trans link)
    obtain ⟨_,_,_,_,head,_⟩ := State.work_source link work
    obtain ⟨can,first⟩ := (head item).mp selected
    exact ⟨submit,can,first,m,u,entropy,settled,update,work,selected,rfl⟩

/-- A failed connection is retired even when no notice fits. Repeated
failure handling cannot emit the same rejection notices twice. -/
theorem State.failed_once (s : Loop.State β σ μ ε ρ) (err later : Error) :
    (s.failed err).service = none ∧ (s.failed err).failed later = s.failed err := by
  have gone : (s.failed err).service = none := by
    cases link : s.service with
    | none => simp [State.failed,link]
    | some b => exact (State.failed_queue (err := err) link).1
  exact ⟨gone,by rw [State.failed,gone]⟩

/-- Neither further transport results nor staging a disconnect nor the
next display batch can recreate a lost grant. -/
theorem State.retired (gone : s.service = none) (i : Pump.Input (Update σ μ ε))
    (r : Posix.Ready) (t : Instant) (err : Error)
    (x : X11.Multi.State σ μ ε ρ .default) (out : X11.Multi.Output μ ε) :
    s.work x out r t = .ok .idle ∧ s.permit x out t = false ∧
    s.serviceStep i t = s ∧ s.failed err = s ∧ (s.next x out t).1.service = none ∧
    ∀ n stop critical y, s.sent out n stop t critical = .ok y → y.service = none := by
  refine ⟨by simp [State.work,gone,pure,Except.pure],by simp [State.permit,gone],
    by simp [State.serviceStep,gone],by rw [State.failed,gone],(s.next_service x out t).trans gone,?_⟩
  intro n stop critical y ok
  have result := (State.sent_service ok).2.2
  split at result <;> rw [result.1,gone] <;> rfl

/-- Every surviving service has stepped the old pump successfully.
Errors and disconnects do not secretly install a fresh service. -/
theorem State.serviceStep_live (link : s.service = some b)
    (live : (s.serviceStep i t).service = some next) :
    ∃ o, Pump.step b.pump i = .ok o ∧ o.state.closed = false ∧
      b.Kept next i o ∧ (s.serviceStep i t).notices = s.notices ++ o.messages.toList := by
  cases State.serviceStep_result link i t with
  | lost e _ result =>
    rw [result,(s.failed_once e e).1] at live
    contradiction
  | closed _ _ gone _ =>
    rw [gone] at live
    contradiction
  | active step openPump same kept notices =>
    cases Option.some.inj (same.symm.trans live)
    exact ⟨_,step,openPump,kept,notices⟩

/-- Exact FIFO conservation. Only the receipt supplied to a successful
pump application leaves the queue. No owner or payload can change and
the same item cannot be removed twice from one occurrence. -/
theorem State.serviceStep_queue (scheduled : s.Scheduled x out r t i)
    (link : s.service = some b) (live : (s.serviceStep i t).service = some next) :
    b.queue.toList = (supplied i).toList ++ next.queue.toList ∧
    next.hooks = b.hooks ∧ next.disconnect = b.disconnect ∧ next.excess = b.excess ∧
    next.cost = b.cost - ((supplied i).bind fun pair => b.hooks.capture pair.2).getD 0 ∧
    ∃ o, Pump.step b.pump i = .ok o ∧ o.state = next.pump ∧ o.state.closed = false := by
  obtain ⟨o,step,openPump,kept,_⟩ := State.serviceStep_live link live
  refine ⟨?_,kept.hooks,kept.disconnect,kept.excess,?_,o,step,kept.pump.symm,openPump⟩
  · rw [kept.queue]
    cases chosen : supplied i with
    | none => simp
    | some pair =>
      have head := (scheduled.source link chosen).2.2.1
      have first : b.queue.toList.head? = some pair := by
        rw [List.head?_eq_getElem?,Array.getElem?_toList,head]
      obtain ⟨tail,eq⟩ := List.head?_eq_some_iff.mp first
      simp [Array.toList_extract,List.extract,← Array.length_toList,eq]
  · rw [kept.cost]
    cases chosen : supplied i with
    | none => simp
    | some pair => simp [(scheduled.source link chosen).2.2.1]

/-- Loss of the peer during a protected pending write stops immediately.
The notice policy of `failed_queue` applies even for a partial packet. -/
theorem State.protected_disconnect (link : s.service = some b)
    (writing : b.pump.write?.isSome = true) (guarded : b.hooks.protectedWrite b.pump.model = true) :
    s.serviceStep .eof t = s.failed (.protocol "D-Bus" "peer closed during dispatch") := by
  simp [State.serviceStep,link,writing,guarded]

/-- Successful transport progress, including a retained end-of-file
while the pump drains, cannot charge or extract a receipt. -/
theorem State.serviceStep_preserved (link : s.service = some b)
    (live : (s.serviceStep i t).service = some next) (empty : supplied i = none) :
    next.queue = b.queue ∧ next.cost = b.cost := by
  obtain ⟨_,_,_,kept,_⟩ := State.serviceStep_live link live
  simp [kept.queue,kept.cost,empty]

/-- Consumption identifies a successful pump step on an update with the
settled snapshot and the original queue head. Pump success need not
mean acceptance of a requested operation or transmission of its bytes. -/
theorem State.serviceStep_consumed (scheduled : s.Scheduled x out r t i)
    (link : s.service = some b) (live : (s.serviceStep i t).service = some next) :
    next.queue.size < b.queue.size ↔
    ∃ m u item o, Settled x out m ∧ b.Submits r t ∧
      b.hooks.canStart b.pump.model = true ∧
      i = .application u ∧ u.windows = m.state ∧ u.now = t-x.epoch ∧ u.source = some item ∧
      b.queue.toList = item :: next.queue.toList ∧
      Pump.step b.pump (.application u) = .ok o ∧ o.state = next.pump := by
  constructor
  · intro smaller
    cases selected : supplied i with
    | none =>
      rw [(State.serviceStep_preserved link live selected).1] at smaller
      exact absurd smaller (Nat.lt_irrefl _)
    | some pair =>
      obtain ⟨submit,can,_,m,u,entropy,settled,update,_,same,eq⟩ := scheduled.source link selected
      have fifo := (State.serviceStep_queue scheduled link live).1
      rw [selected] at fifo
      obtain ⟨o,step,_,kept,_⟩ := State.serviceStep_live link live
      rw [eq] at step
      let applied := {u with entropy := if u.needsToken then entropy else .empty}
      exact ⟨m,applied,pair,o,settled,submit,can,eq,
        by rw [show applied.windows = u.windows from rfl,update]; rfl,
        by rw [show applied.now = u.now from rfl,update]; rfl,same,fifo,step,kept.pump.symm⟩
  · rintro ⟨_,_,_,_,_,_,_,_,_,_,_,fifo,_⟩
    have len := congrArg List.length fifo
    simp only [Array.length_toList,List.length_cons] at len
    rw [len]
    exact Nat.lt_succ_self _

/-- An over-budget queue retained for notices cannot submit even its
first item. The error branch of the host retires this service. -/
theorem State.excess_retired (link : s.service = some b) (over : b.excess = some err) :
    s.work x out r t = .error err ∧ (s.failed err).service = none := by
  exact ⟨by simp [State.work,link,over,bind,Except.bind,throw,throwThe,MonadExceptOf.throw],
    (s.failed_once err err).1⟩

end LeanGtk.Driver.Loop
