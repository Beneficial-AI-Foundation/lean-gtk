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
even if a charge failed. The queue alone does not authorize transmission. -/
theorem Service.gather_queue (b : Service β σ μ ε) (out : X11.Multi.Output μ ε) :
    (b.gather out).hooks = b.hooks ∧ (b.gather out).pump = b.pump ∧
    (b.gather out).queue.toList = b.queue.toList ++ b.hooks.selected out.outputs.toList :=
  b.fold_queue _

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
      b.queue.toList ++ if s.off+n < out.display.size ∨ critical then []
        else b.hooks.selected out.outputs.toList := by
  have result := (sent_service ok).2.2
  split at result
  · rename_i short
    simp [result.1,short]
  · rename_i done
    rw [result.1]
    cases s.service with
    | none => rfl
    | some b => simp [done,(b.gather_queue out).2.2]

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

end LeanGtk.Driver.Loop
