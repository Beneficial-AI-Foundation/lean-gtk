import LeanGtk.Backend.X11.BatchHistory
import LeanGtk.Backend.DBus.PumpHistory

/-! # X11 service scheduling (review/PLAN.md §3c)

The service call selects an operation with `State.work`. Its return type
depends on that selection. The response and error proofs below cover all
values of those types. The IO interpreter supplies the bytes, readiness
and clocks. Evaluating a permit under a descriptor lock is a separate
transport obligation.
-/

namespace LeanGtk.Driver.XHost

open DBus

variable {β σ μ ε ρ : Type} {s : Loop.State β σ μ ε ρ}
  {x : X11.Multi.State σ μ ε ρ .default} {out : X11.Multi.Output μ ε}
  {r : Posix.Ready} {t : Instant} {work : Result (Loop.Work σ μ ε)}
  {i : Pump.Input (Loop.Update σ μ ε)} {err : Error}

section Calls

variable {m : Type → Type} [Monad m] {φ τ : Type} (ops : Ops m φ μ ε ρ τ) (bus : φ)
  (s : Loop.State β σ μ ε ρ) (x : X11.Multi.State σ μ ε ρ .default) (out : X11.Multi.Output μ ε)

/-- The write operation receives the selected bytes and cursor, together
with the permit for the same display snapshot, even on a retry. -/
theorem serviceIO_write (bytes : ByteArray) (offset : Nat) :
    serviceIO ops bus s x out (.ok (.write bytes offset)) =
      ops.checkedWrite bus bytes offset (s.permit x out) := rfl

theorem serviceIO_read (n : Nat) :
    serviceIO ops bus s x out (.ok (.read n)) = ops.read bus n := rfl

theorem serviceIO_update (u : Loop.Update σ μ ε) :
    serviceIO ops bus s x out (.ok (.step (.application u))) =
      if u.needsToken then ops.entropy else pure .empty := rfl

end Calls

/-- An IO failure and a work-selection error are the only reasons for
an error before the pump runs. -/
theorem serviceDecision_error (reply : Result (ServiceReply work)) :
    reply.bind (serviceDecision work) = .error err ↔
      reply = .error err ∨ (∃ value, reply = .ok value ∧ work = .error err) := by
  cases reply with
  | error => simp [Except.bind]
  | ok value =>
    cases work with
    | error => simp [Except.bind,serviceDecision]
    | ok w =>
      cases w with
      | step j => cases j <;> simp [Except.bind,serviceDecision]
      | _ => simp [Except.bind,serviceDecision]

/-- The only successful responses that skip the pump. -/
inductive Quiet : (w : Result (Loop.Work σ μ ε)) → Result (ServiceReply w) → Prop where
  | idle : Quiet (.ok .idle) (.ok ())
  | blocked {n} : Quiet (.ok (.read n)) (.ok none)

theorem serviceDecision_quiet (reply : Result (ServiceReply work)) :
    reply.bind (serviceDecision work) = .ok none ↔ Quiet work reply := by
  constructor
  · intro ok
    cases reply with
    | error => contradiction
    | ok value =>
      cases work with
      | error => contradiction
      | ok w =>
        cases w with
        | step j => cases j <;> cases ok
        | idle => exact .idle
        | write => cases ok
        | read n =>
          change Option ByteArray at value
          cases value with
          | none => exact .blocked
          | some => cases ok
  · intro quiet
    cases quiet <;> rfl

/-- Recover `Scheduled` from the actual decision on every typed response.
No assumption on the entropy bytes or the acknowledged count is needed. -/
theorem serviceDecision_scheduled (selected : s.work x out r t = work)
    (reply : Result (ServiceReply work)) (ok : reply.bind (serviceDecision work) = .ok (some i)) :
    s.Scheduled x out r t i := by
  cases reply with
  | error => cases ok
  | ok value =>
    cases work with
    | error => cases ok
    | ok w =>
      cases w with
      | idle => cases ok
      | write bytes offset =>
        cases ok
        exact .written value selected
      | read n =>
        change Option ByteArray at value
        cases value with
        | none => cases ok
        | some bytes =>
          cases ok
          exact .read bytes selected
      | step j =>
        cases j <;> cases ok
        case application.refl => exact .application value selected
        all_goals exact .direct selected (by intro u eq; cases eq)

/-- Conversely every scheduled input has a response for exactly the
chosen operation. This is a statement about possible typed responses,
independent of whether a particular device returns them. -/
theorem serviceDecision_iff :
    s.Scheduled x out r t i ↔
      ∃ reply : Result (ServiceReply (s.work x out r t)),
        reply.bind (serviceDecision (s.work x out r t)) = .ok (some i) := by
  constructor
  · intro scheduled
    cases scheduled with
    | application entropy work => rw [work]; exact ⟨.ok entropy,rfl⟩
    | written n work => rw [work]; exact ⟨.ok n,rfl⟩
    | read bytes work => rw [work]; exact ⟨.ok (some bytes),rfl⟩
    | direct work other =>
      rw [work]
      cases i <;> first | exact ⟨.ok (),rfl⟩ | exact absurd rfl (other _)
  · rintro ⟨reply,ok⟩
    exact serviceDecision_scheduled rfl reply ok

/-- The checked write returns only an acknowledgment. The display
permit is given to the primitive by `serviceIO_write`. -/
theorem serviceDecision_write (bytes : ByteArray) (offset n : Nat) :
    serviceDecision (σ := σ) (μ := μ) (ε := ε) (.ok (.write bytes offset)) n =
      .ok (some (.written n)) := rfl

theorem serviceDecision_read (budget : Nat) (bytes : ByteArray) :
    serviceDecision (σ := σ) (μ := μ) (ε := ε) (.ok (.read budget)) (some bytes) =
      .ok (some (if bytes.isEmpty then .eof else .read bytes)) := rfl

theorem serviceDecision_update (u : Loop.Update σ μ ε) (entropy : ByteArray) :
    serviceDecision (.ok (.step (.application u))) entropy =
      .ok (some (.application {u with entropy := if u.needsToken then entropy else .empty})) := rfl

/-- The close operation performed on retirement may report an error.
It cannot alter queued work, restore a service, or issue an update. -/
theorem peerClosed_service (s : Loop.State β σ μ ε ρ) (answer : Result Unit) :
    (peerClosed s answer).service = s.service ∧
    (peerClosed s answer).notices = s.notices ∧ (peerClosed s answer).off = s.off := by
  cases answer <;> exact ⟨rfl,rfl,rfl⟩

/-- The service component of a turn at a sampled time. Other parts of
the loop state can change while the host handles a close or display read.
Errors before the pump and errors in a scheduled pump step are distinct. -/
inductive ServiceChange (s : Loop.State β σ μ ε ρ)
    (x : X11.Multi.State σ μ ε ρ .default) (out : X11.Multi.Output μ ε)
    (r : Posix.Ready) (t : Instant) : Option (Loop.Service β σ μ ε) → Prop where
  | failed (err : Error) : ServiceChange s x out r t (s.failed err).service
  | quiet {reply} (blocked : Quiet (s.work x out r t) reply) :
      ServiceChange s x out r t s.service
  | step {i : _} (scheduled : s.Scheduled x out r t i) :
      ServiceChange s x out r t (s.serviceStep i t).service

/-- Classify each actual typed reply, including a thrown IO error, before
any close diagnostic. This retains the full resulting state. -/
theorem serviceResult_cases (selected : s.work x out r t = work)
    (reply : Result (ServiceReply work)) :
    (∃ e, reply.bind (serviceDecision work) = .error e ∧ serviceResult s t work reply = s.failed e) ∨
    (Quiet work reply ∧ serviceResult s t work reply = s) ∨
    ∃ i, reply.bind (serviceDecision work) = .ok (some i) ∧ s.Scheduled x out r t i ∧
      serviceResult s t work reply = s.serviceStep i t := by
  unfold serviceResult
  cases decided : reply.bind (serviceDecision work) with
  | error e => exact .inl ⟨e,rfl,rfl⟩
  | ok input =>
    cases input with
    | none => exact .inr (.inl ⟨(serviceDecision_quiet reply).mp decided,rfl⟩)
    | some i => exact .inr (.inr ⟨i,rfl,serviceDecision_scheduled selected reply decided,rfl⟩)

theorem serviceResult_change (reply : Result (ServiceReply (s.work x out r t))) :
    ServiceChange s x out r t (serviceResult s t (s.work x out r t) reply).service := by
  rcases serviceResult_cases (s := s) (x := x) (out := out) (r := r) (t := t) rfl reply with
    ⟨e,_,failed⟩ | ⟨quiet,idle⟩ | ⟨i,_,scheduled,stepped⟩
  · rw [failed]; exact .failed e
  · rw [idle]; exact .quiet quiet
  · rw [stepped]; exact .step scheduled

/-- Exact over all typed `attempt` responses. The reverse direction
establishes representability, without asserting IO success. -/
theorem serviceChange_iff {after : Option (Loop.Service β σ μ ε)} :
    ServiceChange s x out r t after ↔
      ∃ reply, (serviceResult s t (s.work x out r t) reply).service = after := by
  constructor
  · intro change
    cases change with
    | failed err => exact ⟨.error err,rfl⟩
    | @quiet reply blocked =>
      refine ⟨reply,?_⟩
      unfold serviceResult
      rw [(serviceDecision_quiet _).mpr blocked]
    | step scheduled =>
      obtain ⟨reply,eq⟩ := serviceDecision_iff.mp scheduled
      exact ⟨reply,by rw [serviceResult,eq]⟩
  · rintro ⟨reply,rfl⟩
    exact serviceResult_change reply

variable {b next : Loop.Service β σ μ ε}

/-- Only a service already present can survive a host turn. An idle
turn preserves the entire service. A scheduled turn exposes the actual
input and successful pump result via `State.serviceStep_live`. -/
theorem ServiceChange.live (change : ServiceChange s x out r t (some next)) :
    ∃ b, s.service = some b ∧
      (b = next ∨ ∃ i, s.Scheduled x out r t i ∧ (s.serviceStep i t).service = some next) := by
  generalize eq : some next = after at change
  cases change with
  | failed err =>
    rw [(s.failed_once err err).1] at eq
    contradiction
  | quiet => exact ⟨next,eq.symm,.inl rfl⟩
  | @step i scheduled =>
    cases link : s.service with
    | none =>
      simp [Loop.State.serviceStep,link] at eq
    | some old => exact ⟨old,rfl,.inr ⟨i,scheduled,rfl⟩⟩

/-- A decrease along any actual service turn identifies the submitted
head, including its owner generation, at the current settled snapshot. -/
theorem ServiceChange.consumed (change : ServiceChange s x out r t (some next))
    (link : s.service = some b) (smaller : next.queue.size < b.queue.size) :
    ∃ m u item o, Loop.Settled x out m ∧ b.Submits r t ∧ b.hooks.canStart b.pump.model = true ∧
      s.Scheduled x out r t (.application u) ∧
      (s.serviceStep (.application u) t).service = some next ∧
      u.windows = m.state ∧ u.now = t-x.epoch ∧ u.source = some item ∧
      b.queue.toList = item :: next.queue.toList ∧
      Pump.step b.pump (.application u) = .ok o ∧ o.state = next.pump := by
  obtain ⟨old,found,action⟩ := change.live
  cases Option.some.inj (found.symm.trans link)
  rcases action with rfl | ⟨i,scheduled,survived⟩
  · exact absurd smaller (Nat.lt_irrefl _)
  obtain ⟨m,u,item,o,settled,submit,can,rfl,windows,now,source,queue,step,installed⟩ :=
    (Loop.State.serviceStep_consumed scheduled link survived).mp smaller
  exact ⟨m,u,item,o,settled,submit,can,scheduled,survived,windows,now,source,queue,step,installed⟩

/-- The exchange can always use this projection, whether the peer
remains open or the host processes a close result. -/
theorem serviceTurn_change (reply : Result (ServiceReply (s.work x out r t)))
    (closed : Result Unit) :
    let next := serviceResult s t (s.work x out r t) reply
    ServiceChange s x out r t (if next.service.isNone then peerClosed next closed else next).service := by
  dsimp only
  split
  · rw [(peerClosed_service _ _).1]
    exact serviceResult_change reply
  · exact serviceResult_change reply

/-- Preserve the specific reply, rather than merely recovering some
response yielding the same service. Even among identical repeated
receipts this advances the queue by exactly its head occurrence. -/
theorem serviceResult_consumed (reply : Result (ServiceReply (s.work x out r t)))
    (link : s.service = some b)
    (live : (serviceResult s t (s.work x out r t) reply).service = some next)
    (smaller : next.queue.size < b.queue.size) :
    ∃ m u item o, Loop.Settled x out m ∧ b.Submits r t ∧ b.hooks.canStart b.pump.model = true ∧
      reply.bind (serviceDecision (s.work x out r t)) = .ok (some (.application u)) ∧
      s.Scheduled x out r t (.application u) ∧
      u.windows = m.state ∧ u.now = t-x.epoch ∧ u.source = some item ∧
      b.queue.toList = item :: next.queue.toList ∧
      Pump.step b.pump (.application u) = .ok o ∧ o.state = next.pump := by
  rcases serviceResult_cases (s := s) (x := x) (out := out) (r := r) (t := t) rfl reply with
    ⟨e,_,failed⟩ | ⟨_,idle⟩ | ⟨i,decided,scheduled,stepped⟩
  · rw [failed,(s.failed_once e e).1] at live
    contradiction
  · rw [idle,link] at live
    cases Option.some.inj live
    exact absurd smaller (Nat.lt_irrefl _)
  rw [stepped] at live
  obtain ⟨m,u,item,o,settled,submit,can,rfl,windows,now,source,queue,step,installed⟩ :=
    (Loop.State.serviceStep_consumed scheduled link live).mp smaller
  exact ⟨m,u,item,o,settled,submit,can,decided,scheduled,windows,now,source,queue,step,installed⟩

/-! ## Exchange and returning host turns -/

variable {before after ready : Loop.State β σ μ ε ρ}

/-- An actual service turn including a possible peer-close diagnostic
uses the same service transition as the pure response. -/
theorem Serviced.change (served : Serviced before r x out after) :
    ∃ t, ServiceChange before x out r t after.service := by
  obtain ⟨time,reply,closed,eq⟩ := served
  rw [eq]
  exact ⟨time,serviceTurn_change (plain _ _ reply) closed⟩

/-- The service projection across an exchange. The state used by the
service may already have new wake-ups or staged notices. Keep that
state for scheduling and for the pump's notice capacity check. -/
def ServiceExchange (initial : Option (Loop.Service β σ μ ε))
    (x : X11.Multi.State σ μ ε ρ .default) (out : X11.Multi.Output μ ε)
    (final : Option (Loop.Service β σ μ ε)) : Prop :=
  final = initial ∨ ∃ host : Loop.State β σ μ ε ρ, ∃ r t, host.service = initial ∧ ServiceChange host x out r t final

theorem Exchanged.service (exchange : Exchanged before x out after) :
    ServiceExchange before.service (ρ := ρ) x out after.service := by
  cases exchange with
  | stable same => exact .inl same.service
  | call host r next link served kept =>
    obtain ⟨time,change⟩ := served.change
    exact .inr ⟨host,r,time,link.service,by rw [kept.service]; exact change⟩

variable {old : Option (Loop.Service β σ μ ε)}

/-- A surviving connection cannot appear from an exchange on a
retired service. A changed pump has one scheduled predecessor. -/
theorem ServiceExchange.live (exchange : ServiceExchange old x out (some next)) :
    ∃ b, old = some b ∧ (next = b ∨
      ∃ host : Loop.State β σ μ ε ρ, ∃ r t i, host.service = some b ∧ host.Scheduled x out r t i ∧
        (host.serviceStep i t).service = some next) := by
  rcases exchange with eq | ⟨host,r,t,link,change⟩
  · exact ⟨next,eq.symm,.inl rfl⟩
  obtain ⟨b,found,action⟩ := change.live
  refine ⟨b,link.symm.trans found,?_⟩
  rcases action with eq | ⟨i,work,result⟩
  · exact .inl eq.symm
  exact .inr ⟨host,r,t,i,found,work,result⟩

theorem ServiceExchange.retired {final : Option (Loop.Service β σ μ ε)}
    (exchange : ServiceExchange none x out final) : final = none := by
  cases final with
  | none => rfl
  | some next =>
    obtain ⟨_,eq,_⟩ := exchange.live
    contradiction

/-- Across all exchange paths a live service keeps the queue or takes
its exact head once. The latter supplies a successful scheduled pump
step, with its original display state, input and service sample. -/
theorem ServiceExchange.queue (exchange : ServiceExchange (some b) x out (some next)) :
    next.hooks = b.hooks ∧ next.disconnect = b.disconnect ∧
    (b.queue = next.queue ∨
      ∃ host : Loop.State β σ μ ε ρ, ∃ r t, ∃ u : Loop.Update σ μ ε, ∃ item o, host.service = some b ∧
        host.Scheduled x out r t (.application u) ∧
        (host.serviceStep (.application u) t).service = some next ∧ u.source = some item ∧
        b.queue.toList = item :: next.queue.toList ∧
        Pump.step b.pump (.application u) = .ok o ∧ o.state = next.pump) := by
  obtain ⟨old,found,action⟩ := exchange.live
  cases Option.some.inj found
  rcases action with rfl | ⟨host,r,t,i,link,work,result⟩
  · exact ⟨rfl,rfl,.inl rfl⟩
  obtain ⟨fifo,hooks,disconnect,_⟩ := Loop.State.serviceStep_queue work link result
  refine ⟨hooks,disconnect,?_⟩
  cases selected : Loop.supplied i with
  | none => exact .inl (Loop.State.serviceStep_preserved link result selected).1.symm
  | some item =>
    rw [selected] at fifo
    have decrease := congrArg List.length fifo
    simp only [Array.length_toList,Option.toList_some,List.singleton_append,List.length_cons] at decrease
    obtain ⟨_,u,pair,o,_,_,_,rfl,_,_,source,queue,pump,installed⟩ :=
      (Loop.State.serviceStep_consumed work link result).mp (by rw [decrease]; exact Nat.lt_succ_self _)
    exact .inr ⟨host,r,t,u,pair,o,link,work,result,source,queue,pump,installed⟩

namespace Batch

variable {initial current following : Batch β σ μ ε ρ} {stop : Option Duration}
  {n : Nat} {time clock : Instant} {sent prepared : Loop.State β σ μ ε ρ}
  {keep : Loop.State β σ μ ε ρ → Batch β σ μ ε ρ}
  {reports : List (Windows.Output μ ε)}
  {advanceTo : Loop.State β σ μ ε ρ → Instant → Result (Batch β σ μ ε ρ)}

/-- A retry can process the previous queue, but cannot collect a new
output. The display cursor adjustment leaves the exchange result intact. -/
theorem short_service (write : current.write n stop time = .ok (.retry sent keep))
    (exchange : Exchanged sent current.display current.out ready) :
    ServiceExchange current.loop.service current.display current.out (keep ready).loop.service := by
  have h := exchange.service
  rw [(retry write).1] at h
  obtain ⟨_,_,rfl⟩ := retry_iff.mp write
  exact h

/-- After collection, cleanup and job replies, only the exchange can
modify the service. Choosing the next display input preserves its result. -/
theorem step_service
    (write : current.write n stop time = .ok (.complete sent reports (.inr advanceTo)))
    (stable : Kept sent prepared) (exchange : Exchanged prepared current.display current.out ready)
    (go : advanceTo ready clock = .ok following) :
    ServiceExchange sent.service current.display current.out following.loop.service := by
  rw [(advanced write go).2.2.1,Loop.State.next_service,← stable.service]
  exact exchange.service

/-- Every return carries its write check before the service exchange.
The queue of `sent` follows from `State.sent_queue`, including critical
and zero-byte batches. Only a denied claim returns without a write, and it leaves the loop alone. -/
theorem Returned.service (edge : Returned stop current following) :
    following.loop = current.loop ∨ ∃ n time sent, current.loop.sent current.out n stop time current.display.critical = .ok sent ∧
      ServiceExchange sent.service current.display current.out following.loop.service := by
  cases edge with
  | withdraw => exact .inl rfl
  | short _ write exchange =>
    exact .inr ⟨_,_,_,(retry_iff.mp write).1,by rw [(retry write).1]; exact short_service write exchange⟩
  | step _ write stable exchange go =>
    exact .inr ⟨_,_,_,(complete_iff.mp write).1,step_service write stable exchange go⟩

/-- Forget the stronger service evidence to reuse the ordered batch and
application histories. No hypothesis about display output equality or
service preservation is needed. -/
theorem Reached.driven (path : Reached stop initial current) :
    ∃ done inputs, Driven initial done inputs current := by
  induction path with
  | start => exact ⟨[],[],.start⟩
  | more _ edge ih =>
    obtain ⟨_,_,prior⟩ := ih
    cases edge with
    | withdraw mark inside start _ => exact ⟨_,_,.withdraw prior mark inside start⟩
    | short _ write _ => exact ⟨_,_,.short _ prior write⟩
    | step _ write _ _ go => exact ⟨_,_,.step prior write go⟩

/-- Collecting the records of a batch keeps the answers for a lost connection. -/
theorem gather_disconnect (b : Loop.Service β σ μ ε) (out : X11.Multi.Output μ ε) :
    (b.gather out).disconnect = b.disconnect := by
  unfold Loop.Service.gather
  dsimp only
  split
  · rfl
  rename_i live
  clear live
  generalize out.outputs.toList.flatMap (·.records.toList) = items
  induction items generalizing b with
  | nil => rfl
  | cons item items ih =>
    rw [List.foldl_cons,ih]
    unfold Loop.Service.record
    repeat' split
    all_goals rfl

/-- A connected endpoint has the same grant and disconnect policy as
its predecessor. A short or critical transfer skips collection. -/
theorem Returned.live (edge : Returned stop current following)
    (link : following.loop.service = some next) :
    ∃ old, current.loop.service = some old ∧ next.hooks = old.hooks ∧
      next.disconnect = old.disconnect := by
  rcases edge.service with same | ⟨_,_,sent,ok,exchange⟩
  · exact ⟨next,by rw [← same]; exact link,rfl,rfl⟩
  rw [link] at exchange
  obtain ⟨prior,connected,_⟩ := exchange.live
  rw [connected] at exchange
  obtain ⟨hooks,disconnect,_⟩ := exchange.queue
  have effect := (Loop.State.sent_service ok).2.2
  split at effect
  · exact ⟨prior,effect.1.symm.trans connected,hooks,disconnect⟩
  · rw [effect.1] at connected
    cases previous : current.loop.service with
    | none => rw [previous] at connected; contradiction
    | some old =>
      rw [previous] at connected
      cases Option.some.inj connected
      exact ⟨old,rfl,hooks.trans (old.gather_queue current.out).1,disconnect.trans (gather_disconnect old current.out)⟩

/-- A surviving service traces to the original grant across every
return, including any number of intervening display retries. -/
theorem Reached.live (path : Reached stop initial current)
    (link : current.loop.service = some next) :
    ∃ first, initial.loop.service = some first ∧ next.hooks = first.hooks ∧
      next.disconnect = first.disconnect := by
  induction path generalizing next with
  | start => exact ⟨next,link,rfl,rfl⟩
  | more _ edge ih =>
    obtain ⟨_,previous,hooks,disconnect⟩ := edge.live link
    obtain ⟨_,found,original,policy⟩ := ih previous
    exact ⟨_,found,hooks.trans original,disconnect.trans policy⟩

theorem Reached.retired (path : Reached stop initial current)
    (gone : initial.loop.service = none) : current.loop.service = none := by
  cases link : current.loop.service with
  | none => rfl
  | some next =>
    obtain ⟨_,found,_⟩ := path.live link
    rw [gone] at found
    contradiction

end Batch

/-! ## From service startup to the pending queue -/

namespace Source

open WindowRoster (Owner)

abbrev Call (σ μ ε : Type) := Pump.Input (Loop.Update σ μ ε)
abbrev Item (μ ε : Type) := Owner × Commands.Receipt μ ε
abbrev Endpoint (β σ μ ε : Type) := Pump.State β (Loop.Update σ μ ε) (Notice μ) .default

/-- The ordered pump steps, retaining the actual state at the service
call. This includes notices after display collection and before the
step's capacity check. The first and final pump states need not differ. -/
inductive Calls (ρ : Type) (policy : Loop.Hooks β σ μ ε) (initial : Endpoint β σ μ ε) :
    List (Call σ μ ε) → Endpoint β σ μ ε → Prop where
  | start : Calls ρ policy initial [] initial
  | more {past old next x out r t i : _} (host : Loop.State β σ μ ε ρ)
      (prior : Calls ρ policy initial past old.pump) (link : host.service = some old)
      (hooks : old.hooks = policy)
      (work : host.Scheduled x out r t i) (live : (host.serviceStep i t).service = some next) :
      Calls ρ policy initial (past ++ [i]) next.pump

variable {first active : Loop.Service β σ μ ε} {past : List (Call σ μ ε)}
  {policy : Loop.Hooks β σ μ ε}
  {startPump last : Endpoint β σ μ ε}
  {cfg : Pump.Config β (Loop.Update σ μ ε) (Notice μ)} {uid : UInt32}
  {gathered reports : List (Windows.Output μ ε)}

theorem Calls.reachable (trace : Calls ρ policy startPump past last)
    (launch : Pump.start .default cfg uid = .ok startPump) :
    Pump.History.Reachable cfg uid last := by
  induction trace with
  | start => exact .start launch
  | more host _ link _ _ live ih =>
    obtain ⟨o,step,_,kept,_⟩ := Loop.State.serviceStep_live link live
    rw [kept.pump]
    exact .next ih step

/-- All and only the collected records occur in FIFO order, with the
successful pump submissions first and the unconsumed suffix after them.
The gathered report list omits critical batches. -/
structure Queue (ρ : Type) (first active : Loop.Service β σ μ ε) (past : List (Call σ μ ε))
    (gathered : List (Windows.Output μ ε)) : Prop where
  calls : Calls ρ first.hooks first.pump past active.pump
  hooks : active.hooks = first.hooks
  fifo : past.filterMap Loop.supplied ++ active.queue.toList = first.hooks.selected gathered

theorem Queue.start (empty : first.queue = #[]) : Queue ρ first first [] [] :=
  ⟨.start,rfl,by simp [empty,Loop.Hooks.selected]⟩

theorem Queue.exchange (prior : Queue ρ first b past gathered)
    (action : ServiceExchange (some b) x out (some next)) :
    ∃ calls, Queue ρ first next calls gathered := by
  obtain ⟨hooks,_,_⟩ := action.queue
  obtain ⟨old,eq,step⟩ := action.live
  cases Option.some.inj eq
  rcases step with rfl | ⟨host,r,t,i,link,work,live⟩
  · exact ⟨_,prior⟩
  have fifo := (Loop.State.serviceStep_queue work link live).1
  refine ⟨past ++ [i],.more host prior.calls link prior.hooks work live,hooks.trans prior.hooks,?_⟩
  rw [List.filterMap_append,List.append_assoc,← prior.fifo,fifo]
  cases selected : Loop.supplied i <;> simp [selected]

/-- Account for the actual display transfer before any further step.
This includes a final batch and a batch whose subsequent exchange or
application step fails. -/
theorem Queue.sent {n stop time} (prior : Queue ρ first b past gathered)
    (link : s.service = some b) (ok : s.sent out n stop time x.critical = .ok after)
    (live : after.service = some next) :
    Queue ρ first next past (gathered ++
      if s.off+n < out.display.size ∨ x.critical ∨ b.excess.isSome then [] else out.outputs.toList) := by
  have effect := (Loop.State.sent_service ok).2.2
  split at effect
  · rename_i skipped
    have skipped : s.off+n < out.display.size ∨ x.critical ∨ b.excess.isSome :=
      skipped.elim .inl fun h => .inr (.inl h)
    rw [ite_eq_left skipped,List.append_nil]
    cases Option.some.inj (live.symm.trans (effect.1.trans link))
    exact prior
  · rename_i complete
    rw [not_or] at complete
    rw [effect.1,link] at live
    cases Option.some.inj live
    obtain ⟨hooks,pump,items⟩ := b.gather_queue out
    refine ⟨by rw [pump]; exact prior.calls,hooks.trans prior.hooks,?_⟩
    rw [items,← List.append_assoc,prior.fifo,prior.hooks]
    cases b.excess <;>
      simp [complete,Loop.Hooks.selected,List.flatMap_append,List.filter_append]

/-- Get the earlier service when a successful display write still
has a service. -/
theorem sent_prior {n stop time critical}
    (ok : s.sent out n stop time critical = .ok after) (live : after.service = some next) :
    ∃ b, s.service = some b := by
  have effect := (Loop.State.sent_service ok).2.2
  cases link : s.service with
  | some b => exact ⟨b,rfl⟩
  | none =>
    split at effect <;> rw [effect.1,link] at live <;> contradiction

variable {initial current : Batch β σ μ ε ρ} {stop : Option Duration}

/-- Simultaneous induction over the driver history. Each short return
extends only the service history. Each completed return advances the
display and appends exactly its noncritical report list. -/
theorem queue_prefix (path : Batch.Reached stop initial current)
    (started : initial.loop.service = some first) (empty : first.queue = #[])
    (live : current.loop.service = some active) :
    ∃ done inputs calls gathered, Batch.Driven initial done inputs current ∧
      Queue ρ first active calls gathered ∧ gathered.Sublist (done.flatMap (·.outputs.toList)) := by
  induction path generalizing active with
  | start =>
    cases Option.some.inj (live.symm.trans started)
    exact ⟨[],[],[],[],.start,.start empty,.slnil⟩
  | @more batch next _ edge ih =>
    obtain ⟨b,previous,_,_⟩ := edge.live live
    obtain ⟨done,inputs,past,items,driven,queue,order⟩ := ih previous
    cases edge with
    | withdraw mark inside start _ =>
      cases Option.some.inj (live.symm.trans previous)
      exact ⟨_,_,past,items,.withdraw driven mark inside start,queue,order⟩
    | @short n time sent keep ready _ write exchange =>
      have action := Batch.short_service write exchange
      rw [previous,live] at action
      obtain ⟨calls,remaining⟩ := queue.exchange action
      exact ⟨_,_,calls,items,.short ready driven write,remaining,order⟩
    | @step n time sent shown advance prepared ready clock following _ write stable exchange go =>
      have action := Batch.step_service write stable exchange go
      rw [live] at action
      obtain ⟨mid,link,_⟩ := action.live
      rw [link] at action
      have collected := queue.sent previous (Batch.complete_iff.mp write).1 link
      obtain ⟨calls,remaining⟩ := collected.exchange action
      refine ⟨_,_,calls,_,.step driven write go,remaining,?_⟩
      rw [List.flatMap_append,List.flatMap_singleton]
      exact order.append (by split <;> first | exact List.nil_sublist _ | exact List.Sublist.refl _)

/-- A connection before the write, or just after its checked collection.
No success assumption on the rest of the host turn is required. -/
inductive Boundary (stop : Option Duration) (current : Batch β σ μ ε ρ) :
    Loop.Service β σ μ ε → Prop where
  | pending {b : _} (link : current.loop.service = some b) : Boundary stop current b
  | collected {n time sent b : _}
      (write : current.loop.sent current.out n stop time current.display.critical = .ok sent)
      (link : sent.service = some b) : Boundary stop current b

/-- The answers for a lost connection are those of the grant that opened it. -/
theorem Boundary.disconnect (live : Boundary stop current active)
    (path : Batch.Reached stop initial current) (started : initial.loop.service = some first) :
    active.disconnect = first.disconnect := by
  cases live with
  | pending link =>
    obtain ⟨_,found,_,same⟩ := path.live link
    cases Option.some.inj (started.symm.trans found)
    exact same
  | collected write link =>
    obtain ⟨old,previous⟩ := sent_prior write link
    obtain ⟨_,found,_,same⟩ := path.live previous
    cases Option.some.inj (started.symm.trans found)
    have effect := (Loop.State.sent_service write).2.2
    split at effect
    · cases Option.some.inj (link.symm.trans (effect.1.trans previous))
      exact same
    · rw [effect.1,previous] at link
      cases Option.some.inj link
      exact (Batch.gather_disconnect old current.out).trans same

theorem boundary_queue (path : Batch.Reached stop initial current)
    (started : initial.loop.service = some first) (empty : first.queue = #[])
    (live : Boundary stop current active) :
    ∃ done inputs calls gathered, Batch.Driven initial done inputs current ∧
      Queue ρ first active calls gathered ∧
      gathered.Sublist (done.flatMap (·.outputs.toList) ++ current.out.outputs.toList) := by
  cases live with
  | pending link =>
    obtain ⟨_,_,_,_,run,queue,order⟩ := queue_prefix path started empty link
    exact ⟨_,_,_,_,run,queue,order.trans (List.sublist_append_left ..)⟩
  | collected write link =>
    obtain ⟨_,previous⟩ := sent_prior write link
    obtain ⟨_,_,_,_,run,queue,order⟩ := queue_prefix path started empty previous
    exact ⟨_,_,_,_,run,queue.sent previous write link,order.append (by
      split <;> first | exact List.nil_sublist _ | exact List.Sublist.refl _)⟩

abbrev Model (μ ε : Type) := Portal.Dispatch.State μ ε .default

variable {address : DBus.Address} {complete : Portal.Dispatch.Completion → Option μ}
  {profile : Option Windows.Restricted.Profile} {p : Program σ μ ε ρ}
  {mode : Runtime.Mode μ} {entries : List (Windows.History.Entry σ μ ε ρ .default)}
  {settings : Option (Runtime.Config μ .default)} {edges : List (X11.Multi.Edge σ μ ε ρ .default)}
  {firstBus bus : Loop.Service (Model μ ε) σ μ ε}

private theorem selected_order (hooks : Loop.Hooks β σ μ ε)
    (order : gathered.Sublist reports) :
    (hooks.selected gathered).Sublist (hooks.selected reports) := by
  apply List.Sublist.filter
  induction order with
  | slnil => exact .slnil
  | cons a _ ih => exact ih.trans (List.sublist_append_right ..)
  | cons_cons a _ ih => exact ih.append_left _

private theorem capture_guarded (address : DBus.Address) (complete : Portal.Dispatch.Completion → Option μ)
    (pair : Item μ ε)
    (cap : ((Loop.portals σ μ ε address complete).hooks.capture pair.2).isSome = true) :
    ∃ token op, pair.2.request = .privileged token op := by
  obtain ⟨owner,cmd,request⟩ := pair
  cases request <;> first | exact ⟨_,_,rfl⟩ | contradiction

/-- Locate every submitted or still queued portal receipt within the
actual run. The portal's selected projection is invariant under the X11
adapter's redaction, placeholders and extra backend denials. -/
theorem Queue.origin (queue : Queue ρ firstBus bus past gathered)
    (hooks : firstBus.hooks = (Loop.portals σ μ ε address complete).hooks)
    (order : gathered.Sublist reports)
    (aligned : X11.Multi.Iteration.Aligned profile edges
      (entries.filterMap Windows.History.Entry.report?) reports)
    (history : X11.Multi.Installation.Recorded profile p mode settings x.runtime entries) :
    Batch.Origin profile p mode settings entries
      (past.filterMap Loop.supplied ++ bus.queue.toList) := by
  have selected := selected_order (Loop.portals σ μ ε address complete).hooks order
  rw [queue.fifo,hooks]
  rw [Loop.portals_selected_aligned address complete aligned] at selected
  apply Batch.origin history
  · rw [Batch.records_eq]
    exact selected.trans List.filter_sublist
  intro pair mem
  exact capture_guarded (σ := σ) address complete pair (List.mem_filter.mp mem).2

variable {beginning currentBus : Batch (Model μ ε) σ μ ε ρ}
  {config : X11.Backend.Config μ .default} {now : Instant} {ime : Bool}

/-- A single witness links the input history, collected reports, queued
suffix and pump reached after any delay. It also applies before a
transport attempt whose result is an error or connection retirement. -/
structure Evidence (address : DBus.Address) (complete : Portal.Dispatch.Completion → Option μ)
    (uid : UInt32) (firstBus bus : Loop.Service (Model μ ε) σ μ ε)
    (profile : Option Windows.Restricted.Profile) (p : Program σ μ ε ρ) (mode : Runtime.Mode μ)
    (beginning current : Batch (Model μ ε) σ μ ε ρ)
    (settings : Option (Runtime.Config μ .default))
    (entries : List (Windows.History.Entry σ μ ε ρ .default)) (past : List (Call σ μ ε)) : Prop where
  initialHooks : firstBus.hooks = (Loop.portals σ μ ε address complete).hooks
  hooks : bus.hooks = (Loop.portals σ μ ε address complete).hooks
  launch : Pump.start .default (Loop.portals σ μ ε address complete).config uid = .ok firstBus.pump
  pump : Pump.History.Reachable (Loop.portals σ μ ε address complete).config uid bus.pump
  ordered : ∃ done inputs gathered edges, Batch.Driven beginning done inputs current ∧
    Queue ρ firstBus bus past gathered ∧
    gathered.Sublist (done.flatMap (·.outputs.toList) ++ current.out.outputs.toList) ∧
    X11.Multi.Iteration.Path profile p mode beginning.display
      (done.flatMap (·.outputs.toList) ++ current.out.outputs.toList)
      edges current.display settings entries
  history : X11.Multi.Installation.Recorded profile p mode settings current.display.runtime entries
  origin : Batch.Origin profile p mode settings entries
    (past.filterMap Loop.supplied ++ bus.queue.toList)

theorem initialized (start : X11.Multi.Discovering profile p config mode now ime
      beginning.display beginning.out)
    (openBus : Loop.start (Loop.portals σ μ ε address complete).config uid now
      (Loop.portals σ μ ε address complete).hooks = .ok firstBus)
    (connected : beginning.loop.service = some firstBus)
    (path : Batch.Reached stop beginning currentBus) (live : Boundary stop currentBus bus) :
    ∃ settings entries past, Evidence address complete uid firstBus bus profile p mode
      beginning currentBus settings entries past := by
  obtain ⟨hooks,empty,_,_,_,launch⟩ := Loop.start_queue openBus
  obtain ⟨done,inputs,calls,gathered,driven,queue,order⟩ := boundary_queue path connected empty live
  obtain ⟨edges,settings,entries,record⟩ := driven.history start
  exact ⟨settings,entries,calls,hooks,queue.hooks.trans hooks,launch,queue.calls.reachable launch,
    ⟨done,inputs,gathered,edges,driven,queue,order,record⟩,
    record.history,queue.origin hooks order record.aligned record.history⟩

/-- Invert a chosen occurrence, including the successful suffix from the
resulting pump to the delayed write. The split is positional because a
pump can acknowledge zero bytes several times. -/
theorem Calls.position (trace : Calls ρ policy startPump past last)
    {left right : List (Call σ μ ε)} (split : past = left ++ i :: right) :
    ∃ host : Loop.State β σ μ ε ρ, ∃ old next x out r t,
      Calls ρ policy startPump left old.pump ∧ host.service = some old ∧ old.hooks = policy ∧
      host.Scheduled x out r t i ∧ (host.serviceStep i t).service = some next ∧
      Calls ρ policy next.pump right last := by
  induction trace generalizing right with
  | start => simp at split
  | @more earlier old next x out r t j host prior link hooks work live ih =>
    rcases List.eq_nil_or_concat right with rfl | ⟨rest,k,rfl⟩
    · have len := congrArg List.length split
      simp only [List.length_append,List.length_cons,List.length_nil,Nat.add_right_cancel_iff] at len
      obtain ⟨rfl,eq⟩ := List.append_inj split len
      cases List.cons.inj eq |>.1
      exact ⟨host,old,next,x,out,r,t,prior,link,hooks,work,live,.start⟩
    rw [List.concat_eq_append,← List.cons_append,← List.append_assoc] at split
    have len := congrArg List.length split
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.add_right_cancel_iff] at len
    obtain ⟨earlierEq,lastEq⟩ := List.append_inj split (by simpa [List.length_append] using len)
    cases List.cons.inj lastEq |>.1
    obtain ⟨s,b,c,y,o,r',t',prefixCalls,found,policyEq,scheduled,step,suffix⟩ := ih earlierEq
    rw [List.concat_eq_append]
    exact ⟨s,b,c,y,o,r',t',prefixCalls,found,policyEq,scheduled,step,.more host suffix link hooks work live⟩

/-- The exact application occurrence before a delay identifies the queue
head, the source state (including its notices), the successful callback,
and the later sequence of inputs. The same occurrence can be used with
`Evidence.origin` using the filtered earlier and later calls. -/
theorem Evidence.application
    (proof : Evidence address complete uid firstBus bus profile p mode
      beginning currentBus settings entries past)
    {left right : List (Call σ μ ε)} {u : Loop.Update σ μ ε} {item : Item μ ε}
    (split : past = left ++ .application u :: right) (chosen : u.source = some item) :
    ∃ host : Loop.State (Model μ ε) σ μ ε ρ, ∃ old next x out r t o d,
      Calls ρ firstBus.hooks firstBus.pump left old.pump ∧ host.service = some old ∧
      old.hooks = (Loop.portals σ μ ε address complete).hooks ∧
      host.Scheduled x out r t (.application u) ∧ (host.serviceStep (.application u) t).service = some next ∧
      old.queue.toList = item :: next.queue.toList ∧
      Pump.step old.pump (.application u) = .ok o ∧ o.state = next.pump ∧
      (Loop.portals σ μ ε address complete).config.application old.pump.model u = .ok d ∧
      Calls ρ firstBus.hooks next.pump right bus.pump ∧
      past.filterMap Loop.supplied ++ bus.queue.toList =
        left.filterMap Loop.supplied ++ item :: (right.filterMap Loop.supplied ++ bus.queue.toList) := by
  obtain ⟨_,_,_,_,_,queue,_⟩ := proof.ordered
  obtain ⟨host,old,next,x,out,r,t,before,link,hooks,work,live,after⟩ := queue.calls.position split
  obtain ⟨fifo,_,_,_,_,o,step,installed,_⟩ := Loop.State.serviceStep_queue work link live
  obtain ⟨_,_,d,callback,_⟩ := (before.reachable proof.launch).application step
  exact ⟨host,old,next,x,out,r,t,o,d,before,link,hooks.trans proof.initialHooks,work,live,
    by simpa [Loop.supplied,chosen] using fifo,step,installed,callback,after,
    by simp [split,List.filterMap_append,Loop.supplied,chosen]⟩

/-- The next source has already passed release checks at submission,
even when entropy acquisition, the callback or transport later fails.
Only scheduling the update is required. -/
theorem Evidence.pending
    (proof : Evidence address complete uid firstBus bus profile p mode
      beginning currentBus settings entries past)
    {host : Loop.State (Model μ ε) σ μ ε ρ} {u : Loop.Update σ μ ε} {item : Item μ ε}
    (link : host.service = some bus)
    (selected : host.work currentBus.display currentBus.out r t = .ok (.step (.application u)))
    (choice : u.source = some item) :
    ∃ entry input report config token op,
      entry ∈ entries ∧ settings = some config ∧
      Windows.History.Entry.budget? p config true entry = some input ∧ entry.report? = some report ∧
      item ∈ report.records.toList ∧ item.2.request = .privileged token op ∧
      item.2.command = Cmd.guarded token op ∧
      Windows.History.Released profile (Windows.History.staged profile mode p input).1 entry.result report ∧
      Windows.History.Checked profile (Windows.History.staged profile mode p input).1 item := by
  obtain ⟨_,_,_,_,head,_⟩ := Loop.State.work_source link selected
  have atHead : bus.queue.toList.head? = some item := by
    rw [List.head?_eq_getElem?,Array.getElem?_toList]
    exact ((head item).mp choice).2
  obtain ⟨rest,fifo⟩ := List.head?_eq_some_iff.mp atHead
  obtain ⟨_,entry,_,_,_,cfg,input,report,token,op,all,config,budget,reported,here,
    _,_,request,cmd,released,checked⟩ :=
    proof.origin (past.filterMap Loop.supplied) item rest (by rw [fifo])
  exact ⟨entry,input,report,cfg,token,op,by rw [all]; simp,config,budget,reported,
    by rw [here]; simp,request,cmd,released,checked⟩

/-- Construct the exact desktop turn used by `XHost.run` after opening
the service and applying the transport switches to the ordinary display. -/
def desktop (address : DBus.Address) (complete : Portal.Dispatch.Completion → Option μ)
    (first : Loop.Service (Model μ ε) σ μ ε) (display : X11.Multi.State σ μ ε ρ .default)
    (out : X11.Multi.Output μ ε) (requested available vsync latching : Bool) :
    Batch (Model μ ε) σ μ ε ρ :=
  ⟨{service := some first,unserved := (Loop.portals σ μ ε address complete).hooks.unserved},
    ((display.share (requested && available)).pace vsync).latch latching,out⟩

/-- Real desktop initialization and any successful host prefix, including
a checked display write before a failed or terminal host turn. The same
witness accounts for both earlier submissions and the current queue. -/
theorem service_source_history {name data : ByteArray}
    (requested available vsync latching : Bool)
    (openBus : Loop.start (Loop.portals σ μ ε address complete).config uid now
      (Loop.portals σ μ ε address complete).hooks = .ok firstBus)
    (start : X11.Multi.start p config name data mode now = .ok (x,out))
    (path : Batch.Reached stop
      (desktop address complete firstBus x out requested available vsync latching) currentBus)
    (live : Boundary stop currentBus bus) :
    ∃ settings entries past, Evidence address complete uid firstBus bus none p mode
      (desktop address complete firstBus x out requested available vsync latching)
      currentBus settings entries past :=
  initialized ((X11.Multi.multi_callbacks_fixed (.ordinary start)).switches
    (requested && available) vsync latching) openBus rfl path live

end Source

/-! ## Transport-certified service calls -/

/-- The running service call uses the checked report even when the
writer is retrying an existing buffer. -/
theorem serviceCall_write {m : Type → Type} [Monad m] {φ τ : Type}
    (ops : Ops m φ μ ε ρ τ) (socket : φ) (bytes : ByteArray) (off : Nat) :
    serviceCall ops socket s x out (.ok (.write bytes off)) =
      ops.checkedReport socket bytes off (s.permit x out) := rfl

/-- A successful pump decision retains its actual typed report. A naked
count cannot inhabit this relation. Errors have no decision to insert. -/
def Witnessed (s : Loop.State β σ μ ε ρ) (x : X11.Multi.State σ μ ε ρ .default)
    (out : X11.Multi.Output μ ε) (r : Posix.Ready) (t : Instant)
    (i : Pump.Input (Loop.Update σ μ ε)) : Prop :=
  ∃ reply, (plain (s.permit x out) (s.work x out r t) reply).bind
    (serviceDecision (s.work x out r t)) = .ok (some i)

/-- Every witnessed decision is also an ordinary scheduled call. -/
theorem Witnessed.scheduled (h : Witnessed s x out r t i) : s.Scheduled x out r t i := by
  obtain ⟨reply,ok⟩ := h
  exact serviceDecision_scheduled rfl _ ok

/-- No direct pump operation can inject an acknowledgment. A write
reports the exact scheduled buffer, bounded count, and first-byte sample. -/
theorem Witnessed.written {n : Nat} (h : Witnessed s x out r t (.written n)) :
    ∃ bytes off, s.work x out r t = .ok (.write bytes off) ∧
      ∃ report : Posix.WriteReport bytes off (s.permit x out), report.count = n := by
  have selected : ∃ bytes off, s.work x out r t = .ok (.write bytes off) := by
    generalize eq : Pump.Input.written n = j at h
    cases h.scheduled with
    | application => contradiction
    | read => split at eq <;> contradiction
    | written _ chosen => exact ⟨_,_,chosen⟩
    | direct chosen _ =>
      rw [← eq] at chosen
      simp only [Loop.State.work,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at chosen
      repeat' first | split at chosen | contradiction
      all_goals cases chosen
  obtain ⟨bytes,off,work⟩ := selected
  refine ⟨bytes,off,work,?_⟩
  unfold Witnessed at h
  rw [work] at h
  obtain ⟨reply,ok⟩ := h
  cases reply with
  | error => cases ok
  | ok report => cases ok; exact ⟨report,rfl⟩

/-- A count cannot be injected when every first-byte check fails,
even if the count is zero or would clear the entire frame. -/
theorem Witnessed.no_injection {bytes : ByteArray}
    (selected : s.work x out r t = .ok (.write bytes 0))
    (denied : ∀ sample, s.permit x out sample = false) (n : Nat) :
    ¬Witnessed s x out r t (.written n) := by
  intro h
  obtain ⟨_,_,work,report,_⟩ := h.written
  rw [selected] at work
  cases work
  obtain ⟨sample,_,ok⟩ := report.first
  rw [denied] at ok
  contradiction

/-- A surviving service has either been retained, or it processed a
witnessed input from the selected operation in this exchange. -/
theorem Serviced.witnessed (served : Serviced before r x out after)
    (alive : after.service = some next) :
    before.service = some next ∨ ∃ t i, Witnessed before x out r t i ∧
      (before.serviceStep i t).service = some next := by
  obtain ⟨time,reply,closed,eq⟩ := served
  rw [eq] at alive
  split at alive
  · rw [(peerClosed_service ..).1] at alive
    rename_i gone
    simp [alive] at gone
  · rcases serviceResult_cases (s := before) (x := x) (out := out) (r := r) (t := time)
      rfl (plain (before.permit x out) _ reply) with
      ⟨e,_,failed⟩ | ⟨_,idle⟩ | ⟨i,decided,_,stepped⟩
    · rw [failed,(before.failed_once e e).1] at alive
      contradiction
    · rw [idle] at alive
      exact .inl alive
    · rw [stepped] at alive
      exact .inr ⟨time,i,⟨reply,decided⟩,alive⟩

/-- The service in a completed exchange either stayed intact or took
one witnessed decision at the same display state. -/
theorem Exchanged.witnessed (exchange : Exchanged before x out after)
    (alive : after.service = some next) :
    before.service = some next ∨
      ∃ host : Loop.State β σ μ ε ρ, ∃ r t i, host.service = before.service ∧
        Witnessed host x out r t i ∧ (host.serviceStep i t).service = some next := by
  cases exchange with
  | stable kept => exact .inl (kept.service.symm.trans alive)
  | call host r after same step kept =>
    rcases step.witnessed (kept.service.symm.trans alive) with eq | ⟨t,i,call,live⟩
    · exact .inl (same.service.symm.trans eq)
    · exact .inr ⟨host,r,t,i,same.service,call,live⟩

namespace Source

variable {first active : Loop.Service β σ μ ε} {past : List (Call σ μ ε)}
  {initial current : Batch β σ μ ε ρ} {stop : Option Duration}
  {gathered reports : List (Windows.Output μ ε)}

/-- An exact source prefix at this boundary. This includes the pending
batch's reports if they were already collected before the exchange. -/
def Prefix (initial current : Batch β σ μ ε ρ) (first active : Loop.Service β σ μ ε)
    (past : List (Call σ μ ε)) : Prop :=
  ∃ done inputs gathered, Batch.Driven initial done inputs current ∧
    Queue ρ first active past gathered ∧
    gathered.Sublist (done.flatMap (·.outputs.toList) ++ current.out.outputs.toList)

/-- Each surviving call retains its own batch, initialized prefix and
actual typed reply. The witness is erased, including the receipt queue. -/
inductive CheckedCalls (stop : Option Duration) (initial : Batch β σ μ ε ρ)
    (first : Loop.Service β σ μ ε) : List (Call σ μ ε) → Endpoint β σ μ ε → Prop where
  | start : CheckedCalls stop initial first [] first.pump
  | more {past old next current r t i : _} (host : Loop.State β σ μ ε ρ)
      (prior : CheckedCalls stop initial first past old.pump)
      (path : Batch.Reached stop initial current) (edge : Boundary stop current old)
      (front : Prefix initial current first old past)
      (link : host.service = some old) (hooks : old.hooks = first.hooks)
      (call : Witnessed host current.display current.out r t i)
      (live : (host.serviceStep i t).service = some next) :
      CheckedCalls stop initial first (past ++ [i]) next.pump

variable {last : Endpoint β σ μ ε}

/-- The earlier pump and FIFO results apply to this stronger history. -/
theorem CheckedCalls.calls (trace : CheckedCalls stop initial first past last) :
    Calls ρ first.hooks first.pump past last := by
  induction trace with
  | start => exact .start
  | more host _ _ _ _ link hooks call live ih =>
    exact .more host ih link hooks call.scheduled live

/-- Recover the chosen occurrence, with the correct batch at the time of
that service call. Equal counts in the same frame remain distinguishable. -/
theorem CheckedCalls.position (trace : CheckedCalls stop initial first past last)
    {left right : List (Call σ μ ε)} (split : past = left ++ i :: right) :
    ∃ host : Loop.State β σ μ ε ρ, ∃ old next current r t,
      CheckedCalls stop initial first left old.pump ∧
      Batch.Reached stop initial current ∧ Boundary stop current old ∧
      Prefix initial current first old left ∧ host.service = some old ∧ old.hooks = first.hooks ∧
      Witnessed host current.display current.out r t i ∧
      (host.serviceStep i t).service = some next ∧ Calls ρ first.hooks next.pump right last := by
  induction trace generalizing right with
  | start => simp at split
  | @more earlier old next current r t j host prior path edge front link hooks call live ih =>
    rcases List.eq_nil_or_concat right with rfl | ⟨rest,k,rfl⟩
    · have len := congrArg List.length split
      simp only [List.length_append,List.length_cons,List.length_nil,Nat.add_right_cancel_iff] at len
      obtain ⟨rfl,eq⟩ := List.append_inj split len
      cases List.cons.inj eq |>.1
      exact ⟨host,old,next,current,r,t,prior,path,edge,front,link,hooks,call,live,.start⟩
    rw [List.concat_eq_append,← List.cons_append,← List.append_assoc] at split
    have len := congrArg List.length split
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.add_right_cancel_iff] at len
    obtain ⟨earlierEq,lastEq⟩ := List.append_inj split (by simpa [List.length_append] using len)
    cases List.cons.inj lastEq |>.1
    obtain ⟨s,b,c,y,r',t',trace,history,liveAt,ordered,found,policy,checked,step,suffix⟩ := ih earlierEq
    rw [List.concat_eq_append]
    exact ⟨s,b,c,y,r',t',trace,history,liveAt,ordered,found,policy,checked,step,
      .more host suffix link hooks call.scheduled live⟩

private theorem checked_exchange {before after : Loop.State β σ μ ε ρ}
    (path : Batch.Reached stop initial current) (edge : Boundary stop current b)
    (front : Prefix initial current first b past)
    (prior : Queue ρ first b past gathered)
    (trace : CheckedCalls stop initial first past b.pump)
    (link : before.service = some b)
    (exchange : Exchanged before current.display current.out after)
    (alive : after.service = some next) :
    ∃ calls, Queue ρ first next calls gathered ∧ CheckedCalls stop initial first calls next.pump := by
  rcases exchange.witnessed alive with same | ⟨host,r,t,i,eq,call,live⟩
  · cases Option.some.inj (same.symm.trans link)
    exact ⟨past,prior,trace⟩
  have found := eq.trans link
  obtain ⟨fifo,hooks,_⟩ := Loop.State.serviceStep_queue call.scheduled found live
  have calls := CheckedCalls.more host trace path edge front found prior.hooks call live
  refine ⟨_,⟨calls.calls,hooks.trans prior.hooks,?_⟩,calls⟩
  rw [List.filterMap_append,List.append_assoc,← prior.fifo,fifo]
  cases selected : Loop.supplied i <;> simp [selected]


private theorem checked_sent {n stop time} (trace : CheckedCalls stop initial first past b.pump)
    (link : s.service = some b) (ok : s.sent out n stop time x.critical = .ok after)
    (live : after.service = some next) :
    CheckedCalls stop initial first past next.pump := by
  have effect := (Loop.State.sent_service ok).2.2
  split at effect
  · cases Option.some.inj (live.symm.trans (effect.1.trans link))
    exact trace
  · rw [effect.1,link] at live
    cases Option.some.inj live
    rw [(b.gather_queue out).2.1]
    exact trace

private theorem checked_queue (path : Batch.Reached stop initial current)
    (started : initial.loop.service = some first) (empty : first.queue = #[])
    (live : current.loop.service = some active) :
    ∃ done inputs calls gathered, Batch.Driven initial done inputs current ∧
      Queue ρ first active calls gathered ∧ gathered.Sublist (done.flatMap (·.outputs.toList)) ∧
      CheckedCalls stop initial first calls active.pump := by
  induction path generalizing active with
  | start =>
    cases Option.some.inj (live.symm.trans started)
    exact ⟨[],[],[],[],.start,.start empty,.slnil,.start⟩
  | @more batch next path edge ih =>
    obtain ⟨b,previous,_,_⟩ := edge.live live
    obtain ⟨done,inputs,past,items,driven,queue,order,trace⟩ := ih previous
    cases edge with
    | withdraw mark inside start _ =>
      cases Option.some.inj (live.symm.trans previous)
      exact ⟨_,_,past,items,.withdraw driven mark inside start,queue,order,trace⟩
    | @short n time sent keep ready _ write exchange =>
      have link := (Batch.retry write).1.trans previous
      have alive : ready.service = some active := by
        obtain ⟨_,_,rfl⟩ := Batch.retry_iff.mp write
        exact live
      have front : Prefix initial batch first b past :=
        ⟨done,inputs,items,driven,queue,order.trans (List.sublist_append_left ..)⟩
      obtain ⟨calls,remaining,checked⟩ := checked_exchange path (.pending previous) front queue
        trace link exchange alive
      exact ⟨_,_,calls,items,.short ready driven write,remaining,order,checked⟩
    | @step n time sent shown advance prepared ready clock following _ write stable exchange go =>
      have action := Batch.step_service write stable exchange go
      rw [live] at action
      obtain ⟨mid,link,_⟩ := action.live
      have collected := queue.sent previous (Batch.complete_iff.mp write).1 link
      have trace' := checked_sent trace previous (Batch.complete_iff.mp write).1 link
      have order' := order.append (show
          (if batch.loop.off+n < batch.out.display.size ∨ batch.display.critical ∨ b.excess.isSome then []
            else batch.out.outputs.toList).Sublist batch.out.outputs.toList from by
        split <;> first | exact List.nil_sublist _ | exact List.Sublist.refl _)
      have front : Prefix initial batch first mid past := ⟨done,inputs,_,driven,collected,order'⟩
      rw [(Batch.advanced write go).2.2.1,Loop.State.next_service] at live
      obtain ⟨calls,remaining,checked⟩ := checked_exchange path
        (.collected (Batch.complete_iff.mp write).1 link) front collected trace' (stable.service.trans link)
        exchange live
      refine ⟨_,_,calls,_,.step driven write go,remaining,?_,checked⟩
      rw [List.flatMap_append,List.flatMap_singleton]
      exact order'

/-- Every real boundary, including the one before a terminal or failed
turn, has a source prefix carrying checked reports for all earlier calls. -/
theorem checked_boundary (path : Batch.Reached stop initial current)
    (started : initial.loop.service = some first) (empty : first.queue = #[])
    (live : Boundary stop current active) :
    ∃ calls, Prefix initial current first active calls ∧
      CheckedCalls stop initial first calls active.pump := by
  cases live with
  | pending link =>
    obtain ⟨_,_,_,_,run,queue,order,trace⟩ := checked_queue path started empty link
    exact ⟨_,⟨_,_,_,run,queue,order.trans (List.sublist_append_left ..)⟩,trace⟩
  | collected write link =>
    obtain ⟨_,previous⟩ := sent_prior write link
    obtain ⟨_,_,_,_,run,queue,order,trace⟩ := checked_queue path started empty previous
    exact ⟨_,⟨_,_,_,run,queue.sent previous write link,order.append (by
      split <;> first | exact List.nil_sublist _ | exact List.Sublist.refl _)⟩,
      checked_sent trace previous write link⟩


variable {address : DBus.Address} {complete : Portal.Dispatch.Completion → Option μ}
  {p : Program σ μ ε ρ} {mode : Runtime.Mode μ} {uid : UInt32}
  {config : X11.Backend.Config μ .default} {now : Instant}
  {firstBus bus : Loop.Service (Model μ ε) σ μ ε}
  {currentBus : Batch (Model μ ε) σ μ ε ρ}

/-- Reconstruct the exact window history up to this particular service
call. This keeps the supplied prefix, even when the pump state repeats. -/
theorem Prefix.evidence {name data : ByteArray}
    {requested available vsync latching : Bool}
    (prefixRun : Prefix (desktop address complete firstBus x out requested available vsync latching)
      currentBus firstBus bus past)
    (openBus : Loop.start (Loop.portals σ μ ε address complete).config uid now
      (Loop.portals σ μ ε address complete).hooks = .ok firstBus)
    (start : X11.Multi.start p config name data mode now = .ok (x,out)) :
    ∃ settings entries, Evidence address complete uid firstBus bus none p mode
      (desktop address complete firstBus x out requested available vsync latching)
      currentBus settings entries past := by
  obtain ⟨hooks,_,_,_,_,launch⟩ := Loop.start_queue openBus
  obtain ⟨done,inputs,gathered,driven,queue,order⟩ := prefixRun
  obtain ⟨edges,settings,entries,record⟩ := driven.history
    ((X11.Multi.multi_callbacks_fixed (.ordinary start)).switches
      (requested && available) vsync latching)
  exact ⟨settings,entries,hooks,queue.hooks.trans hooks,launch,queue.calls.reachable launch,
    ⟨done,inputs,gathered,edges,driven,queue,order,record⟩,
    record.history,queue.origin hooks order record.aligned record.history⟩

/-- The desktop launch and each returning host turn produce the same
ordered evidence and transport-certified calls, including after stalls. -/
theorem service_checked_history {name data : ByteArray}
    (requested available vsync latching : Bool)
    (openBus : Loop.start (Loop.portals σ μ ε address complete).config uid now
      (Loop.portals σ μ ε address complete).hooks = .ok firstBus)
    (start : X11.Multi.start p config name data mode now = .ok (x,out))
    (path : Batch.Reached stop
      (desktop address complete firstBus x out requested available vsync latching) currentBus)
    (live : Boundary stop currentBus bus) :
    let beginning := desktop address complete firstBus x out requested available vsync latching
    ∃ settings entries past, Evidence address complete uid firstBus bus none p mode
      beginning currentBus settings entries past ∧
      CheckedCalls stop beginning firstBus past bus.pump := by
  obtain ⟨past,front,calls⟩ := checked_boundary path rfl (Loop.start_queue openBus).2.1 live
  obtain ⟨settings,entries,proof⟩ := front.evidence openBus start
  exact ⟨settings,entries,past,proof,calls⟩

end Source
/-! ## Room for the messages of the service (review/PLAN.md §3c) -/

section Room

variable {β σ μ ε ρ : Type} {before after host : Loop.State β σ μ ε ρ}
  {x : X11.Multi.State σ μ ε ρ .default} {out : X11.Multi.Output μ ε} {r : Posix.Ready}
  {initial current : Batch β σ μ ε ρ} {stop : Option Duration}

/-- Whatever the transport answers, the messages stay within the limit. -/
theorem Serviced.room (served : Serviced before r x out after) (h : before.Room) : after.Room := by
  obtain ⟨time,reply,closed,eq⟩ := served
  have core : (serviceResult before time (before.work x out r time)
      (plain (before.permit x out) (before.work x out r time) reply)).Room := by
    unfold serviceResult
    split
    · exact h.failed _
    · exact h
    · exact h.serviceStep _ _
  rw [eq]
  split
  · unfold Loop.State.Room
    rw [(peerClosed_kept _ closed).notices]
    exact core
  · exact core

/-- So they do in an exchange. -/
theorem Exchanged.room (exchange : Exchanged before x out after) (h : before.Room) : after.Room := by
  unfold Loop.State.Room at *
  cases exchange with
  | stable kept => rw [kept.notices]; exact h
  | call host r mid same step kept =>
    rw [kept.notices]
    exact step.room (by unfold Loop.State.Room; rw [same.notices]; exact h)

/-- And in every loop state that the driver returns. -/
theorem Batch.Reached.room (path : Batch.Reached stop initial current) (h : initial.loop.Room) :
    current.loop.Room := by
  induction path with
  | start => exact h
  | more _ edge ih =>
    cases edge with
    | withdraw => exact ih
    | short _ write exchange =>
      obtain ⟨check,_,rfl⟩ := Batch.retry_iff.mp write
      exact exchange.room (ih.sent check)
    | step _ write stable exchange go =>
      have collected := ih.sent (Batch.complete_iff.mp write).1
      have prepared := Exchanged.room exchange (by
        unfold Loop.State.Room at collected ⊢
        rw [stable.notices]
        exact collected)
      rw [(Batch.advanced write go).2.2.1]
      exact prepared.next _ _ _

namespace Source

/-- A loop state that a turn can have here: the one of the batch, or the one after a display write, when
the commands of the batch are collected. The turn can have changed it since, for example by a wake-up, but
not its service or its messages. `Boundary` names the service of such a state. -/
inductive Held (stop : Option Duration) (current : Batch β σ μ ε ρ) (host : Loop.State β σ μ ε ρ) :
    Prop where
  | pending (kept : Kept current.loop host)
  | collected {n time sent}
      (write : current.loop.sent current.out n stop time current.display.critical = .ok sent)
      (kept : Kept sent host)

/-- Each of them has room. -/
theorem Held.room (held : Held stop current host) (path : Batch.Reached stop initial current)
    (h : initial.loop.Room) : host.Room := by
  unfold Loop.State.Room
  cases held with
  | pending kept => rw [kept.notices]; exact path.room h
  | collected write kept => rw [kept.notices]; exact (path.room h).sent write

/-- The service at a boundary is that of such a state. -/
theorem Boundary.held {bus : Loop.Service β σ μ ε} (live : Boundary stop current bus) :
    ∃ host, Held stop current host ∧ host.service = some bus := by
  cases live with
  | pending link => exact ⟨_,.pending (.refl _),link⟩
  | collected write link => exact ⟨_,.collected write (.refl _),link⟩

end Source

/-! ### The queue of the service (review/PLAN.md §7b) -/

/-- Whatever the transport answers, a service that is left after an exchange keeps its budget. -/
theorem Exchanged.charged (exchange : Exchanged before x out after) (h : before.Charged) :
    after.Charged := by
  intro b link
  have step := exchange.service
  rw [link] at step
  obtain ⟨old,had,kept⟩ := step.live
  rcases kept with rfl | ⟨host,_,_,_,same,scheduled,live⟩
  · exact h _ had
  · obtain ⟨fifo,_,_,excess,cost,_⟩ := Loop.State.serviceStep_queue scheduled same live
    exact (h _ had).step fifo excess cost

/-- And in every loop state that the driver returns. -/
theorem Batch.Reached.charged (path : Batch.Reached stop initial current) (h : initial.loop.Charged) :
    current.loop.Charged := by
  induction path with
  | start => exact h
  | more _ edge ih =>
    cases edge with
    | withdraw => exact ih
    | short _ write exchange =>
      obtain ⟨check,_,rfl⟩ := Batch.retry_iff.mp write
      exact exchange.charged (ih.sent check)
    | step _ write stable exchange go =>
      have collected := ih.sent (Batch.complete_iff.mp write).1
      have ready := exchange.charged fun b link => collected b (stable.service ▸ link)
      intro b link
      rw [(Batch.advanced write go).2.2.1,Loop.State.next_service] at link
      exact ready b link

/-- And in every state that a turn can have here. -/
theorem Source.Held.charged (held : Source.Held stop current host) (path : Batch.Reached stop initial current)
    (h : initial.loop.Charged) : host.Charged := by
  intro b link
  cases held with
  | pending kept => exact path.charged h b (kept.service ▸ link)
  | collected write kept => exact (path.charged h).sent write b (kept.service ▸ link)

/-- One write adds at most the commands of its batch, and none to a service that is over its budget. -/
theorem Source.sent_grows {n time} {sent : Loop.State β σ μ ε ρ} {old : Loop.Service β σ μ ε}
    (path : Batch.Reached stop initial current) (h : initial.loop.Charged)
    (write : current.loop.sent current.out n stop time current.display.critical = .ok sent)
    (link : current.loop.service = some old) :
    ∃ next, sent.service = some next ∧ next.queue.size ≤ old.queue.size + if old.excess.isSome then 0
      else (current.out.outputs.toList.flatMap (·.records.toList)).length := by
  have effect := (Loop.State.sent_service write).2.2
  split at effect
  · exact ⟨old,effect.1.trans link,Nat.le_add_right _ _⟩
  · exact ⟨old.gather current.out,by rw [effect.1,link]; rfl,
      (Loop.Service.gather_charged (path.charged h old link) _).2⟩

/-! ### Input that was read (review/PLAN.md §7b) -/

/-- An exchange reads only what the session has room for, whatever the host and the service answer. -/
theorem Exchanged.fed (exchange : Exchanged before x out after) :
    (after.waiting ≤ before.waiting ∨ after.waiting + x.buffered ≤ Limits.default.displayReply) ∧
      (before.Slight → after.Slight) := by
  cases exchange with
  | stable kept => exact ⟨kept.waiting,kept.slight⟩
  | call host r mid same step kept =>
    have between : mid.waiting ≤ before.waiting := by rw [step.waiting]; exact same.waiting
    refine ⟨kept.waiting.imp_left (Nat.le_trans · between),fun few => kept.slight ?_⟩
    have few := same.slight few
    obtain ⟨_,staged,replies⟩ := step.inputs
    unfold Loop.State.Slight Loop.State.typed at few ⊢
    rw [staged,replies]
    exact few

/-- In every loop state that the driver returns: what was read and what the session has not decoded fit together,
and little else is ready. -/
theorem Batch.Reached.fed (path : Batch.Reached stop initial current)
    (opened : X11.Multi.Kept.Opened initial.display) (silent : initial.out.outputs = #[])
    (fresh : initial.loop.waiting = 0) (few : initial.loop.Slight) :
    current.loop.waiting + current.display.buffered ≤ Limits.default.displayReply ∧ current.loop.Slight := by
  induction path with
  | start =>
    have small := (X11.Multi.Waits.run_held opened (.refl _)).1
    exact ⟨by rw [fresh,Nat.zero_add]; exact Nat.le_trans (X11.Multi.State.buffered_le _) small,few⟩
  | @more b next prior edge ih =>
    have sent {n time out sent} (ok : b.loop.sent out n stop time b.display.critical = .ok sent) :
        sent.waiting = b.loop.waiting ∧ sent.Slight := by
      obtain ⟨buf,staged,replies⟩ := Loop.State.sent_waiting ok
      have few := ih.2
      unfold Loop.State.Slight Loop.State.typed Loop.State.waiting at *
      rw [buf,staged,replies]
      exact ⟨rfl,few⟩
    have fits {a c : Loop.State β σ μ ε ρ} (same : a.waiting ≤ b.loop.waiting)
        (h : Exchanged a b.display b.out c) : c.waiting + b.display.buffered ≤ Limits.default.displayReply :=
      h.fed.1.elim (fun less => Nat.le_trans (Nat.add_le_add_right (Nat.le_trans less same) _) ih.1) id
    cases edge with
    | withdraw => exact ih
    | short _ write exchange =>
      obtain ⟨check,_,rfl⟩ := Batch.retry_iff.mp write
      have room := fits (Nat.le_of_eq (sent check).1) exchange
      exact ⟨room,exchange.fed.2 (sent check).2⟩
    | step _ write stable exchange go =>
      have wrote := sent (Batch.complete_iff.mp write).1
      have room := fits (Nat.le_trans stable.waiting (Nat.le_of_eq wrote.1)) exchange
      have some := exchange.fed.2 (stable.slight wrote.2)
      obtain ⟨_,_,driven⟩ := prior.driven
      obtain ⟨_,_,loop,_,stepped⟩ := Batch.advanced write go
      have less := X11.Multi.Waits.step_unread opened (driven.turns silent) stepped
      rw [loop]
      have chosen (r : Loop.State β σ μ ε ρ) t := r.next_waiting b.display b.out t
      have sum {a i w u v n : Nat} : u ≤ v + i → a + i ≤ w → w + v ≤ n → a + u ≤ n := by omega
      exact ⟨sum less (chosen _ _).1 room,(chosen _ _).2 some⟩

end Room

end LeanGtk.Driver.XHost
