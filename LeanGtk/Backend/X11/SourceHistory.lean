import LeanGtk.Backend.X11.BatchHistory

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

end LeanGtk.Driver.XHost
