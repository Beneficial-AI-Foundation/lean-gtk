import LeanGtk.Backend.LateQueue
import LeanGtk.Backend.X11.Host

/-! # The X11 loop and late answers (Plan.md §3.4, §4.11 C-2, §4.14 S-7; docs/requests-plan.md §5.6)

About the plan of each wait (`Loop.State.plan`), the queue between other threads and the loop
(`Backend.LateQueue`), and the order in which both sides use the queue and the wake-up. That the
`IO` code of `Driver.Late` and `Driver.bell` follows this order is read, not proved: it is trusted
like the rest of the driver.
-/

namespace LeanGtk.Spec
open Backend Driver

namespace LateLoop

/-- One use of a queue. -/
inductive Use (ρ : Type) where
  | put (id : EffectId) (reply : Option ρ)
  | take

/-- A queue with a record of what went in and what came out, oldest first. -/
structure Record (ρ : Type) (lim : Limits) where
  queue : LateQueue ρ lim := {phase := .running}
  accepted : List (EffectId × Option ρ) := []
  taken : List (EffectId × Option ρ) := []

/-- One use, written down. -/
def Record.step {ρ : Type} {lim : Limits} (r : Record ρ lim) : Use ρ → Record ρ lim
  | .put id reply => match r.queue.put id reply with
    | .error _ => r
    | .ok queue => {r with queue,accepted := r.accepted ++ [(id,reply)]}
  | .take =>
    {r with queue := r.queue.take.2,taken := r.taken ++ r.queue.take.1.toList}

/-- The answering threads, the pair of sockets and the loop. -/
structure World (β σ μ ε ρ : Type) (lim : Limits) where
  queue : LateQueue ρ lim := {phase := .running}
  loop : Loop.State β σ μ ε ρ := {}
  /-- Answers that are queued while their threads have not yet written to the pair. -/
  owed : Nat := 0
  /-- Bytes that can be read from the pair. A wait returns at once if there is one. -/
  bytes : Nat := 0

/-- One action. The threads and the loop take turns in any order. -/
inductive Act (ρ : Type) where
  /-- A thread queues an answer. -/
  | answer (id : EffectId) (reply : Option ρ)
  /-- A thread writes its byte. A pair that is not empty may refuse it as full. -/
  | ring (full : Bool)
  /-- The loop's wait returns, and reads at least one byte if there is one. -/
  | wait (more : Nat)
  /-- The loop reaches the place where it asks for a late answer. -/
  | ask

/-- Carry out one action with the functions of the driver. -/
def World.step {β σ μ ε ρ : Type} {lim : Limits} (w : World β σ μ ε ρ lim) :
    Act ρ → World β σ μ ε ρ lim
  | .answer id reply => match w.queue.put id reply with
    | .error _ => w
    | .ok queue => {w with queue,owed := w.owed + 1}
  | .ring full =>
    if w.owed == 0 then w
    else {w with owed := w.owed - 1,bytes := if full && w.bytes != 0 then w.bytes else w.bytes + 1}
  | .wait more => {w with loop := w.loop.hear (w.bytes != 0),bytes := w.bytes - (more + 1)}
  | .ask =>
    if w.loop.rung then
      {w with queue := w.queue.take.2,loop := w.loop.asked w.queue.take.1.isSome}
    else w

end LateLoop
open LateLoop

/-- PRIMARY SPEC
C-2, A-5. Late answers change the plan of a wait in one way only: after a wake-up, while the loop
can take a reply, the wait is zero. Without a wake-up the whole plan is that of
`Loop.State.planned`, the function that made the plan before there were late answers. In every
case the plan reads, writes and watches the bus exactly as that one. -/
def late_plan_unchanged : Prop :=
  ∀ (β σ μ ε ρ : Type) (s : Loop.State β σ μ ε ρ) (x : X11.Multi.State σ μ ε ρ .default)
    (out : X11.Multi.Output μ ε) (jobs : Bool) (t : Instant),
    (s.rung = false → s.plan x out jobs t = s.planned x out jobs t) ∧
    ((s.plan x out jobs t).waitNs ≠ (s.planned x out jobs t).waitNs →
      s.rung = true ∧ s.checkJobs x out = true ∧ (s.plan x out jobs t).waitNs = some 0) ∧
    {s.plan x out jobs t with waitNs := none} = {s.planned x out jobs t with waitNs := none}

/-- PRIMARY SPEC
C-2, A-5. Only a wake-up of the host marks the loop as woken. Sending, choosing the next input and
the work of the bus leave the mark as it is, a wait without a wake-up does too, and a loop starts
without it. With `late_plan_unchanged`, a run that nobody wakes waits as if there were no late
answers. -/
def late_only_bell : Prop :=
  ∀ (β σ μ ε ρ : Type) (s : Loop.State β σ μ ε ρ),
    ({} : Loop.State β σ μ ε ρ).rung = false ∧ (s.hear false).rung = s.rung ∧
    (∀ out n stop t critical next, s.sent out n stop t critical = .ok next → next.rung = s.rung) ∧
    (∀ x out t, (s.next x out t).1.rung = s.rung) ∧
    (∀ input t, (s.serviceStep input t).rung = s.rung) ∧
    ∀ e, (s.failed e).rung = s.rung

/-- PRIMARY SPEC
C-2, A-5. Effects that wait for a late answer do not shorten a wait. For any number of them the
loop plans the same wait as without them, so it does not poll for their answers. -/
def late_waiting_no_timeout : Prop :=
  ∀ (β σ μ ε ρ τ : Type) (s : Loop.State β σ μ ε ρ) (x : X11.Multi.State σ μ ε ρ .default)
    (out : X11.Multi.Output μ ε) (t : Instant) (jobs : XHost.Registry μ ρ τ)
    (waiting : List (WindowRoster.Owner × EffectId)),
    s.plan x out (waiting.foldl (fun j w => j.answer w.1 w.2 .later) jobs).running t =
      s.plan x out jobs.running t

/-- PRIMARY SPEC
C-2. No wake-up is lost. Other threads queue an answer and then write to the pair, also many at
once and also when the pair is full. The loop reads the pair in its wait, and asks for one answer
at a time until there is none. In any interleaving: if an answer is queued, then a thread is still
about to write, or the pair is readable and the next wait returns at once, or the loop still knows
that it must ask. So the loop never blocks on an answer that is completely handed over. -/
def late_no_lost_wake : Prop :=
  ∀ (β σ μ ε ρ : Type) (lim : Limits) (acts : List (Act ρ)),
    let w := acts.foldl World.step ({} : World β σ μ ε ρ lim)
    w.queue.contents ≠ [] → 0 < w.owed ∨ 0 < w.bytes ∨ w.loop.rung = true

/-- PRIMARY SPEC
C-2, S-7. The queue gives out the accepted answers in their order and each one once, holds at most
`Limits.eventQueue`, and refuses an answer during the run only when it holds that many. -/
def late_queue_exact : Prop :=
  ∀ (ρ : Type) (lim : Limits) (uses : List (Use ρ)),
    let r := uses.foldl Record.step ({} : Record ρ lim)
    r.taken ++ r.queue.contents = r.accepted ∧
    r.queue.contents.length ≤ lim.eventQueue ∧
    ∀ id reply, (r.queue.put id reply).isOk = decide (r.queue.contents.length < lim.eventQueue)

/-- PRIMARY SPEC
C-2. A queue serves one run. It takes no answer before the run and none after it, gives none out
after it, and refuses to begin a second run during the first one or after it. -/
def late_one_run : Prop :=
  ∀ (ρ : Type) (lim : Limits) (q : LateQueue ρ lim),
    (q.phase ≠ .running → ∀ id reply, (q.put id reply).isOk = false) ∧
    (∀ next, q.start = .ok next →
      q.phase = .unused ∧ next.contents = [] ∧ next.start.isOk = false) ∧
    (q.stop.take.1 = none ∧ q.stop.start.isOk = false ∧
      ∀ id reply, (q.stop.put id reply).isOk = false) ∧
    (∀ id reply next, q.put id reply = .ok next → next.phase = q.phase) ∧
    q.take.2.phase = q.phase

end LeanGtk.Spec
