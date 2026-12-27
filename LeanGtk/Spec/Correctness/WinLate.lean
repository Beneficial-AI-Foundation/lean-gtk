import LeanGtk.Backend.Win.Loop

/-! # The Win32 loop and late answers (Plan.md §3.4, §4.8 A-5, §4.11 C-2; docs/requests-plan.md §5.6)

`State.planned` is the plan without regard to late answers, and `LateEar` is what the loop knows about
them between two waits. `win_late_kept` speaks only of the queue, the ear and a wake-up that is
remembered, so it holds for every loop that is built this way. That `lgtk_win_wake`,
`lgtk_win_next` and `Driver.Late` follow the order of `WinLate.World` is read and tested, not proved.
-/

namespace LeanGtk.Spec
open Backend Win.Loop

namespace WinLate

/-- The answering threads, the shim and the loop. -/
structure World (ρ : Type) (lim : Limits) where
  queue : LateQueue ρ lim := { phase := .running }
  ear : LateEar := .asleep
  /-- Answers that are queued while their threads have not yet called the shim. -/
  owed : Nat := 0
  /-- The shim remembers a wake-up. A wait returns at once if it does. -/
  rung : Bool := false

/-- One action. The threads and the loop take turns in any order. -/
inductive Act (ρ : Type) where
  /-- A thread queues an answer. -/
  | answer (id : EffectId) (reply : Option ρ)
  /-- A thread calls the shim. -/
  | wake
  /-- A wait of the loop returns, with a record of the window or without one. -/
  | wait (record : Bool)
  /-- The loop comes to the place where it asks for a late answer. -/
  | ask

/-- Carry out one action with the functions of the loop. A record leaves the wake-up for the next wait. -/
def World.step {ρ : Type} {lim : Limits} (w : World ρ lim) : Act ρ → World ρ lim
  | .answer id reply => match w.queue.put id reply with
    | .error _ => w
    | .ok queue => { w with queue, owed := w.owed + 1 }
  | .wake => if w.owed == 0 then w else { w with owed := w.owed - 1, rung := true }
  | .wait record => { w with ear := w.ear.heard true, rung := record && w.rung }
  | .ask => match w.ear with
    | .woken => { w with queue := w.queue.take.2, ear := .asked w.queue.take.1.isSome }
    | _ => w

end WinLate
open WinLate

/-- PRIMARY SPEC
C-2, A-5. Late answers change the plan of the Win32 loop only where it would wait. There a loop that
was woken asks for one answer first, and a loop that got one looks for input without blocking. A
loop with nothing to ask has exactly the plan that it had before there were late answers. -/
def win_late_plan_unchanged : Prop :=
  ∀ (σ μ ε ρ τ : Type) (lim : Limits) (s : State σ μ ε ρ τ lim) (t : Instant),
    (s.ear = .asleep → s.plan t = s.planned t) ∧
    ∀ act, s.plan t = .ok act → s.planned t = .ok act ∨
      ∃ ns resume, s.planned t = .ok (.poll ns resume) ∧
        ((s.ear = .woken ∧ ∃ work, act = .job work) ∨ (s.ear = .more ∧ act = .poll 0 resume))

/-- PRIMARY SPEC
C-2, A-5. A loop starts with nothing to ask, and on a host without late answers no turn changes that,
whatever the host does. With `win_late_plan_unchanged`, such a run waits exactly as before. The state
of the host is arbitrary, and it may fail in every call. -/
def win_late_only_asked : Prop :=
  ∀ (σ μ ε ρ τ ω : Type) (lim : Limits),
    (∀ (p : Program σ μ ε ρ) (cfg : Config μ lim) (mode : Runtime.Mode μ) (s : State σ μ ε ρ τ lim),
      start p cfg mode = .ok s → s.ear = .asleep) ∧
    ∀ (ops : Ops (EStateM Error ω) μ ε ρ τ) (s n : State σ μ ε ρ τ lim) (w v : ω),
      ops.jobs.arrived = none → s.ear = .asleep →
      (perform ops s).run w = .ok (.ok (.inr n)) v → n.ear = .asleep

/-- PRIMARY SPEC
C-2, A-5. Effects that wait for a late answer do not shorten a wait of the Win32 loop. For any number
of them it plans a wait of the same length as without them, so it does not poll for their answers. -/
def win_late_waiting : Prop :=
  ∀ (σ μ ε ρ τ : Type) (lim : Limits) (s : State σ μ ε ρ τ lim) (t : Instant) (ids : List EffectId)
    (ns : UInt64) (resume : Option ByteArray → Instant → Result (State σ μ ε ρ τ lim)),
    s.planned t = .ok (.poll ns resume) →
    ∃ again, (ids.foldl State.owing s).planned t = .ok (.poll ns again)

/-- PRIMARY SPEC
C-2. No wake-up is lost. Other threads queue an answer and then call the shim, also many at once. In
any interleaving with the waits and questions of the loop: if an answer is queued, then a thread is
still about to call the shim, or the shim remembers a wake-up and the next wait returns at once, or
the loop still has to ask and does not block. A record of the window that comes at the same time does
not use up the wake-up. -/
def win_late_kept : Prop :=
  ∀ (ρ : Type) (lim : Limits) (acts : List (Act ρ)),
    let w := acts.foldl World.step ({} : World ρ lim)
    w.queue.contents ≠ [] → 0 < w.owed ∨ w.rung = true ∨ w.ear ≠ .asleep

end LeanGtk.Spec
