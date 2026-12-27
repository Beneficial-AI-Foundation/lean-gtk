import LeanGtk.Backend.Mac.Loop

/-! # The AppKit loop and late answers (Plan.md §3.4, §4.8 A-5, §4.11 C-2; docs/requests-plan.md §5.6)

`State.planned` is the plan without regard to late answers, and `LateEar` is what the loop knows about
them between two waits. That no wake-up is lost is `win_late_kept`: it speaks only of the queue, the
ear and a wake-up that is remembered, so it covers this loop too. `mac_late_heard` says that the turns of
this loop move the ear as that model does. That `lgtk_mac_wake`, `lgtk_mac_record` and `Driver.Late` follow
the model is read and tested, not proved.
-/

namespace LeanGtk.Spec
open Backend Mac Mac.Loop

/-- PRIMARY SPEC
C-2, A-5. Late answers change the plan of the AppKit loop only where it would wait. There a loop that
was woken asks for one answer first, and a loop that got one looks for input without blocking. A
loop with nothing to ask has exactly the plan that it had before there were late answers. -/
def mac_late_plan_unchanged : Prop :=
  ∀ (σ μ ε ρ τ : Type) (lim : Limits) (s : State σ μ ε ρ τ lim) (t : Instant),
    (s.ear = .asleep → s.plan t = s.planned t) ∧
    ∀ act, s.plan t = .ok act → s.planned t = .ok act ∨
      ∃ ms resume, s.planned t = .ok (.poll ms resume) ∧
        ((s.ear = .woken ∧ ∃ work, act = .job work) ∨ (s.ear = .more ∧ act = .poll 0 resume))

/-- PRIMARY SPEC
C-2, A-5. A loop starts with nothing to ask, and on a host without late answers no turn changes that,
whatever the host does. With `mac_late_plan_unchanged`, such a run waits exactly as before. The state
of the host is arbitrary, it may have any of the optional calls, and it may fail in every call. -/
def mac_late_only_asked : Prop :=
  ∀ (σ μ ε ρ τ ω : Type) (lim : Limits),
    (∀ (p : Program σ μ ε ρ) (cfg : Config μ lim) (mode : Runtime.Mode μ) (services : Service.Config σ μ)
      (s : State σ μ ε ρ τ lim), start p cfg mode services = .ok s → s.ear = .asleep) ∧
    ∀ (ops : Ops (EStateM Error ω) μ ε ρ τ) (service : Option (Service.Request → EStateM Error ω ByteArray))
      (transfer : Option (Service.TransferCall → UInt32 → EStateM Error ω ByteArray))
      (accessibility : Option (UInt64 → Ax.Rows → EStateM Error ω Unit))
      (surfaces : Option (Surfaces.Ops (EStateM Error ω))) (s n : State σ μ ε ρ τ lim) (w v : ω),
      ops.jobs.arrived = none → s.ear = .asleep →
      (perform ops s service transfer accessibility surfaces).run w = .ok (.ok (.inr n)) v → n.ear = .asleep

/-- PRIMARY SPEC
C-2, A-5. Effects that wait for a late answer do not shorten a wait of the AppKit loop. For any number
of them it plans a wait of the same length as without them, so it does not poll for their answers. -/
def mac_late_waiting : Prop :=
  ∀ (σ μ ε ρ τ : Type) (lim : Limits) (s : State σ μ ε ρ τ lim) (t : Instant) (ids : List EffectId)
    (ms : UInt32) (resume : Option ByteArray → Instant → Result (State σ μ ε ρ τ lim)),
    s.planned t = .ok (.poll ms resume) →
    ∃ again, (ids.foldl State.owing s).planned t = .ok (.poll ms again)

/-- PRIMARY SPEC
C-2. On a host with late answers a loop asks for them after every wait, also after one that brought a
record. Where it would wait next, it asks the host once. If there was an answer, accepted or refused, it
looks for input without blocking and asks again. Only when the host had none may it block. -/
def mac_late_heard : Prop :=
  ∀ (σ μ ε ρ τ ω : Type) (lim : Limits) (ops : Ops (EStateM Error ω) μ ε ρ τ)
    (service : Option (Service.Request → EStateM Error ω ByteArray))
    (transfer : Option (Service.TransferCall → UInt32 → EStateM Error ω ByteArray))
    (accessibility : Option (UInt64 → Ax.Rows → EStateM Error ω Unit))
    (surfaces : Option (Surfaces.Ops (EStateM Error ω))) (s : State σ μ ε ρ τ lim) (w u v : ω) (t : Instant)
    (ms : UInt32) (resume : Option ByteArray → Instant → Result (State σ μ ε ρ τ lim)),
    ops.now w = .ok t u →
    (∀ n, ops.jobs.arrived.isSome = true → s.plan t = .ok (.poll ms resume) →
      (perform ops s service transfer accessibility surfaces).run w = .ok (.ok (.inr n)) v → n.ear = .woken) ∧
    ∀ fetch reply, ops.jobs.arrived = some fetch → s.ear = .woken → s.planned t = .ok (.poll ms resume) →
      fetch u = .ok reply v →
      ∃ n, (perform ops s service transfer accessibility surfaces).run w = .ok (.ok (.inr n)) v ∧
        n.ear = if reply.isSome then .more else .asleep

end LeanGtk.Spec
