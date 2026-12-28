import LeanGtk.Backend.X11.Restricted

/-! # Restricted application handoffs (Plan.md §4.11 C-0, C-2, C-5, review/PLAN.md §1b)

These are the decisions and output channels at the shared window boundary.
A request can still be declined by the backend. A frame can still fail to
reach the screen. Discovery traffic is outside the application inventory.
-/

namespace LeanGtk.Spec
open Windows Windows.Restricted

/-- Check the decision itself, even for a receipt with a placeholder command. -/
def Allowed (cfg : Profile) {μ ε : Type} (r : Commands.Receipt μ ε) : Prop :=
  ∀ c, Capability.receipt r = some c → c ∈ cfg.policy.grants

/-- Include the serialized transfer slot and automatic channels such as the
first frame, wakeups, task cancellation and shutdown. -/
def HandoffAllowed (cfg : Profile) {σ μ ε ρ : Type} {lim : Limits}
    (m : Machine σ μ ε ρ lim) (out : Windows.Output μ ε) : Prop :=
  Carries (Allowed cfg) m out ∧
    (∀ c ∈ (Capability.windows out).channels, c ∈ cfg.policy.grants) ∧
    (∀ _f ∈ out.frames, Capability.display ∈ cfg.policy.grants)

/-- SECONDARY SPEC
C-0. The restricted publication boundary forwards every cancellation when
tasks are permitted. Otherwise it forwards none and reports any attempted
cancellation with a fixed error, even for a foreign backend machine. -/
def profile_cancellations : Prop :=
  ∀ (μ ε : Type) (cfg : Profile) (out : Windows.Output μ ε),
    let sent := release cfg out
    if Capability.task ∈ cfg.policy.grants then
      sent.cancelTasks = out.cancelTasks ∧ sent.errors = out.errors
    else sent.cancelTasks = #[] ∧ sent.errors =
      if out.cancelTasks.isEmpty then out.errors else out.errors.push (reason .task)

/-- SECONDARY SPEC
C-0. Given a permitted incoming slot, the restricted backend continuation
preserves slot authorization and releases only permitted decisions and
output channels, even after backpressure or a last close. -/
def profile_resume_allowed : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (cfg : Profile) (p : Program σ μ ε ρ)
    (m : Machine σ μ ε ρ lim) (mode : Runtime.Mode μ),
    (∀ x ∈ m.clipboard, Allowed cfg x.2) →
      let b := resumeMachine cfg p m mode
      HandoffAllowed cfg b.1 b.2

/-- PRIMARY SPEC
C-0. Every successful restricted startup, with either clipboard mode,
releases only permitted requests, including the first publication. -/
def profile_start_allowed : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (cfg : Profile) (p : Program σ μ ε ρ)
    (settings : Runtime.Config μ lim) (mode : Runtime.Mode μ) (serialize : Bool)
    (s : Session cfg σ μ ε ρ lim) (out : Windows.Output μ ε),
    Restricted.start cfg p settings mode serialize = .ok (s,out) →
      HandoffAllowed cfg s.machine out

/-- SECONDARY SPEC
C-0. X11 initializes without application outputs or a pending transfer.
Any successful call to its installed launch function, including from a
later state with the same bindings, returns permitted first handoffs. -/
def x11_profile_start_allowed : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (cfg : Profile) (p : Program σ μ ε ρ)
    (config : X11.Backend.Config μ lim) (name data : ByteArray) (mode : Runtime.Mode μ) (now : Instant)
    (s : X11.Multi.State σ μ ε ρ lim) (out : X11.Multi.Output μ ε),
    X11.Multi.startRestricted cfg p config name data mode now = .ok (s,out) →
      X11.Multi.Configured s cfg p mode ∧ s.profile? = some cfg ∧ s.runtime = none ∧
      s.awaiting = false ∧ out.outputs = #[] ∧
      ∀ (t : X11.Multi.State σ μ ε ρ lim) (settings : Runtime.Config μ lim)
        (m : Machine σ μ ε ρ lim) (first : Windows.Output μ ε),
        t.bindings = s.bindings → t.bindings.2.2.1 settings = .ok (m,first) →
          HandoffAllowed cfg m first

end LeanGtk.Spec
