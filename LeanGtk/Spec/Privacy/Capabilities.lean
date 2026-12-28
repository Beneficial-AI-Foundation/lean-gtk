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

open X11.Multi

variable {σ μ ε ρ : Type} {lim : Limits}

/-- The ready-to-deliver application record list and every automatic output
channel. This does not classify incoming or unsolicited X11 traffic. -/
def ReportAllowed (cfg : Profile) (out : Windows.Output μ ε) : Prop :=
  (∀ x ∈ out.records.toList, Allowed cfg x.2) ∧
    ∀ c ∈ (Capability.windows out).channels, c ∈ cfg.policy.grants

/-- Each observed submission corresponds to the successful selection call
with this slot's actual owner, decision, input wire and returned wire. -/
def SubmissionAllowed (cfg : Profile) (e : Edge σ μ ε ρ lim) : Prop :=
  Submission e →
    let before := e.1.1
    let after := e.2.value.1
    ∃ wire rt o r w cap, before.session = some wire ∧ before.runtime = some rt ∧
      rt.clipboard = some (o,r) ∧ before.awaiting = false ∧
      before.submit wire rt o r = .ok w ∧ after.session = some w ∧
      Capability.receipt r = some cap ∧ cap ∈ cfg.policy.grants

/-- Invariant at a transport boundary. Authorization of a pending slot
continues even when the wire needs several steps to finish its transfer. -/
def ActiveProfile (cfg : Profile) (p : Program σ μ ε ρ) (mode : Runtime.Mode μ)
    (s : X11.Multi.State σ μ ε ρ lim) : Prop :=
  Configured s cfg p mode ∧ Authority.Slot cfg s

/-- Both sides of a transport iteration, including the ordered accumulator. -/
def BatchProfile (cfg : Profile) (p : Program σ μ ε ρ) (mode : Runtime.Mode μ)
    (b : Batch σ μ ε ρ lim) : Prop :=
  ActiveProfile cfg p mode b.1 ∧ ∀ out ∈ b.2.2.1, ReportAllowed cfg out

/-- Every step has at least one exact witness, and safety applies to all
witnesses. The final accumulator alone could miss a submitted request. -/
def StepAllowed (cfg : Profile) (p : Program σ μ ε ρ) (mode : Runtime.Mode μ)
    (s : X11.Multi.State σ μ ε ρ lim) (i : X11.Multi.Input μ ρ)
    (t : X11.Multi.State σ μ ε ρ lim) (out : X11.Multi.Output μ ε) : Prop :=
  ActiveProfile cfg p mode t ∧ (∀ a ∈ out.outputs, ReportAllowed cfg a) ∧
    (∃ xs, Trace s i xs t out) ∧
    ∀ xs, Trace s i xs t out → ∀ e ∈ xs,
      BatchProfile cfg p mode e.1 ∧ BatchProfile cfg p mode e.2.value ∧ SubmissionAllowed cfg e

/-- PRIMARY SPEC
C-0. A restricted X11 step preserves the installed program, mode, policy
and slot authority. Every intermediate and returned application report
is permitted. Every selection submission in the step has a grant. -/
def x11_profile_step_allowed : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (cfg : Profile) (p : Program σ μ ε ρ)
    (mode : Runtime.Mode μ) (s t : X11.Multi.State σ μ ε ρ lim) (i : X11.Multi.Input μ ρ)
    (out : X11.Multi.Output μ ε), ActiveProfile cfg p mode s →
    X11.Multi.step s i = .ok (t,out) → StepAllowed cfg p mode s i t out

/-- SECONDARY SPEC
C-0. Every admitted prefix, including one followed by failure, preserves
the profile, slot authority and earlier decisions. Any next successful
iteration also preserves them and its submissions require a grant. -/
def x11_profile_prefix_allowed : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (cfg : Profile) (p : Program σ μ ε ρ)
    (mode : Runtime.Mode μ) (s : X11.Multi.State σ μ ε ρ lim) (i : X11.Multi.Input μ ρ)
    (b : Batch σ μ ε ρ lim), ActiveProfile cfg p mode s → Before s i b →
      BatchProfile cfg p mode b ∧
      ∀ r, iteration b = .ok r → BatchProfile cfg p mode r.value ∧ SubmissionAllowed cfg (b,r)

/-- The restricted host iterates the records directly to launch jobs and
uses the separate cancellation array. Include the public task projection
as well. This claim concerns the inputs to the host, independent of IO. -/
def AuthorizedReport (cfg : Profile) (out : Windows.Output μ ε) : Prop :=
  ReportAllowed cfg out ∧
    (Capability.task ∉ cfg.policy.grants →
      (∀ x ∈ out.records, ∀ id job, x.2.request ≠ .task id job) ∧
        out.tasks = [] ∧ out.cancelTasks = #[])

/-- Include every intermediate application batch, even during a turn
that will fail. An unsuccessful iteration returns no new accumulator. -/
def AuthorizedBatch (cfg : Profile) (p : Program σ μ ε ρ) (mode : Runtime.Mode μ)
    (b : Batch σ μ ε ρ lim) : Prop :=
  ActiveProfile cfg p mode b.1 ∧ ∀ a ∈ b.2.2.1, AuthorizedReport cfg a

/-- Every possible next input, without assuming that it succeeds. A
rejected step has no returned handoff trace. The prefix clause still
covers all earlier iterations, including a submission followed by failure. -/
def ProfileAttempt (cfg : Profile) (p : Program σ μ ε ρ) (mode : Runtime.Mode μ)
    (s : X11.Multi.State σ μ ε ρ lim) (i : X11.Multi.Input μ ρ) : Prop :=
  (∀ b, Before s i b → AuthorizedBatch cfg p mode b ∧
    ∀ r, iteration b = .ok r → AuthorizedBatch cfg p mode r.value ∧ SubmissionAllowed cfg (b,r)) ∧
  match X11.Multi.step s i with
  | .error _ => ∀ xs t out, ¬ Trace s i xs t out
  | .ok (t,out) => StepAllowed cfg p mode s i t out ∧
      ∀ a ∈ out.outputs, AuthorizedReport cfg a

/-- Direct pure startup or the host switches installed by
`XHost.connectRestricted` before the first turn. -/
def ProfileInitial (s initial : X11.Multi.State σ μ ε ρ lim) : Prop :=
  initial = s ∨ ∃ paced latched, initial = ((s.share false).pace paced).latch latched

/-- PRIMARY SPEC
C-0. Start the restricted X11 application, optionally install the host's
pacing and sampling switches, then run any finite number of turns. Every
reported decision and automatic output channel is permitted. Without a
task grant there is no job launch or cancellation for the host to perform.
At every reachable boundary the original profile and slot authority hold.
For every next input, including errors, all admitted prefixes and each
selection submission preserve authorization. -/
def profile_handoff_allowed : Prop :=
  ∀ (σ μ ε ρ : Type) (lim : Limits) (cfg : Profile) (p : Program σ μ ε ρ)
    (config : X11.Backend.Config μ lim) (name data : ByteArray) (mode : Runtime.Mode μ) (now : Instant)
    (s : X11.Multi.State σ μ ε ρ lim) (out : X11.Multi.Output μ ε),
    startRestricted cfg p config name data mode now = .ok (s,out) →
      out.outputs = #[] ∧
      ∀ initial reports final, ProfileInitial s initial → Turns initial reports final →
        ActiveProfile cfg p mode final ∧ final.profile? = some cfg ∧
        (∀ a ∈ reports, AuthorizedReport cfg a) ∧
        ∀ i, ProfileAttempt cfg p mode final i

end LeanGtk.Spec
