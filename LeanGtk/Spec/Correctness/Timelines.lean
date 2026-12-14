import LeanGtk.Anim.Timeline

/-! # Finite animation tracks (Plan.md §4.8 A-2, A-3) -/

namespace LeanGtk.Spec

open Anim

/-- PRIMARY SPEC
Each finite track ends within the configured duration cap. It shows the
source up to the start and the exact target at and past the deadline.
When start and deadline coincide the target wins (A-2). -/
def timeline_endpoints : Prop :=
  ∀ (α : Type) [Animatable α] [SpringSpace α] (lim : Limits) (a : Animation)
    (now : Nat) (source target : α),
    let s := Timeline.start lim a now source target
    s.deadline = now + a.duration lim ∧ s.deadline ≤ now + lim.animDuration ∧
    (∀ t, t ≤ now → t < s.deadline → s.sample t = source) ∧
    (∀ t, s.deadline ≤ t → s.sample t = target ∧ s.active t = false)

/-- PRIMARY SPEC
The first frame of a replacement track equals the old sample, including
the position and velocity of every spring component. A zero-duration
replacement presents the new target immediately (A-3, A-2). -/
def timeline_retarget : Prop :=
  ∀ (α : Type) [Animatable α] [SpringSpace α] (s : Timeline α) (lim : Limits)
    (a : Animation) (now : Nat) (target : α),
    let next := s.retarget lim a now target
    next.initial = s.frame now ∧
    next.frame now = if a.duration lim = 0 then .rest target else s.frame now

/-- SECONDARY SPEC
After retargeting, each spring integrates its own prior position and velocity
toward the corresponding new component, even on direction reversal (A-3). -/
def timeline_spring_axes : Prop :=
  ∀ (α : Type) [Animatable α] [SpringSpace α] (s : Timeline α) (lim : Limits)
    (c : Spring.Config) (time later : Nat) (target : α),
    time < later → later < time + c.duration lim →
    ((s.retarget lim (.oscillator c) time target).frame later).axes =
      (s.frame time).axes.zipWith (fun state f =>
        c.weights.integrate (f target) ((later - time) / Spring.stepNs) state)
          Animatable.components

end LeanGtk.Spec
