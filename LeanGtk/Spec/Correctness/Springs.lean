import LeanGtk.Anim.Spring

/-! # Spring deadlines and continuity (Plan.md §4.8 A-2 and A-3, §4.9 X-7) -/

namespace LeanGtk.Spec

open Anim

/-- PRIMARY SPEC
A spring chooses its deadline at start, within both time limits. Earlier
samples preserve the initial state through the start, except that a zero
duration snaps at the start itself. All samples from the deadline onward
give exactly the target at rest (A-2). -/
def spring_deadline : Prop :=
  ∀ (lim : Limits) (c : Spring.Config) (now : Nat) (initial : Spring.State) (target : Int),
    let s := Spring.start lim c now initial target
    s.deadline = now + c.duration lim ∧
    s.deadline ≤ now + lim.springSettle ∧ s.deadline ≤ now + lim.animDuration ∧
    (∀ t, t ≤ now → t < s.deadline → s.sample t = initial) ∧
    (∀ t, s.deadline ≤ t → s.sample t = .ofUnits target)

/-- PRIMARY SPEC
Retargeting carries the precise current position and velocity into the next
spring. The first sample preserves both, including fractional bits, unless
the new duration is zero and requires an immediate snap (A-3, A-2, X-7). -/
def spring_retarget : Prop :=
  ∀ (s : Spring) (lim : Limits) (c : Spring.Config) (time : Nat) (target : Int),
    let next := s.retarget lim c time target
    next.initial = s.sample time ∧
    next.sample time = if c.duration lim = 0 then .ofUnits target else s.sample time

/-- SECONDARY SPEC
Every positive response and nonnegative damping with positive limits
presents exactly the prior spring's position and velocity at retarget (A-3). -/
def spring_continuity : Prop :=
  ∀ (s : Spring) (lim : Limits) (c : Spring.Config) (time : Nat) (target : Int),
    0 < c.response → 0 ≤ c.damping → 0 < lim.springSettle → 0 < lim.animDuration →
    (s.retarget lim c time target).sample time = s.sample time

/-- SECONDARY SPEC
The number of integer updates before snapping is bounded by both caps
and splitting the updates at any step preserves the result (A-2). -/
def spring_steps : Prop :=
  (∀ (lim : Limits) (c : Spring.Config) (now time : Nat), time < now + c.duration lim →
    (time - now) / Spring.stepNs ≤ lim.springSettle / Spring.stepNs ∧
    (time - now) / Spring.stepNs ≤ lim.animDuration / Spring.stepNs) ∧
  ∀ (w : Spring.Weights) (target : Int) (n m : Nat) (s : Spring.State),
    w.integrate target (n+m) s = w.integrate target m (w.integrate target n s)

end LeanGtk.Spec
