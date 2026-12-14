import LeanGtk.Anim.ScrollPhysics
import LeanGtk.Tree.Scroll
import LeanGtk.App.Scheduler

/-! # Presented scroll motion (Plan.md §4.5 L-10, §4.8 A-2, A-5) -/

namespace LeanGtk.Spec
open Anim.ScrollPhysics

/-- PRIMARY SPEC
At every instant, including spring overshoot, the presented offset agrees
with layout's clamp. Resizing either extent preserves the visible position
up to the new limit, without replaying rejected travel (L-10). -/
def physics_offset : Prop :=
  ∀ (s : State) now (content viewport : Len),
    let axis := Scroll.Axis.mk s.bounds.content s.bounds.viewport
    let next := Scroll.Axis.mk content viewport
    let pos := s.sample now
    pos = (axis.atOffset (s.requested now)).offset ∧
    0 ≤ pos ∧ pos ≤ axis.maxOffset ∧
    (s.resize now content viewport).sample now = ((axis.atOffset pos).resize next).offset

/-- PRIMARY SPEC
For the current content and viewport, the painted thumb stays on the
track. Its position preserves the order of presented samples, and dragging
in increasing order never decreases the offset (L-10). -/
def physics_thumb : Prop :=
  ∀ (s : State) now,
    let axis := Scroll.Axis.mk s.bounds.content s.bounds.viewport
    let pos := s.sample now
    let bar := Scroll.bar (axis.atOffset pos)
    0 ≤ bar.thumb ∧ 0 ≤ bar.position pos ∧ bar.position pos + bar.thumb ≤ bar.length ∧
    (∀ other, pos ≤ s.sample other → bar.position pos ≤ bar.position (s.sample other)) ∧
    ∀ x y, x ≤ y → 0 ≤ bar.offsetAt x ∧ bar.offsetAt x ≤ bar.offsetAt y ∧
      bar.offsetAt y ≤ axis.maxOffset

/-- PRIMARY SPEC
An inertial tail starts at the actual presented offset. Each nonzero
wheel impulse applies exactly one clamped delta there. Programmed motion
ends exactly at the legal goal, honoring capped duration and reduce motion
(L-10, A-2, X-7). -/
def physics_motion : Prop :=
  ∀ (s : State) lim reduce now v delta (a : Animation) goal,
    let next := s.scrollTo lim reduce now a goal
    let endTime := now + (Anim.ReduceMotion.resolve reduce a).duration lim
    (s.fling lim reduce now v).sample now = s.sample now ∧
    (delta ≠ 0 → (s.wheel lim reduce now delta).sample now = s.bounds.clamp (s.sample now + delta)) ∧
    next.deadline = some endTime ∧ next.sample endTime = s.bounds.clamp goal

/-- PRIMARY SPEC
The scheduler sees exactly the current scroll demand. From its deadline
onward, the motion presents its final value and requests no wake (A-2, A-5). -/
def physics_demand : Prop :=
  ∀ (s : State) (c : Scheduler.Clock),
    Scheduler.running c [s.wake c.animation] = s.active c.animation ∧
    ∀ stop, s.deadline = some stop → stop ≤ c.animation →
      s.sample c.animation = s.sample stop ∧ s.wake c.animation = none

end LeanGtk.Spec
