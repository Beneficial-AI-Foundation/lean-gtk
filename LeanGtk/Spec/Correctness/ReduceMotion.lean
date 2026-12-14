import LeanGtk.Anim.ReduceMotion

/-! # Accessible animation schedules (Plan.md §4.9 X-7) -/

namespace LeanGtk.Spec
open Anim ReduceMotion

/-- PRIMARY SPEC
Every descriptor resolves to zero duration under reduce motion and is
unchanged when motion is allowed (X-7). -/
def reduce_descriptor : Prop :=
  ∀ (a : Animation) (lim : Limits),
    (resolve true a).duration lim = 0 ∧ resolve false a = a

/-- PRIMARY SPEC
Both a new animation and a replacement have zero duration under reduce
motion. From their start onward they present the target at rest and ask
for no animation frames, regardless of prior velocity (X-7). -/
def reduce_schedules : Prop :=
  ∀ (α : Type) [Animatable α] [SpringSpace α] (s : Timeline α) (lim : Limits)
    (a : Animation) (now : Nat) (source target : α),
    let first := start true lim a now source target
    let next := retarget true s lim a now target
    first.duration = 0 ∧ next.duration = 0 ∧
    ∀ time, now ≤ time →
      (first.frame time = .rest target ∧ first.active time = false) ∧
      (next.frame time = .rest target ∧ next.active time = false)

/-- PRIMARY SPEC
Enabling reduce motion during a track immediately clears motion and velocity,
even for delayed tracks. Later preference changes cannot resume the old
motion. With no reduction the original live track passes through (X-7). -/
def reduce_inflight : Prop :=
  ∀ (α : Type) [Animatable α] [SpringSpace α] (s : Timeline α),
    let stopped := settle true s
    stopped.duration = 0 ∧ settle false s = s ∧
    (∀ b, settle b stopped = stopped) ∧
    ∀ t, stopped.frame t = .rest s.target ∧ stopped.active t = false

end LeanGtk.Spec
