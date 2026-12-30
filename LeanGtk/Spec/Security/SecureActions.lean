import LeanGtk.Event.SecureAction

/-! # Secure press traces (Plan.md §4.6 H-8) -/

namespace LeanGtk.Spec

open SecureAction

/-- A live occurrence under the pointer is enabled through every ancestor, and
nothing later in paint order covers the point, even a noninteractive layer. The
picture that is drawn with this tree shows the whole view: no part of its frame is
outside the window or cut off by a view around it, it is fully opaque and
nothing is painted over it. -/
def SecureAt {μ : Type} {lim : Limits} (s : Sample μ lim) (o : Lifecycle.Owner) : Prop :=
  ∃ p t before after, s.point = some p ∧
    HitTarget.paintOrder s.ctx.root = before ++ t :: after ∧
    t.Eligible s.ctx.accept p ∧ (∀ later ∈ after, ¬ covers p later) ∧
    t.id = o.id ∧ Lifecycle.owner? s.ctx.session t.id = some o ∧ Pictured s.ctx.root o.id

/-- PRIMARY SPEC
H-8. Every permitted press has a nonempty, uninterrupted suffix of observations
starting at least the secure delay before the press. The same owner, with its
birth frame, is topmost, visible and enabled under the pointer at every such
observation and at the press itself. This holds for any list of observations.
That the running program makes one at every change of the pointer, the windows
and the picture is not part of this statement. -/
def secure_press : Prop :=
  ∀ (μ : Type) lim (xs : List (Sample μ lim)) (ctx : Grab.Context μ lim) time target p,
    permit (run xs) ctx time target p →
    ∃ (o : Lifecycle.Owner) (pre : List (Sample μ lim)) (first : Sample μ lim)
        (rest : List (Sample μ lim)), target.id = o.id ∧ SecureAt ⟨ctx,time,some p⟩ o ∧
      xs = pre ++ first :: rest ∧ first.time + lim.secureDelay ≤ time ∧
      ∀ x ∈ first :: rest, SecureAt x o ∧ first.time ≤ x.time ∧ x.time ≤ time

/-- PRIMARY SPEC
H-8. A press is permitted only if its target can be seen as a whole and nothing lies over any part of it, also away
from the pointer. The whole frame of the target counts, and every layer that is painted later counts, whether it takes input or
not. Only the content of the target itself is no cover, and neither is a layer that is hidden, fully
transparent or clipped away there. Besides, the picture that is drawn with the tree shows the whole target
(`Pictured`, `Composition.shows`): the whole frame of the target is inside the window, no view around it cuts off a part of
it, as a scroll view does with a button that is half scrolled out, the target and everything around it is fully opaque, it is not just coming in, and
no command that is painted later touches a pixel of its frame. That includes a text that leaves the frame
of its own view, a view that is just leaving and the bar of a full screen. What this means for the pixels is in
`secure_unpainted`. -/
def secure_uncovered : Prop :=
  ∀ (μ : Type) lim (s : State) (ctx : Grab.Context μ lim) time (target : HitTarget μ lim) p,
    permit s ctx time target p → Uncovered ctx.root target.id

/-- PRIMARY SPEC
H-8. An observation of one owner cannot authorize a different lifetime at
the same identity, regardless of the elapsed time. -/
def secure_replacement : Prop :=
  ∀ (μ : Type) lim (s : State) (ctx : Grab.Context μ lim) time target p o start,
    s.dwell = some (o,start) → Lifecycle.owner? ctx.session target.id ≠ some o →
    permit s ctx time target p = false

end LeanGtk.Spec
