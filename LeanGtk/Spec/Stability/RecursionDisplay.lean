import LeanGtk.Backend.X11.Shm
import LeanGtk.Backend.Mac.Loop
import LeanGtk.Backend.Mac.Surfaces

/-! # Rounds between a program and a display (Plan.md §4.1 S-4, S-7, review/PLAN.md §7c, 7c.rec.display)

Some functions between the loop and a display call themselves through a monad, once for each segment, record or
area. That uses stack for each round. The statements here bound the rounds.
`Tests/Core/Recursion.lean` lists the functions. -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
S-4, S-7. A frame goes to shared memory only if each of its uploads gets a segment of its own. So a frame with
more uploads than the pool has segments, which are at most three, gets no plan. What is behind the fourth upload
has no influence on the answer. -/
def segment_plan_bounded : Prop :=
  ∀ (lim : Limits) (p : X11.Shm.Pool lim) (t : X11.Present.Target) (ops : List PresentOp),
    (∀ us, p.planAll t ops = some us → us.length = ops.length ∧ ops.length ≤ p.slots.length) ∧
    p.planAll t ops = p.planAll t (ops.take (X11.Shm.maxSegments + 1))

/-- PRIMARY SPEC
S-4, S-7. One wait of the macOS loop asks the host for at most `Limits.eventQueue` records, and for one if the
limit is zero, however many the host has and whatever is in them. `asked` is any count that a call of the host
raises by at most one. -/
def mac_wait_bounded : Prop :=
  ∀ (σ μ ε ρ τ ω : Type) (lim : Limits) (ops : Mac.Loop.Ops (EStateM Error ω) μ ε ρ τ) (asked : ω → Nat),
    (∀ ms u r v, ops.next ms u = .ok r v → asked v ≤ asked u + 1) →
    ∀ (s : Mac.Loop.State σ μ ε ρ τ lim) ms u got v, s.read ops ms u = .ok got v →
      asked v ≤ asked u + max 1 lim.eventQueue

/-- PRIMARY SPEC
S-4, S-7. If no macOS surface of a pool has more than 16 remembered areas, a frame is written into one with at
most 16 writes, whatever its damage is, and no surface has more afterwards, also after a failed write. A new pool has no
surfaces, and nothing is remembered for a new surface. So this holds in every run. -/
def mac_areas_bounded : Prop :=
  let Few (p : Mac.Surfaces.Pool) := ∀ areas, some areas ∈ p.slots → areas.length ≤ 16
  Few {} ∧ ∀ (lim : Limits) (p : Mac.Surfaces.Pool), Few p →
    (∀ i d, (p.areas lim i d).length ≤ 16) ∧ (∀ d target, Few (p.advance lim d target)) ∧
    (∀ i, Few (p.forget i)) ∧ Few {p with slots := p.slots ++ [none]}

end LeanGtk.Spec
