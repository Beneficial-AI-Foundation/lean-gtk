import LeanGtk.App.Scheduler

/-! # Presentation clock traces and finite frame demand (Plan.md §4.8 A-4, A-5) -/

namespace LeanGtk.Spec

open Scheduler

/-- PRIMARY SPEC
A-4. Each host reading advances real time to the monotone maximum. Animation
time changes only on an armed, due frame and then by exactly the smaller of
elapsed wall time and the cap. The published sample agrees with that clock. -/
def animation_advance : Prop :=
  ∀ (c : Clock) sample interval cap,
    let (next,info) := c.advance sample interval cap
    next.now = max c.now sample ∧
    c.animation ≤ next.animation ∧ next.animation ≤ c.animation + cap ∧
    (info.isSome = true ↔ ∃ t, c.lastFrame = some t ∧ t + max 1 interval ≤ next.now) ∧
    match info with
    | none => next.animation = c.animation ∧ next.lastFrame = c.lastFrame
    | some f =>
      next.lastFrame = some next.now ∧ f.time = next.animation ∧
      f.time = c.animation + f.delta ∧
      f.delta = min cap (next.now - c.lastFrame.getD next.now)

/-- PRIMARY SPEC
A-4. Across any trace including regressions, long pauses and changes of
demand, animation time never decreases or gains more than one cap per
reading. Real time still reaches every supplied host timestamp. -/
def animation_trace : Prop :=
  ∀ (c : Clock) interval cap xs,
    let final := c.replay interval cap xs
    c.animation ≤ final.animation ∧ final.animation ≤ c.animation + xs.length * cap ∧
    c.now ≤ final.now ∧ ∀ x ∈ xs, x.1 ≤ final.now

/-- SECONDARY SPEC
A-5. Erasing a typed track to its deadline preserves exactly its frame
demand at the current accumulated animation time. -/
def animation_track : Prop :=
  ∀ (α : Type) (s : Anim.Timeline α) (c : Clock),
    running c [track s] = s.active c.animation

/-- PRIMARY SPEC
A-5. The merged plan requests a frame exactly for host demand or a live
finite track. Inactive tracks leave the entire plan unchanged. Active tracks
choose the earlier of the paced frame and every existing host wake. -/
def animation_demand : Prop :=
  ∀ (c : Clock) interval tracks (host : Plan),
    let out := planTracks c interval tracks host
    let due := max c.now (c.lastFrame.getD c.now + max 1 interval)
    (out.frame = true ↔ host.frame = true ∨ ∃ t, some t ∈ tracks ∧ c.animation < t) ∧
    (running c tracks = false → out = host) ∧
    (running c tracks = true → out.wakeAt = some (min due (host.wakeAt.getD due)))

end LeanGtk.Spec
