import LeanGtk.App.GameLoop
import LeanGtk.App.Runtime
import LeanGtk.Backend.X11.Loop

/-! # Frame deadlines on a grid (Plan.md §1.4 R-NES-1, R-NES-2, §4.7 V-9, §4.8 A-4, A-5)

The grid of an interval is the set of its multiples in host time. An interval of zero counts
as one nanosecond, as in the scheduler. `Clock.gridPace` leads from the last frame to the next
grid point, and the runtime passes it as the pace of `Clock.advance`.
-/

namespace LeanGtk.Spec
open Scheduler

/-- The grid point after the one at or before `last`: the deadline that follows a frame, or
the start of an animation, at `last`. -/
def cadenceDue (interval : Duration) (last : Instant) : Instant :=
  gridPoint interval last + max 1 interval

/-- Feed host readings, each paired with whether something still animates afterwards. Return
the last state and the number of frames. -/
def cadenceRun (interval cap : Duration) : Clock → List (Instant × Bool) → Clock × Nat
  | c, [] => (c,0)
  | c, (sample,running) :: rest =>
    let (next,info) := c.advance sample (c.gridPace interval) cap
    let (last,frames) := cadenceRun interval cap (next.arm running) rest
    (last,info.isSome.toNat + frames)

/-- Publish one frame at each of these host times and collect the samples. -/
def cadenceBeats (interval cap : Duration) : Clock → List Instant → Clock × List FrameInfo
  | c, [] => (c,[])
  | c, t :: rest =>
    let (next,info) := (c.tick t).beat interval cap
    let (last,infos) := cadenceBeats interval cap next rest
    (last,info :: infos)

/-- PRIMARY SPEC
A-5. No burst. Over any host readings, with jumps, repetitions and animations that stop and
start again, each frame uses up a grid point of its own. So a stretch of time has at most one
frame for each whole interval in it, plus one. -/
def cadence_rate : Prop :=
  ∀ (c : Clock) (interval cap : Duration) (xs : List (Instant × Bool)),
    let start := c.lastFrame.getD c.now
    let (final,frames) := cadenceRun interval cap c xs
    start ≤ c.now →
      gridPoint interval start + frames * max 1 interval ≤ gridPoint interval final.now ∧
      frames ≤ (final.now - start) / max 1 interval + 1

/-- PRIMARY SPEC
R-NES-1, V-9. The rate asked for is reached exactly. If the wake-up for each deadline comes
late by any time shorter than one interval, every wake-up gives a frame and no grid point is
skipped: after `n` of them the deadline has moved by exactly `n` intervals. The delays do not
add up. -/
def cadence_exact : Prop :=
  ∀ (c : Clock) (interval cap : Duration) (last : Instant) (late : List Duration),
    c.lastFrame = some last → c.now < cadenceDue interval last →
    (∀ l ∈ late, l < max 1 interval) →
    let readings := late.mapIdx fun k l =>
      (cadenceDue interval last + k * max 1 interval + l,true)
    let (final,frames) := cadenceRun interval cap c readings
    frames = late.length ∧ ∃ t, final.lastFrame = some t ∧
      cadenceDue interval t = cadenceDue interval last + late.length * max 1 interval

/-- PRIMARY SPEC
A-5, V-9. A reading starts a frame exactly from the deadline on. An earlier one leaves the
deadline alone. After a frame the next deadline is the first grid point in the future, at most
one interval away. If the frame was late by less than an interval, that is one interval after
the old deadline, however late the frame was. -/
def cadence_late : Prop :=
  ∀ (c : Clock) (interval cap : Duration) (last sample : Instant), c.lastFrame = some last →
    let due := cadenceDue interval last
    let (next,info) := c.advance sample (c.gridPace interval) cap
    (info.isSome = true ↔ due ≤ next.now) ∧
    (info = none → next.lastFrame = some last) ∧
    (info.isSome → next.lastFrame = some next.now ∧
      next.now < cadenceDue interval next.now ∧
      cadenceDue interval next.now ≤ next.now + max 1 interval ∧
      cadenceDue interval next.now % max 1 interval = 0 ∧
      (next.now < due + max 1 interval →
        cadenceDue interval next.now = due + max 1 interval))

/-- PRIMARY SPEC
A-5. No catch-up. After a stall or a suspension of any length one frame is due. Any further
readings before the next grid point give none. -/
def cadence_gap : Prop :=
  ∀ (c : Clock) (interval cap : Duration) (sample : Instant) (more : List Instant),
    let (next,info) := c.advance sample (c.gridPace interval) cap
    info.isSome → (∀ t ∈ more, t < cadenceDue interval next.now) →
      (cadenceRun interval cap next (more.map (·,true))).2 = 0

/-- PRIMARY SPEC
V-9. Idle means no wake-up. A clock that nothing animates gives no frame at any reading.
Without a live track the plan of the host is unchanged. A host without frame observers,
messages, timers and gestures asks for neither a frame nor a wake-up. -/
def cadence_idle : Prop :=
  (∀ (c : Clock) (interval cap : Duration) (xs : List Instant), c.lastFrame = none →
    (cadenceRun interval cap c (xs.map (·,false))).2 = 0) ∧
  (∀ (c : Clock) (interval : Duration) tracks (host : Plan), running c tracks = false →
    planTracks c (c.gridPace interval) tracks host = host) ∧
  (∀ (μ : Type) (lim : Limits) (cfg : Host.Config μ lim) (subs : List (Sub μ))
    (s : Host.State μ lim), Host.animation subs = false → s.queue.items.isEmpty →
    s.commands.timers.deadline = none → Route.deadline s.route = none →
    Host.plan cfg subs s false false = ⟨false,none⟩)

/-- PRIMARY SPEC
V-9, A-5. The runtime follows the grid. A clock input moves a window's animation clock by
`Clock.advance` with the grid pace. While a track is live the planned wake-up is no later than
the deadline, or now if that has passed. The same holds for the shared clock of frame
observers. So a wake-up is never missed, and other work can only make it earlier. -/
def cadence_runtime : Prop :=
  (∀ (σ μ ρ : Type) (lim : Limits) (s : Runtime.State σ μ lim) (now : Instant)
    (accepted : List (μ × Option Animation)),
    (Runtime.animate s (.clock now : HostInput μ ρ) accepted).1.clock =
      (s.animation.clock.advance now (s.animation.clock.gridPace s.cfg.host.interval)
        s.cfg.host.frameCap).1) ∧
  (∀ (σ μ : Type) (lim : Limits) (s : Runtime.State σ μ lim) (retry : List (Host.Pending μ))
    (last : Instant), s.animation.clock.lastFrame = some last →
    running s.animation.clock (s.animation.allDeadlines s.transitions) = true →
    ∃ w, (Runtime.schedule s retry).wakeAt = some w ∧
      w ≤ max s.animation.clock.now (cadenceDue s.cfg.host.interval last)) ∧
  (∀ (μ : Type) (lim : Limits) (cfg : Host.Config μ lim) (subs : List (Sub μ))
    (s : Host.State μ lim) (dirty pending : Bool) (last : Instant),
    Host.animation subs = true → s.frameAnchor = some last →
    ∃ w, (Host.plan cfg subs s dirty pending).wakeAt = some w ∧
      w ≤ max s.clock.now (cadenceDue cfg.interval last))

/-- PRIMARY SPEC
A-4, R-NES-2. What a frame observer sees. Before the deadline nothing changes but the time.
From then on one frame starts, the next deadline counts from it, and the published time is
that of the latest grid point, with a step of at most the cap. Host time, which timers use,
is the real reading. -/
def cadence_frames : Prop :=
  ∀ (μ : Type) (lim : Limits) (cfg : Host.Config μ lim) (subs : List (Sub μ))
    (s : Host.State μ lim) (time last : Instant),
    Host.animation subs = true → s.frameAnchor = some last →
    let next := (Host.clock cfg subs s time).state
    let point := gridPoint cfg.interval next.clock.now
    next.clock.now = max s.clock.now time ∧
    if next.clock.now < cadenceDue cfg.interval last then
      next.frameAnchor = some last ∧ next.clock.animation = s.clock.animation
    else
      next.frameAnchor = some next.clock.now ∧ next.clock.lastFrame = some point ∧
      next.clock.animation =
        s.clock.animation + min cfg.frameCap (point - s.clock.lastFrame.getD point)

/-- PRIMARY SPEC
A-4. The published time never runs back, each step is at most the cap, and the steps add up to
the time. If the cap cuts nothing off, the published time follows the host clock with a lag of
less than one interval, over any number of frames and any delays. -/
def cadence_time : Prop :=
  ∀ (c : Clock) (interval cap : Duration) (first : Instant) (xs : List Instant),
    c.lastFrame = some first → first ≤ gridPoint interval c.now → xs ≠ [] →
    let (final,infos) := cadenceBeats interval cap c xs
    (infos.map FrameInfo.time).Pairwise (· ≤ ·) ∧
    (∀ f ∈ infos, f.delta ≤ cap ∧ c.animation ≤ f.time) ∧
    final.animation = c.animation + (infos.map FrameInfo.delta).sum ∧
    ((∀ f ∈ infos, f.delta < cap) →
      let lag := (final.now - first) - (final.animation - c.animation)
      first + (final.animation - c.animation) = gridPoint interval final.now ∧
      lag < max 1 interval)

/-- PRIMARY SPEC
A-4, R-NES-2. No systematic jitter for a fixed step. A frame that is late by less than an interval
is published exactly one interval after the frame before (or the cap, if that is less). The
fixed-step helper then sees either `k` or `k + 1` ticks in it, where `k` is the whole number of
ticks in an interval. A simulation no slower than the frames therefore never skips one. -/
def cadence_steps : Prop :=
  (∀ (c : Clock) (interval cap : Duration) (point : Instant), c.lastFrame = some point →
    point % max 1 interval = 0 → point + max 1 interval ≤ c.now →
    c.now < point + 2 * max 1 interval →
    (c.beat interval cap).2.delta = min cap (max 1 interval)) ∧
  (∀ (g : GameLoop.Clock) (rate : GameLoop.Rate) (interval : Duration) (last : Instant)
    (f : FrameInfo), g.last = some last → g.fraction < 1000000000 → f.time = last + interval →
    let k := interval * rate.hz / 1000000000
    let batch := g.advance rate f
    batch.clock.fraction < 1000000000 ∧
    k ≤ batch.steps + batch.dropped ∧ batch.steps + batch.dropped ≤ k + 1)

/-- PRIMARY SPEC
V-9, R-NES-1. The X11 loop waits for exactly the time to the earliest deadline, without
rounding, and without limit only if there is no deadline. Only a wait of more than 24 days is
cut short. In whole milliseconds the wait is never shorter than the exact one, so a host that
offers only those does not wake too early. -/
def cadence_wait : Prop :=
  ∀ (t : Instant) (wake : List (Option Instant)),
    match Driver.Loop.remaining t wake with
    | none => ∀ d, some d ∉ wake
    | some w => w ≤ Driver.Loop.longestWait ∧ (∀ d, some d ∈ wake → t + w ≤ max t d) ∧
      (w < Driver.Loop.longestWait → ∃ d, some d ∈ wake ∧ t + w = max t d) ∧
      ∀ p : Driver.Loop.Plan, p.waitNs = some w →
        ∃ ms, p.timeoutMs = some ms ∧ w ≤ ms * 1000000 ∧ ms * 1000000 < w + 1000000

end LeanGtk.Spec
