import LeanGtk.Anim.Timeline
import LeanGtk.App.Sub

/-! # Pure scheduling (Plan.md §3.3, §4.7 V-9, §4.8 A-4, A-5, §5.7)

Deadlines use validated host time. The animation clock advances only on a frame,
with a capped delta. Timers count as future input, not as a reason to draw.

**Cadence (R-NES-1).** `Clock.advance` and the plans take a *pace*: how long after the last
frame the next may start. With a constant pace every late wake-up moves all later frames. The
runtime passes `Clock.gridPace` instead, the distance to the next multiple of the interval, so
deadlines stay on a grid that no frame can move. The grid starts at time zero of the host
clock. It needs no state, and all windows share it.
-/

namespace LeanGtk.Scheduler

/-- Host nanoseconds, last frame sample, and elapsed animation time. -/
structure Clock where
  now : Instant := 0
  lastFrame : Option Instant := none
  animation : Instant := 0
  deriving Repr, DecidableEq

/-- Accept arbitrary samples, including late or repeated host notifications. -/
def Clock.tick (c : Clock) (sample : Instant) : Clock :=
  { c with now := max c.now sample }

/-- Publish a zero delta on the first frame. After suspension advance animation
time by at most one cap, while keeping timers on the real monotone timeline. -/
def Clock.frame (c : Clock) (cap : Duration) : Clock × FrameInfo :=
  let delta := min cap (c.now - c.lastFrame.getD c.now)
  let time := c.animation + delta
  ({ c with lastFrame := some c.now, animation := time }, ⟨time,delta⟩)

/-- Arm a presentation clock after publishing the first active track. Later
commits preserve the anchor. Disarming discards all idle wall time without
resetting the accumulated animation timestamp. -/
def Clock.arm (c : Clock) (running : Bool) : Clock :=
  { c with lastFrame := if running then c.lastFrame <|> some c.now else none }

/-- Tick the real host clock unconditionally. A separately armed presentation
clock samples only on a due frame, without advancing on early input, catching
up missed frames, or resetting the anchor on clock regressions. -/
def Clock.advance (c : Clock) (sample : Instant) (interval cap : Duration) :
    Clock × Option FrameInfo :=
  let t := c.tick sample
  match c.lastFrame with
  | none => (t,none)
  | some anchor =>
    if t.now < anchor + max 1 interval then (t,none)
    else
      let (next,info) := t.frame cap
      (next,some info)

/-- The latest multiple of the interval that is not after `t`. -/
def gridPoint (interval : Duration) (t : Instant) : Instant := t - t % max 1 interval

/-- Time from the last frame, or from now without one, to the next grid point. It is at least
one nanosecond and at most the interval. After a gap of any length it leads to the next
grid point only, so nothing is caught up. -/
def Clock.gridPace (c : Clock) (interval : Duration) : Duration :=
  max 1 interval - c.lastFrame.getD c.now % max 1 interval

/-- Publish the grid point of a due frame instead of the moment at which the host woke up.
A frame that is late by less than an interval then has a delta of exactly one interval, and a
simulation with a fixed step sees no jitter. Host time itself is not changed. -/
def Clock.beat (c : Clock) (interval cap : Duration) : Clock × FrameInfo :=
  let (next,info) := {c with now := gridPoint interval c.now}.frame cap
  ({next with now := c.now},info)

/-- Publish a grid point after frames that published host time. As `beat`, but the published
time does not step back behind the last frame. -/
def Clock.meter (c : Clock) (interval cap : Duration) : Clock × FrameInfo :=
  let (next,info) := {c with now := max (gridPoint interval c.now) (c.lastFrame.getD 0)}.frame cap
  ({next with now := c.now},info)

/-- Who decides when an armed clock starts a frame. The timer is `grid`. A host that is paced by
its display decides for each clock reading, and the clocks of all windows follow. -/
inductive Drive where
  /-- The clock itself, at the grid points of the interval. -/
  | grid
  /-- As `grid`, after frames that may have published host time. -/
  | resume
  /-- No frame at this reading. -/
  | hold
  /-- A frame now, for every clock that is armed and not already at this time. -/
  | now
  deriving Repr, DecidableEq

/-- Time from the last frame of a clock to its next one, or none if this reading starts none. -/
def Drive.pace (d : Drive) (c : Clock) (interval : Duration) : Option Duration :=
  match d with
  | .grid | .resume => some (c.gridPace interval)
  | .hold => none
  | .now => some 1

/-- Start a due frame. One that the display asked for publishes the host's own time: on a fast
display several frames may lie between two grid points. -/
def Drive.publish (d : Drive) (c : Clock) (interval cap : Duration) : Clock × FrameInfo :=
  match d with
  | .grid => c.beat interval cap
  | .resume => c.meter interval cap
  | .hold | .now => c.frame cap

/-- Replay host readings paired with whether tracks remain after each
presentation. An idle suffix freezes animation time but leaves timers live. -/
def Clock.replay (c : Clock) (interval cap : Duration) (xs : List (Instant × Bool)) : Clock :=
  xs.foldl (fun clock x => (clock.advance x.1 interval cap).1.arm x.2) c

/-- A one-shot command, or a recurring subscription identified by a runtime slot. -/
structure Timer (μ : Type) where
  due : Instant
  message : μ
  recurring : Option (Nat × Duration) := none

/-- Timers in registration order. Capacity is shared as a policy with other queues. -/
structure Timers (lim : Limits) (μ : Type) where
  entries : List (Timer μ) := []
  bounded : entries.length ≤ lim.eventQueue := by simp

variable {lim : Limits} {μ : Type}

namespace Timers

/-- Store one timer or return the unaccepted timer for retry. -/
def offer (q : Timers lim μ) (t : Timer μ) : Timers lim μ × Option (Timer μ) :=
  if h : q.entries.length < lim.eventQueue then
    (⟨q.entries ++ [t], by simpa using Nat.succ_le_of_lt h⟩, none)
  else (q, some t)

/-- Schedule a one-shot command. Zero delay is eligible immediately. -/
def after (q : Timers lim μ) (now : Instant) (delay : Duration) (message : μ) :=
  q.offer { due := now + delay, message }

/-- Cancel one subscription slot without disturbing other timers. -/
def cancel (q : Timers lim μ) (slot : Nat) : Timers lim μ :=
  ⟨q.entries.filter (fun t => t.recurring.map Prod.fst != some slot),
    Nat.le_trans (List.length_filter_le _ _) q.bounded⟩

/-- Start or replace a subscription. The caller retains unchanged slots between
renders. The shortest repeat interval is one nanosecond. -/
def every (q : Timers lim μ) (now : Instant) (slot : Nat) (period : Duration) (message : μ) :=
  (q.cancel slot).offer
    { due := now + max 1 period, message, recurring := some (slot, max 1 period) }

/-- Absolute next deadline, including past deadlines waiting for delivery. -/
def deadline (q : Timers lim μ) : Option Instant :=
  (q.entries.map Timer.due).min?

/-- Earliest deadline with registration order breaking ties. Fire one at a time,
only while there is room for a message. A late periodic wake emits one sample
and re-arms from now, avoiding unbounded catch-up after a long sleep. -/
def fire (q : Timers lim μ) (now : Instant) : Option (μ × Timers lim μ) := do
  let due ← q.deadline
  if due > now then return ← none
  let p := fun t : Timer μ => t.due == due
  match h : q.entries.find? p with
  | none => none
  | some t =>
    let other := q.entries.eraseP p
    have len : other.length = q.entries.length - 1 :=
      List.length_eraseP_of_mem (List.mem_of_find?_eq_some h) (List.find?_some h)
    have pos := List.length_pos_of_mem (List.mem_of_find?_eq_some h)
    have bound := q.bounded
    match t.recurring with
    | none => some (t.message, ⟨other, by omega⟩)
    | some (_,period) =>
      let again := { t with due := now + max 1 period }
      some (t.message, ⟨other ++ [again], by simp; omega⟩)

end Timers

/-- Pending input already ready for dispatch belongs in pending. A live frame
subscription counts as continuous animation. -/
structure Demand where
  dirty : Bool := false
  animating : Bool := false
  pending : Bool := false
  deriving Repr, DecidableEq

/-- Whether work requires a frame and the absolute time to wake the host. -/
structure Plan where
  frame : Bool
  wakeAt : Option Instant
  deriving Repr, DecidableEq

/-- Decide after a step. Dirty state or messages require immediate service.
Otherwise pace continuous frames and take the earlier of timer and frame. -/
def plan (clock : Clock) (interval : Duration) (d : Demand) (q : Timers lim μ) : Plan :=
  let now := clock.now
  let immediate := d.dirty || d.pending
  -- Input arriving between frames must not postpone the scheduled frame.
  let next := max now (clock.lastFrame.getD now + max 1 interval)
  let wake := if immediate then some now else
    match q.deadline with
    | some t => some (if d.animating then min next (max now t) else max now t)
    | none => if d.animating then some next else none
  ⟨immediate || d.animating, wake⟩

/-- Erase the value type of a finite track for heterogeneous scheduling.
An instantaneous track has no frame demand, even before its start. -/
def track {α : Type} (s : Anim.Timeline α) : Option Instant :=
  if s.duration = 0 then none else some s.deadline

/-- Decide demand on the capped clock, independently of wall time. -/
def running (c : Clock) (tracks : List (Option Instant)) : Bool :=
  tracks.any fun t => t.any fun deadline => c.animation < deadline

/-- Arm on publication and disarm on the last completion, removal or snap. -/
def Clock.armTracks (c : Clock) (tracks : List (Option Instant)) : Clock :=
  c.arm (running c tracks)

/-- Merge finite animation demand into the existing host plan after all
other wake sources, including gestures. Only a sooner wake can replace one.
Use the same pace as in `Clock.advance`. -/
def planTracks (c : Clock) (interval : Duration) (tracks : List (Option Instant))
    (host : Plan) : Plan :=
  if running c tracks then
    let due := max c.now (c.lastFrame.getD c.now + max 1 interval)
    ⟨true,some (min due (host.wakeAt.getD due))⟩
  else host

end LeanGtk.Scheduler
