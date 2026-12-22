import LeanGtk.Anim.ReduceMotion

/-!
# Finite one-axis scroll physics (Plan.md §4.5 L-10, §4.8 A-2, §5.6)

Times are animation clock nanoseconds. Velocity is a signed logical length per second.
An impulse decelerates uniformly. Direct wheel travel happens immediately,
then inertia adds a finite tail. Compute displacement from the initial sample
so intermediate frame rates cannot affect the result. Clamp overshoot at the
presentation boundary, including undershoot from a spring.
-/

namespace LeanGtk.Anim.ScrollPhysics

/-- One axis in logical units, supplied from the presented layout. -/
structure Bounds where
  content : Len
  viewport : Len
  deriving DecidableEq, Repr

/-- Same closed interval as the layout scroll axis. -/
def Bounds.clamp (b : Bounds) (position : Len) : Len :=
  min (max 0 (b.content - b.viewport)) (max 0 position)

/-- An uninterrupted momentum segment. Duration is the time until rest. -/
structure Flight where
  origin : Len
  velocity : Len
  start : Nat
  duration : Nat
  deriving DecidableEq, Repr

private def second : Nat := 1000000000

/-- Time at which the initial velocity has fully decayed. -/
def Flight.deadline (f : Flight) : Nat := f.start + f.duration

private def Flight.elapsed (f : Flight) (now : Nat) : Nat := min (now - f.start) f.duration

-- Apply the sign after truncation for symmetric motion in both directions.
private def directed (v : Len) (magnitude : Nat) : Len :=
  if v < 0 then ⟨-(magnitude : Int)⟩ else ⟨magnitude⟩

/-- Unconstrained displacement integrates v(t) = v₀ (1 - t / duration).
The duration-zero case stays exactly at the origin. -/
def Flight.position (f : Flight) (now : Nat) : Len :=
  let e := f.elapsed now
  let distance := f.velocity.units.natAbs * e * (2 * f.duration - e) /
    (2 * second * f.duration)
  f.origin + directed f.velocity distance

/-- Residual velocity, quantized only for the next input impulse. -/
def Flight.speed (f : Flight) (now : Nat) : Len :=
  directed f.velocity (f.velocity.units.natAbs * (f.duration - f.elapsed now) / f.duration)

/-- No further change at or after the exact deadline. -/
theorem Flight.finished (f : Flight) (time : Nat) (h : f.deadline ≤ time) :
    f.position time = f.position f.deadline ∧ f.speed time = 0 := by
  have e : f.elapsed time = f.duration := by unfold elapsed deadline at *; omega
  have d : f.elapsed f.deadline = f.duration := by unfold elapsed deadline; omega
  simp only [position,speed,e,d,Nat.sub_self,Nat.mul_zero,Nat.zero_div]
  exact ⟨trivial,by unfold directed; split <;> rfl⟩

/-- Direct positioning, kinetic motion and programmed scroll-to are exclusive. -/
inductive Motion where
  | rest (offset : Len)
  | momentum (flight : Flight)
  | seek (track : Timeline Len)
  deriving DecidableEq, Repr

/-- Physics for one live viewport. A new operation replaces the old segment.
The diagnostic belongs to the most recently scheduled operation. -/
structure State where
  bounds : Bounds
  motion : Motion
  diagnostic : Option Error := none
  deriving Repr

namespace State

/-- Begin from an installed layout or a direct thumb position. -/
def start (content viewport offset : Len) : State :=
  let b : Bounds := ⟨content,viewport⟩
  ⟨b,.rest (b.clamp offset),none⟩

/-- Unconstrained coordinate before the common overscroll policy. -/
def requested (s : State) (now : Nat) : Len :=
  match s.motion with
  | .rest pos => pos
  | .momentum f => f.position now
  | .seek t => t.sample now

/-- The only offset to install for layout, painting and input. -/
def sample (s : State) (now : Nat) : Len := s.bounds.clamp (s.requested now)

/-- Signed rejected travel, never added to the painted offset. -/
def overscroll (s : State) (now : Nat) : Len := s.requested now - s.sample now

/-- Absolute deadline, even if the viewport reaches a hard edge sooner. -/
def deadline (s : State) : Option Nat :=
  match s.motion with
  | .rest _ => none
  | .momentum f => some f.deadline
  | .seek t => some t.deadline

/-- Ignore a saturated fling once even its endpoint is already visible.
Spring tracks can reverse and therefore live through their last excursion. -/
def active (s : State) (now : Nat) : Bool :=
  match s.motion with
  | .rest _ => false
  | .momentum f => now < f.deadline && s.sample now != s.sample f.deadline
  | .seek t => t.active now

/-- One optional entry for Scheduler.planTracks and Clock.armTracks.
Sample once at the final wake before discarding the completed segment. -/
def wake (s : State) (now : Nat) : Option Nat := if s.active now then s.deadline else none

/-- Cancel at the presented value, discarding any rejected edge travel. -/
def stop (s : State) (now : Nat) : State := {s with motion := .rest (s.sample now)}

/-- Enable reduce motion while moving. A programmed target completes
immediately. A kinetic tail stops at the user's present position. -/
def settle (s : State) (now : Nat) : State :=
  match s.motion with
  | .seek t => {s with motion := .rest (s.bounds.clamp t.target)}
  | _ => s.stop now

/-- Update the axis before sampling a resized viewport. Continue a live
segment if the current request still fits both ranges. A rejected position
is fixed at its new boundary, so increasing the range cannot replay it. -/
def resize (s : State) (now : Nat) (content viewport : Len) : State :=
  let b : Bounds := ⟨content,viewport⟩
  if b == s.bounds then s else
    let offset := b.clamp (s.sample now)
    if s.active now && offset == s.requested now then {s with bounds := b}
    else {s with bounds := b, motion := .rest offset}

/-- Start a finite inertial tail from the current visible position. Nominal
deceleration is 2400 logical pixels per second squared. The global duration
cap shortens the stopping time and increases deceleration if necessary. -/
def fling (s : State) (lim : Limits) (reduce : Bool) (now : Nat) (velocity : Len) : State :=
  let ns := velocity.units.natAbs * second / (2400 * Len.unitsPerPx)
  let duration := min ns lim.animDuration
  let origin := s.sample now
  if reduce || ns == 0 then ⟨s.bounds,.rest origin,none⟩ else
    let diagnostic := match lim.check .animDuration ns with
      | .ok _ => none
      | .error err => some err
    ⟨s.bounds,.momentum ⟨origin,velocity,now,duration⟩,diagnostic⟩

/-- Apply the device delta once. Each delta also contributes eight times
its distance per second to the tail. A reversal discards old momentum. -/
def wheel (s : State) (lim : Limits) (reduce : Bool) (now : Nat) (delta : Len) : State :=
  if delta == 0 then (if reduce then s.settle now else s) else
    let carry := match s.motion with
      | .momentum f => if s.active now && (decide (f.velocity < 0) == decide (delta < 0))
          then f.speed now else 0
      | _ => 0
    let moved := {s with motion := .rest (s.bounds.clamp (s.sample now + delta))}
    moved.fling lim reduce now (carry + (8 : Int) * delta)

/-- Retarget an unclipped track from its full sampled frame, retaining
spring velocity. After clipping, start from the actual edge at rest. -/
def scrollTo (s : State) (lim : Limits) (reduce : Bool) (now : Nat)
    (a : Animation) (goal : Len) : State :=
  let pos := s.sample now
  let dst := s.bounds.clamp goal
  let initial := match s.motion with
    | .seek t => if t.sample now == pos then t.frame now else Frame.rest pos
    | _ => Frame.rest pos
  let track := Timeline.schedule lim (ReduceMotion.resolve reduce a) now initial dst
  ⟨s.bounds,.seek track,track.diagnostic⟩

private theorem clamp_twice (b : Bounds) (p : Len) : b.clamp (b.clamp p) = b.clamp p := by
  unfold Bounds.clamp
  coord_omega Len

/-- Resizing at any instant preserves the displayed position exactly up
to the new limit, including during momentum or a spring overshoot. -/
theorem resize_sample (s : State) (now : Nat) (content viewport : Len) :
    (s.resize now content viewport).sample now =
      (Bounds.mk content viewport).clamp (s.sample now) := by
  unfold resize
  dsimp only
  split
  · next eq => rw [beq_iff_eq.mp eq]; exact (clamp_twice ..).symm
  · split
    · next h =>
        have eq := beq_iff_eq.mp ((Bool.and_eq_true ..).mp h).2
        change (Bounds.mk content viewport).clamp (s.requested now) = _
        rw [← eq,clamp_twice]
    · exact clamp_twice ..

/-- A new inertial segment adds no instantaneous displacement. -/
theorem fling_start (s : State) (lim : Limits) (reduce : Bool) (now : Nat) (v : Len) :
    (s.fling lim reduce now v).sample now = s.sample now := by
  unfold fling
  dsimp only
  split
  · exact clamp_twice ..
  · simp only [sample,requested,Flight.position,Flight.elapsed,Nat.sub_self,Nat.zero_min,
      Nat.mul_zero,Nat.zero_mul,Nat.zero_div]
    have e : directed v 0 = 0 := by unfold directed; split <;> rfl
    rw [e]
    have add (x : Len) : x + 0 = x := by have : Coord.key (0 : Len) = 0 := rfl; coord_omega Len
    simp only [add,clamp_twice]

/-- Each wheel impulse contributes the ordinary delta once at the input
timestamp. All inertial displacement belongs to later samples. -/
theorem wheel_start (s : State) (lim : Limits) (reduce : Bool) (now : Nat) (delta : Len)
    (nonzero : delta ≠ 0) :
    (s.wheel lim reduce now delta).sample now = s.bounds.clamp (s.sample now + delta) := by
  simp only [wheel,beq_iff_eq,nonzero,ite_false,fling_start]
  exact clamp_twice ..

/-- Once the deadline has passed, the visible coordinate never changes
again and the operation contributes no further scheduler demand. -/
theorem finished (s : State) (endTime now : Nat) (hd : s.deadline = some endTime)
    (later : endTime ≤ now) :
    s.sample now = s.sample endTime ∧ s.wake now = none := by
  cases s with
  | mk b m diag =>
    cases m with
    | rest => contradiction
    | momentum f =>
      cases hd
      simp [sample,requested,(f.finished now later).1,wake,active,Nat.not_lt.mpr later]
    | seek t =>
      cases hd
      simp [sample,requested,Timeline.sample,t.frame_end now later,
        t.frame_end _ (Nat.le_refl _),wake,active,Timeline.active,Nat.not_lt.mpr later]

/-- Every programmed motion ends at the legal target using its actual
duration, including a zero-duration accessibility override. -/
theorem scrollTo_end (s : State) (lim : Limits) (reduce : Bool) (now : Nat)
    (a : Animation) (goal : Len) :
    let next := s.scrollTo lim reduce now a goal
    let endTime := now + (ReduceMotion.resolve reduce a).duration lim
    next.deadline = some endTime ∧ next.sample endTime = s.bounds.clamp goal := by
  refine ⟨rfl,?_⟩
  simp only [scrollTo,sample,requested,Timeline.sample]
  rw [Timeline.frame_end _ (now + (ReduceMotion.resolve reduce a).duration lim) (by exact Nat.le_refl _)]
  exact clamp_twice ..

end State
end LeanGtk.Anim.ScrollPhysics
