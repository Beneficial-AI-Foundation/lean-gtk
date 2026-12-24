import LeanGtk.Anim.Curve
import LeanGtk.Core.Error

/-!
# Integer springs (Plan.md §3.5, §3.7, §4.8 A-2 and A-3, §5.6)

The clock selects a whole number of 4 ms steps from the start. Sampling
therefore depends only on the timestamp, including after skipped frames.
A start compiles the rational parameters to integer coefficients once.
Only the deadline decides when to snap. Zero duration takes precedence over
the initial value at the exact start, including on a retarget (X-7).
-/

namespace LeanGtk.Anim

namespace Spring

/-- Natural period in seconds and dimensionless damping ratio. Decimal
literals are exact. Zero response requests immediate completion. -/
structure Config where
  /-- Period of the spring in seconds: smaller is faster. Zero finishes at once, and a negative
  value does so with an error. -/
  response : Rat := 0.35
  /-- How fast the swinging dies out. Below 1 the spring swings past the target; 1 is critical
  damping. A negative value finishes at once with an error. -/
  damping : Rat := 0.8
  deriving DecidableEq, Repr

/-- The integrator advances by 4 ms, independent of presentation rate. -/
def stepNs : Nat := 4000000

/-- Integer position and velocity per step, with sixteen extra fractional bits
below the caller's chosen unit. Retargeting preserves even these guard bits. -/
structure State where
  positionTicks : Int
  velocityTicks : Int
  deriving DecidableEq, Repr

/-- Lift signed component units or signed progress units to integrator precision. -/
def State.ofUnits (position : Int) (velocity : Int := 0) : State :=
  ⟨position * 65536, velocity * 65536⟩

/-- Presented position rounded to the nearest caller unit, ties upwards. -/
def State.position (s : State) : Int := (s.positionTicks + 32768) / 65536

/-- Velocity per 4 ms step rounded using the same convention as position. -/
def State.velocity (s : State) : Int := (s.velocityTicks + 32768) / 65536

/-- The initial and snapped positions render exactly. -/
@[simp] theorem State.position_ofUnits (p v : Int) : (ofUnits p v).position = p := by
  unfold position ofUnits
  dsimp
  omega

/-- Lifting a velocity to integrator precision preserves its value. -/
@[simp] theorem State.velocity_ofUnits (p v : Int) : (ofUnits p v).velocity = v := by
  unfold velocity ofUnits
  dsimp
  omega

/-- Implicit Euler weights for incoming momentum and displacement to target. -/
structure Weights where
  momentum : Int
  pull : Int
  divisor : Nat
  positive : 0 < divisor
  deriving DecidableEq, Repr

/-- For w = 2π step / response, the implicit update is
`v' = (v + w² (target - x)) / (1 + 2 damping w + w²)`, then `x' = x + v'`.
Use 355/113 for π. Clear denominators once, including the exact damping ratio.
Invalid or instant configurations take no steps. -/
def Config.weights (c : Config) : Weights :=
  let w : Rat := 710 / 113 * stepNs / 1000000000 / c.response
  let k := w * w
  let d := 1 + 2 * c.damping * w + k
  let divisor := k.den * d.num.toNat
  ⟨↑(k.den * d.den), k.num * d.den, max 1 divisor, by omega⟩

/-- One implicit update. Only the velocity division rounds. -/
def Weights.step (w : Weights) (target : Int) (s : State) : State :=
  let change := w.momentum * s.velocityTicks + w.pull * (target * 65536 - s.positionTicks)
  let v := (change + ↑(w.divisor / 2)) / (w.divisor : Int)
  ⟨s.positionTicks + v, v⟩

/-- A resting target is a fixed point of the actual integer update. -/
@[simp] theorem Weights.step_rest (w : Weights) (target : Int) :
    w.step target (.ofUnits target) = .ofUnits target := by
  have h := w.positive
  have hz : (((w.divisor : Int) / 2) / (w.divisor : Int)) = 0 :=
    Int.ediv_eq_zero_of_lt (by omega) (by omega)
  simp [step, State.ofUnits, hz]

/-- Advance by exactly the requested number of whole steps. -/
def Weights.integrate (w : Weights) (target : Int) : Nat → State → State
  | 0, s => s
  | n+1, s => w.integrate target n (w.step target s)

/-- Splitting a run at a step boundary preserves the complete state. -/
theorem Weights.integrate_add (w : Weights) (target : Int) (n m : Nat) (s : State) :
    w.integrate target (n+m) s = w.integrate target m (w.integrate target n s) := by
  induction n generalizing s with
  | zero => simp [integrate]
  | succ n ih => rw [Nat.succ_add, integrate, integrate, ih]

/-- Deadline policy, in nanoseconds. Use two periods scaled by the slower
of damping and reciprocal damping, rounded upwards. An undamped oscillator
has no natural decay, so use the allowed lifetime. This is a scheduling
policy, independent of any convergence threshold or frame cadence. -/
def Config.requested (c : Config) (lim : Limits) : Nat :=
  if c.response ≤ 0 ∨ c.damping < 0 then 0
  else if c.damping = 0 then min lim.springSettle lim.animDuration
  else
    let ns : Rat := 2000000000 * c.response * max c.damping (1 / c.damping)
    max 1 ns.ceil.toNat

/-- Duration after both resource caps. -/
def Config.duration (c : Config) (lim : Limits) : Nat :=
  min (c.requested lim) (min lim.springSettle lim.animDuration)

/-- Positive response and usable limits give a nonzero duration, including
when the requested period is below one nanosecond. -/
theorem Config.duration_pos (c : Config) (lim : Limits) (hr : 0 < c.response)
    (hd : 0 ≤ c.damping) (hs : 0 < lim.springSettle) (ha : 0 < lim.animDuration) :
    0 < c.duration lim := by
  unfold duration requested
  rw [ite_eq_right (by grind)]
  by_cases h : c.damping = 0 <;> simp [h] <;> omega

/-- Record invalid parameters or the binding cap, even though sampling is total. -/
def Config.diagnostic (c : Config) (lim : Limits) : Option Error :=
  if c.response < 0 ∨ c.damping < 0 then
    some (.invalidArgument "negative spring response or damping")
  else
    let cap := if lim.springSettle ≤ lim.animDuration then
      LimitKind.springSettle else LimitKind.animDuration
    match lim.check cap (c.requested lim) with
    | .ok _ => none
    | .error e => some e

end Spring

/-- A compiled spring. Use `Spring.start` to establish the two deadline bounds. -/
structure Spring where
  startTime : Nat
  duration : Nat
  initial : Spring.State
  target : Int
  weights : Spring.Weights
  diagnostic : Option Error
  deriving DecidableEq, Repr

namespace Spring

/-- Choose a deadline once and store any parameter or limit diagnostic. -/
def start (lim : Limits) (config : Config) (now : Nat) (initial : State) (target : Int) : Spring :=
  ⟨now, config.duration lim, initial, target, config.weights, config.diagnostic lim⟩

/-- Animate the signed unit interval, allowing overshoot during the run. -/
def progress (lim : Limits) (config : Config) (now : Nat) : Spring :=
  start lim config now (.ofUnits Progress.zero.units) Progress.one.units

/-- First timestamp that must present the target at rest. -/
def deadline (s : Spring) : Nat := s.startTime + s.duration

/-- Sample at an absolute timestamp. The deadline branch bypasses integration,
even when the final interval is shorter than a whole step. -/
def sample (s : Spring) (time : Nat) : State :=
  if time ≥ s.deadline then .ofUnits s.target
  else s.weights.integrate s.target ((time - s.startTime) / stepNs) s.initial

/-- Restart at the precise current position and velocity, including at rest. -/
def retarget (s : Spring) (lim : Limits) (config : Config) (time : Nat) (target : Int) : Spring :=
  start lim config time (s.sample time) target

/-- The duration respects both limits. -/
theorem duration_bounds (lim : Limits) (c : Config) :
    c.duration lim ≤ lim.springSettle ∧ c.duration lim ≤ lim.animDuration := by
  unfold Config.duration
  omega

/-- At or after the deadline the target is exact and velocity is zero. -/
theorem sample_end (s : Spring) (time : Nat) (h : s.deadline ≤ time) :
    s.sample time = .ofUnits s.target := ite_eq_left h

/-- Earlier samples, including the first sample of a noninstant spring, are unchanged. -/
theorem sample_initial (s : Spring) (time : Nat) (h : time ≤ s.startTime)
    (before : time < s.deadline) : s.sample time = s.initial := by
  rw [sample, ite_eq_right (Nat.not_le.mpr before), Nat.sub_eq_zero_of_le h]
  rfl

/-- The boundary rule applies equally to a fresh start and to a retarget. -/
theorem sample_start (s : Spring) :
    s.sample s.startTime = if s.duration = 0 then .ofUnits s.target else s.initial := by
  split
  · exact sample_end s _ (by unfold deadline; omega)
  · exact sample_initial s _ (Nat.le_refl _) (by unfold deadline; omega)

/-- No sample taken before snapping can run more than the capped step count. -/
theorem steps_bound (lim : Limits) (c : Config) (now time : Nat)
    (h : time < now + c.duration lim) :
    (time - now) / stepNs ≤ lim.springSettle / stepNs ∧
    (time - now) / stepNs ≤ lim.animDuration / stepNs := by
  have := duration_bounds lim c
  exact ⟨Nat.div_le_div_right (by omega), Nat.div_le_div_right (by omega)⟩

/-- The first presented retarget sample is exactly continuous in both
components, unless an instant transition requires the new target at rest. -/
theorem sample_retarget (s : Spring) (lim : Limits) (c : Config) (time : Nat) (target : Int) :
    (s.retarget lim c time target).sample time =
      if c.duration lim = 0 then .ofUnits target else s.sample time :=
  sample_start (s.retarget lim c time target)

end Spring
end LeanGtk.Anim
