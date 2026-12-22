import LeanGtk.Audio.Format

/-!
# Exact sound time (Plan.md §3.5, §4.15 M-1)

A duration is a `Nat` of nanoseconds and a stream position is a `Nat` of frames (Plan.md
§3.5). At `rate` frames per second, `d` nanoseconds are `d · rate / 10⁹` frames, which is
rarely a whole number. Rounding it at every step would drift, so every conversion here is a
floor division that hands back its remainder, and the next step starts from that remainder.

The remainder has one unit in both directions: a *tick*, one billionth of a frame, which is
`1 / rate` of a nanosecond. `d` nanoseconds are `d · rate` ticks and `n` frames are `n · 10⁹`
ticks; frames are ticks divided by `10⁹`, nanoseconds are ticks divided by `rate`.

* `framesDue rate rem d` and `framesRem rate rem d`: the whole frames due after `d`
  nanoseconds when `rem` ticks are carried in, and the ticks to carry out.
  `framesOfDuration rate d` is the case with nothing carried in.
* `FrameClock`: a position in whole frames with its carried ticks. `FrameClock.advance` steps
  it by a duration and `FrameClock.run` by a list of durations. However an interval is split,
  the clock ends in the same state (`FrameClock.advance_add`, `FrameClock.run_eq_advance`),
  and a clock started at zero stands at exactly `⌊t · rate / 10⁹⌋` frames after a total of
  `t` nanoseconds (`FrameClock.run_zero`): no drift.
* `durationDue rate rem n` and `durationRem rate rem n`: the other direction, the whole
  nanoseconds that `n` frames last and the ticks to carry (below `rate`).
  `durationOfFrames rate n` is the case with nothing carried in.
* The two directions undo each other when the remainder is carried across
  (`framesDue_durationDue`, `durationDue_framesDue`); without it a round trip through whole
  nanoseconds loses less than one frame (`le_framesOfDuration_durationOfFrames_succ`).
* `durationUntil rate rem n`: the least duration after which `n` frames are due
  (`le_framesDue_iff`).

Every function is total: a rate of zero gives zero frames and zero nanoseconds. The split
laws hold for every rate; the laws that need a positive rate say so.
-/

namespace LeanGtk.Audio

/-- Nanoseconds in one second, which is also the ticks (billionths of a frame) in one
frame. -/
def nsPerSecond : Nat := 1000000000

/-- A second has a positive number of nanoseconds. -/
theorem nsPerSecond_pos : 0 < nsPerSecond := by decide

/-! ## The arithmetic of a carried remainder -/

/-- Dividing a sum in two steps, the second step starting from the remainder of the first,
gives the same quotient as dividing it at once. Holds for every divisor, zero included. -/
theorem carry_div_add (q r x y : Nat) :
    (r + (x + y)) / q = (r + x) / q + ((r + x) % q + y) / q := by
  by_cases hq : q = 0
  · subst hq; simp
  · have hq : 0 < q := Nat.pos_of_ne_zero hq
    have key : r + (x + y) = (r + x) % q + y + q * ((r + x) / q) := by
      have := Nat.mod_add_div (r + x) q
      omega
    rw [key, Nat.add_mul_div_left _ _ hq]
    omega

/-- Dividing a sum in two steps, the second step starting from the remainder of the first,
leaves the same remainder as dividing it at once. -/
theorem carry_mod_add (q r x y : Nat) :
    (r + (x + y)) % q = ((r + x) % q + y) % q := by
  rw [Nat.mod_add_mod, Nat.add_assoc]

/-! ## Durations to frames -/

/-- The whole frames due after `d` nanoseconds at `rate` frames per second, when `rem` ticks
(billionths of a frame) are carried in from earlier steps. -/
def framesDue (rate rem d : Nat) : Nat := (rem + d * rate) / nsPerSecond

/-- The ticks (billionths of a frame) left over after `framesDue rate rem d`: the remainder
to carry into the next step. Always below `nsPerSecond` (`framesRem_lt`). -/
def framesRem (rate rem d : Nat) : Nat := (rem + d * rate) % nsPerSecond

/-- The whole frames in `d` nanoseconds at `rate` frames per second:
`⌊d · rate / 10⁹⌋`. -/
def framesOfDuration (rate d : Nat) : Nat := d * rate / nsPerSecond

/-- `framesOfDuration` is `framesDue` with nothing carried in. -/
theorem framesOfDuration_eq_framesDue (rate d : Nat) :
    framesOfDuration rate d = framesDue rate 0 d := by
  simp [framesOfDuration, framesDue]

/-- The frames due and the ticks carried account for exactly the ticks that came in:
nothing is lost and nothing is invented. -/
theorem framesDue_mul_add_framesRem (rate rem d : Nat) :
    framesDue rate rem d * nsPerSecond + framesRem rate rem d = rem + d * rate := by
  unfold framesDue framesRem
  rw [Nat.mul_comm]
  exact Nat.div_add_mod _ _

/-- The carried remainder is less than one frame. -/
theorem framesRem_lt (rate rem d : Nat) : framesRem rate rem d < nsPerSecond :=
  Nat.mod_lt _ nsPerSecond_pos

/-- `framesDue` and `framesRem` are the only pair that accounts for every tick with a
remainder of less than one frame. -/
theorem framesDue_framesRem_unique {rate rem d f r : Nat}
    (h : f * nsPerSecond + r = rem + d * rate) (hr : r < nsPerSecond) :
    f = framesDue rate rem d ∧ r = framesRem rate rem d := by
  unfold framesDue framesRem
  rw [← h, Nat.add_comm, Nat.add_mul_div_right _ _ nsPerSecond_pos,
    Nat.add_mul_mod_self_right, Nat.div_eq_of_lt hr, Nat.mod_eq_of_lt hr]
  omega

/-- M-1, no drift: the frames due for `a + b` nanoseconds are the frames due for `a` plus
the frames due for `b` starting from the remainder that `a` left. -/
theorem framesDue_add (rate rem a b : Nat) :
    framesDue rate rem (a + b) =
      framesDue rate rem a + framesDue rate (framesRem rate rem a) b := by
  unfold framesDue framesRem
  rw [Nat.add_mul]
  exact carry_div_add _ _ _ _

/-- M-1, no drift: the remainder after `a + b` nanoseconds is the remainder after `a` and
then `b`. -/
theorem framesRem_add (rate rem a b : Nat) :
    framesRem rate rem (a + b) = framesRem rate (framesRem rate rem a) b := by
  unfold framesRem
  rw [Nat.add_mul]
  exact carry_mod_add _ _ _ _

/-- No time, no frames, when the remainder carried in is less than one frame. -/
theorem framesDue_zero (rate : Nat) {rem : Nat} (h : rem < nsPerSecond) :
    framesDue rate rem 0 = 0 := by
  unfold framesDue
  rw [Nat.zero_mul, Nat.add_zero]
  exact Nat.div_eq_of_lt h

/-- No time: a remainder of less than one frame is carried unchanged. -/
theorem framesRem_zero (rate : Nat) {rem : Nat} (h : rem < nsPerSecond) :
    framesRem rate rem 0 = rem := by
  unfold framesRem
  rw [Nat.zero_mul, Nat.add_zero]
  exact Nat.mod_eq_of_lt h

/-- A longer duration is never due fewer frames. -/
theorem framesDue_mono (rate rem : Nat) {a b : Nat} (h : a ≤ b) :
    framesDue rate rem a ≤ framesDue rate rem b := by
  unfold framesDue
  exact Nat.div_le_div_right (Nat.add_le_add_left (Nat.mul_le_mul_right rate h) rem)

/-- Carrying a remainder never takes a frame away from a step: a step is due at least the
whole frames of its own duration. -/
theorem framesOfDuration_le_framesDue (rate rem d : Nat) :
    framesOfDuration rate d ≤ framesDue rate rem d := by
  unfold framesOfDuration framesDue
  exact Nat.div_le_div_right (Nat.le_add_left _ _)

/-- Carrying a remainder of less than one frame adds at most one frame to a step: every
step is due the whole frames of its own duration, or one more. -/
theorem framesDue_le_framesOfDuration_succ (rate : Nat) {rem : Nat} (h : rem < nsPerSecond)
    (d : Nat) : framesDue rate rem d ≤ framesOfDuration rate d + 1 := by
  unfold framesOfDuration framesDue nsPerSecond at *
  generalize d * rate = x
  omega

/-- `k` whole seconds are exactly `k · rate` frames. -/
theorem framesOfDuration_seconds (rate k : Nat) :
    framesOfDuration rate (k * nsPerSecond) = k * rate := by
  unfold framesOfDuration
  rw [Nat.mul_right_comm]
  exact Nat.mul_div_cancel _ nsPerSecond_pos

/-! ## The frame clock -/

/-- The position of a stream's clock: `frames` whole frames and `rem` ticks (billionths of
a frame) carried towards the next one. `{}` is the clock at zero. -/
structure FrameClock where
  /-- Whole frames since the clock started. -/
  frames : Nat := 0
  /-- Ticks carried towards the next frame. Below `nsPerSecond` after any step. -/
  rem : Nat := 0
  deriving DecidableEq, Repr, Inhabited

namespace FrameClock

/-- The carried remainder is less than one frame. The clock at zero is well formed and every
step gives a well-formed clock. -/
def WellFormed (c : FrameClock) : Prop := c.rem < nsPerSecond

instance (c : FrameClock) : Decidable c.WellFormed := by
  unfold WellFormed; infer_instance

/-- The exact position in ticks (billionths of a frame). -/
def total (c : FrameClock) : Nat := c.frames * nsPerSecond + c.rem

/-- Steps the clock by `d` nanoseconds at `rate` frames per second: the position grows by
the frames due, and the remainder is carried. -/
def advance (c : FrameClock) (rate d : Nat) : FrameClock :=
  { frames := c.frames + framesDue rate c.rem d, rem := framesRem rate c.rem d }

/-- Steps the clock by each duration of `ds` in turn. -/
def run (c : FrameClock) (rate : Nat) (ds : List Nat) : FrameClock :=
  ds.foldl (fun c d => c.advance rate d) c

/-- The clock at zero is well formed. -/
theorem wellFormed_zero : ({} : FrameClock).WellFormed := by decide

/-- Every step gives a well-formed clock, whatever it started from. -/
theorem advance_wellFormed (c : FrameClock) (rate d : Nat) : (c.advance rate d).WellFormed :=
  framesRem_lt rate c.rem d

/-- A step moves the exact position by exactly `d · rate` ticks. -/
theorem advance_total (c : FrameClock) (rate d : Nat) :
    (c.advance rate d).total = c.total + d * rate := by
  have h := framesDue_mul_add_framesRem rate c.rem d
  simp only [total, advance, Nat.add_mul]
  omega

/-- A well-formed clock is determined by its exact position: its frames are the ticks
divided by `10⁹` and its remainder is what is left. -/
theorem eq_of_wellFormed {c : FrameClock} (h : c.WellFormed) :
    c = { frames := c.total / nsPerSecond, rem := c.total % nsPerSecond } := by
  unfold WellFormed at h
  cases c with
  | mk f r =>
    simp only [total, FrameClock.mk.injEq] at *
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ nsPerSecond_pos, Nat.add_mul_mod_self_right,
      Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
    omega

/-- M-1, no drift: one step of `a + b` nanoseconds is a step of `a` and then a step of `b`.
Holds for every clock and every rate. -/
theorem advance_add (c : FrameClock) (rate a b : Nat) :
    c.advance rate (a + b) = (c.advance rate a).advance rate b := by
  simp only [advance, framesDue_add, framesRem_add, Nat.add_assoc]

/-- A step of no time leaves a well-formed clock unchanged. -/
theorem advance_zero {c : FrameClock} (h : c.WellFormed) (rate : Nat) : c.advance rate 0 = c := by
  unfold WellFormed at h
  cases c with
  | mk f r => simp only [advance, framesDue_zero rate h, framesRem_zero rate h, Nat.add_zero]

/-- Running no steps leaves the clock unchanged. -/
@[simp] theorem run_nil (c : FrameClock) (rate : Nat) : c.run rate [] = c := rfl

/-- Running a list of steps is its first step and then the rest. -/
@[simp] theorem run_cons (c : FrameClock) (rate d : Nat) (ds : List Nat) :
    c.run rate (d :: ds) = (c.advance rate d).run rate ds := rfl

/-- Running two lists of steps one after the other is running their concatenation. -/
theorem run_append (c : FrameClock) (rate : Nat) (ds es : List Nat) :
    c.run rate (ds ++ es) = (c.run rate ds).run rate es := by
  simp [run]

/-- M-1, no drift, for any number of steps: a step of `d` followed by the steps `ds` is one
step of their total. Holds for every clock and every rate. -/
theorem advance_run (c : FrameClock) (rate d : Nat) (ds : List Nat) :
    (c.advance rate d).run rate ds = c.advance rate (d + ds.sum) := by
  induction ds generalizing d with
  | nil => simp
  | cons e es ih =>
    rw [run_cons, ← advance_add, ih, List.sum_cons, Nat.add_assoc]

/-- M-1, no drift: running any list of steps from a well-formed clock is one step of their
total. -/
theorem run_eq_advance {c : FrameClock} (h : c.WellFormed) (rate : Nat) (ds : List Nat) :
    c.run rate ds = c.advance rate ds.sum := by
  cases ds with
  | nil => simp [advance_zero h]
  | cons d ds => rw [run_cons, advance_run, List.sum_cons]

/-- M-1: any two ways to split the same interval leave a well-formed clock in the same
state: the same frames and the same remainder. -/
theorem run_eq_of_sum_eq {c : FrameClock} (h : c.WellFormed) (rate : Nat) {ds es : List Nat}
    (hs : ds.sum = es.sum) : c.run rate ds = c.run rate es := by
  rw [run_eq_advance h, run_eq_advance h, hs]

/-- Running keeps a well-formed clock well formed. -/
theorem run_wellFormed {c : FrameClock} (h : c.WellFormed) (rate : Nat) (ds : List Nat) :
    (c.run rate ds).WellFormed := by
  rw [run_eq_advance h]
  exact advance_wellFormed _ _ _

/-- Running a list of steps moves the exact position by exactly the total time in ticks.
Holds for every clock. -/
theorem run_total (c : FrameClock) (rate : Nat) (ds : List Nat) :
    (c.run rate ds).total = c.total + ds.sum * rate := by
  cases ds with
  | nil => simp
  | cons d ds => rw [run_cons, advance_run, advance_total, List.sum_cons]

/-- One step from zero: the frames are `⌊d · rate / 10⁹⌋` and the remainder is what is
left. -/
theorem advance_zero_clock (rate d : Nat) :
    ({} : FrameClock).advance rate d =
      { frames := framesOfDuration rate d, rem := d * rate % nsPerSecond } := by
  simp [advance, framesDue, framesRem, framesOfDuration]

/-- M-1, no drift: a clock started at zero and run through any steps stands at exactly
`⌊t · rate / 10⁹⌋` frames, with remainder `t · rate mod 10⁹`, where `t` is the total time. -/
theorem run_zero (rate : Nat) (ds : List Nat) :
    ({} : FrameClock).run rate ds =
      { frames := framesOfDuration rate ds.sum, rem := ds.sum * rate % nsPerSecond } := by
  rw [run_eq_advance wellFormed_zero, advance_zero_clock]

end FrameClock

/-! ## Frames to durations -/

/-- The whole nanoseconds that `n` frames last at `rate` frames per second, when `rem` ticks
(each `1 / rate` of a nanosecond) are carried in from earlier steps. -/
def durationDue (rate rem n : Nat) : Nat := (rem + n * nsPerSecond) / rate

/-- The ticks (each `1 / rate` of a nanosecond) left over after `durationDue rate rem n`:
the remainder to carry into the next step. Below `rate` when the rate is positive
(`durationRem_lt`). -/
def durationRem (rate rem n : Nat) : Nat := (rem + n * nsPerSecond) % rate

/-- The whole nanoseconds that `n` frames last at `rate` frames per second:
`⌊n · 10⁹ / rate⌋`. -/
def durationOfFrames (rate n : Nat) : Nat := n * nsPerSecond / rate

/-- The least duration after which `n` frames are due when `rem` ticks are carried in
(`le_framesDue_iff`): `⌈(n · 10⁹ − rem) / rate⌉` nanoseconds, zero when the carried ticks
already cover `n` frames. -/
def durationUntil (rate rem n : Nat) : Nat := (n * nsPerSecond - rem + (rate - 1)) / rate

/-- `durationOfFrames` is `durationDue` with nothing carried in. -/
theorem durationOfFrames_eq_durationDue (rate n : Nat) :
    durationOfFrames rate n = durationDue rate 0 n := by
  simp [durationOfFrames, durationDue]

/-- The nanoseconds due and the ticks carried account for exactly the ticks that came in. -/
theorem durationDue_mul_add_durationRem (rate rem n : Nat) :
    durationDue rate rem n * rate + durationRem rate rem n = rem + n * nsPerSecond := by
  unfold durationDue durationRem
  rw [Nat.mul_comm]
  exact Nat.div_add_mod _ _

/-- At a positive rate the carried remainder is less than one nanosecond (`rate` ticks). -/
theorem durationRem_lt {rate : Nat} (h : 0 < rate) (rem n : Nat) : durationRem rate rem n < rate :=
  Nat.mod_lt _ h

/-- No drift in the other direction: the nanoseconds of `a + b` frames are those of `a` plus
those of `b` starting from the remainder that `a` left. -/
theorem durationDue_add (rate rem a b : Nat) :
    durationDue rate rem (a + b) =
      durationDue rate rem a + durationDue rate (durationRem rate rem a) b := by
  unfold durationDue durationRem
  rw [Nat.add_mul]
  exact carry_div_add _ _ _ _

/-- No drift in the other direction: the remainder after `a + b` frames is the remainder
after `a` and then `b`. -/
theorem durationRem_add (rate rem a b : Nat) :
    durationRem rate rem (a + b) = durationRem rate (durationRem rate rem a) b := by
  unfold durationRem
  rw [Nat.add_mul]
  exact carry_mod_add _ _ _ _

/-- More frames never last a shorter time. -/
theorem durationDue_mono (rate rem : Nat) {a b : Nat} (h : a ≤ b) :
    durationDue rate rem a ≤ durationDue rate rem b := by
  unfold durationDue
  exact Nat.div_le_div_right (Nat.add_le_add_left (Nat.mul_le_mul_right nsPerSecond h) rem)

/-- The frames of `k` whole seconds last exactly `k` seconds. -/
theorem durationOfFrames_seconds {rate : Nat} (h : 0 < rate) (k : Nat) :
    durationOfFrames rate (k * rate) = k * nsPerSecond := by
  unfold durationOfFrames
  rw [Nat.mul_right_comm]
  exact Nat.mul_div_cancel _ h

/-! ## The two directions together -/

/-- Frames to a duration and back, carrying the remainder across, is the identity: the
nanoseconds and ticks that `n` frames last are due exactly `n` frames. -/
theorem framesDue_durationDue (rate : Nat) {rem : Nat} (hrem : rem < nsPerSecond) (n : Nat) :
    framesDue rate (durationRem rate rem n) (durationDue rate rem n) = n := by
  have key := durationDue_mul_add_durationRem rate rem n
  unfold framesDue
  rw [Nat.add_comm, key, Nat.add_mul_div_right _ _ nsPerSecond_pos, Nat.div_eq_of_lt hrem]
  omega

/-- Frames to a duration and back, carrying the remainder across, gives back the ticks that
were carried in. -/
theorem framesRem_durationDue (rate : Nat) {rem : Nat} (hrem : rem < nsPerSecond) (n : Nat) :
    framesRem rate (durationRem rate rem n) (durationDue rate rem n) = rem := by
  have key := durationDue_mul_add_durationRem rate rem n
  unfold framesRem
  rw [Nat.add_comm, key, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem]

/-- A duration to frames and back, carrying the remainder across, is the identity: the
frames and ticks due for `d` nanoseconds last exactly `d` nanoseconds. -/
theorem durationDue_framesDue {rate rem : Nat} (hrem : rem < rate) (d : Nat) :
    durationDue rate (framesRem rate rem d) (framesDue rate rem d) = d := by
  have key := framesDue_mul_add_framesRem rate rem d
  unfold durationDue
  rw [Nat.add_comm, key, Nat.add_mul_div_right _ _ (by omega : 0 < rate), Nat.div_eq_of_lt hrem]
  omega

/-- A duration to frames and back, carrying the remainder across, gives back the ticks that
were carried in. -/
theorem durationRem_framesDue {rate rem : Nat} (hrem : rem < rate) (d : Nat) :
    durationRem rate (framesRem rate rem d) (framesDue rate rem d) = rem := by
  have key := framesDue_mul_add_framesRem rate rem d
  unfold durationRem
  rw [Nat.add_comm, key, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem]

/-- Frames to whole nanoseconds and back never gains a frame. -/
theorem framesOfDuration_durationOfFrames_le (rate n : Nat) :
    framesOfDuration rate (durationOfFrames rate n) ≤ n := by
  unfold framesOfDuration durationOfFrames
  have h1 : n * nsPerSecond / rate * rate ≤ n * nsPerSecond := Nat.div_mul_le_self _ _
  calc n * nsPerSecond / rate * rate / nsPerSecond
      ≤ n * nsPerSecond / nsPerSecond := Nat.div_le_div_right h1
    _ = n := Nat.mul_div_cancel _ nsPerSecond_pos

/-- Frames to whole nanoseconds and back loses less than one frame, at any positive rate of
at most `10⁹` frames per second. -/
theorem le_framesOfDuration_durationOfFrames_succ {rate : Nat} (h : 0 < rate)
    (hle : rate ≤ nsPerSecond) (n : Nat) :
    n ≤ framesOfDuration rate (durationOfFrames rate n) + 1 := by
  unfold framesOfDuration durationOfFrames
  have h1 := Nat.div_add_mod (n * nsPerSecond) rate
  have h2 : n * nsPerSecond % rate < rate := Nat.mod_lt _ h
  rw [Nat.mul_comm rate] at h1
  have h3 := Nat.lt_div_mul_add (a := n * nsPerSecond / rate * rate) nsPerSecond_pos
  have h4 : n * nsPerSecond <
      (n * nsPerSecond / rate * rate / nsPerSecond + 1 + 1) * nsPerSecond := by
    rw [Nat.add_mul _ 1, Nat.one_mul, Nat.add_mul _ 1, Nat.one_mul]
    omega
  have := Nat.lt_of_mul_lt_mul_right h4
  omega

/-- A duration to whole frames and back never gains time. -/
theorem durationOfFrames_framesOfDuration_le (rate d : Nat) :
    durationOfFrames rate (framesOfDuration rate d) ≤ d := by
  unfold framesOfDuration durationOfFrames
  by_cases h : rate = 0
  · subst h; simp
  · have h1 : d * rate / nsPerSecond * nsPerSecond ≤ d * rate := Nat.div_mul_le_self _ _
    calc d * rate / nsPerSecond * nsPerSecond / rate
        ≤ d * rate / rate := Nat.div_le_div_right h1
      _ = d := Nat.mul_div_cancel _ (Nat.pos_of_ne_zero h)

/-- `durationUntil rate rem n` is the least duration after which `n` frames are due: `n`
frames are due after `d` nanoseconds exactly when `d` is at least that long. -/
theorem le_framesDue_iff {rate : Nat} (h : 0 < rate) (rem n d : Nat) :
    n ≤ framesDue rate rem d ↔ durationUntil rate rem n ≤ d := by
  unfold framesDue durationUntil
  rw [Nat.le_div_iff_mul_le nsPerSecond_pos, Nat.div_le_iff_le_mul_add_pred h,
    Nat.mul_comm rate d]
  omega

/-- After `durationUntil rate rem n` nanoseconds, `n` frames are due. -/
theorem le_framesDue_durationUntil {rate : Nat} (h : 0 < rate) (rem n : Nat) :
    n ≤ framesDue rate rem (durationUntil rate rem n) :=
  (le_framesDue_iff h rem n _).mpr (Nat.le_refl _)

/-- Before `durationUntil rate rem n` nanoseconds, fewer than `n` frames are due. -/
theorem framesDue_lt_of_lt_durationUntil {rate : Nat} (h : 0 < rate) {rem n d : Nat}
    (hd : d < durationUntil rate rem n) : framesDue rate rem d < n := by
  apply Nat.lt_of_not_le
  intro hle
  have := (le_framesDue_iff h rem n d).mp hle
  omega

end LeanGtk.Audio
