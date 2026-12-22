import LeanGtk.Audio.Time
import Tests.Kit.Suite
import Tests.Kit.Gen
import Tests.Kit.Prop

/-!
# Exact sound time suite (task 20.2; Plan.md §3.5, §4.15 M-1)

Fixed examples and property tests for the conversions between durations (nanoseconds) and
positions (frames) with a carried remainder, and for `Audio.FrameClock`. The first consumer
is the emulator's 60.0988 Hz frame clock: its 3606 frames of one minute are stepped through
here and the frames requested are compared with the closed form. The properties are proved
in `LeanGtk/Proofs/Correctness/AudioFormat.lean`; these tests exercise the compiled code.
The expected numbers of the fixed examples were computed independently of this code.
-/

namespace Tests.Audio.Time

open LeanGtk LeanGtk.Audio Tests.Kit

/-- Ten to the ninth: nanoseconds in a second, and the modulus of a frame remainder. -/
@[noinline] def ns : Nat := 1000000000

/-- Picks from `xs` one time in four, else keeps the raw number: random generators rarely
hit the degenerate values, so the tests put them in on purpose. -/
def special (xs : List Nat) (i : Nat) : Nat :=
  if i % 4 == 0 then xs.getD (i / 4 % xs.length) 0 else i

/-- A rate from a raw number: stream rates, the boundaries of the scope, and rates no
stream may have (zero, one, around `10⁹`). -/
def rateOf : Nat → Nat :=
  special [0, 1, 7, 7999, 8000, 11025, 22050, 44100, 48000, 96000, 192000, 192001,
    999999999, 1000000000, 1000000001]

/-- A carried remainder from a raw number, not always below the modulus. -/
def remOf : Nat → Nat :=
  special [0, 1, 999999998, 999999999, 1000000000, 1000000001, 1999999999]

/-- A duration or a frame count from a raw number. -/
def countOf : Nat → Nat :=
  special [0, 1, 2, 22675, 22676, 16639267, 16639268, 999999999, 1000000000, 1000000001]

/-- Raw material for a rate, a remainder and two counts. -/
def genCase : Gen ((Nat × Nat) × (Nat × Nat)) :=
  Gen.pair (Gen.pair (Gen.nat 400000) (Gen.nat 1999999999))
    (Gen.pair (Gen.nat 100000000000) (Gen.nat 100000000000))

/-- Raw material for a rate and a list of steps of up to 50 ms. -/
def genRun : Gen (Nat × List Nat) :=
  Gen.pair (Gen.nat 400000) (Gen.listOf 24 (Gen.nat 50000000))

/-- The end of the emulator's frame `n` in nanoseconds: one frame is 2500/150247 s
(60.0988 Hz), rounded up to a whole nanosecond as `NesShell.tickTime` does. -/
def tickTime (n : Nat) : Nat := (n * 2500 * ns + 150246) / 150247

/-- The durations of the emulator's first `n` frames. -/
def tickSteps (n : Nat) : List Nat :=
  (List.range n).map fun k => tickTime (k + 1) - tickTime k

/-- The frames each step of a run asked for, from the clock at zero. -/
def stepFrames (rate : Nat) (ds : List Nat) : List Nat :=
  (ds.foldl (fun (acc : FrameClock × Array Nat) d =>
    let c := acc.1.advance rate d
    (c, acc.2.push (c.frames - acc.1.frames))) ({}, #[])).2.toList

/-- Does the clock from zero stand at `⌊t · rate / 10⁹⌋` after every step of `ds`? -/
def neverDrifts (rate : Nat) (ds : List Nat) : Bool :=
  (ds.foldl (fun (acc : (FrameClock × Nat) × Bool) d =>
    let c := acc.1.1.advance rate d
    let t := acc.1.2 + d
    ((c, t), acc.2 && c.frames == t * rate / ns && c.rem == t * rate % ns))
    (({}, 0), true)).2

/-- Adjacent steps merged in pairs: another split of the same interval. -/
def mergePairs : List Nat → List Nat
  | a :: b :: rest => (a + b) :: mergePairs rest
  | rest => rest

/-- Every step cut in two: another split of the same interval. -/
def halve (ds : List Nat) : List Nat :=
  ds.foldr (fun d acc => d / 2 :: (d - d / 2) :: acc) []

/-- Property checks, `trials` trials each. -/
def props (trials : Nat := 100) : IO Nat := do
  let mut fails := 0
  fails := fails + (← check "frames due and the remainder account for every tick" genCase
    (fun ((i, j), (k, _)) =>
      let rate := rateOf i; let rem := remOf j; let d := countOf k
      framesDue rate rem d * ns + framesRem rate rem d == rem + d * rate &&
        decide (framesRem rate rem d < ns))
    (trials := trials))
  fails := fails + (← check "splitting an interval keeps the frames and the remainder" genCase
    (fun ((i, j), (k, l)) =>
      let rate := rateOf i; let rem := remOf j; let a := countOf k; let b := countOf l
      framesDue rate rem (a + b) ==
          framesDue rate rem a + framesDue rate (framesRem rate rem a) b &&
        framesRem rate rem (a + b) == framesRem rate (framesRem rate rem a) b)
    (trials := trials))
  fails := fails + (← check "a step is due its own whole frames or one more" genCase
    (fun ((i, j), (k, _)) =>
      let rate := rateOf i; let rem := remOf j % ns; let d := countOf k
      let own := framesOfDuration rate d
      own == d * rate / ns &&
        (framesDue rate rem d == own || framesDue rate rem d == own + 1))
    (trials := trials))
  fails := fails + (← check "a run of steps is one step of its total" genRun
    (fun (i, ds) =>
      let rate := rateOf i
      let zero : FrameClock := {}
      zero.run rate ds == zero.advance rate ds.sum &&
        (zero.run rate ds).frames == ds.sum * rate / ns &&
        (zero.run rate ds).rem == ds.sum * rate % ns &&
        (zero.run rate ds).total == ds.sum * rate)
    (trials := trials))
  fails := fails + (← check "the clock never drifts at any step of a run" genRun
    (fun (i, ds) =>
      let rate := rateOf i
      neverDrifts rate ds && (stepFrames rate ds).sum == framesOfDuration rate ds.sum)
    (trials := trials))
  fails := fails + (← check "any split of the same interval gives the same clock"
    (Gen.pair genRun (Gen.nat 999999999))
    (fun ((i, ds), j) =>
      let rate := rateOf i
      let c : FrameClock := { frames := j % 1000, rem := remOf j % ns }
      let whole := c.run rate ds
      c.run rate ds.reverse == whole && c.run rate (mergePairs ds) == whole &&
        c.run rate (halve ds) == whole && c.run rate [ds.sum] == whole &&
        c.run rate (ds ++ [0]) == whole && decide whole.WellFormed)
    (trials := trials))
  fails := fails + (← check "the time of frames accounts for every tick and splits exactly"
    genCase
    (fun ((i, j), (k, l)) =>
      let rate := rateOf i; let rem := remOf j; let a := countOf k; let b := countOf l
      durationDue rate rem a * rate + durationRem rate rem a == rem + a * ns &&
        (rate == 0 || decide (durationRem rate rem a < rate)) &&
        durationDue rate rem (a + b) ==
          durationDue rate rem a + durationDue rate (durationRem rate rem a) b &&
        durationRem rate rem (a + b) == durationRem rate (durationRem rate rem a) b)
    (trials := trials))
  fails := fails + (← check "frames to time and back with the remainder is the identity"
    genCase
    (fun ((i, j), (k, _)) =>
      let rate := rateOf i; let n := countOf k
      let rem := remOf j % ns
      let back := framesDue rate (durationRem rate rem n) (durationDue rate rem n) == n &&
        framesRem rate (durationRem rate rem n) (durationDue rate rem n) == rem
      -- The other way round needs a remainder below the rate, so a positive rate.
      let rem' := if rate == 0 then 0 else remOf j % rate
      let forth := rate == 0 ||
        (durationDue rate (framesRem rate rem' n) (framesDue rate rem' n) == n &&
          durationRem rate (framesRem rate rem' n) (framesDue rate rem' n) == rem')
      back && forth)
    (trials := trials))
  fails := fails + (← check "whole round trips gain nothing and lose less than a frame"
    genCase
    (fun ((i, _), (k, _)) =>
      let rate := rateOf i; let n := countOf k
      let back := framesOfDuration rate (durationOfFrames rate n)
      decide (back ≤ n) && (rate == 0 || decide (ns < rate) || decide (n ≤ back + 1)) &&
        decide (durationOfFrames rate (framesOfDuration rate n) ≤ n))
    (trials := trials))
  fails := fails + (← check "durationUntil is the least wait for the frames" genCase
    (fun ((i, j), (k, _)) =>
      let rate := rateOf i; let rem := remOf j; let n := countOf k % 100000000
      let w := durationUntil rate rem n
      rate == 0 ||
        (decide (n ≤ framesDue rate rem w) && (w == 0 || decide (framesDue rate rem (w - 1) < n))))
    (trials := trials))
  fails := fails + (← check "whole seconds are exact"
    (Gen.pair (Gen.nat 400000) (Gen.nat 100000))
    (fun (i, k) =>
      let rate := rateOf i
      framesOfDuration rate (k * ns) == k * rate &&
        (rate == 0 || durationOfFrames rate (k * rate) == k * ns))
    (trials := trials))
  return fails

/-- Fixed examples: stream rates, the emulator's frame clock, boundary rates and degenerate
inputs. -/
def examples : IO Nat := do
  let mut fails := 0
  fails := fails + (← expect "nsPerSecond is 10⁹" (nsPerSecond == 1000000000))
  -- 44 100 Hz (the emulator's stream).
  fails := fails + (← expect "44100 Hz: one second is 44100 frames"
    (framesOfDuration 44100 ns == 44100 && framesRem 44100 0 ns == 0))
  fails := fails + (← expect "44100 Hz: 1 ms is 44 frames and a tenth of a frame"
    (framesDue 44100 0 1000000 == 44 && framesRem 44100 0 1000000 == 100000000))
  fails := fails + (← expect "44100 Hz: ten steps of 1 ms are 441 frames, not 440"
    ((FrameClock.run {} 44100 (List.replicate 10 1000000)) == { frames := 441, rem := 0 }))
  fails := fails + (← expect "44100 Hz: 250 ms is 11025 frames"
    (framesOfDuration 44100 250000000 == 11025))
  fails := fails + (← expect "44100 Hz: one frame lasts 22675 ns and 32500 ticks"
    (durationOfFrames 44100 1 == 22675 && durationRem 44100 0 1 == 32500))
  fails := fails + (← expect "44100 Hz: 22675 ns hold no whole frame, 22676 ns hold one"
    (framesOfDuration 44100 22675 == 0 && framesOfDuration 44100 22676 == 1 &&
      framesRem 44100 0 22676 == 11600))
  fails := fails + (← expect "44100 Hz: one frame and back with the remainder is one frame"
    (framesDue 44100 32500 22675 == 1 && framesRem 44100 32500 22675 == 0))
  -- 48 000 Hz (the default).
  fails := fails + (← expect "48000 Hz: 1 ms is exactly 48 frames"
    (framesDue 48000 0 1000000 == 48 && framesRem 48000 0 1000000 == 0))
  fails := fails + (← expect "48000 Hz: 80 ms is 3840 frames"
    (framesOfDuration 48000 80000000 == 3840))
  fails := fails + (← expect "48000 Hz: three frames last exactly 62500 ns"
    (durationOfFrames 48000 3 == 62500 && durationRem 48000 0 3 == 0))
  fails := fails + (← expect "192000 Hz: a day is 16588800000 frames"
    (framesOfDuration 192000 (86400 * ns) == 16588800000))
  -- The emulator's frame clock: 3606 frames of 2500/150247 s, a little over one minute.
  let steps := tickSteps 3606
  fails := fails + (← expect "emulator: frame 1 ends at 16639268 ns" (tickTime 1 == 16639268))
  fails := fails + (← expect "emulator: the steps are 16639267 or 16639268 ns"
    (steps.all fun d => d == 16639267 || d == 16639268))
  fails := fails + (← expect "emulator: the steps add up to the end of frame 3606"
    (steps.sum == tickTime 3606 && tickTime 3606 == 60001198028))
  fails := fails + (← expect "emulator: the first frame asks for 733 frames at 44100 Hz"
    (FrameClock.advance {} 44100 (tickTime 1) == { frames := 733, rem := 791718800 }))
  let c44 := FrameClock.run {} 44100 steps
  fails := fails + (← expect "emulator at 44100 Hz: 2646052 frames after 3606 steps"
    (c44 == { frames := 2646052, rem := 833034800 }))
  fails := fails + (← expect "emulator at 44100 Hz: the closed form ⌊t · rate / 10⁹⌋"
    (c44.frames == tickTime 3606 * 44100 / ns))
  fails := fails + (← expect "emulator at 44100 Hz: equal to the ideal 3606 · 2500 · 44100 / 150247"
    (c44.frames == 3606 * 2500 * 44100 / 150247))
  fails := fails + (← expect "emulator at 44100 Hz: every step asks for 733 or 734 frames"
    ((stepFrames 44100 steps).all fun f => f == 733 || f == 734))
  fails := fails + (← expect "emulator at 44100 Hz: the steps' frames add up to the position"
    ((stepFrames 44100 steps).sum == 2646052))
  fails := fails + (← expect "emulator at 44100 Hz: never off the closed form at any step"
    (neverDrifts 44100 steps))
  fails := fails + (← expect "emulator at 44100 Hz: without the remainder 2854 frames are lost"
    ((steps.map (framesOfDuration 44100)).sum == 2643198))
  let c48 := FrameClock.run {} 48000 steps
  fails := fails + (← expect "emulator at 48000 Hz: 2880057 frames after 3606 steps"
    (c48 == { frames := 2880057, rem := 505344000 }))
  fails := fails + (← expect "emulator at 48000 Hz: every step asks for 798 or 799 frames"
    ((stepFrames 48000 steps).all fun f => f == 798 || f == 799))
  fails := fails + (← expect "emulator at 48000 Hz: never off the closed form at any step"
    (neverDrifts 48000 steps))
  -- Boundary rates: a whole second is exact at each.
  fails := fails + (← expect "boundary rates: one second is exactly the rate in frames"
    ([7999, 8000, 192000, 192001].all fun rate =>
      framesOfDuration rate ns == rate && framesRem rate 0 ns == 0 &&
        durationOfFrames rate rate == ns && durationRem rate 0 rate == 0))
  fails := fails + (← expect "boundary rates: one frame and back with the remainder"
    ([7999, 8000, 192000, 192001].all fun rate =>
      framesDue rate (durationRem rate 0 1) (durationDue rate 0 1) == 1 &&
        framesRem rate (durationRem rate 0 1) (durationDue rate 0 1) == 0))
  -- Zero duration and zero frames.
  fails := fails + (← expect "zero duration: no frames, the remainder is kept"
    (framesDue 44100 0 0 == 0 && framesRem 44100 0 0 == 0 &&
      framesDue 44100 999999999 0 == 0 && framesRem 44100 999999999 0 == 999999999))
  fails := fails + (← expect "zero duration: the clock stays where it is"
    (let c : FrameClock := { frames := 7, rem := 999999999 }
     c.advance 44100 0 == c && c.run 44100 [] == c && c.run 44100 [0, 0, 0] == c))
  fails := fails + (← expect "zero frames: no time, the remainder is kept"
    (durationDue 44100 0 0 == 0 && durationRem 44100 0 0 == 0 &&
      durationDue 44100 44099 0 == 0 && durationRem 44100 44099 0 == 44099))
  fails := fails + (← expect "the clock at zero is zero frames and no remainder"
    (({} : FrameClock) == { frames := 0, rem := 0 } && ({} : FrameClock).total == 0))
  -- A remainder just below the modulus.
  fails := fails + (← expect "remainder 10⁹ − 1: one nanosecond at 44100 Hz completes a frame"
    (framesDue 44100 999999999 1 == 1 && framesRem 44100 999999999 1 == 44099))
  fails := fails + (← expect "remainder 10⁹ − 1: one tick completes a frame exactly"
    (framesDue 1 999999999 1 == 1 && framesRem 1 999999999 1 == 0))
  fails := fails + (← expect "remainder 10⁹ − 2: one tick does not complete a frame"
    (framesDue 1 999999998 1 == 0 && framesRem 1 999999998 1 == 999999999))
  fails := fails + (← expect "remainder rate − 1: one frame at 44100 Hz lasts 22676 ns"
    (durationDue 44100 44099 1 == 22676 && durationRem 44100 44099 1 == 32499))
  -- A remainder of a frame or more is counted, not dropped.
  fails := fails + (← expect "a remainder of two frames and five ticks is two frames due"
    (let c : FrameClock := { frames := 0, rem := 2 * ns + 5 }
     !decide c.WellFormed && c.advance 44100 0 == { frames := 2, rem := 5 } &&
       (c.advance 44100 0).total == c.total))
  -- Rate zero: every function is total.
  fails := fails + (← expect "rate 0: no frames are ever due"
    (framesOfDuration 0 ns == 0 && framesDue 0 0 (86400 * ns) == 0 && framesRem 0 7 ns == 7))
  fails := fails + (← expect "rate 0: durations are zero, the ticks stay in the remainder"
    (durationOfFrames 0 5 == 0 && durationDue 0 0 5 == 0 && durationRem 0 0 5 == 5 * ns &&
      durationUntil 0 0 5 == 0))
  -- The least wait.
  fails := fails + (← expect "the wait for one frame at 44100 Hz is 22676 ns"
    (durationUntil 44100 0 1 == 22676))
  fails := fails + (← expect "the wait for one frame with 10⁹ − 1 ticks carried is 1 ns"
    (durationUntil 44100 999999999 1 == 1))
  fails := fails + (← expect "the wait for one frame with a tenth of a frame carried"
    (durationUntil 44100 100000000 1 == 20409))
  fails := fails + (← expect "the wait for no frames is zero"
    (durationUntil 44100 0 0 == 0 && durationUntil 44100 999999999 0 == 0))
  fails := fails + (← expect "the wait for frames already covered by the remainder is zero"
    (durationUntil 44100 (2 * ns) 1 == 0 && durationUntil 44100 (2 * ns) 2 == 0))
  fails := fails + (← expect "the wait for three frames at 48000 Hz is 62500 ns"
    (durationUntil 48000 0 3 == 62500))
  fails := fails + (← expect "the wait for one second of frames is one second"
    (durationUntil 44100 0 44100 == ns))
  return fails

/-- The exact sound time suite. -/
def suite : Suite where
  name := "audio.time"
  run := do
    return (← props) + (← examples)

end Tests.Audio.Time
