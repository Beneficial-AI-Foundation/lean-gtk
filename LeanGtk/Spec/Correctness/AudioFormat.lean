import LeanGtk.Audio.Format
import LeanGtk.Audio.Time

/-!
# Sound formats and exact time (Plan.md §4.15, M-1)

Statements for the first and the last sentence of M-1: `bytes = frames · channels · width`
with the checked stream format, and frames due for a duration with a carried remainder (no
drift). The two middle sentences of M-1 (the sample codec, widening and narrowing, mono to
stereo and back) are not stated here: they belong to task 20.3 and `Spec/Correctness/Pcm.lean`,
with the code they talk about.

Conventions used below. A *frame* is one sample per channel. A duration is a `Nat` of
nanoseconds; a position is a `Nat` of frames; a rate is frames per second. A remainder is
counted in billionths of a frame, which is `1 / rate` of a nanosecond, so `10⁹` of them make
a frame and `rate` of them make a nanosecond. The statements write `1000000000` in full;
it is `Audio.nsPerSecond`. Every statement holds for every rate, not only the rates a stream
may have, unless it says otherwise.
-/

namespace LeanGtk.Spec

open LeanGtk

/-! ## Formats and sizes -/

/-- PRIMARY SPEC
A mono frame holds one sample and a stereo frame holds two; an unsigned 8-bit sample takes
one byte and a signed 16-bit sample takes two (M-1). -/
def audio_format_sizes : Prop :=
  Audio.Channels.mono.count = 1 ∧ Audio.Channels.stereo.count = 2 ∧
    Audio.SampleFormat.u8.width = 1 ∧ Audio.SampleFormat.s16le.width = 2

/-- PRIMARY SPEC
For every stream format, the size in bytes of any number of frames is exactly
frames × channels × bytes per sample (M-1). -/
def audio_bytes_eq_frames_channels_width : Prop :=
  ∀ (s : Audio.Spec) (n : Nat), s.bytesOfFrames n = n * s.channels.count * s.format.width

/-- PRIMARY SPEC
Converting a number of frames to bytes and back gives the same number of frames, and the
size of any number of frames is a whole number of frames (M-1). -/
def audio_frames_bytes_round_trip : Prop :=
  ∀ (s : Audio.Spec) (n : Nat),
    s.framesOfBytes (s.bytesOfFrames n) = n ∧ s.WholeFrames (s.bytesOfFrames n)

/-- PRIMARY SPEC
Every byte count splits exactly into its whole frames and a tail shorter than one frame, so
no byte is lost or counted twice; and a byte count is a whole number of frames exactly when
it is the size of some number of frames, which is when converting it to frames and back
gives the same count (M-1). -/
def audio_bytes_split_into_frames_and_tail : Prop :=
  ∀ (s : Audio.Spec) (b : Nat),
    s.bytesOfFrames (s.framesOfBytes b) + s.tailBytes b = b ∧
      s.tailBytes b < s.channels.count * s.format.width ∧
      (s.WholeFrames b ↔ ∃ n, b = n * s.channels.count * s.format.width) ∧
      (s.WholeFrames b ↔ s.bytesOfFrames (s.framesOfBytes b) = b)

/-- PRIMARY SPEC
The checked constructor of a stream format accepts exactly the formats in scope and returns
them unchanged: every channel layout and sample encoding, at any rate from 8 000 Hz up to
the sound rate limit (192 000 Hz by default) (M-1). -/
def audio_spec_check_accepts_exactly_valid : Prop :=
  ∀ (lim : Limits) (s r : Audio.Spec),
    Audio.Spec.check lim s = .ok r ↔ (8000 ≤ s.rate ∧ s.rate ≤ lim.audioRate) ∧ r = s

/-- PRIMARY SPEC
A stream format out of scope is refused with an error, never clamped to a rate in scope: a
rate above the sound rate limit gives a limit error that names the limit, the rate asked for
and the bound; any other rate below 8 000 Hz gives an "unsupported" error (M-1). -/
def audio_spec_check_refusals : Prop :=
  ∀ (lim : Limits) (s : Audio.Spec),
    (lim.audioRate < s.rate →
      Audio.Spec.check lim s = .error (.limitExceeded .audioRate s.rate lim.audioRate)) ∧
    (s.rate ≤ lim.audioRate → s.rate < 8000 →
      ∃ what, Audio.Spec.check lim s = .error (.unsupported what))

/-- SECONDARY SPEC
The default stream format is 48 000 Hz, stereo, signed 16-bit, and the default limits accept
it (M-1). -/
def audio_spec_default_accepted : Prop :=
  Audio.Spec.check Limits.default {} =
    .ok { rate := 48000, channels := .stereo, format := .s16le }

/-! ## Exact time -/

/-- PRIMARY SPEC
The frames due for a duration and the remainder carried on account for exactly the time
that passed: frames × 10⁹ plus the new remainder equals the remainder carried in plus
nanoseconds × rate, and the new remainder is less than one frame. They are the only two
numbers that do so. No fraction of a frame is lost or invented, at any rate (M-1). -/
def audio_frames_due_exact : Prop :=
  ∀ (rate rem d : Nat),
    Audio.framesDue rate rem d * 1000000000 + Audio.framesRem rate rem d = rem + d * rate ∧
      Audio.framesRem rate rem d < 1000000000 ∧
      ∀ f r : Nat, f * 1000000000 + r = rem + d * rate → r < 1000000000 →
        f = Audio.framesDue rate rem d ∧ r = Audio.framesRem rate rem d

/-- PRIMARY SPEC
Splitting an interval changes nothing: the frames due for a + b nanoseconds are the frames
due for a plus the frames due for b when b starts from the remainder a left, and the final
remainder is the same. This holds for every rate, every remainder carried in and every
split (M-1). -/
def audio_time_split_exact : Prop :=
  ∀ (rate rem a b : Nat),
    Audio.framesDue rate rem (a + b) =
        Audio.framesDue rate rem a + Audio.framesDue rate (Audio.framesRem rate rem a) b ∧
      Audio.framesRem rate rem (a + b) = Audio.framesRem rate (Audio.framesRem rate rem a) b

/-- SECONDARY SPEC
A frame clock steps by the frames due: a step adds the frames due for its duration to the
position and keeps the new remainder, and a run of steps takes them one after the other
(M-1). -/
def audio_clock_steps_by_frames_due : Prop :=
  ∀ (rate : Nat) (c : Audio.FrameClock) (d : Nat) (ds : List Nat),
    (c.advance rate d).frames = c.frames + Audio.framesDue rate c.rem d ∧
      (c.advance rate d).rem = Audio.framesRem rate c.rem d ∧
      c.run rate [] = c ∧
      c.run rate (d :: ds) = (c.advance rate d).run rate ds

/-- PRIMARY SPEC
A frame clock does not drift: started at zero and stepped through any sequence of
durations, at any rate, it stands at exactly ⌊t × rate / 10⁹⌋ frames with the remainder
t × rate mod 10⁹, where t is the total of the durations in nanoseconds (M-1). -/
def audio_clock_no_drift : Prop :=
  ∀ (rate : Nat) (ds : List Nat),
    (Audio.FrameClock.run {} rate ds).frames = ds.sum * rate / 1000000000 ∧
      (Audio.FrameClock.run {} rate ds).rem = ds.sum * rate % 1000000000

/-- PRIMARY SPEC
Any two ways to split the same interval into steps leave a frame clock in the same state,
with the same frames and the same remainder, and both equal one step of the whole interval.
This holds from every clock whose remainder is less than one frame, which is the clock at
zero and every clock after a step (M-1). -/
def audio_clock_any_split_agrees : Prop :=
  (∀ (rate : Nat) (c : Audio.FrameClock) (ds es : List Nat), c.rem < 1000000000 →
      c.run rate ds = c.advance rate ds.sum ∧
      (ds.sum = es.sum → c.run rate ds = c.run rate es)) ∧
    (({} : Audio.FrameClock).rem < 1000000000 ∧
      ∀ (rate : Nat) (c : Audio.FrameClock) (d : Nat), (c.advance rate d).rem < 1000000000)

/-- SECONDARY SPEC
A longer duration is never due fewer frames, at any rate and from any remainder (M-1). -/
def audio_frames_due_monotone : Prop :=
  ∀ (rate rem a b : Nat), a ≤ b → Audio.framesDue rate rem a ≤ Audio.framesDue rate rem b

/-- SECONDARY SPEC
The carried remainder moves a step by less than one frame: a step is due the whole frames
of its own duration, ⌊nanoseconds × rate / 10⁹⌋, or exactly one more, when the remainder
carried in is less than one frame (M-1). -/
def audio_frames_due_within_one_frame : Prop :=
  ∀ (rate rem d : Nat), rem < 1000000000 →
    d * rate / 1000000000 ≤ Audio.framesDue rate rem d ∧
      Audio.framesDue rate rem d ≤ d * rate / 1000000000 + 1

/-- PRIMARY SPEC
The time a number of frames lasts is exact in the same way: nanoseconds × rate plus the new
remainder equals the remainder carried in plus frames × 10⁹; at a positive rate the new
remainder is less than one nanosecond; and splitting a run of frames changes neither the
nanoseconds nor the final remainder (M-1). -/
def audio_duration_of_frames_exact : Prop :=
  ∀ (rate rem a b : Nat),
    Audio.durationDue rate rem a * rate + Audio.durationRem rate rem a = rem + a * 1000000000 ∧
      (0 < rate → Audio.durationRem rate rem a < rate) ∧
      Audio.durationDue rate rem (a + b) =
        Audio.durationDue rate rem a + Audio.durationDue rate (Audio.durationRem rate rem a) b ∧
      Audio.durationRem rate rem (a + b) =
        Audio.durationRem rate (Audio.durationRem rate rem a) b

/-- PRIMARY SPEC
Frames and durations convert into each other without loss when the remainder is carried
across. The time that n frames last, with its remainder, is due exactly n frames and leaves
the remainder it started from; the frames due for d nanoseconds, with their remainder, last
exactly d nanoseconds and leave the remainder they started from (M-1). -/
def audio_frames_duration_round_trip : Prop :=
  (∀ (rate rem n : Nat), rem < 1000000000 →
      Audio.framesDue rate (Audio.durationRem rate rem n) (Audio.durationDue rate rem n) = n ∧
      Audio.framesRem rate (Audio.durationRem rate rem n) (Audio.durationDue rate rem n) = rem) ∧
    (∀ (rate rem d : Nat), rem < rate →
      Audio.durationDue rate (Audio.framesRem rate rem d) (Audio.framesDue rate rem d) = d ∧
      Audio.durationRem rate (Audio.framesRem rate rem d) (Audio.framesDue rate rem d) = rem)

/-- PRIMARY SPEC
Without a remainder, the whole frames in a duration are ⌊nanoseconds × rate / 10⁹⌋ and the
whole nanoseconds of a run of frames are ⌊frames × 10⁹ / rate⌋. A round trip through either
never gains anything, and frames taken through whole nanoseconds and back lose less than
one frame at any positive rate up to 10⁹ frames per second (M-1). -/
def audio_whole_conversions_lose_less_than_one_frame : Prop :=
  ∀ (rate n d : Nat),
    Audio.framesOfDuration rate d = d * rate / 1000000000 ∧
      Audio.durationOfFrames rate n = n * 1000000000 / rate ∧
      Audio.framesOfDuration rate (Audio.durationOfFrames rate n) ≤ n ∧
      (0 < rate → rate ≤ 1000000000 →
        n ≤ Audio.framesOfDuration rate (Audio.durationOfFrames rate n) + 1) ∧
      Audio.durationOfFrames rate (Audio.framesOfDuration rate d) ≤ d

/-- PRIMARY SPEC
Whole seconds are exact: k seconds are exactly k × rate frames, and at a positive rate
k × rate frames last exactly k seconds (M-1). -/
def audio_whole_seconds_exact : Prop :=
  ∀ (rate k : Nat),
    Audio.framesOfDuration rate (k * 1000000000) = k * rate ∧
      (0 < rate → Audio.durationOfFrames rate (k * rate) = k * 1000000000)

/-- PRIMARY SPEC
The wait for a number of frames is exact: at a positive rate, n frames are due after d
nanoseconds exactly when d is at least the computed wait, so that wait is the least
duration after which they are due, whatever remainder is carried in (M-1). -/
def audio_duration_until_is_least : Prop :=
  ∀ (rate rem n d : Nat), 0 < rate →
    (n ≤ Audio.framesDue rate rem d ↔ Audio.durationUntil rate rem n ≤ d)

end LeanGtk.Spec
