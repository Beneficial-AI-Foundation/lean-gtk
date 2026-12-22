import LeanGtk.Core.Error

/-!
# Sound formats and sizes (Plan.md §3.5, §4.15 M-1, §5.10)

The three values that describe a PCM stream, and the exact arithmetic between frames and
bytes. A *sample* is one number of one channel; a *frame* is one sample per channel.

* `SampleFormat` (`u8`, `s16le`) and `Channels` (`mono`, `stereo`): the encodings and layouts
  of Tier 1, with `SampleFormat.width` (bytes per sample) and `Channels.count` (samples per
  frame).
* `Spec`: rate in frames per second, layout and encoding of one stream. `Spec.frameBytes` is
  the size of one frame.
* `Spec.Valid lim` says a spec is in scope: its rate is at least `minRate` (8 000 Hz) and at
  most `lim.audioRate` (192 000 Hz by default). `Spec.check` is the checked constructor: it
  returns the spec unchanged exactly when it is valid (`Spec.check_eq_ok_iff`); a rate above
  the limit is `Error.limitExceeded` with `LimitKind.audioRate`, a rate below the minimum is
  `Error.unsupported`.
* `Spec.bytesOfFrames`, `Spec.framesOfBytes`, `Spec.tailBytes` and `Spec.WholeFrames`: sizes.
  `bytes = frames · channels · width` (`Spec.bytesOfFrames_eq`), frames to bytes and back is
  the identity, and a byte count splits into whole frames and a tail shorter than one frame.

The sample codec and the conversions between formats and layouts are in `Audio/Pcm.lean` and
`Audio/Convert.lean` (task 20.3); exact time is in `Audio/Time.lean`.
-/

namespace LeanGtk.Audio

/-! ## Sample formats -/

/-- How one sample is stored in a byte stream (Plan.md §5.10). Inside the toolkit a sample
is an `Int` in `[−32768, 32767]` whatever the format (Plan.md §3.5). -/
inductive SampleFormat where
  /-- Unsigned 8-bit: one byte, silence is 128. -/
  | u8
  /-- Signed 16-bit, little-endian: two bytes, silence is 0. -/
  | s16le
  deriving DecidableEq, Repr, Inhabited

namespace SampleFormat

/-- The bytes one sample takes: 1 for `u8`, 2 for `s16le`. -/
def width : SampleFormat → Nat
  | .u8 => 1
  | .s16le => 2

/-- A sample takes at least one byte. -/
theorem width_pos (f : SampleFormat) : 0 < f.width := by
  cases f <;> decide

/-- A sample takes at most two bytes. -/
theorem width_le_two (f : SampleFormat) : f.width ≤ 2 := by
  cases f <;> decide

end SampleFormat

/-! ## Channel layouts -/

/-- The channel layout of a stream (Plan.md §5.10). Stereo frames are interleaved: left,
then right. -/
inductive Channels where
  /-- One channel. -/
  | mono
  /-- Two channels: left, then right. -/
  | stereo
  deriving DecidableEq, Repr, Inhabited

namespace Channels

/-- The samples in one frame: 1 for `mono`, 2 for `stereo`. -/
def count : Channels → Nat
  | .mono => 1
  | .stereo => 2

/-- A frame has at least one sample. -/
theorem count_pos (c : Channels) : 0 < c.count := by
  cases c <;> decide

/-- A frame has at most two samples. -/
theorem count_le_two (c : Channels) : c.count ≤ 2 := by
  cases c <;> decide

end Channels

/-! ## Stream specifications -/

/-- Frames per second, channel layout and sample encoding of one stream (Plan.md §5.10).
The defaults are 48 000 Hz, stereo, signed 16-bit. Any `Nat` is a rate here; `Spec.check`
accepts the rates in scope and `Spec.Valid` names them. -/
structure Spec where
  /-- Frames per second. -/
  rate : Nat := 48000
  /-- The channel layout. -/
  channels : Channels := .stereo
  /-- The sample encoding. -/
  format : SampleFormat := .s16le
  deriving DecidableEq, Repr

/-- The default spec (`{}`: 48 000 Hz, stereo, signed 16-bit), not the all-zero one. -/
instance : Inhabited Spec := ⟨{}⟩

/-- The lowest sample rate in scope: 8 000 Hz (Plan.md §3.5). The highest is the limit
`Limits.audioRate`. -/
def minRate : Nat := 8000

namespace Spec

/-! ### The checked constructor -/

/-- A spec is in scope under `lim`: its rate is at least `minRate` (8 000 Hz) and at most
`lim.audioRate`. Every layout and every format is in scope. -/
def Valid (lim : Limits) (s : Spec) : Prop :=
  minRate ≤ s.rate ∧ s.rate ≤ lim.audioRate

instance (lim : Limits) (s : Spec) : Decidable (s.Valid lim) := by
  unfold Valid; infer_instance

/-- The error `check` gives for a rate below `minRate`: the rate is well formed, but streams
that slow are not implemented. -/
def rateTooLow (rate : Nat) : Error :=
  .unsupported s!"sound rate {rate} Hz is below the minimum of {minRate} Hz"

/-- The checked constructor: `.ok s`, the spec unchanged, exactly when `s.Valid lim`
(`check_eq_ok_iff`). A rate above `lim.audioRate` is
`Error.limitExceeded .audioRate rate lim.audioRate` (`check_of_rate_gt`); otherwise a rate
below `minRate` is `rateTooLow rate` (`check_of_rate_lt`). -/
def check (lim : Limits) (s : Spec) : Result Spec := do
  lim.check .audioRate s.rate
  if s.rate < minRate then .error (rateTooLow s.rate) else .ok s

/-- `check` in closed form: the limit is tested first, then the minimum. -/
theorem check_eq (lim : Limits) (s : Spec) :
    check lim s =
      if lim.audioRate < s.rate then
        .error (.limitExceeded .audioRate s.rate lim.audioRate)
      else if s.rate < minRate then .error (rateTooLow s.rate)
      else .ok s := by
  unfold check Limits.check
  have hget : lim.get .audioRate = lim.audioRate := rfl
  rw [hget]
  by_cases h : s.rate ≤ lim.audioRate
  · have h' : ¬ lim.audioRate < s.rate := by omega
    simp only [h, h', ↓reduceIte]
    rfl
  · have h' : lim.audioRate < s.rate := by omega
    simp only [h, h', ↓reduceIte]
    rfl

/-- `check` succeeds exactly on the valid specs, and returns the spec unchanged. -/
theorem check_eq_ok_iff (lim : Limits) (s r : Spec) :
    check lim s = .ok r ↔ s.Valid lim ∧ r = s := by
  rw [check_eq]
  unfold Valid
  by_cases h1 : lim.audioRate < s.rate
  · simp only [h1, ↓reduceIte, reduceCtorEq, false_iff]
    omega
  · by_cases h2 : s.rate < minRate
    · simp only [h1, h2, ↓reduceIte, reduceCtorEq, false_iff]
      omega
    · simp only [h1, h2, ↓reduceIte, Except.ok.injEq]
      constructor
      · intro h; exact ⟨by omega, h.symm⟩
      · intro h; exact h.2.symm

/-- A valid spec passes `check` unchanged. -/
theorem check_of_valid {lim : Limits} {s : Spec} (h : s.Valid lim) : check lim s = .ok s :=
  (check_eq_ok_iff lim s s).mpr ⟨h, rfl⟩

/-- A rate above the limit is a `limitExceeded` error that names the limit, the rate and
the bound. -/
theorem check_of_rate_gt {lim : Limits} {s : Spec} (h : lim.audioRate < s.rate) :
    check lim s = .error (.limitExceeded .audioRate s.rate lim.audioRate) := by
  rw [check_eq]; simp only [h, ↓reduceIte]

/-- A rate within the limit but below the minimum is the `rateTooLow` error. -/
theorem check_of_rate_lt {lim : Limits} {s : Spec} (hle : s.rate ≤ lim.audioRate)
    (hlt : s.rate < minRate) : check lim s = .error (rateTooLow s.rate) := by
  have h1 : ¬ lim.audioRate < s.rate := by omega
  rw [check_eq]; simp only [h1, hlt, ↓reduceIte]

/-- `check` fails exactly on the specs that are not valid. -/
theorem check_eq_error_iff (lim : Limits) (s : Spec) :
    (∃ e, check lim s = .error e) ↔ ¬ s.Valid lim := by
  constructor
  · rintro ⟨e, he⟩ hv
    rw [check_of_valid hv] at he
    cases he
  · intro hv
    cases hc : check lim s with
    | error e => exact ⟨e, rfl⟩
    | ok r => exact absurd ((check_eq_ok_iff lim s r).mp hc).1 hv

/-- The default spec (48 000 Hz, stereo, signed 16-bit) is valid under the default limits. -/
theorem valid_default : ({} : Spec).Valid Limits.default := by decide

/-- A valid spec has a positive rate. -/
theorem Valid.rate_pos {lim : Limits} {s : Spec} (h : s.Valid lim) : 0 < s.rate := by
  have := h.1
  unfold minRate at this
  omega

/-- Validity depends only on the rate: changing the layout or the format keeps it. -/
theorem Valid.of_rate_eq {lim : Limits} {s t : Spec} (h : s.Valid lim) (hr : t.rate = s.rate) :
    t.Valid lim := by
  unfold Valid at *
  rw [hr]; exact h

/-! ### Frames and bytes -/

/-- The bytes in one frame: one sample of `format.width` bytes for each of the
`channels.count` channels. It is 1, 2 or 4. -/
def frameBytes (s : Spec) : Nat := s.channels.count * s.format.width

/-- A frame takes at least one byte. -/
theorem frameBytes_pos (s : Spec) : 0 < s.frameBytes :=
  Nat.mul_pos s.channels.count_pos s.format.width_pos

/-- A frame takes at most four bytes. -/
theorem frameBytes_le_four (s : Spec) : s.frameBytes ≤ 4 :=
  Nat.mul_le_mul s.channels.count_le_two s.format.width_le_two

/-- The bytes that `n` frames take. -/
def bytesOfFrames (s : Spec) (n : Nat) : Nat := n * s.frameBytes

/-- The whole frames in `b` bytes; a tail shorter than one frame is not counted
(`tailBytes`). -/
def framesOfBytes (s : Spec) (b : Nat) : Nat := b / s.frameBytes

/-- The bytes of `b` left after its whole frames: less than one frame (`tailBytes_lt`). -/
def tailBytes (s : Spec) (b : Nat) : Nat := b % s.frameBytes

/-- `b` bytes are a whole number of frames. -/
def WholeFrames (s : Spec) (b : Nat) : Prop := b % s.frameBytes = 0

instance (s : Spec) (b : Nat) : Decidable (s.WholeFrames b) := by
  unfold WholeFrames; infer_instance

/-- M-1: `bytes = frames · channels · width`. -/
theorem bytesOfFrames_eq (s : Spec) (n : Nat) :
    s.bytesOfFrames n = n * s.channels.count * s.format.width := by
  unfold bytesOfFrames frameBytes
  rw [Nat.mul_assoc]

/-- No frames take no bytes. -/
@[simp] theorem bytesOfFrames_zero (s : Spec) : s.bytesOfFrames 0 = 0 := by
  simp [bytesOfFrames]

/-- One frame takes `frameBytes` bytes. -/
@[simp] theorem bytesOfFrames_one (s : Spec) : s.bytesOfFrames 1 = s.frameBytes := by
  simp [bytesOfFrames]

/-- Sizes add: the bytes of `a + b` frames are the bytes of `a` plus the bytes of `b`. -/
theorem bytesOfFrames_add (s : Spec) (a b : Nat) :
    s.bytesOfFrames (a + b) = s.bytesOfFrames a + s.bytesOfFrames b := by
  simp [bytesOfFrames, Nat.add_mul]

/-- More frames never take fewer bytes, and conversely. -/
theorem bytesOfFrames_le_iff (s : Spec) (a b : Nat) :
    s.bytesOfFrames a ≤ s.bytesOfFrames b ↔ a ≤ b := by
  unfold bytesOfFrames
  exact Nat.mul_le_mul_right_iff s.frameBytes_pos

/-- Different frame counts take different byte counts. -/
theorem bytesOfFrames_inj (s : Spec) {a b : Nat}
    (h : s.bytesOfFrames a = s.bytesOfFrames b) : a = b := by
  unfold bytesOfFrames at h
  exact Nat.eq_of_mul_eq_mul_right s.frameBytes_pos h

/-- Frames to bytes and back is the identity. -/
@[simp] theorem framesOfBytes_bytesOfFrames (s : Spec) (n : Nat) :
    s.framesOfBytes (s.bytesOfFrames n) = n := by
  unfold framesOfBytes bytesOfFrames
  exact Nat.mul_div_cancel n s.frameBytes_pos

/-- The tail after the whole frames is shorter than one frame. -/
theorem tailBytes_lt (s : Spec) (b : Nat) : s.tailBytes b < s.frameBytes :=
  Nat.mod_lt b s.frameBytes_pos

/-- A byte count is exactly its whole frames plus its tail: nothing is lost. -/
theorem bytesOfFrames_framesOfBytes_add_tailBytes (s : Spec) (b : Nat) :
    s.bytesOfFrames (s.framesOfBytes b) + s.tailBytes b = b := by
  unfold bytesOfFrames framesOfBytes tailBytes
  rw [Nat.mul_comm]
  exact Nat.div_add_mod b s.frameBytes

/-- The whole frames of a byte count never take more bytes than there are. -/
theorem bytesOfFrames_framesOfBytes_le (s : Spec) (b : Nat) :
    s.bytesOfFrames (s.framesOfBytes b) ≤ b := by
  have := s.bytesOfFrames_framesOfBytes_add_tailBytes b
  omega

/-- More bytes never hold fewer whole frames. -/
theorem framesOfBytes_mono (s : Spec) {a b : Nat} (h : a ≤ b) :
    s.framesOfBytes a ≤ s.framesOfBytes b :=
  Nat.div_le_div_right h

/-- A byte count is a whole number of frames exactly when its tail is empty. -/
theorem wholeFrames_iff_tailBytes (s : Spec) (b : Nat) : s.WholeFrames b ↔ s.tailBytes b = 0 :=
  Iff.rfl

/-- A byte count is a whole number of frames exactly when bytes to frames and back is the
identity on it. -/
theorem wholeFrames_iff (s : Spec) (b : Nat) :
    s.WholeFrames b ↔ s.bytesOfFrames (s.framesOfBytes b) = b := by
  have h := s.bytesOfFrames_framesOfBytes_add_tailBytes b
  rw [wholeFrames_iff_tailBytes]
  omega

/-- The bytes of `n` frames are a whole number of frames. -/
theorem wholeFrames_bytesOfFrames (s : Spec) (n : Nat) : s.WholeFrames (s.bytesOfFrames n) := by
  unfold WholeFrames bytesOfFrames
  exact Nat.mul_mod_left n s.frameBytes

/-- A byte count is a whole number of frames exactly when it is the size of some number of
frames. -/
theorem wholeFrames_iff_exists (s : Spec) (b : Nat) :
    s.WholeFrames b ↔ ∃ n, b = s.bytesOfFrames n := by
  constructor
  · intro h
    exact ⟨s.framesOfBytes b, ((s.wholeFrames_iff b).mp h).symm⟩
  · rintro ⟨n, rfl⟩
    exact s.wholeFrames_bytesOfFrames n

/-- No bytes are a whole number of frames. -/
theorem wholeFrames_zero (s : Spec) : s.WholeFrames 0 := by
  unfold WholeFrames
  exact Nat.zero_mod _

/-- Two whole numbers of frames add to a whole number of frames. -/
theorem WholeFrames.add {s : Spec} {a b : Nat} (ha : s.WholeFrames a) (hb : s.WholeFrames b) :
    s.WholeFrames (a + b) := by
  unfold WholeFrames at *
  rw [Nat.add_mod, ha, hb]
  exact Nat.zero_mod _

/-- After a whole number of frames, the frames of what follows simply add: chunks cut at
frame boundaries hold the same frames as the whole. -/
theorem framesOfBytes_add_of_wholeFrames {s : Spec} {a : Nat} (ha : s.WholeFrames a) (b : Nat) :
    s.framesOfBytes (a + b) = s.framesOfBytes a + s.framesOfBytes b := by
  obtain ⟨n, rfl⟩ := (s.wholeFrames_iff_exists a).mp ha
  rw [framesOfBytes_bytesOfFrames]
  unfold framesOfBytes bytesOfFrames
  rw [Nat.add_comm (n * s.frameBytes) b, Nat.add_mul_div_right b n s.frameBytes_pos]
  exact Nat.add_comm _ _

end Spec

end LeanGtk.Audio
