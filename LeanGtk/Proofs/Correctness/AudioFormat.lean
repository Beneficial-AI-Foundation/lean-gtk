import LeanGtk.Spec.Correctness.AudioFormat

/-!
# Proofs of `LeanGtk.Spec.Correctness.AudioFormat` (M-1)

Each theorem restates lemmas proved next to the code in `Audio/Format.lean` and
`Audio/Time.lean`. `1000000000` in the statements is `Audio.nsPerSecond` unfolded.
-/

namespace LeanGtk.Proofs

open LeanGtk LeanGtk.Audio

/-- By evaluation of `Channels.count` and `SampleFormat.width`. -/
theorem audio_format_sizes : LeanGtk.Spec.audio_format_sizes :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Restates `Spec.bytesOfFrames_eq`. -/
theorem audio_bytes_eq_frames_channels_width : LeanGtk.Spec.audio_bytes_eq_frames_channels_width :=
  Audio.Spec.bytesOfFrames_eq

/-- Restates `Spec.framesOfBytes_bytesOfFrames` and `Spec.wholeFrames_bytesOfFrames`. -/
theorem audio_frames_bytes_round_trip : LeanGtk.Spec.audio_frames_bytes_round_trip :=
  fun s n => ⟨s.framesOfBytes_bytesOfFrames n, s.wholeFrames_bytesOfFrames n⟩

/-- Restates `Spec.bytesOfFrames_framesOfBytes_add_tailBytes`, `Spec.tailBytes_lt`,
`Spec.wholeFrames_iff_exists` and `Spec.wholeFrames_iff`. -/
theorem audio_bytes_split_into_frames_and_tail :
    LeanGtk.Spec.audio_bytes_split_into_frames_and_tail := by
  intro s b
  refine ⟨s.bytesOfFrames_framesOfBytes_add_tailBytes b, s.tailBytes_lt b, ?_,
    s.wholeFrames_iff b⟩
  rw [s.wholeFrames_iff_exists b]
  constructor
  · rintro ⟨n, h⟩; exact ⟨n, by rw [h, s.bytesOfFrames_eq]⟩
  · rintro ⟨n, h⟩; exact ⟨n, by rw [h, s.bytesOfFrames_eq]⟩

/-- Restates `Spec.check_eq_ok_iff`. -/
theorem audio_spec_check_accepts_exactly_valid :
    LeanGtk.Spec.audio_spec_check_accepts_exactly_valid :=
  Audio.Spec.check_eq_ok_iff

/-- Restates `Spec.check_of_rate_gt` and `Spec.check_of_rate_lt`. -/
theorem audio_spec_check_refusals : LeanGtk.Spec.audio_spec_check_refusals :=
  fun _ _ => ⟨fun h => Audio.Spec.check_of_rate_gt h,
    fun hle hlt => ⟨_, Audio.Spec.check_of_rate_lt hle hlt⟩⟩

/-- Restates `Spec.check_of_valid` at `Spec.valid_default`. -/
theorem audio_spec_default_accepted : LeanGtk.Spec.audio_spec_default_accepted :=
  Audio.Spec.check_of_valid Audio.Spec.valid_default

/-- Restates `framesDue_mul_add_framesRem`, `framesRem_lt` and
`framesDue_framesRem_unique`. -/
theorem audio_frames_due_exact : LeanGtk.Spec.audio_frames_due_exact :=
  fun rate rem d => ⟨framesDue_mul_add_framesRem rate rem d, framesRem_lt rate rem d,
    fun _ _ h hr => framesDue_framesRem_unique h hr⟩

/-- Restates `framesDue_add` and `framesRem_add`. -/
theorem audio_time_split_exact : LeanGtk.Spec.audio_time_split_exact :=
  fun rate rem a b => ⟨framesDue_add rate rem a b, framesRem_add rate rem a b⟩

/-- By the definitions of `FrameClock.advance` and `FrameClock.run`. -/
theorem audio_clock_steps_by_frames_due : LeanGtk.Spec.audio_clock_steps_by_frames_due :=
  fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩

/-- Restates `FrameClock.run_zero`. -/
theorem audio_clock_no_drift : LeanGtk.Spec.audio_clock_no_drift := by
  intro rate ds
  rw [FrameClock.run_zero]
  exact ⟨rfl, rfl⟩

/-- Restates `FrameClock.run_eq_advance`, `FrameClock.run_eq_of_sum_eq`,
`FrameClock.wellFormed_zero` and `FrameClock.advance_wellFormed`. -/
theorem audio_clock_any_split_agrees : LeanGtk.Spec.audio_clock_any_split_agrees :=
  ⟨fun rate _ ds _ h =>
      ⟨FrameClock.run_eq_advance h rate ds, fun hs => FrameClock.run_eq_of_sum_eq h rate hs⟩,
    FrameClock.wellFormed_zero, fun rate c d => FrameClock.advance_wellFormed c rate d⟩

/-- Restates `framesDue_mono`. -/
theorem audio_frames_due_monotone : LeanGtk.Spec.audio_frames_due_monotone :=
  fun rate rem _ _ h => framesDue_mono rate rem h

/-- Restates `framesOfDuration_le_framesDue` and `framesDue_le_framesOfDuration_succ`. -/
theorem audio_frames_due_within_one_frame : LeanGtk.Spec.audio_frames_due_within_one_frame :=
  fun rate rem d h => ⟨framesOfDuration_le_framesDue rate rem d,
    framesDue_le_framesOfDuration_succ rate h d⟩

/-- Restates `durationDue_mul_add_durationRem`, `durationRem_lt`, `durationDue_add` and
`durationRem_add`. -/
theorem audio_duration_of_frames_exact : LeanGtk.Spec.audio_duration_of_frames_exact :=
  fun rate rem a b => ⟨durationDue_mul_add_durationRem rate rem a,
    fun h => durationRem_lt h rem a, durationDue_add rate rem a b, durationRem_add rate rem a b⟩

/-- Restates `framesDue_durationDue`, `framesRem_durationDue`, `durationDue_framesDue` and
`durationRem_framesDue`. -/
theorem audio_frames_duration_round_trip : LeanGtk.Spec.audio_frames_duration_round_trip :=
  ⟨fun rate _ n h => ⟨framesDue_durationDue rate h n, framesRem_durationDue rate h n⟩,
    fun _ _ d h => ⟨durationDue_framesDue h d, durationRem_framesDue h d⟩⟩

/-- Restates `framesOfDuration_durationOfFrames_le`,
`le_framesOfDuration_durationOfFrames_succ` and `durationOfFrames_framesOfDuration_le`; the
first two parts hold by definition. -/
theorem audio_whole_conversions_lose_less_than_one_frame :
    LeanGtk.Spec.audio_whole_conversions_lose_less_than_one_frame :=
  fun rate n d => ⟨rfl, rfl, framesOfDuration_durationOfFrames_le rate n,
    fun h hle => le_framesOfDuration_durationOfFrames_succ h hle n,
    durationOfFrames_framesOfDuration_le rate d⟩

/-- Restates `framesOfDuration_seconds` and `durationOfFrames_seconds`. -/
theorem audio_whole_seconds_exact : LeanGtk.Spec.audio_whole_seconds_exact :=
  fun rate k => ⟨framesOfDuration_seconds rate k, fun h => durationOfFrames_seconds h k⟩

/-- Restates `le_framesDue_iff`. -/
theorem audio_duration_until_is_least : LeanGtk.Spec.audio_duration_until_is_least :=
  fun _ rem n d h => le_framesDue_iff h rem n d

end LeanGtk.Proofs
