import LeanGtk.Spec.Correctness.FastAudio

/-!
# Proofs of `LeanGtk.Spec.Correctness.FastAudio` (P-1)

Each theorem restates the `@[csimp]` theorem of a kernel in `Audio/Fast/`, or a range lemma
beside it.
-/

namespace LeanGtk.Proofs

open LeanGtk.Audio

/-- From `Pcm.convert_eq_convertFast`, `Pcm.toFormat_eq_toFormatFast` and
`Pcm.toChannels_eq_toChannelsFast`. -/
theorem fast_convert_eq_reference : LeanGtk.Spec.fast_convert_eq_reference :=
  ⟨fun p ch fmt => by rw [Pcm.convert_eq_convertFast],
    fun p fmt => by rw [Pcm.toFormat_eq_toFormatFast],
    fun p ch => by rw [Pcm.toChannels_eq_toChannelsFast]⟩

/-- From `Pcm.gain_eq_gainFast`. -/
theorem fast_gain_eq_reference : LeanGtk.Spec.fast_gain_eq_reference :=
  fun p g => by rw [Pcm.gain_eq_gainFast]

/-- From `Pcm.fade_eq_fadeFast`. -/
theorem fast_fade_eq_reference : LeanGtk.Spec.fast_fade_eq_reference :=
  fun φ pos p => by rw [Pcm.fade_eq_fadeFast]

/-- From `Pcm.mixFrames_eq_mixFramesFast` and `Pcm.mix_eq_mixFast`. -/
theorem fast_mix_eq_reference : LeanGtk.Spec.fast_mix_eq_reference :=
  fun s vs h => ⟨fun n => by rw [Pcm.mixFrames_eq_mixFramesFast], by rw [Pcm.mix_eq_mixFast]⟩

/-- From `Pcm.resampleChunk_eq_resampleChunkFast` and `Pcm.resample_eq_resampleFast`. -/
theorem fast_resample_eq_reference : LeanGtk.Spec.fast_resample_eq_reference :=
  ⟨fun r rate s p => by rw [Pcm.resampleChunk_eq_resampleChunkFast],
    fun lim kind rate p => by rw [Pcm.resample_eq_resampleFast]⟩

/-- From `Fast.applyGain_min`. -/
theorem fast_gain_cap : LeanGtk.Spec.fast_gain_cap := by
  intro g x h
  have e := Fast.applyGain_min g x
  unfold Fast.gainCap at e
  rw [Nat.min_eq_right h] at e
  exact e.symm

/-- From `Fast.ready_stream`. -/
theorem fast_resample_stream_stays_fast : LeanGtk.Spec.fast_resample_stream_stays_fast :=
  fun r rate hn hd s chunks hs p hp => Fast.ready_stream r rate hn hd s chunks hs p hp

end LeanGtk.Proofs
