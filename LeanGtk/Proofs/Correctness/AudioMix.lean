import LeanGtk.Spec.Correctness.AudioMix

/-!
# Proofs of `LeanGtk.Spec.Correctness.AudioMix` (M-2)

Each theorem restates lemmas proved next to the code in `Audio/Gain.lean` and
`Audio/Mix.lean`. In the statements `max (-32768) (min 32767 x)` is `Audio.Sample.clamp x`
and 65536 is `Audio.unityGain`.
-/

namespace LeanGtk.Proofs

open LeanGtk LeanGtk.Audio

/-- By the definition of `applyGain`, `applyGain_inRange` and `Pcm.sample_gain`. -/
theorem audio_gain_never_wraps : LeanGtk.Spec.audio_gain_never_wraps :=
  ⟨fun g x => ⟨rfl, applyGain_inRange g x⟩,
    fun g p => ⟨rfl, p.frames_gain g, fun f c => p.sample_gain g f c⟩⟩

/-- Restates `applyGain_unity` and `Pcm.gain_unity`. -/
theorem audio_gain_unity_is_identity : LeanGtk.Spec.audio_gain_unity_is_identity :=
  ⟨fun _ h1 h2 => applyGain_unity ⟨h1, h2⟩,
    fun p => ⟨p.gain_unity, congrArg Pcm.bytes p.gain_unity⟩⟩

/-- Restates `Pcm.gain_zero`, with the bytes of `Pcm.silence`, and `Pcm.gain_silence`. -/
theorem audio_gain_zero_is_silence : LeanGtk.Spec.audio_gain_zero_is_silence := by
  refine ⟨fun p => ⟨p.gain_zero, ?_⟩, Pcm.gain_silence⟩
  rw [p.gain_zero]
  show (fillBytes _ _).data.toList = _
  rw [toList_fillBytes, Audio.Spec.bytesOfFrames_eq]
  cases p.spec.format <;> rfl

/-- Restates `applyGain_of_le_unity` and `scaled_between`. -/
theorem audio_gain_at_most_unity_in_range : LeanGtk.Spec.audio_gain_at_most_unity_in_range := by
  intro g x hg h1 h2
  have e := applyGain_of_le_unity hg ⟨h1, h2⟩
  have hr := applyGain_inRange g x
  have hb := scaled_between hg x
  rw [e] at hr ⊢
  exact ⟨rfl, hr, hb⟩

/-- Restates `applyGain_mono_sample`, `applyGain_mono_gain` and `applyGain_anti_gain`. -/
theorem audio_gain_monotone : LeanGtk.Spec.audio_gain_monotone :=
  ⟨fun g _ _ h => applyGain_mono_sample g h,
    fun _ _ _ h => ⟨applyGain_mono_gain h, applyGain_anti_gain h⟩⟩

/-- Restates `Pcm.gain_append`, `Pcm.gain_take` and `Pcm.gain_drop`. -/
theorem audio_gain_commutes_with_chunks : LeanGtk.Spec.audio_gain_commutes_with_chunks :=
  ⟨Pcm.gain_append, fun g p n => ⟨p.gain_take g n, p.gain_drop g n⟩⟩

/-- Restates `Fade.gainAt_mono`, `Fade.gainAt_anti` and `Fade.gainAt_between`. -/
theorem audio_fade_monotone : LeanGtk.Spec.audio_fade_monotone :=
  fun φ => ⟨fun h _ _ => Fade.gainAt_mono h, fun h _ _ => Fade.gainAt_anti h, φ.gainAt_between⟩

/-- Restates `Fade.gainAt_of_le` and `Fade.gainAt_eq_target_iff`. -/
theorem audio_fade_reaches_target_at_last_frame :
    LeanGtk.Spec.audio_fade_reaches_target_at_last_frame :=
  fun φ => ⟨fun _ => Fade.gainAt_of_le (by omega), fun _ _ => Fade.gainAt_of_le (by omega),
    fun hne i hi h => by have := (Fade.gainAt_eq_target_iff hne i).mp h; omega,
    fun _ _ => Fade.gainAt_of_le (by omega)⟩

/-- Restates `Fade.gainAt_up` and `Fade.gainAt_down`; at the last frame the whole distance
is gone. -/
theorem audio_fade_is_a_line : LeanGtk.Spec.audio_fade_is_a_line := by
  intro φ i hi
  by_cases h : i + 1 < φ.frames
  · exact ⟨Fade.gainAt_up h, Fade.gainAt_down h⟩
  · have e : i + 1 = φ.frames := by omega
    rw [Fade.gainAt_of_le (by omega), e, Nat.mul_div_cancel _ (by omega),
      Nat.mul_div_cancel _ (by omega)]
    omega

/-- Restates `Pcm.sample_fade` and `Pcm.fade_of_le`. -/
theorem audio_fade_scales_each_frame : LeanGtk.Spec.audio_fade_scales_each_frame :=
  fun φ pos p => ⟨rfl, p.frames_fade φ pos, fun f c => p.sample_fade φ pos f c,
    fun h => Pcm.fade_of_le h p⟩

/-- Restates `Pcm.fade_append`, `Pcm.fade_take` and `Pcm.fade_drop`. -/
theorem audio_fade_commutes_with_chunks : LeanGtk.Spec.audio_fade_commutes_with_chunks :=
  ⟨Pcm.fade_append, fun φ pos p n => ⟨p.fade_take φ pos n, p.fade_drop φ pos n⟩⟩

/-- Restates `mixSamples_eq`, `mixSamples_nil` and `mixSamples_singleton`. -/
theorem audio_mix_is_exact_sum_saturated_once :
    LeanGtk.Spec.audio_mix_is_exact_sum_saturated_once :=
  ⟨fun xs => ⟨mixSamples_eq xs, mixSamples_inRange xs,
      fun h1 h2 => (mixSamples_eq xs).trans (Sample.clamp_of_inRange ⟨h1, h2⟩)⟩,
    mixSamples_nil, fun _ h1 h2 => mixSamples_singleton ⟨h1, h2⟩⟩

/-- Restates `Pcm.sample_mixFrames`, `mixTotal_eq` and `mixLevel_eq_mixSamples`. -/
theorem audio_mix_of_voices : LeanGtk.Spec.audio_mix_of_voices := by
  intro s n vs h
  refine ⟨rfl, Pcm.frames_mixFrames s n vs h, fun f c hf hc => ⟨?_, fun hu => ?_⟩⟩
  · rw [Pcm.sample_mixFrames h hf hc, mixLevel, mixTotal_eq]; rfl
  · rw [Pcm.sample_mixFrames h hf hc, mixLevel_eq_mixSamples hu, mixSamples_eq]; rfl

/-- Restates `mixSamples_perm`, `Pcm.mixFrames_perm` and `Pcm.mix_perm`. -/
theorem audio_mix_order_independent : LeanGtk.Spec.audio_mix_order_independent :=
  ⟨fun _ _ => mixSamples_perm,
    fun _ n _ _ h h' hp => ⟨Pcm.mixFrames_perm n hp h h', Pcm.mix_perm hp h h'⟩⟩

/-- Restates `Pcm.mixFrames_nil`, `Pcm.mix_singleton` and `Pcm.gain_unity`. -/
theorem audio_mix_empty_and_single : LeanGtk.Spec.audio_mix_empty_and_single :=
  ⟨Pcm.mixFrames_nil, fun _ v h => ⟨Pcm.mix_singleton v h, fun hg => by
    rw [Pcm.mix_singleton v h, hg]; exact v.pcm.gain_unity⟩⟩

/-- Restates `mixLevel_filter` and `longest_le_iff`. -/
theorem audio_mix_unequal_lengths : LeanGtk.Spec.audio_mix_unequal_lengths := by
  refine ⟨fun s n vs h f c hf hc => ?_, fun s vs h m => ?_⟩
  · rw [Pcm.sample_mixFrames h hf hc, mixLevel_filter, mixLevel, mixTotal_eq]; rfl
  · rw [Pcm.frames_mix]; exact longest_le_iff vs m

/-- Restates `Pcm.mixFrames_add`. -/
theorem audio_mix_commutes_with_chunks : LeanGtk.Spec.audio_mix_commutes_with_chunks :=
  fun _ a b _ h h' e => Pcm.mixFrames_add a b h h' e

end LeanGtk.Proofs
