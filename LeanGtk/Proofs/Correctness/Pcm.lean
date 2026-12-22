import LeanGtk.Spec.Correctness.Pcm

/-!
# Proofs of `LeanGtk.Spec.Correctness.Pcm` (M-1)

Each theorem restates lemmas proved next to the code in `Audio/Pcm.lean` and
`Audio/Convert.lean`. The range `−32768 … 32767` in the statements is
`Audio.Sample.InRange` unfolded, `max (-32768) (min 32767 x)` is `Audio.Sample.clamp x`, and
`(l + r) / 2` is `Audio.mixDown l r`.
-/

namespace LeanGtk.Proofs

open LeanGtk LeanGtk.Audio

/-- Restates `Sample.encodeU8_decodeU8`, `Sample.decodeU8_inRange` and
`Sample.decodeU8_encodeU8`. -/
theorem pcm_u8_sample_round_trip : LeanGtk.Spec.pcm_u8_sample_round_trip := by
  refine ⟨fun b => ⟨rfl, Sample.decodeU8_inRange b, Sample.encodeU8_decodeU8 b⟩, ?_⟩
  intro x h1 h2
  have hc : Sample.clamp x = x := Sample.clamp_of_inRange ⟨h1, h2⟩
  rw [Sample.decodeU8_encodeU8, hc]
  exact ⟨rfl, fun h => by omega⟩

/-- Restates `Sample.encodeS16Lo_decodeS16`, `Sample.encodeS16Hi_decodeS16`,
`Sample.decodeS16_inRange` and `Sample.decodeS16_encodeS16`. -/
theorem pcm_s16le_sample_round_trip : LeanGtk.Spec.pcm_s16le_sample_round_trip := by
  refine ⟨fun lo hi => ⟨Sample.encodeS16Lo_decodeS16 lo hi, Sample.encodeS16Hi_decodeS16 lo hi,
    Sample.decodeS16_inRange lo hi, ?_⟩, ?_⟩
  · simp only [Sample.decodeS16]
    split <;> omega
  · intro x h1 h2
    rw [Sample.decodeS16_encodeS16]
    exact Sample.clamp_of_inRange ⟨h1, h2⟩

/-- By the definition of `SampleFormat.quantize`, and `Pcm.samples_ofSamples`. -/
theorem pcm_encoding_saturates : LeanGtk.Spec.pcm_encoding_saturates :=
  ⟨fun _ => rfl, fun _ => rfl, Pcm.samples_ofSamples⟩

/-- Restates `Pcm.size_eq_frames_channels_width`, `Pcm.length_samples` and
`Pcm.inRange_of_mem_samples`. -/
theorem pcm_buffer_sizes_and_range : LeanGtk.Spec.pcm_buffer_sizes_and_range :=
  fun p => ⟨p.size_eq_frames_channels_width, p.length_samples, p.inRange_of_mem_samples⟩

/-- Restates `Pcm.ofSamples_samples` and `Pcm.ext_samples`. -/
theorem pcm_decode_then_encode_is_identity : LeanGtk.Spec.pcm_decode_then_encode_is_identity :=
  ⟨fun p _ => p.ofSamples_samples, fun _ _ hs h => Pcm.ext_samples hs h⟩

/-- Restates `Pcm.samples_ofSamples_of_carries` and `Pcm.frames_ofSamples`. -/
theorem pcm_encode_then_decode_is_identity : LeanGtk.Spec.pcm_encode_then_decode_is_identity :=
  fun s xs h hx =>
    ⟨Pcm.samples_ofSamples_of_carries s xs h hx, rfl, Pcm.frames_ofSamples s xs h⟩

/-- Restates `Pcm.toList_bytes` and `SampleFormat.encodeList_cons`. -/
theorem pcm_byte_layout : LeanGtk.Spec.pcm_byte_layout :=
  ⟨Pcm.toList_bytes, fun _ => rfl, fun x xs => SampleFormat.encodeList_cons .u8 x xs,
    fun x xs => SampleFormat.encodeList_cons .s16le x xs⟩

/-- Restates `Pcm.sample_eq_getD`, `Pcm.sample_of_channel_ge`, `Pcm.sample_of_frame_ge` and
`Pcm.sample_inRange`. -/
theorem pcm_sample_access : LeanGtk.Spec.pcm_sample_access :=
  fun p f c => ⟨fun hc => p.sample_eq_getD f hc, fun hc => Pcm.sample_of_channel_ge f hc,
    fun hf => Pcm.sample_of_frame_ge c hf, p.sample_inRange f c⟩

/-- Restates `Pcm.ofBytes_eq_ok_iff`, `Pcm.ofBytes_of_size_gt` and
`Pcm.ofBytes_of_partial`. -/
theorem pcm_checked_constructor : LeanGtk.Spec.pcm_checked_constructor :=
  fun lim kind s b =>
    ⟨Pcm.ofBytes_eq_ok_iff lim kind s b, fun h => Pcm.ofBytes_of_size_gt s h,
      fun hle h => ⟨_, Pcm.ofBytes_of_partial hle h⟩⟩

/-- Restates `Pcm.frames_append`, `Pcm.samples_append`, `Pcm.frames_take`, `Pcm.frames_drop`,
`Pcm.samples_take`, `Pcm.samples_drop`, `Pcm.take_append_drop`, `Pcm.frames_extract` and
`Pcm.samples_extract`. -/
theorem pcm_append_and_slices : LeanGtk.Spec.pcm_append_and_slices :=
  ⟨fun p q h => ⟨rfl, p.frames_append q h, p.samples_append q h⟩,
    fun p n => ⟨p.frames_take n, p.frames_drop n, p.samples_take n, p.samples_drop n,
      fun h => p.take_append_drop n h⟩,
    fun p a b => ⟨rfl, p.frames_extract a b, p.samples_extract a b⟩⟩

/-- Restates `Pcm.frames_silence`, `Pcm.samples_silence`, `toList_fillBytes`,
`Pcm.frames_empty` and `Pcm.samples_empty`. -/
theorem pcm_silence : LeanGtk.Spec.pcm_silence := by
  intro s n
  refine ⟨rfl, Pcm.frames_silence s n, Pcm.samples_silence s n, ?_, Pcm.frames_empty s,
    Pcm.samples_empty s⟩
  show (fillBytes (s.bytesOfFrames n) s.format.silenceByte).data.toList = _
  rw [toList_fillBytes, Audio.Spec.bytesOfFrames_eq]
  cases s.format <;> rfl

/-- Restates `Pcm.frames_ofFn`, `Pcm.sample_ofFn`, `Pcm.frames_map`, `Pcm.samples_map` and
`Pcm.map_eq_self`. -/
theorem pcm_tabulate_and_map : LeanGtk.Spec.pcm_tabulate_and_map :=
  ⟨fun s n g => ⟨rfl, Pcm.frames_ofFn s n g, fun _ _ hf hc => Pcm.sample_ofFn g hf hc⟩,
    fun g p => ⟨rfl, Pcm.frames_map g p, Pcm.samples_map g p, fun h => Pcm.map_eq_self h⟩⟩

/-- Restates `Pcm.frames_convert` and `Pcm.size_convert`. -/
theorem pcm_convert_keeps_frames : LeanGtk.Spec.pcm_convert_keeps_frames :=
  fun ch fmt p => ⟨rfl, Pcm.frames_convert ch fmt p, Pcm.size_convert ch fmt p⟩

/-- Restates `Pcm.convert_self`. -/
theorem pcm_convert_same_is_identity : LeanGtk.Spec.pcm_convert_same_is_identity :=
  fun p => ⟨p.convert_self, p.toFormat_self, p.toChannels_self⟩

/-- Restates `Pcm.toFormat_s16le_toFormat_u8`, `Pcm.samples_toFormat_s16le` and
`Pcm.toFormat_s16le_toFormat`. -/
theorem pcm_widen_then_narrow_is_identity : LeanGtk.Spec.pcm_widen_then_narrow_is_identity :=
  ⟨fun _ h => Pcm.toFormat_s16le_toFormat_u8 h, Pcm.samples_toFormat_s16le,
    Pcm.toFormat_s16le_toFormat⟩

/-- Restates `Pcm.samples_toFormat_u8_toFormat_s16le` (with the saturation removed, since
every sample of a buffer is in range), `Pcm.toFormat_u8_toFormat_s16le` and
`Pcm.toFormat_s16le_toFormat_u8`. -/
theorem pcm_narrow_then_widen_drops_low_byte :
    LeanGtk.Spec.pcm_narrow_then_widen_drops_low_byte := by
  refine ⟨fun p => ?_, fun x => by omega, fun p h hx => Pcm.toFormat_u8_toFormat_s16le h hx,
    fun q h => by rw [Pcm.toFormat_s16le_toFormat_u8 h]⟩
  rw [Pcm.samples_toFormat_u8_toFormat_s16le]
  apply List.map_congr_left
  intro x hx
  show Sample.clamp x / 256 * 256 = x / 256 * 256
  rw [Sample.clamp_of_inRange (p.inRange_of_mem_samples x hx)]

/-- Restates `Pcm.toChannels_stereo_toChannels_mono` and `Pcm.sample_toChannels_stereo`. -/
theorem pcm_mono_stereo_mono_is_identity : LeanGtk.Spec.pcm_mono_stereo_mono_is_identity :=
  ⟨fun _ h => Pcm.toChannels_stereo_toChannels_mono h,
    fun _ _ _ h hf hc => Pcm.sample_toChannels_stereo h hf hc⟩

/-- Restates `Pcm.sample_toChannels_mono`, `Pcm.sample_toChannels_mono_s16le`,
`mixDown_floor`, `mixDown_exact`, `mixDown_between` and `mixDown_inRange`. -/
theorem pcm_stereo_to_mono_is_floor_average :
    LeanGtk.Spec.pcm_stereo_to_mono_is_floor_average := by
  refine ⟨fun p f h hf => ⟨fun hfmt => Pcm.sample_toChannels_mono_s16le h hfmt hf, fun hfmt => ?_⟩,
    fun l r => ⟨mixDown_floor l r, fun h => mixDown_exact h, mixDown_between l r,
      fun h1 h2 h3 h4 => mixDown_inRange ⟨h1, h2⟩ ⟨h3, h4⟩⟩⟩
  rw [Pcm.sample_toChannels_mono h hf, hfmt]
  show Sample.clamp (mixDown (p.sample f 0) (p.sample f 1)) / 256 * 256 = _
  rw [Sample.clamp_of_inRange (mixDown_inRange (p.sample_inRange _ _) (p.sample_inRange _ _))]
  rfl

/-- Restates `Pcm.convert_append` and `Pcm.convert_silence`. -/
theorem pcm_convert_commutes_with_append : LeanGtk.Spec.pcm_convert_commutes_with_append :=
  ⟨fun ch fmt p q h h' => Pcm.convert_append ch fmt p q h h',
    fun ch fmt s n => Pcm.convert_silence ch fmt s n⟩

end LeanGtk.Proofs
