import LeanGtk.Spec.Stability.Wav

/-! # Proofs of `LeanGtk.Spec.Stability.Wav` (Plan.md §4.15 M-4) -/

namespace LeanGtk.Proofs
open Audio Audio.Wav

/-- Restates `Wav.decode_of_size_gt` and `Wav.decode_ok`; the frame count is the invariant
of `Pcm`. -/
theorem wav_decode_bounded : Spec.wav_decode_bounded := by
  intro lim b
  refine ⟨decode_of_size_gt, fun clip h => ?_⟩
  obtain ⟨hl, hv, offset, h20, hin, _⟩ := decode_ok h
  exact ⟨hl, by omega, hv.1, hv.2, clip.size_eq_frames_channels_width⟩

/-- Restates `Wav.decode_ok`. -/
theorem wav_clip_is_a_data_chunk : Spec.wav_clip_is_a_data_chunk := by
  intro lim b clip h
  obtain ⟨_, _, h⟩ := decode_ok h
  exact h

/-- Restates `Wav.decodeCounted_fst` and `Wav.decodeCounted_snd`. -/
theorem wav_decode_work_bounded : Spec.wav_decode_work_bounded :=
  fun lim b => ⟨decodeCounted_fst lim b, decodeCounted_snd lim b⟩

/-- Restates `Wav.decode_skip`. -/
theorem wav_unknown_chunks_skipped : Spec.wav_unknown_chunks_skipped :=
  fun _ _ _ _ clip h1 h2 hl hs => decode_skip h1 h2 hl (by omega) clip

/-- Restates `Wav.encode_eq_ok_iff`, `Wav.decode_encode`, `Wav.size_layout` and
`Wav.extract_layout`. -/
theorem wav_roundtrip : Spec.wav_roundtrip := by
  intro lim clip
  constructor
  · simp only [encode_eq_ok_iff, exists_and_left, exists_eq, and_true]
    unfold Encodable Audio.Spec.Valid minRate encodedSize Audio.Spec.frameBytes
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4, h5⟩
      exact ⟨h1, h2, h3, by omega, by omega⟩
    · rintro ⟨h1, h2, h3, h4, h5⟩
      exact ⟨⟨h1, h2⟩, h3, by omega, by omega⟩
  · intro b h
    obtain ⟨_, rfl⟩ := (encode_eq_ok_iff ..).mp h
    exact ⟨decode_encode h, size_layout clip, extract_layout clip⟩

/-- Restates `Wav.layout_eq_riff`. -/
theorem wav_canonical_layout : Spec.wav_canonical_layout := by
  intro lim clip b h
  rw [((encode_eq_ok_iff ..).mp h).2, layout_eq_riff]

end LeanGtk.Proofs
