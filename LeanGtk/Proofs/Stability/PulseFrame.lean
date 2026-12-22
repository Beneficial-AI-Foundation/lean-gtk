import LeanGtk.Spec.Stability.PulseFrame

/-! # Bounds and round trips for sound-server frames (Plan.md §4.15 M-6; §4.10 B-1, B-2) -/

namespace LeanGtk.Proofs
open Pulse.Wire

/-- The scanner and the strict decoder share one checked cursor and one validation of the
descriptor; restates `Frame.scan_progress`, `Frame.scan_oversized` and `Frame.decode_ok`. -/
theorem pulse_frame_progress : Spec.pulse_frame_progress := by
  intro lim b
  refine ⟨fun _ _ h => Frame.scan_progress h, fun _ _ _ h => Frame.scan_progress h, ?_, ?_⟩
  · intro start hs
    obtain ⟨d, rd⟩ := Frame.readDescriptor_ok hs
    exact ⟨d, rd, Frame.scan_oversized hs rd⟩
  · intro f h
    obtain ⟨d, rd, acc, len, cap, next, _, _, pay⟩ := Frame.decode_ok h
    rw [Nat.zero_add] at next pay
    exact ⟨d, rd, acc, len, cap, next, pay⟩

/-- Uses the descriptor readback and the exact payload slice; restates `Frame.encoded`,
`Frame.encode_valid`, `Frame.scan_encode_at` and `Frame.decode_encode`. -/
theorem pulse_frame_roundtrip : Spec.pulse_frame_roundtrip := by
  intro lim
  refine ⟨Frame.encodeControl_eq lim, Frame.encodeAudio_eq lim, fun f => ⟨⟨?_, ?_⟩, ?_⟩⟩
  · intro hv
    exact ⟨_, Frame.encode_valid hv⟩
  · rintro ⟨b, ok⟩
    exact (Frame.encoded ok).1
  · intro b ok
    obtain ⟨hv, eq, sz⟩ := Frame.encoded ok
    have decoded := Frame.decode_encode ok
    obtain ⟨d, rd, _, _, _, _, _, _, _⟩ := Frame.decode_ok decoded
    have read : Frame.readDescriptor b = .ok f.descriptor := by
      have := Frame.read_fixed f.descriptor ByteArray.empty f.payload
      rw [ByteArray.empty_append, ByteArray.size_empty, ← eq] at this
      exact this
    exact ⟨Frame.fixed_size _, eq, sz, Frame.descriptor_length hv, read,
      Frame.scan_encode_at ok, Frame.scan_encode ok, decoded⟩

end LeanGtk.Proofs
