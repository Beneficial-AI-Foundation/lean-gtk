import LeanGtk.Spec.Stability.WaylandCodec

/-! # Wayland argument proofs (Plan.md §4.10 B-1/B-2) -/

namespace LeanGtk.Proofs
open Wayland.Wire

/-- Transfer byte and descriptor progress from the two decoders. -/
theorem wayland_codec_progress : Spec.wayland_codec_progress := by
  intro lim e s b fds
  exact ⟨fun _ _ => Arguments.scan_progress,fun _ => Arguments.decode_ok⟩

/-- Combine typed readback with the exact two-word header. -/
theorem wayland_codec_roundtrip : Spec.wayland_codec_roundtrip := by
  intro lim e s args b ok
  obtain ⟨⟨f,hf,h⟩,stream,strict⟩ := Arguments.encoded ok
  obtain ⟨hv,bytes,size⟩ := Frame.encoded hf
  obtain ⟨op,len⟩ := Frame.Header.unpack hv
  exact ⟨⟨f,h,bytes,size,op.trans h.2.2.1,len.trans size.symm,
    (Frame.decode_ok (Frame.decode_encode hf)).2.1⟩,stream,strict⟩

end LeanGtk.Proofs
