import LeanGtk.Spec.Stability.WaylandFrame

/-! # Wayland stream proofs (Plan.md §4.10 B-1, B-2) -/

namespace LeanGtk.Proofs
open Wayland.Wire

/-- The header check bounds the complete and incremental decoders. -/
theorem wayland_frame_progress : Spec.wayland_frame_progress := by
  intro lim e b
  exact ⟨fun _ _ => Frame.scan_progress,fun _ => Frame.decode_ok⟩

/-- Packing is exact and the stream reader stops at the declared size. -/
theorem wayland_frame_roundtrip : Spec.wayland_frame_roundtrip := by
  intro lim e f b ok
  obtain ⟨hv,eq,sz⟩ := Frame.encoded ok
  obtain ⟨op,len⟩ := Frame.Header.unpack hv
  have dec := Frame.decode_encode ok
  exact ⟨hv,Frame.fixed_size ..,eq,sz,op,len.trans sz.symm,(Frame.decode_ok dec).2.1,
    Frame.scan_encode ok,dec⟩

end LeanGtk.Proofs
