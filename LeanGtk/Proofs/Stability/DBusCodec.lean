import LeanGtk.Spec.Stability.DBusCodec

/-! # D-Bus typed message proofs (Plan.md §4.10 B-1/B-2) -/

namespace LeanGtk.Proofs
open DBus.Wire

/-- Both entry points compose frame and value bounds. -/
theorem dbus_message_progress : Spec.dbus_message_progress := by
  intro lim b fds
  exact ⟨fun _ _ => Message.scan_progress,fun _ => Message.decode_ok⟩

/-- Combine typed readback with exact framing, length and padding. -/
theorem dbus_message_roundtrip : Spec.dbus_message_roundtrip := by
  intro lim m fds b ok
  obtain ⟨⟨f,hf,rep⟩,stream,strict⟩ := Message.encoded ok
  obtain ⟨hv,bytes,size⟩ := Frame.encoded hf
  obtain ⟨pad,aligned,_⟩ := f.header.aligned
  exact ⟨⟨f,rep,hv,bytes,pad,aligned,size,(Frame.decode_ok (Frame.decode_encode hf)).2.1⟩,
    stream,strict⟩

end LeanGtk.Proofs
