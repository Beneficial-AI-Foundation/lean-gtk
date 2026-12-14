import LeanGtk.Spec.Stability.DBusFrame

/-! # Bounds and round trips for raw D-Bus frames (Plan.md §4.10 B-1, B-2) -/

namespace LeanGtk.Proofs
open DBus.Wire

/-- Both entry points use the same checked cursor and length arithmetic. -/
theorem dbus_frame_progress : Spec.dbus_frame_progress := by
  intro lim b
  exact ⟨fun _ _ => Frame.scan_progress,fun _ => Frame.decode_ok⟩

/-- Use the prefix readback and the checked slices at their exact offsets. -/
theorem dbus_frame_roundtrip : Spec.dbus_frame_roundtrip := by
  intro lim f b ok
  obtain ⟨hv,eq,sz⟩ := Frame.encoded ok
  obtain ⟨pad,aligned,zeros⟩ := f.header.aligned
  have decoded := Frame.decode_encode ok
  have read := (Frame.decode_ok decoded).2.1
  exact ⟨hv,Frame.fixed_size _,eq,pad,aligned,zeros,sz,read,Frame.scan_encode ok,decoded⟩

end LeanGtk.Proofs
