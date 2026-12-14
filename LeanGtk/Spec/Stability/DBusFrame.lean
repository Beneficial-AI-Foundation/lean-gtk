import LeanGtk.Backend.DBus.Wire.Frame

/-! # D-Bus raw message framing (Plan.md §4.10 B-1, B-2) -/

namespace LeanGtk.Spec
open DBus.Wire

/-- PRIMARY SPEC
B-1. Stream framing either requests strictly more input within the per-message
limit or consumes exactly one bounded message, including at least its sixteen
fixed bytes. The decoded lengths, variable sections and zero alignment padding
agree with the input. Strict decoding consumes the entire buffer. -/
def dbus_frame_progress : Prop :=
  ∀ (lim : Limits) (b : ByteArray),
    (∀ (start : Nat) (s : Frame.Scan), Frame.scan lim b start = .ok s →
      Frame.Progress lim b start s) ∧
    (∀ (f : Frame), Frame.decode lim b = .ok f → Frame.Progress lim b 0 (.done f b.size))

/-- PRIMARY SPEC
B-2. Every encoded D-Bus frame has a sixteen-byte fixed header in the
requested order, a nonzero type and serial, exact field and body byte counts,
and fewer than eight zero bytes before the aligned body. It respects protocol
and local caps. A stream reader recovers the frame before any suffix and
the exact decoder recovers it from the encoded bytes alone. -/
def dbus_frame_roundtrip : Prop :=
  ∀ (lim : Limits) (f : Frame) (b : ByteArray), Frame.encode lim f = .ok b →
    f.header.Valid lim ∧ f.header.fixed.bytes.size = 16 ∧
    b = f.header.fixed.bytes ++ f.fields ++ f.header.zeros ++ f.body ∧
    f.header.pad < 8 ∧ f.header.offset % 8 = 0 ∧ f.header.zeros.size = f.header.pad ∧
    b.size = f.header.size ∧ Frame.readHeader b = .ok f.header ∧
    (∀ tail, Frame.scan lim (b ++ tail) = .ok (.done f b.size)) ∧
    Frame.decode lim b = .ok f

end LeanGtk.Spec
