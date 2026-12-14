import LeanGtk.Backend.Wayland.Wire.Frame

/-! # Wayland stream guarantees (Plan.md §4.10 B-1, B-2) -/

namespace LeanGtk.Spec
open Wayland.Wire

/-- PRIMARY SPEC
B-1. A successful Wayland stream step needs strictly more bytes within
the cap or consumes one aligned, bounded message of at least eight bytes.
The sender, opcode, byte size and argument bytes agree with the input.
Exact decoding accepts precisely one complete frame. -/
def wayland_frame_progress : Prop :=
  ∀ (lim : Limits) (e : Endian) (b : ByteArray),
    (∀ start result, Frame.scan lim e b start = .ok result → Frame.Progress lim e b start result) ∧
    (∀ f, Frame.decode lim e b = .ok f → Frame.Progress lim e b 0 (.done f b.size))

/-- PRIMARY SPEC
B-2. An encoded Wayland frame has a nonzero sender and two header words
followed by the unchanged aligned arguments. The high half of the control
word counts all bytes, the low half gives the opcode. Strict decoding and
stream decoding before any suffix recover the frame in either host order. -/
def wayland_frame_roundtrip : Prop :=
  ∀ (lim : Limits) (e : Endian) (f : Frame) (b : ByteArray), Frame.encode lim e f = .ok b →
    f.header.Valid lim ∧ (f.header.fixed e).bytes.size = 8 ∧
    b = (f.header.fixed e).bytes ++ f.body ∧ b.size = f.header.size ∧
    f.header.control.toUInt16 = f.opcode ∧ f.header.control.toNat / 65536 = b.size ∧
    Frame.readHeader e b = .ok f.header ∧
    (∀ tail, Frame.scan lim e (b ++ tail) = .ok (.done f b.size)) ∧
    Frame.decode lim e b = .ok f

end LeanGtk.Spec
