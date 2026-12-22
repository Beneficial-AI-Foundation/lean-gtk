import LeanGtk.Backend.DBus.Wire.Message

/-! # D-Bus message guarantees (Plan.md §4.10 B-1/B-2) -/

namespace LeanGtk.Spec
open DBus.Wire

/-- PRIMARY SPEC
B-1. The D-Bus stream decoder requests strictly more bytes within the
frame cap or consumes a complete bounded frame of at least sixteen bytes.
The message has the required fields, exact descriptor count, in-range
indices, and an exact body decoded from the header signature. Strict
decoding consumes the entire input. -/
def dbus_message_progress : Prop :=
  ∀ (lim : Limits) (b : ByteArray) (fds : Nat),
    (∀ start s, Message.scan lim b start fds = .ok s → Message.Progress lim fds b start s) ∧
    (∀ m, Message.decode lim b fds = .ok m → Message.Progress lim fds b 0 (.done m b.size))

/-- PRIMARY SPEC
B-2. Every encoded D-Bus message carries its own kind, flags, serial,
header fields and typed arguments. Its lengths and zero padding match
the payload. Strict decoding and stream decoding before an arbitrary
suffix recover that message with the same descriptor count. -/
def dbus_message_roundtrip : Prop :=
  ∀ (lim : Limits) (m : Message) (fds : Nat) (b : ByteArray),
    Message.encode lim m fds = .ok b →
    (∃ f : Frame, Message.Represents lim fds f m ∧ f.header.Valid lim ∧
      b = f.header.fixed.bytes ++ f.fields ++ f.header.zeros ++ f.body ∧
      f.header.pad < 8 ∧ f.header.offset % 8 = 0 ∧ b.size = f.header.size ∧
      Frame.readHeader b = .ok f.header) ∧
    (∀ tail, Message.scan lim (b ++ tail) 0 fds = .ok (.done m b.size)) ∧
    Message.decode lim b fds = .ok m

end LeanGtk.Spec
