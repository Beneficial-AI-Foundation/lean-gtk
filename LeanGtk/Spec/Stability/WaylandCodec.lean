import LeanGtk.Backend.Wayland.Wire.Arguments

/-! # Wayland argument guarantees (Plan.md §4.10 B-1/B-2) -/

namespace LeanGtk.Spec
open Wayland.Wire

/-- PRIMARY SPEC
B-1. A successful typed Wayland stream step needs strictly more bounded
bytes or descriptors, or consumes a bounded frame of at least eight
bytes and exactly the schema's ordered slots. The argument reader
exhausts the body and matches the object and opcode. Strict decoding
also exhausts the supplied bytes and descriptor count. -/
def wayland_codec_progress : Prop :=
  ∀ (lim : Limits) (e : Endian) (s : Schema) (b : ByteArray) (fds : Nat),
    (∀ start result, Arguments.scan lim e s b start fds = .ok result →
      Arguments.Progress lim e s b start fds result) ∧
    (∀ args, Arguments.decode lim e s b fds = .ok args →
      Arguments.Progress lim e s b 0 fds (.done args b.size fds))

/-- PRIMARY SPEC
B-2. Every encoded Wayland request has the specified object and opcode,
the actual aligned byte length and ordered descriptor slots. The exact
decoder recovers the arguments. Appending bytes and queuing additional
descriptors leave the first decoded request and its extent unchanged. -/
def wayland_codec_roundtrip : Prop :=
  ∀ (lim : Limits) (e : Endian) (s : Schema) (args : List Arg) (b : ByteArray),
    Arguments.encode lim e s args = .ok b →
    (∃ f : Frame, Arguments.Consumed lim e s f args ∧ b = (f.header.fixed e).bytes ++ f.body ∧
      b.size = f.header.size ∧ f.header.control.toUInt16 = s.opcode ∧
      f.header.control.toNat / 65536 = b.size ∧ Frame.readHeader e b = .ok f.header) ∧
    (∀ tail extra, Arguments.scan lim e s (b ++ tail) 0 (s.slots+extra) =
      .ok (.done args b.size s.slots)) ∧ Arguments.decode lim e s b s.slots = .ok args

end LeanGtk.Spec
