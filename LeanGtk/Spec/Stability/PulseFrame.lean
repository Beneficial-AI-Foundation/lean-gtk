import LeanGtk.Backend.Pulse.Wire.Frame

/-!
# Sound-server framing guarantees (Plan.md §4.15 M-6; §4.10 B-1, B-2)

M-6 for the framing layer of the sound-server client: the 20-byte descriptor and the payload
it announces (`docs/sound-protocol.md`, section 4). The tagged values inside a control
payload have their own group (`Stability/PulseValue`, task 20.10b).
-/

namespace LeanGtk.Spec
open Pulse.Wire

/-- PRIMARY SPEC
M-6 for framing, the total and bounded half (B-1). For every set of limits, every byte
array and every start offset, a successful step of the sound-server frame scanner is one of
two things. Either it asks for more input: then the start is inside the buffer, the offset it
asks for is beyond the end of the buffer, is at least a whole 20-byte descriptor after the
start, and is never further than the descriptor plus `Limits.audioReply` bytes. Or it
returns one frame: then the five descriptor words at the start were read from the buffer and
accepted (a length that is not zero, at most `Limits.audioReply` and at most the protocol's
16 MiB; flags zero on a control packet, exactly a seek mode on an audio packet), the length
word equals the payload size, the payload is exactly the buffer's bytes between the
descriptor and the returned offset, and the returned offset is more than 20 bytes after the
start and not beyond the end of the buffer. So the scanner never reads past its input and
never accepts more than `Limits.audioReply` payload bytes per frame. A length above
`Limits.audioReply` is refused with that limit named as soon as the 20 descriptor bytes are
there, whatever follows. The strict decoder gives the same guarantees and consumes the whole
buffer. -/
def pulse_frame_progress : Prop :=
  ∀ (lim : Limits) (b : ByteArray),
    (∀ (start n : Nat), Frame.scan lim b start = .ok (.need n) →
      start ≤ b.size ∧ b.size < n ∧ start + 20 ≤ n ∧ n ≤ start + 20 + lim.audioReply) ∧
    (∀ (start : Nat) (f : Frame) (next : Nat), Frame.scan lim b start = .ok (.done f next) →
      ∃ d : Descriptor, Frame.readDescriptor b start = .ok d ∧ d.Accepts lim f.head ∧
        d.length.toNat = f.payload.size ∧ f.payload.size ≤ lim.audioReply ∧
        next = start + 20 + f.payload.size ∧ start + 20 < next ∧ next ≤ b.size ∧
        f.payload = b.extract (start + 20) next) ∧
    (∀ (start : Nat), start + 20 ≤ b.size →
      ∃ d : Descriptor, Frame.readDescriptor b start = .ok d ∧
        (lim.audioReply < d.length.toNat → Frame.scan lim b start =
          .error (.limitExceeded .audioReply d.length.toNat lim.audioReply))) ∧
    (∀ (f : Frame), Frame.decode lim b = .ok f →
      ∃ d : Descriptor, Frame.readDescriptor b 0 = .ok d ∧ d.Accepts lim f.head ∧
        d.length.toNat = f.payload.size ∧ f.payload.size ≤ lim.audioReply ∧
        b.size = 20 + f.payload.size ∧ f.payload = b.extract 20 b.size)

/-- PRIMARY SPEC
M-6 for framing, the well-formed half (B-2). For every set of limits, the sound-server frame
encoder succeeds exactly on valid frames: a control packet, or an audio packet whose channel
is not the control marker, with a payload that is not empty, at most 64 KiB and at most
`Limits.audioReply`. The control-packet and audio-packet encoders are this encoder. Every
encoding is a 20-byte descriptor followed by the unchanged payload; the descriptor's length
word equals the payload size and the descriptor reads back word for word. Scanning the
encoding recovers exactly the frame and the offset just after it, after any prefix and before
any suffix, so two frames back to back are read one after the other; the strict decoder
recovers the frame from the encoded bytes alone. -/
def pulse_frame_roundtrip : Prop :=
  ∀ (lim : Limits),
    (∀ (payload : ByteArray),
      Frame.encodeControl lim payload = Frame.encode lim (.control payload)) ∧
    (∀ (channel : UInt32) (data : ByteArray) (offset : UInt64) (seek : Seek),
      Frame.encodeAudio lim channel data offset seek =
        Frame.encode lim (.audio channel offset seek data)) ∧
    ∀ (f : Frame),
      (f.Valid lim ↔ ∃ b, Frame.encode lim f = .ok b) ∧
      ∀ (b : ByteArray), Frame.encode lim f = .ok b →
        f.descriptor.fixed.bytes.size = 20 ∧
        b = f.descriptor.fixed.bytes ++ f.payload ∧
        b.size = 20 + f.payload.size ∧
        f.descriptor.length.toNat = f.payload.size ∧
        Frame.readDescriptor b = .ok f.descriptor ∧
        (∀ (pre tail : ByteArray),
          Frame.scan lim (pre ++ b ++ tail) pre.size = .ok (.done f (pre.size + b.size))) ∧
        (∀ (tail : ByteArray), Frame.scan lim (b ++ tail) = .ok (.done f b.size)) ∧
        Frame.decode lim b = .ok f

end LeanGtk.Spec
