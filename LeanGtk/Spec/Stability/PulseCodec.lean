import LeanGtk.Backend.Pulse.Wire.RequestModel

/-!
# Sound-server request guarantees (Plan.md §4.15 M-6; §4.10 B-2)

M-6 for everything the sound client sends (`docs/sound-protocol.md`, section 6): control
requests with their tags, and audio data. Frames and tagged values have their own groups
(`Stability/PulseFrame`, `Stability/PulseValue`); server messages are in
`Stability/PulseMessage`. Which requests exist at all is `Privacy/AudioFootprint` (M-9).
-/

namespace LeanGtk.Spec
open Pulse.Wire

/-- PRIMARY SPEC
M-6 for requests, the round trip (B-2). A packet is a control request with its tag, or audio
data for one stream. Whenever the client encodes a packet, our own model decoder, a strict
reader written from the protocol document, gives back exactly that packet, with every number,
name, cookie byte and audio byte unchanged: nothing was truncated. It does so on the encoding
alone, and also where the encoding sits between any earlier bytes and any later bytes, and
then also gives the offset just after the packet. Two packets with the same encoding are
therefore the same packet. -/
def pulse_request_roundtrip : Prop :=
  ∀ (lim : Limits) (p : Request.Packet) (b : ByteArray), p.encode lim = .ok b →
    Request.Packet.decode lim b = .ok p ∧
    (∀ (pre suf : ByteArray), Request.Packet.decodeAt lim (pre ++ b ++ suf) pre.size =
      .ok (p, pre.size + b.size)) ∧
    ∀ (q : Request.Packet), q.encode lim = .ok b → q = p

/-- PRIMARY SPEC
M-6 for requests: exactly which requests the encoder takes, so that the round trip is not
empty. A control request encodes if and only if its tag is not 0xFFFFFFFF, its payload is
within `Limits.audioReply`, and it is valid; every valid payload is at most 353 bytes, so
under the default limits (65536 bytes) a valid request with an ordinary tag always encodes.
Valid means: for authentication, always (a cookie is 256 bytes by its type); for the client's
name, no zero byte and at most 256 bytes of UTF-8; for the creation of a stream, a sample rate
from 8000 Hz to the smaller of `Limits.audioRate` and 768000 Hz, a stream name under the same
rule, a target size and optional capacity, prebuffer and minimum request sizes that are each
from 1 to 4294967294 bytes, and a sync id of at most 4294967295; for every other request, a
channel other than 0xFFFFFFFF. Audio data encodes if and only if the channel is not 0xFFFFFFFF
and there are from 1 to 65536 bytes, within `Limits.audioReply`. -/
def pulse_request_accepts : Prop :=
  (∀ (lim : Limits) (tag : UInt32) (r : Request),
    ((∃ b, r.encode lim tag = .ok b) ↔
      tag ≠ 0xFFFFFFFF ∧ r.Valid lim ∧ r.payloadSize ≤ lim.audioReply) ∧
    (r.Valid lim → 0 < r.payloadSize ∧ r.payloadSize ≤ 353)) ∧
  (∀ (tag : UInt32) (r : Request), tag ≠ 0xFFFFFFFF → r.Valid Limits.default →
    ∃ b, r.encode Limits.default tag = .ok b) ∧
  (∀ (lim : Limits) (c : Request.Cookie), c.bytes.size = 256 ∧ (Request.auth c).Valid lim) ∧
  (∀ (lim : Limits) (name : String), (Request.setClientName name).Valid lim ↔
    (∀ (i : Nat) (h : i < name.toUTF8.size), name.toUTF8[i] ≠ 0) ∧ name.toUTF8.size ≤ 256) ∧
  (∀ (lim : Limits) (s : Request.Stream), (Request.create s).Valid lim ↔
    (8000 ≤ s.spec.rate ∧ s.spec.rate ≤ lim.audioRate) ∧ s.spec.rate ≤ 768000 ∧
    ((∀ (i : Nat) (h : i < s.name.toUTF8.size), s.name.toUTF8[i] ≠ 0) ∧
      s.name.toUTF8.size ≤ 256) ∧
    ((0 < s.buffer.target ∧ s.buffer.target < 4294967295) ∧
      (∀ n ∈ s.buffer.capacity, 0 < n ∧ n < 4294967295) ∧
      (∀ n ∈ s.buffer.prebuffer, 0 < n ∧ n < 4294967295) ∧
      ∀ n ∈ s.buffer.minRequest, 0 < n ∧ n < 4294967295) ∧
    s.syncId ≤ 4294967295) ∧
  (∀ (lim : Limits) (c : UInt32) (paused : Bool),
    ((Request.delete c).Valid lim ↔ c ≠ 0xFFFFFFFF) ∧
    ((Request.cork c paused).Valid lim ↔ c ≠ 0xFFFFFFFF) ∧
    ((Request.flush c).Valid lim ↔ c ≠ 0xFFFFFFFF) ∧
    ((Request.drain c).Valid lim ↔ c ≠ 0xFFFFFFFF) ∧
    ((Request.latency c).Valid lim ↔ c ≠ 0xFFFFFFFF)) ∧
  (∀ (lim : Limits) (c : UInt32) (data : ByteArray),
    (∃ b, (Request.Packet.audio c data).encode lim = .ok b) ↔
      c ≠ 0xFFFFFFFF ∧ 0 < data.size ∧ data.size ≤ 65536 ∧ data.size ≤ lim.audioReply)

/-- PRIMARY SPEC
M-6 for requests: each encoded frame's length field equals its payload (B-2). Every encoded
packet starts with a readable 20-byte descriptor whose length word is exactly the number of
bytes after it. For a control request that number is the request's payload size, which counts
the command, the tag and every field; the channel word is 0xFFFFFFFF, and the two offset
words and the flags are zero. For audio data the number is the size of the data, the channel
word is the stream's channel, the offset and the flags are zero (append at the write index, no
shared memory), and the bytes after the descriptor are the data unchanged. -/
def pulse_request_length : Prop :=
  (∀ (lim : Limits) (tag : UInt32) (r : Request) (b : ByteArray), r.encode lim tag = .ok b →
    ∃ n : UInt32, Frame.readDescriptor b = .ok ⟨n, 0xFFFFFFFF, 0, 0, 0⟩ ∧
      b.size = 20 + n.toNat ∧ n.toNat = r.payloadSize) ∧
  (∀ (lim : Limits) (c : UInt32) (data b : ByteArray),
    (Request.Packet.audio c data).encode lim = .ok b →
    ∃ n : UInt32, Frame.readDescriptor b = .ok ⟨n, c, 0, 0, 0⟩ ∧
      b.size = 20 + n.toNat ∧ n.toNat = data.size ∧ b.extract 20 b.size = data)

end LeanGtk.Spec
