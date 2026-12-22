import LeanGtk.Backend.Pulse.Wire.RequestModel

/-!
# Closed footprint of the sound client (Plan.md §4.15 M-9)

What the sound client can say to the sound server, as statements about the bytes it sends.
The type `Request` has eight constructors, so these statements cover every control packet that
can be encoded. Which socket and which cookie file are used is not stated here: that part of
M-9 belongs to the client and its driver (tasks 20.12 and later).
-/

namespace LeanGtk.Spec
open Pulse.Wire

/-- The bytes of a tagged 32-bit value below 256: the tag `L`, three zero bytes and the
number. -/
def Parts.smallWord (n : UInt8) : ByteArray := [0x4C, 0, 0, 0, n].toByteArray

/-- The command number the protocol document gives each request. -/
def Parts.commandNumber : Request → UInt8
  | .create _ => 3
  | .delete _ => 4
  | .auth _ => 8
  | .setClientName _ => 9
  | .drain _ => 12
  | .latency _ => 14
  | .cork _ _ => 41
  | .flush _ => 42

/-- PRIMARY SPEC
M-9, the closed command set. Every frame the sound client encodes is one of two things.
Either it is a control frame, and then the first value of its payload, bytes 20 to 24 of the
frame, is a command number from this list and nothing else: 3 create a playback stream, 4
delete a playback stream, 8 authenticate, 9 set this client's own name, 12 drain, 14 ask for a
playback stream's latency, 41 pause or resume, 42 flush. So no frame carries a command that opens a
record stream (5), uploads or plays a sample (15 to 18), loads a module (51), changes the
volume or mute of a sink (36, 39), changes the default sink or source (44, 45), or
kills another client (48) or stream (49, 50). Or it is an audio frame: its channel is not the
control channel, its payload is exactly the audio bytes the caller gave, and it is appended at
the stream's write index. Which number belongs to which request is also stated. -/
def pulse_closed_commands : Prop :=
  (∀ (lim : Limits) (p : Request.Packet) (b : ByteArray), p.encode lim = .ok b →
    (∃ payload : ByteArray, Frame.decode lim b = .ok (.control payload) ∧
      ∃ n ∈ ([3, 4, 8, 9, 12, 14, 41, 42] : List UInt8),
        b.extract 20 25 = Parts.smallWord n) ∨
    (∃ (channel : UInt32) (data : ByteArray), p = .audio channel data ∧
      channel ≠ 0xFFFFFFFF ∧ Frame.decode lim b = .ok (.audio channel 0 .relative data))) ∧
  (∀ (lim : Limits) (tag : UInt32) (r : Request) (b : ByteArray), r.encode lim tag = .ok b →
    b.extract 20 25 = Parts.smallWord (Parts.commandNumber r))

/-- PRIMARY SPEC
M-9, a creation request always asks for a plain playback stream. The payload of every encoded
creation request decodes to exactly these values and no others: command 3; the tag; the sample
spec (format code 0 for unsigned 8-bit or 3 for signed 16-bit little-endian, one or two
channels, the rate); the channel map (mono, or front left and front right); sink index
0xFFFFFFFF and a null sink name, so no sink is ever chosen and the server uses its default; the
buffer capacity; whether to start paused; the target, prebuffer and minimum request sizes; the
sync id; a volume of 0x10000 (unity) for each channel; nine false flags (no remapping, no
remixing, no fixed format, rate or channels, movable by the user, no variable rate, not muted,
no change of the sink's latency); and a property list whose only entry is `media.name`. A size
that was not given is 0xFFFFFFFF, "let the server choose". -/
def pulse_create_plain_playback : Prop :=
  ∀ (lim : Limits) (tag : UInt32) (s : Request.Stream) (b : ByteArray),
    (Request.create s).encode lim tag = .ok b →
    ∃ payload : ByteArray, Frame.decode lim b = .ok (.control payload) ∧
      Value.decodeAll lim payload = .ok
        [ .u32 3, .u32 tag,
          .sampleSpec ⟨match s.spec.format with | .u8 => 0 | .s16le => 3,
            match s.spec.channels with | .mono => 1 | .stereo => 2,
            UInt32.ofNat s.spec.rate⟩,
          .channelMap (match s.spec.channels with
            | .mono => [0].toByteArray
            | .stereo => [1, 2].toByteArray),
          .u32 0xFFFFFFFF, .null,
          .u32 ((s.buffer.capacity.map UInt32.ofNat).getD 0xFFFFFFFF),
          .bool s.corked,
          .u32 (UInt32.ofNat s.buffer.target),
          .u32 ((s.buffer.prebuffer.map UInt32.ofNat).getD 0xFFFFFFFF),
          .u32 ((s.buffer.minRequest.map UInt32.ofNat).getD 0xFFFFFFFF),
          .u32 (UInt32.ofNat s.syncId),
          .volumes (match s.spec.channels with
            | .mono => [0x10000]
            | .stereo => [0x10000, 0x10000]),
          .bool false, .bool false, .bool false, .bool false, .bool false, .bool false,
          .bool false, .bool false, .bool false,
          .props [.text "media.name" s.name] ]

/-- PRIMARY SPEC
M-9, the other requests say nothing beyond their purpose. The payload of an encoded
authentication request is command 8, the tag, the version word 13 with no flag bit (so shared
memory is never offered) and the 256 cookie bytes. Setting the name sends one property,
`application.name`, and no other fact about the user or the machine. Every request about an
existing stream names just that stream's channel, with the pause flag for cork and a zero time
for latency. Nothing follows these values. -/
def pulse_requests_say_no_more : Prop :=
  ∀ (lim : Limits) (tag : UInt32) (r : Request) (b : ByteArray), r.encode lim tag = .ok b →
    ∃ payload : ByteArray, Frame.decode lim b = .ok (.control payload) ∧
      match r with
      | .auth cookie =>
        Value.decodeAll lim payload = .ok [.u32 8, .u32 tag, .u32 13, .bytes cookie.bytes]
      | .setClientName name => Value.decodeAll lim payload =
          .ok [.u32 9, .u32 tag, .props [.text "application.name" name]]
      | .create _ => True
      | .delete c => Value.decodeAll lim payload = .ok [.u32 4, .u32 tag, .u32 c]
      | .cork c paused =>
        Value.decodeAll lim payload = .ok [.u32 41, .u32 tag, .u32 c, .bool paused]
      | .flush c => Value.decodeAll lim payload = .ok [.u32 42, .u32 tag, .u32 c]
      | .drain c => Value.decodeAll lim payload = .ok [.u32 12, .u32 tag, .u32 c]
      | .latency c =>
        Value.decodeAll lim payload = .ok [.u32 14, .u32 tag, .u32 c, .time 0 0]

end LeanGtk.Spec
