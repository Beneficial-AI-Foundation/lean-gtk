import LeanGtk.Backend.Pulse.Wire.Message

/-!
# Sound-server message guarantees (Plan.md §4.15 M-6, M-7 (d); §4.10 B-1, B-2)

M-6 for what the sound server sends: messages and the bodies of replies
(`docs/sound-protocol.md`, sections 6 and 7). The descriptor and the tagged values have their
own groups (`Stability/PulseFrame`, `Stability/PulseValue`), and so have the requests of the
client (task 20.11a). `Value.decodePrefix lim b n` below is the list of the first `n` tagged
values of a payload `b`, or of all of them when it holds fewer; `pulse_value_progress` and
`pulse_value_roundtrip` say what it does.
-/

namespace LeanGtk.Spec
open Pulse.Wire

/-- PRIMARY SPEC
M-6 for server messages, the bounded half (B-1), and the wire part of M-7 (d). Decoding a
message, or a reply of any expected shape, succeeds only on a payload of at least 10 bytes (a
command and a tag) and at most `Limits.audioReply` bytes. A larger payload is refused with
the error that names that limit, its size and the bound. Every other failure is one of two
errors that name the sound server: malformed input (the bytes are not tagged values) or a
protocol error (a value is missing, of the wrong kind or out of range). So every payload
gives a message or one of these three errors. A control frame is decoded as its payload; an
audio frame from the server is no message and no error. -/
def pulse_message_bounded : Prop :=
  (∀ (lim : Limits) (b : ByteArray) (m : ServerMessage),
    ServerMessage.decode lim b = .ok m → 10 ≤ b.size ∧ b.size ≤ lim.audioReply) ∧
  (∀ (lim : Limits) (s : ReplyShape) (b : ByteArray) (r : Reply),
    decodeReply lim s b = .ok r → 10 ≤ b.size ∧ b.size ≤ lim.audioReply) ∧
  (∀ (lim : Limits) (b : ByteArray), lim.audioReply < b.size →
    ServerMessage.decode lim b = .error (.limitExceeded .audioReply b.size lim.audioReply) ∧
    ∀ (s : ReplyShape),
      decodeReply lim s b = .error (.limitExceeded .audioReply b.size lim.audioReply)) ∧
  (∀ (lim : Limits) (b : ByteArray) (e : Error), b.size ≤ lim.audioReply →
    (ServerMessage.decode lim b = .error e ∨ ∃ s, decodeReply lim s b = .error e) →
    (∃ offset text, e = .malformed "sound server" offset text) ∨
      ∃ text, e = .protocol "sound server" text) ∧
  (∀ (lim : Limits) (b : ByteArray),
    ServerMessage.ofFrame lim (.control b) = (ServerMessage.decode lim b).map some) ∧
  (∀ (lim : Limits) (channel : UInt32) (offset : UInt64) (seek : Seek) (data : ByteArray),
    ServerMessage.ofFrame lim (.audio channel offset seek data) = .ok none)

/-- PRIMARY SPEC
M-6 for server messages: exactly which payloads give which message. Each line says that the
decoder answers with that message if and only if the first two, three or four tagged values
of the payload are the ones listed: the command number, the tag, and the fields. Nothing
after them matters, and every number is the one on the wire, untruncated. The tag is returned
for a reply (command 2) and an error (command 0), and has no influence otherwise. A credit
(61) may be any 32-bit amount. The channel of a credit, overflow (62), killed (64), suspended
(76) or moved (78) message is never 2³² − 1, the number that marks control packets; a payload
with that channel gives no message. An underflow (63) or started (86) message names a channel
when its third value is one, and otherwise names none. Every other command number gives
`other` with that number, and it needs a command and a tag only. -/
def pulse_message_meaning : Prop :=
  ∀ (lim : Limits) (b : ByteArray),
  (∀ (tag : UInt32), ServerMessage.decode lim b = .ok (.reply tag) ↔
    Value.decodePrefix lim b 2 = .ok [.u32 2, .u32 tag]) ∧
  (∀ (tag code : UInt32), ServerMessage.decode lim b = .ok (.error tag code) ↔
    Value.decodePrefix lim b 3 = .ok [.u32 0, .u32 tag, .u32 code]) ∧
  (∀ (c n : UInt32), ServerMessage.decode lim b = .ok (.request c n) ↔
    c ≠ 0xFFFFFFFF ∧
      ∃ tag, Value.decodePrefix lim b 4 = .ok [.u32 61, .u32 tag, .u32 c, .u32 n]) ∧
  (∀ (c : UInt32), ServerMessage.decode lim b = .ok (.overflow c) ↔
    c ≠ 0xFFFFFFFF ∧ ∃ tag, Value.decodePrefix lim b 3 = .ok [.u32 62, .u32 tag, .u32 c]) ∧
  (∀ (c : UInt32), ServerMessage.decode lim b = .ok (.killed c) ↔
    c ≠ 0xFFFFFFFF ∧ ∃ tag, Value.decodePrefix lim b 3 = .ok [.u32 64, .u32 tag, .u32 c]) ∧
  (∀ (c : UInt32) (on : Bool), ServerMessage.decode lim b = .ok (.suspended c on) ↔
    c ≠ 0xFFFFFFFF ∧
      ∃ tag, Value.decodePrefix lim b 4 = .ok [.u32 76, .u32 tag, .u32 c, .bool on]) ∧
  (∀ (c : UInt32), ServerMessage.decode lim b = .ok (.moved c) ↔
    c ≠ 0xFFFFFFFF ∧ ∃ tag, Value.decodePrefix lim b 3 = .ok [.u32 78, .u32 tag, .u32 c]) ∧
  (∀ (c : UInt32), ServerMessage.decode lim b = .ok (.underflow (some c)) ↔
    c ≠ 0xFFFFFFFF ∧ ∃ tag, Value.decodePrefix lim b 3 = .ok [.u32 63, .u32 tag, .u32 c]) ∧
  (ServerMessage.decode lim b = .ok (.underflow none) ↔
    ∃ tag rest, Value.decodePrefix lim b 3 = .ok (.u32 63 :: .u32 tag :: rest) ∧
      ∀ c, rest = [.u32 c] → c = 0xFFFFFFFF) ∧
  (∀ (c : UInt32), ServerMessage.decode lim b = .ok (.started (some c)) ↔
    c ≠ 0xFFFFFFFF ∧ ∃ tag, Value.decodePrefix lim b 3 = .ok [.u32 86, .u32 tag, .u32 c]) ∧
  (ServerMessage.decode lim b = .ok (.started none) ↔
    ∃ tag rest, Value.decodePrefix lim b 3 = .ok (.u32 86 :: .u32 tag :: rest) ∧
      ∀ c, rest = [.u32 c] → c = 0xFFFFFFFF) ∧
  (∀ (command : UInt32), ServerMessage.decode lim b = .ok (.other command) ↔
    command ∉ ([0, 2, 61, 62, 63, 64, 76, 78, 86] : List UInt32) ∧
      ∃ tag, Value.decodePrefix lim b 2 = .ok [.u32 command, .u32 tag])

/-- PRIMARY SPEC
M-6 for server messages: an unknown command is skipped, never interpreted. A payload that
starts with a 32-bit command other than 0, 2, 61, 62, 63, 64, 76, 78 and 86 and a 32-bit tag
gives `other` with that command, whatever bytes follow, even bytes that are no tagged value,
as long as the payload is within `Limits.audioReply`. -/
def pulse_message_unknown_skipped : Prop :=
  ∀ (lim : Limits) (command tag : UInt32) (rest : ByteArray),
    command ∉ ([0, 2, 61, 62, 63, 64, 76, 78, 86] : List UInt32) →
    (Value.layoutAll [.u32 command, .u32 tag] ++ rest).size ≤ lim.audioReply →
    ServerMessage.decode lim (Value.layoutAll [.u32 command, .u32 tag] ++ rest) =
      .ok (.other command)

/-- PRIMARY SPEC
M-6 for the replies of the sound server: exactly which payloads give which reply, for each
shape the client can expect. In every case the payload starts with the command 2 and a tag;
what follows the listed values does not matter, and every number is the one on the wire. For
auth, one 32-bit word whose low 16 bits are the version, at least 13; its high bits are
dropped. For set client name, the client's index. For a created stream, eight values: a
channel other than 2³² − 1, the stream's index, the first credit, the buffer's cap, target,
prebuffer and smallest request, and the sample spec; the cap is not 0 and none of the other
three exceeds it; the format code is at most 12, the channels are 1 to 32 and the rate is 1
to 768 000. For latency, seven values, of which the third is a boolean and the last two are
the signed write and read indices; the other four may be anything. For the plain
acknowledgement, nothing more. A decoder asked for one shape never answers with another, and
a payload accepted as a reply is also one the message decoder calls a reply. -/
def pulse_reply_meaning : Prop :=
  ∀ (lim : Limits) (b : ByteArray),
  (∀ (version : Nat), decodeReply lim .auth b = .ok (.auth version) ↔
    13 ≤ version ∧ ∃ tag word, version = word.toNat % 65536 ∧
      Value.decodePrefix lim b 3 = .ok [.u32 2, .u32 tag, .u32 word]) ∧
  (∀ (index : UInt32), decodeReply lim .clientName b = .ok (.clientName index) ↔
    ∃ tag, Value.decodePrefix lim b 3 = .ok [.u32 2, .u32 tag, .u32 index]) ∧
  (∀ (c : CreatedStream), decodeReply lim .created b = .ok (.created c) ↔
    c.channel ≠ 0xFFFFFFFF ∧
    0 < c.buffer.cap.toNat ∧ c.buffer.target.toNat ≤ c.buffer.cap.toNat ∧
    c.buffer.prebuffer.toNat ≤ c.buffer.cap.toNat ∧
    c.buffer.minRequest.toNat ≤ c.buffer.cap.toNat ∧
    c.spec.format.toNat ≤ 12 ∧ 1 ≤ c.spec.channels.toNat ∧ c.spec.channels.toNat ≤ 32 ∧
    1 ≤ c.spec.rate.toNat ∧ c.spec.rate.toNat ≤ 768000 ∧
    ∃ tag, Value.decodePrefix lim b 10 = .ok [.u32 2, .u32 tag, .u32 c.channel, .u32 c.index,
      .u32 c.credit, .u32 c.buffer.cap, .u32 c.buffer.target, .u32 c.buffer.prebuffer,
      .u32 c.buffer.minRequest, .sampleSpec c.spec]) ∧
  (∀ (p : PlaybackPosition), decodeReply lim .latency b = .ok (.latency p) ↔
    ∃ tag v1 v2 v3 v4, Value.decodePrefix lim b 9 = .ok [.u32 2, .u32 tag, v1, v2,
      .bool p.playing, v3, v4, .s64 p.writeIndex, .s64 p.readIndex]) ∧
  (decodeReply lim .ack b = .ok .ack ↔
    ∃ tag, Value.decodePrefix lim b 2 = .ok [.u32 2, .u32 tag]) ∧
  (∀ (s : ReplyShape) (r : Reply), decodeReply lim s b = .ok r →
    r.shape = s ∧ ∃ tag, ServerMessage.decode lim b = .ok (.reply tag))

/-- PRIMARY SPEC
M-6 for server messages, the round trip (B-2) against our own model server. Every valid
message can be encoded with any tag when the limit allows 20 bytes. Decoding an encoded
message gives it back, with any tag, any further values the server appended and any bytes
after those, within `Limits.audioReply`. Only an underflow or started message that names no
channel must stand alone, because a number after it would be its channel. A message is
invalid exactly when its channel is 2³² − 1 or when it is `other` with one of the nine
interpreted commands, and the decoder never returns an invalid one. -/
def pulse_message_roundtrip : Prop :=
  (∀ (lim : Limits) (m : ServerMessage) (tag : UInt32), m.Valid → 20 ≤ lim.audioReply →
    ∃ b, m.encode lim tag = .ok b) ∧
  (∀ (lim : Limits) (m : ServerMessage) (tag : UInt32) (extra : List Value)
    (b rest : ByteArray), m.encode lim tag extra = .ok b →
    (b ++ rest).size ≤ lim.audioReply →
    (m = .underflow none ∨ m = .started none → extra = [] ∧ rest = .empty) →
    ServerMessage.decode lim (b ++ rest) = .ok m) ∧
  (∀ (lim : Limits) (b : ByteArray) (m : ServerMessage),
    ServerMessage.decode lim b = .ok m → m.Valid) ∧
  (∀ (m : ServerMessage), ¬ m.Valid ↔
    (∃ n, m = .request 0xFFFFFFFF n) ∨ m = .overflow 0xFFFFFFFF ∨ m = .killed 0xFFFFFFFF ∨
    (∃ on, m = .suspended 0xFFFFFFFF on) ∨ m = .moved 0xFFFFFFFF ∨
    m = .underflow (some 0xFFFFFFFF) ∨ m = .started (some 0xFFFFFFFF) ∨
    ∃ command ∈ ([0, 2, 61, 62, 63, 64, 76, 78, 86] : List UInt32), m = .other command)

/-- PRIMARY SPEC
M-6 for the replies of the sound server, the round trip (B-2) against our own model server.
Every valid reply can be encoded for any tag when the limit allows 65 bytes. Decoding an
encoded reply with its own shape gives it back, whatever values and bytes follow it within
`Limits.audioReply`, and the message decoder reads its tag from the same payload. The decoder
never returns an invalid reply. A reply is valid unless it is an auth reply with a version
outside 13 to 65535, or a created stream that breaks one of the rules for its channel, buffer
or sample spec. -/
def pulse_reply_roundtrip : Prop :=
  (∀ (lim : Limits) (r : Reply) (tag : UInt32), r.Valid → 65 ≤ lim.audioReply →
    ∃ b, r.encode lim tag = .ok b) ∧
  (∀ (lim : Limits) (r : Reply) (tag : UInt32) (extra : List Value) (b rest : ByteArray),
    r.encode lim tag extra = .ok b → (b ++ rest).size ≤ lim.audioReply →
    decodeReply lim r.shape (b ++ rest) = .ok r ∧
      ServerMessage.decode lim (b ++ rest) = .ok (.reply tag)) ∧
  (∀ (lim : Limits) (s : ReplyShape) (b : ByteArray) (r : Reply),
    decodeReply lim s b = .ok r → r.Valid) ∧
  (∀ (version : Nat), (Reply.auth version).Valid ↔ 13 ≤ version ∧ version ≤ 65535) ∧
  (∀ (index : UInt32), (Reply.clientName index).Valid) ∧
  (∀ (p : PlaybackPosition), (Reply.latency p).Valid) ∧
  Reply.ack.Valid ∧
  (∀ (c : CreatedStream), (Reply.created c).Valid ↔
    c.channel ≠ 0xFFFFFFFF ∧
    (0 < c.buffer.cap.toNat ∧ c.buffer.target.toNat ≤ c.buffer.cap.toNat ∧
      c.buffer.prebuffer.toNat ≤ c.buffer.cap.toNat ∧
      c.buffer.minRequest.toNat ≤ c.buffer.cap.toNat) ∧
    c.spec.format.toNat ≤ 12 ∧ 1 ≤ c.spec.channels.toNat ∧ c.spec.channels.toNat ≤ 32 ∧
    1 ≤ c.spec.rate.toNat ∧ c.spec.rate.toNat ≤ 768000)

/-- PRIMARY SPEC
M-6 for server messages in the byte stream: a message depends only on its own payload. When a
message is encoded and framed as a control packet, the frame scanner finds exactly that
packet at its place between any other bytes, ends just after it, and the packet decodes to
the message. What came before and what follows has no influence. -/
def pulse_message_in_stream : Prop :=
  ∀ (lim : Limits) (m : ServerMessage) (tag : UInt32) (payload frame before after : ByteArray),
    m.encode lim tag = .ok payload → Frame.encodeControl lim payload = .ok frame →
    Frame.scan lim (before ++ frame ++ after) before.size =
      .ok (.done (.control payload) (before.size + frame.size)) ∧
    ServerMessage.ofFrame lim (.control payload) = .ok (some m)

end LeanGtk.Spec
