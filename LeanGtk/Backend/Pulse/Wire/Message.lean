import LeanGtk.Backend.Pulse.Wire.Value

/-!
# Messages from the sound server (Plan.md §4.15 M-6, M-7 (d); §4.10 B-1, B-2; §3.4)

What a control packet from the sound server means at protocol version 13, written from
`docs/sound-protocol.md` (sections 6, 7 and 9, appendices A to C); nothing here is ported.
A control payload is a sequence of tagged values that starts with a 32-bit command and a
32-bit tag. `ServerMessage.decode` turns it into a closed type:

| Command | Message | Values read after command and tag |
|---|---|---|
| 0 | `error tag code` | code |
| 2 | `reply tag` | none: the body is read by `decodeReply` |
| 61 | `request channel bytes` | channel, bytes |
| 62 | `overflow channel` | channel |
| 63 | `underflow channel?` | channel, if there |
| 64 | `killed channel` | channel |
| 76 | `suspended channel on` | channel, boolean |
| 78 | `moved channel` | channel |
| 86 | `started channel?` | channel, if there |
| any other | `other command` | none |

The body of a reply depends on the request it answers, which only the client knows.
`decodeReply lim shape payload` reads it for a closed `ReplyShape`; the client (task 20.12)
maps each request to its shape, finds the request by the tag of `ServerMessage.reply`, and
then decodes the same payload again.

**The server is an untrusted peer.** Every decoder is total and refuses a payload above
`Limits.audioReply` before reading a byte. The only other failures are `Error.malformed` (the
bytes are not tagged values) and `Error.protocol` (a value is missing, of the wrong kind or
out of range); both name the sound server and end the session (`ServerMessage.decode_error`).

**Decisions.**

1. *More values than listed* are ignored, whatever they are, even bytes that are no tagged
   value: later protocol versions append fields (sections 6.2 and 9). *Fewer* are a protocol
   error.
2. An unlisted command gives `other` as soon as command and tag are there. Nothing after
   them is looked at.
3. The document has the channel of `underflow` and `started` from the fake peer only. Neither
   message is lost over it: the channel is an `Option`, and `none` says that the message named
   no stream. Such a message is counted or noted, never acted on.
4. A channel is never `0xFFFFFFFF`, which marks control packets: audio sent to such a stream
   would be read as control. Where a channel is required, that value is a protocol error.
5. Every credit is accepted and kept exactly, 0 and 2³² − 1 included: any amount is a
   permission, not a size to allocate. The client adds credits as `Nat`, so no sum wraps.
6. The auth reply must announce version 13 or later. Its high 16 bits are flags and are
   dropped (section 6.4).
7. The creation reply is read up to the sample spec (eight fields). The spec must be one the
   protocol allows: format code 0 to 12, 1 to 32 channels, 1 to 768 000 Hz. Whether it is the
   one asked for is the client's comparison. The buffer's hard cap must not be 0, and none of
   the other three attributes may exceed it. The later fields, one of which rests on the fake
   peer, are not read.
8. In the latency reply only the positions of "playing" and the two indices are confirmed.
   The four values between them may be of any kind and are dropped. Indices are signed, not
   monotonic, and the read index may be ahead of the write index (section 9), so none of that
   is refused.
9. Replies to delete, cork, flush and drain are believed empty: `ReplyShape.ack` accepts any
   body (section 10, item 9).
10. An error code is kept as its number, known or not (appendix B); `ServerError.name` has the
    text of the known ones.

An audio packet from the server belongs to no stream of ours, since we open no record stream:
`ServerMessage.ofFrame` answers `none` for it and the client drops it (section 4.2).

`ServerMessage.encode` and `Reply.encode` are the model server: they are used by proofs, tests
and scripted sessions, never by the client. Each decoder is characterised exactly by
`ServerMessage.decode_iff` and `decodeReply_iff`, and the round trips follow.
-/

namespace LeanGtk.Pulse.Wire

/-! ## Commands -/

/-- The commands of the server this client interprets. -/
inductive ServerCommand where
  /-- The request with this tag failed. -/
  | error
  /-- The request with this tag succeeded. -/
  | reply
  /-- More bytes may be written to a stream. -/
  | request
  /-- A stream's server-side buffer was overrun. -/
  | overflow
  /-- A stream's server-side buffer ran dry. -/
  | underflow
  /-- The server removed a stream. -/
  | killed
  /-- The sink of a stream was suspended or resumed. -/
  | suspended
  /-- A stream was moved to another sink. -/
  | moved
  /-- A stream began to play. -/
  | started
  deriving DecidableEq, Repr

namespace ServerCommand

/-- The number of a command on the wire (protocol document, section 6.1). -/
def code : ServerCommand → UInt32
  | .error => 0
  | .reply => 2
  | .request => 61
  | .overflow => 62
  | .underflow => 63
  | .killed => 64
  | .suspended => 76
  | .moved => 78
  | .started => 86

/-- Every command this client interprets. -/
def all : List ServerCommand :=
  [.error, .reply, .request, .overflow, .underflow, .killed, .suspended, .moved, .started]

/-- The command a number names, if this client interprets it. -/
def ofCode (n : UInt32) : Option ServerCommand := all.find? fun c => c.code == n

/-- A number names a command exactly when it is that command's number. -/
theorem ofCode_eq_some {n : UInt32} {c : ServerCommand} : ofCode n = some c ↔ n = c.code := by
  constructor
  · intro h
    have := List.find?_some h
    simp only [beq_iff_eq] at this
    exact this.symm
  · rintro rfl
    cases c <;> rfl

/-- A number is not interpreted exactly when it is none of the nine. -/
theorem ofCode_eq_none {n : UInt32} :
    ofCode n = none ↔ n ∉ ([0, 2, 61, 62, 63, 64, 76, 78, 86] : List UInt32) := by
  rw [ofCode, List.find?_eq_none]
  simp only [all, code, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    beq_iff_eq, not_or]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    exact ⟨Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4, Ne.symm h5, Ne.symm h6, Ne.symm h7,
      Ne.symm h8, Ne.symm h9⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    exact ⟨Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4, Ne.symm h5, Ne.symm h6, Ne.symm h7,
      Ne.symm h8, Ne.symm h9⟩

/-- How many values of the payload are read, command and tag included. -/
def count : ServerCommand → Nat
  | .reply => 2
  | .request | .suspended => 4
  | _ => 3

end ServerCommand

/-! ## Error codes -/

namespace ServerError

/-- Access denied: the server refused the authentication. -/
def accessDenied : UInt32 := 1

/-- No such entity: the answer to a request on a stream that is gone. -/
def noEntity : UInt32 := 5

/-- The meaning of an error code (protocol document, appendix B). `none` for a number that is
not an error code. -/
def name (code : UInt32) : Option String :=
  ["no error", "access denied", "unknown command", "invalid argument", "entity exists",
    "no such entity", "connection refused", "protocol error", "timeout",
    "no authentication key", "internal error", "connection terminated", "entity killed",
    "invalid server", "module initialisation failed", "bad state", "no data",
    "incompatible protocol version", "data too large", "operation not supported",
    "unknown error code", "no such extension", "obsolete functionality", "not implemented",
    "client forked", "input or output error", "device or resource busy"][code.toNat]?

/-- An error code for a log or a status line. -/
def describe (code : UInt32) : String :=
  match name code with
  | some text => s!"{text} (code {code})"
  | none => s!"unknown error (code {code})"

end ServerError

/-! ## Messages -/

/-- One control packet from the server. -/
inductive ServerMessage where
  /-- The request with this tag succeeded. The body is read by `decodeReply`. -/
  | reply (tag : UInt32)
  /-- The request with this tag failed. -/
  | error (tag code : UInt32)
  /-- `bytes` more bytes may be written to the stream on `channel`. -/
  | request (channel bytes : UInt32)
  /-- More was written to the stream than its server-side buffer holds. -/
  | overflow (channel : UInt32)
  /-- The server-side buffer ran dry. `none`: the message named no stream. -/
  | underflow (channel : Option UInt32)
  /-- The stream began to play. `none`: the message named no stream. -/
  | started (channel : Option UInt32)
  /-- The stream is gone. -/
  | killed (channel : UInt32)
  /-- The sink of the stream was suspended (`true`) or resumed (`false`). -/
  | suspended (channel : UInt32) (on : Bool)
  /-- The stream now plays on another sink. -/
  | moved (channel : UInt32)
  /-- A command this client does not interpret. -/
  | other (command : UInt32)
  deriving DecidableEq, Repr

namespace Message
open Frame (controlChannel)

/-! ## Field readers -/

/-- Goes on only when `p` holds; otherwise a protocol error. -/
def require (p : Prop) [Decidable p] (message : String) : Fields Unit := fun vs =>
  if p then .ok ((), vs) else .error (.protocol Frame.source message)

/-- The next value, whatever its kind. -/
def anyValue : Fields Value := Fields.next "a value" some

/-- The command and the tag that start every control packet. -/
def header : Fields (UInt32 × UInt32) := do
  let command ← Fields.u32
  let tag ← Fields.u32
  return (command, tag)

/-- The channel of a stream: any number but the one that marks control packets. -/
def channel : Fields UInt32 := do
  let c ← Fields.u32
  require (c ≠ controlChannel) "a stream on the control channel"
  return c

/-- The channel a message names, if its next value is one. Never fails. -/
def channel? : Fields (Option UInt32) := fun vs =>
  match vs with
  | .u32 c :: rest => .ok (if c = controlChannel then none else some c, rest)
  | _ => .ok (none, vs)

/-- What follows command and tag, for each interpreted command. -/
def body (tag : UInt32) : ServerCommand → Fields ServerMessage
  | .error => do return .error tag (← Fields.u32)
  | .reply => return .reply tag
  | .request => do
    let c ← channel
    return .request c (← Fields.u32)
  | .overflow => do return .overflow (← channel)
  | .underflow => do return .underflow (← channel?)
  | .killed => do return .killed (← channel)
  | .suspended => do
    let c ← channel
    return .suspended c (← Fields.bool)
  | .moved => do return .moved (← channel)
  | .started => do return .started (← channel?)

/-- A whole message of an interpreted command. -/
def reader (c : ServerCommand) : Fields ServerMessage := do
  let (_, tag) ← header
  body tag c

end Message

/-- Decodes a control payload from the server. Command and tag are read first; an unlisted
command gives `other`, and a listed one is read again with the number of values it needs.
What follows those values is not looked at. -/
def ServerMessage.decode (lim : Limits) (payload : ByteArray) : Result ServerMessage :=
  match Fields.parse lim payload 2 Message.header with
  | .error e => .error e
  | .ok (command, _) =>
    match ServerCommand.ofCode command with
    | none => .ok (.other command)
    | some c => Fields.parse lim payload c.count (Message.reader c)

/-- What a frame from the server says. A control packet is decoded. An audio packet gives
`none`: we open no record stream, so it is for nobody and the client drops it unread. -/
def ServerMessage.ofFrame (lim : Limits) : Frame → Result (Option ServerMessage)
  | .control payload => (decode lim payload).map some
  | .audio _ _ _ _ => .ok none

/-! ## Replies -/

/-- What a reply is expected to hold, by the request it answers. -/
inductive ReplyShape where
  /-- The reply to auth: the server's version. -/
  | auth
  /-- The reply to set client name: the client's index. -/
  | clientName
  /-- The reply to create playback stream. -/
  | created
  /-- The reply to get playback latency. -/
  | latency
  /-- The reply to delete, cork, flush and drain: nothing we read. -/
  | ack
  deriving DecidableEq, Repr

/-- The buffer attributes in effect, in bytes (protocol document, section 6.6). -/
structure BufferSizes where
  /-- Hard cap of the server-side buffer (`maxlength`). -/
  cap : UInt32
  /-- The fill the server aims at (`tlength`). -/
  target : UInt32
  /-- Playback starts at this fill (`prebuf`). -/
  prebuffer : UInt32
  /-- The server asks for no fewer bytes than this at once (`minreq`). -/
  minRequest : UInt32
  deriving DecidableEq, Repr

/-- Attributes that make sense together: a buffer that can hold something, and no other
attribute above its cap. -/
def BufferSizes.Valid (b : BufferSizes) : Prop :=
  0 < b.cap.toNat ∧ b.target.toNat ≤ b.cap.toNat ∧ b.prebuffer.toNat ≤ b.cap.toNat ∧
    b.minRequest.toNat ≤ b.cap.toNat

instance (b : BufferSizes) : Decidable b.Valid := by unfold BufferSizes.Valid; infer_instance

/-- A sample spec the protocol allows (appendix C): format code 0 to 12, 1 to 32 channels and
1 to 768 000 frames per second. -/
def SampleSpec.Allowed (s : SampleSpec) : Prop :=
  s.format.toNat ≤ 12 ∧ 1 ≤ s.channels.toNat ∧ s.channels.toNat ≤ 32 ∧
    1 ≤ s.rate.toNat ∧ s.rate.toNat ≤ 768000

instance (s : SampleSpec) : Decidable s.Allowed := by unfold SampleSpec.Allowed; infer_instance

/-- A created playback stream. -/
structure CreatedStream where
  /-- The channel of its audio packets, requests and messages. -/
  channel : UInt32
  /-- The server's index of the stream. Not used by the client. -/
  index : UInt32
  /-- The first credit, in bytes. -/
  credit : UInt32
  /-- The buffer the server chose. -/
  buffer : BufferSizes
  /-- The sample spec the server uses for the stream. -/
  spec : SampleSpec
  deriving DecidableEq, Repr

/-- A creation reply this client accepts. -/
def CreatedStream.Valid (c : CreatedStream) : Prop :=
  c.channel ≠ Frame.controlChannel ∧ c.buffer.Valid ∧ c.spec.Allowed

instance (c : CreatedStream) : Decidable c.Valid := by
  unfold CreatedStream.Valid; infer_instance

/-- The confirmed part of a latency reply. -/
structure PlaybackPosition where
  /-- Whether the stream is playing. -/
  playing : Bool
  /-- Bytes written, on the server's own scale. -/
  writeIndex : Int64
  /-- Bytes read, on the same scale. It can go backwards. -/
  readIndex : Int64
  deriving DecidableEq, Repr

/-- The bytes buffered on the server: the difference of the two indices, exact. Negative when
the read index is ahead. -/
def PlaybackPosition.buffered (p : PlaybackPosition) : Int :=
  p.writeIndex.toInt - p.readIndex.toInt

/-- The body of a reply. -/
inductive Reply where
  /-- The server's protocol version, without its flag bits. -/
  | auth (version : Nat)
  /-- The server's index of this client. -/
  | clientName (index : UInt32)
  /-- A stream was created. -/
  | created (stream : CreatedStream)
  /-- Where playback is. -/
  | latency (position : PlaybackPosition)
  /-- The request was carried out. -/
  | ack
  deriving DecidableEq, Repr

namespace Reply

/-- The shape of a reply. -/
def shape : Reply → ReplyShape
  | .auth _ => .auth
  | .clientName _ => .clientName
  | .created _ => .created
  | .latency _ => .latency
  | .ack => .ack

/-- A reply this client accepts. -/
def Valid : Reply → Prop
  | .auth v => 13 ≤ v ∧ v < 65536
  | .created c => c.Valid
  | _ => True

instance (r : Reply) : Decidable r.Valid := by cases r <;> unfold Valid <;> infer_instance

end Reply

namespace Message

/-- How many values of the payload are read for a shape, command and tag included. -/
def replyCount : ReplyShape → Nat
  | .auth | .clientName => 3
  | .created => 10
  | .latency => 9
  | .ack => 2

/-- What follows command and tag, for each shape of reply. -/
def replyBody : ReplyShape → Fields Reply
  | .auth => do
    let word ← Fields.u32
    require (13 ≤ word.toNat % 65536) "server version below 13"
    return .auth (word.toNat % 65536)
  | .clientName => do return .clientName (← Fields.u32)
  | .created => do
    let c ← channel
    let index ← Fields.u32
    let credit ← Fields.u32
    let cap ← Fields.u32
    let target ← Fields.u32
    let prebuffer ← Fields.u32
    let minRequest ← Fields.u32
    require (BufferSizes.Valid ⟨cap, target, prebuffer, minRequest⟩)
      "contradictory buffer attributes"
    let spec ← Fields.sampleSpec
    require spec.Allowed "sample spec out of range"
    return .created ⟨c, index, credit, ⟨cap, target, prebuffer, minRequest⟩, spec⟩
  | .latency => do
    let _ ← anyValue
    let _ ← anyValue
    let playing ← Fields.bool
    let _ ← anyValue
    let _ ← anyValue
    let written ← Fields.s64
    let read ← Fields.s64
    return .latency ⟨playing, written, read⟩
  | .ack => return .ack

/-- A whole reply of a given shape. -/
def replyReader (shape : ReplyShape) : Fields Reply := do
  let (command, _) ← header
  require (command = ServerCommand.reply.code) "a reply was expected"
  replyBody shape

end Message

/-- Decodes a control payload as a reply of the shape its request calls for. The payload is
the whole one, command and tag included; one that is not a reply is a protocol error. What
follows the values the shape reads is not looked at. -/
def decodeReply (lim : Limits) (shape : ReplyShape) (payload : ByteArray) : Result Reply :=
  Fields.parse lim payload (Message.replyCount shape) (Message.replyReader shape)

/-! ## The model server -/

/-- The tag the model server puts on messages that answer no request. Its value means
nothing: the decoder drops it. -/
def unsolicitedTag : UInt32 := 0xFFFFFFFF

namespace ServerMessage

/-- A message the model server can send: a channel is not the control channel, and `other` is
an unlisted command. -/
def Valid : ServerMessage → Prop
  | .request c _ | .overflow c | .killed c | .suspended c _ | .moved c
  | .underflow (some c) | .started (some c) => c ≠ Frame.controlChannel
  | .other n => ServerCommand.ofCode n = none
  | _ => True

instance (m : ServerMessage) : Decidable m.Valid := by
  unfold Valid; split <;> infer_instance

/-- The values of a message. `tag` is used for messages that carry no tag of their own. -/
def values (tag : UInt32) : ServerMessage → List Value
  | .reply t => [.u32 2, .u32 t]
  | .error t code => [.u32 0, .u32 t, .u32 code]
  | .request c n => [.u32 61, .u32 tag, .u32 c, .u32 n]
  | .overflow c => [.u32 62, .u32 tag, .u32 c]
  | .underflow (some c) => [.u32 63, .u32 tag, .u32 c]
  | .underflow none => [.u32 63, .u32 tag]
  | .started (some c) => [.u32 86, .u32 tag, .u32 c]
  | .started none => [.u32 86, .u32 tag]
  | .killed c => [.u32 64, .u32 tag, .u32 c]
  | .suspended c b => [.u32 76, .u32 tag, .u32 c, .bool b]
  | .moved c => [.u32 78, .u32 tag, .u32 c]
  | .other n => [.u32 n, .u32 tag]

/-- Encodes a message as the model server sends it, followed by `extra` values. Fails on a
message that is not `Valid` and where `Value.encodeAll` does. -/
def encode (lim : Limits) (m : ServerMessage) (tag : UInt32 := unsolicitedTag)
    (extra : List Value := []) : Result ByteArray :=
  if m.Valid then Value.encodeAll lim (m.values tag ++ extra)
  else .error (.invalidArgument "sound server model: this message cannot be sent")

/-- An underflow or started message that names no stream: a value after it would be read as
its channel. -/
def Nameless (m : ServerMessage) : Prop := m = .underflow none ∨ m = .started none

end ServerMessage

namespace Reply

/-- The values of a reply after command and tag, as far as the client reads them. The four
unconfirmed values of a latency reply are zero, of the kinds the document gives. -/
def values : Reply → List Value
  | .auth v => [.u32 (UInt32.ofNat v)]
  | .clientName i => [.u32 i]
  | .created c =>
    [.u32 c.channel, .u32 c.index, .u32 c.credit, .u32 c.buffer.cap, .u32 c.buffer.target,
      .u32 c.buffer.prebuffer, .u32 c.buffer.minRequest, .sampleSpec c.spec]
  | .latency p =>
    [.usec 0, .usec 0, .bool p.playing, .time 0 0, .time 0 0, .s64 p.writeIndex,
      .s64 p.readIndex]
  | .ack => []

/-- Encodes a reply to the request with this tag as the model server sends it, followed by
`extra` values. -/
def encode (lim : Limits) (tag : UInt32) (r : Reply) (extra : List Value := []) :
    Result ByteArray :=
  if r.Valid then Value.encodeAll lim (.u32 2 :: .u32 tag :: (r.values ++ extra))
  else .error (.invalidArgument "sound server model: this reply cannot be sent")

end Reply

/-! ## What the field readers accept -/

namespace Message
open Frame (controlChannel)

private theorem bind_eq {α β : Type} (x : Fields α) (f : α → Fields β) (vs : List Value) :
    (x >>= f) vs = match x vs with
      | .error e => .error e
      | .ok p => f p.1 p.2 := by
  show (x vs >>= fun p => f p.1 p.2) = _
  cases x vs <;> rfl

private theorem bind_ok {α β : Type} {x : Fields α} {f : α → Fields β} {vs rest : List Value}
    {b : β} : (x >>= f) vs = .ok (b, rest) ↔
      ∃ a mid, x vs = .ok (a, mid) ∧ f a mid = .ok (b, rest) := by
  rw [bind_eq]
  cases x vs with
  | error e => simp
  | ok p =>
    constructor
    · exact fun h => ⟨p.1, p.2, rfl, h⟩
    · rintro ⟨a, mid, e, h⟩
      cases e
      exact h

private theorem pure_ok {α : Type} {a b : α} {vs rest : List Value} :
    (pure a : Fields α) vs = .ok (b, rest) ↔ a = b ∧ vs = rest := by
  show (Except.ok (a, vs) : Result _) = _ ↔ _
  simp

private theorem require_ok {p : Prop} [Decidable p] {m : String} {vs rest : List Value} {u : Unit} :
    require p m vs = .ok (u, rest) ↔ p ∧ vs = rest := by
  unfold require
  by_cases h : p <;> simp [h]

private theorem u32_ok {vs rest : List Value} {x : UInt32} :
    Fields.u32 vs = .ok (x, rest) ↔ vs = .u32 x :: rest := by
  refine Fields.next_eq_ok.trans ⟨?_, ?_⟩
  · rintro ⟨v, rfl, h⟩
    cases v <;> simp_all
  · rintro rfl
    exact ⟨_, rfl, rfl⟩

private theorem s64_ok {vs rest : List Value} {x : Int64} :
    Fields.s64 vs = .ok (x, rest) ↔ vs = .s64 x :: rest := by
  refine Fields.next_eq_ok.trans ⟨?_, ?_⟩
  · rintro ⟨v, rfl, h⟩
    cases v <;> simp_all
  · rintro rfl
    exact ⟨_, rfl, rfl⟩

private theorem bool_ok {vs rest : List Value} {x : Bool} :
    Fields.bool vs = .ok (x, rest) ↔ vs = .bool x :: rest := by
  refine Fields.next_eq_ok.trans ⟨?_, ?_⟩
  · rintro ⟨v, rfl, h⟩
    cases v <;> simp_all
  · rintro rfl
    exact ⟨_, rfl, rfl⟩

private theorem spec_ok {vs rest : List Value} {x : SampleSpec} :
    Fields.sampleSpec vs = .ok (x, rest) ↔ vs = .sampleSpec x :: rest := by
  refine Fields.next_eq_ok.trans ⟨?_, ?_⟩
  · rintro ⟨v, rfl, h⟩
    cases v <;> simp_all
  · rintro rfl
    exact ⟨_, rfl, rfl⟩

private theorem any_ok {vs rest : List Value} {x : Value} :
    anyValue vs = .ok (x, rest) ↔ vs = x :: rest := by
  refine Fields.next_eq_ok.trans ⟨?_, ?_⟩
  · rintro ⟨v, rfl, h⟩
    cases h
    rfl
  · rintro rfl
    exact ⟨_, rfl, rfl⟩

private theorem header_ok {vs rest : List Value} {c t : UInt32} :
    header vs = .ok ((c, t), rest) ↔ vs = .u32 c :: .u32 t :: rest := by
  simp only [header, bind_ok, pure_ok, u32_ok, Prod.mk.injEq]
  constructor
  · rintro ⟨_, _, rfl, _, _, rfl, ⟨rfl, rfl⟩, rfl⟩
    rfl
  · rintro rfl
    exact ⟨_, _, rfl, _, _, rfl, ⟨rfl, rfl⟩, rfl⟩

private theorem channel_ok {vs rest : List Value} {c : UInt32} :
    channel vs = .ok (c, rest) ↔ c ≠ controlChannel ∧ vs = .u32 c :: rest := by
  simp only [channel, bind_ok, pure_ok, u32_ok, require_ok]
  constructor
  · rintro ⟨_, _, rfl, _, _, ⟨h, rfl⟩, rfl, rfl⟩
    exact ⟨h, rfl⟩
  · rintro ⟨h, rfl⟩
    exact ⟨_, _, rfl, (), _, ⟨h, rfl⟩, rfl, rfl⟩

/-- A payload read with a field reader: the first `n` values are decoded and the reader takes
them. -/
theorem parse_ok {α : Type} {lim : Limits} {b : ByteArray} {n : Nat} {x : Fields α} {a : α} :
    Fields.parse lim b n x = .ok a ↔
      ∃ vs rest, Value.decodePrefix lim b n = .ok vs ∧ x vs = .ok (a, rest) := by
  unfold Fields.parse
  cases Value.decodePrefix lim b n with
  | error e => simp
  | ok vs =>
    cases h : x vs with
    | error e => simp [h]
    | ok p => cases p; simp [h]

/-! ## A shorter prefix of the same payload -/

private theorem readSeq_take {k n : Nat} {r r' : Bytes.Reader} {rev vs : List Value}
    (h : Value.readSeq n r rev = .ok (vs, r')) (hk : k ≤ n) :
    ∃ s, Value.readSeq k r rev = .ok (vs.take (rev.length + k), s) := by
  induction k generalizing n r rev with
  | zero =>
    obtain ⟨xs, rfl, -⟩ := Value.readSeq_ok h
    exact ⟨r, by simp [Value.readSeq]⟩
  | succ k ih =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    unfold Value.readSeq at h ⊢
    split at h
    · rename_i hend
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
      refine ⟨r, ?_⟩
      simp only [hend, ↓reduceIte]
      rw [List.take_of_length_le (by simp)]
    · rename_i hend
      split at h
      · cases h
      · rename_i v s hv
        obtain ⟨t, ht⟩ := ih h (by omega)
        refine ⟨t, ?_⟩
        simp only [hend, ht, List.length_cons, Bool.false_eq_true, ↓reduceIte]
        rw [show rev.length + 1 + k = rev.length + (k + 1) by omega]

/-- The first `k` values of a payload are the first `k` of its first `n` values. -/
theorem decodePrefix_take {lim : Limits} {b : ByteArray} {k n : Nat} {vs : List Value}
    (h : Value.decodePrefix lim b n = .ok vs) (hk : k ≤ n) :
    Value.decodePrefix lim b k = .ok (vs.take k) := by
  obtain ⟨cap, h⟩ := Value.within_ok.mp h
  refine Value.within_ok.mpr ⟨cap, ?_⟩
  split at h
  · cases h
  · rename_i vs' r' hr
    obtain rfl := Except.ok.inj h
    obtain ⟨s, hs⟩ := readSeq_take hr hk
    simp only [hs, List.length_nil, Nat.zero_add]

/-! ## Every failure is a malformed value or a protocol error -/

/-- The outcome of a cursor read that fails only with malformed input from `src`, and keeps
the source name when it succeeds. -/
private def Sound {α : Type} (src : String) : Result (α × Bytes.Reader) → Prop
  | .error e => ∃ o m, e = .malformed src o m
  | .ok (_, s) => s.source = src

private theorem sound_take {α : Type} {r : Bytes.Reader} {src : String} (h : r.source = src)
    (k : Nat) (f : (s : Bytes.Reader) → s.pos + k ≤ s.stop → α) : Sound src (r.take k f) := by
  unfold Bytes.Reader.take
  split
  · exact h
  · exact ⟨_, _, by rw [← h]; rfl⟩

private theorem sound_chain {α β : Type} {src : String} {x : Result (α × Bytes.Reader)}
    {f : α → Bytes.Reader → Result (β × Bytes.Reader)} (hx : Sound src x)
    (hf : ∀ a s, s.source = src → Sound src (f a s)) : Sound src (Value.chain x f) := by
  unfold Value.chain
  split
  · exact hx
  · exact hf _ _ hx

private theorem sound_read64 {r : Bytes.Reader} {src : String} (h : r.source = src) :
    Sound src (Value.read64 r) :=
  sound_chain (sound_take h ..) fun _ _ h => sound_chain (sound_take h ..) fun _ _ h => h

private theorem sound_text {r : Bytes.Reader} {src : String} (h : r.source = src) :
    Sound src (Value.readText r) := by
  unfold Value.readText
  split
  · exact ⟨_, _, by rw [h]⟩
  · exact sound_take h ..

private theorem sound_words {src : String} (n : Nat) {r : Bytes.Reader} (h : r.source = src)
    (rev : List UInt32) : Sound src (Value.readWords n r rev) := by
  induction n generalizing r rev with
  | zero => exact h
  | succ n ih =>
    have h1 : Sound src r.u32be := sound_take h ..
    unfold Value.readWords
    split
    · rename_i e he
      rw [he] at h1
      exact h1
    · rename_i x s hs
      rw [hs] at h1
      exact ih h1 _

private theorem sound_expect {r : Bytes.Reader} {src : String} (h : r.source = src) (k : Kind) :
    Sound src (Value.expect k r) := by
  refine sound_chain (sound_take h ..) fun t s hs => ?_
  split
  · exact hs
  · exact ⟨_, _, by rw [h]⟩

private theorem sound_entry {r : Bytes.Reader} {src : String} (h : r.source = src) :
    Sound src (Value.readEntry r) := by
  refine sound_chain (sound_text h) fun _ _ h => sound_chain (sound_expect h _) fun _ _ h =>
    sound_chain (sound_take h ..) fun _ _ h => sound_chain (sound_expect h _) fun _ _ h3 =>
    sound_chain (sound_take h3 ..) fun _ _ h => ?_
  split
  · exact sound_chain (sound_take h ..) fun _ _ h => h
  · exact ⟨_, _, by rw [h3]⟩

private theorem sound_props {src : String} (r : Bytes.Reader) (rev : List Property)
    (h : r.source = src) : Sound src (Value.readProps r rev) := by
  fun_induction Value.readProps r rev with
  | case1 r rev e hu =>
    have h1 : Sound src r.u8 := sound_take h ..
    rw [hu] at h1
    exact h1
  | case2 r rev s hu => exact (Bytes.Reader.u8_step hu).source.trans h
  | case3 r rev s e h2 hu =>
    have h1 := sound_entry ((Bytes.Reader.u8_step hu).source.trans h)
    rw [h2] at h1
    exact h1
  | case4 r rev s entry t h2 hu _ ih =>
    exact ih ((Value.readEntry_ok h2).1.source.trans ((Bytes.Reader.u8_step hu).source.trans h))
  | case5 r => exact ⟨_, _, by rw [h]⟩

private theorem sound_body {r : Bytes.Reader} {src : String} (h : r.source = src) (k : Kind) :
    Sound src (Value.readBody k r) := by
  cases k <;> unfold Value.readBody
  case u32 => exact sound_chain (sound_take h ..) fun _ _ h => h
  case u64 => exact sound_chain (sound_read64 h) fun _ _ h => h
  case s64 => exact sound_chain (sound_read64 h) fun _ _ h => h
  case usec => exact sound_chain (sound_read64 h) fun _ _ h => h
  case time =>
    exact sound_chain (sound_take h ..) fun _ _ h => sound_chain (sound_take h ..) fun _ _ h => h
  case string => exact sound_chain (sound_text h) fun _ _ h => h
  case null => exact h
  case yes => exact h
  case no => exact h
  case bytes =>
    exact sound_chain (sound_chain (sound_take h ..) fun _ _ h => sound_take h ..) fun _ _ h => h
  case sampleSpec =>
    exact sound_chain (sound_chain (sound_take h ..) fun _ _ h => sound_chain (sound_take h ..)
      fun _ _ h => sound_chain (sound_take h ..) fun _ _ h => h) fun _ _ h => h
  case channelMap =>
    exact sound_chain (sound_chain (sound_take h ..) fun _ _ h => sound_take h ..) fun _ _ h => h
  case volumes =>
    refine sound_chain (sound_chain (sound_take h ..) fun _ _ h => ?_) fun _ _ h => h
    split
    · exact ⟨_, _, by rw [← h]; rfl⟩
    · exact sound_words _ h _
  case props => exact sound_chain (sound_props _ _ h) fun _ _ h => h

private theorem sound_read {r : Bytes.Reader} {src : String} (h : r.source = src) :
    Sound src (Value.read r) := by
  refine sound_chain (sound_take h ..) fun _ _ hs => ?_
  split
  · exact sound_body hs _
  · exact ⟨_, _, by rw [h]⟩

private theorem sound_seq {src : String} (n : Nat) {r : Bytes.Reader} (h : r.source = src)
    (rev : List Value) : Sound src (Value.readSeq n r rev) := by
  induction n generalizing r rev with
  | zero => exact h
  | succ n ih =>
    have h1 := sound_read h
    unfold Value.readSeq
    split
    · exact h
    · split
      · rename_i e he
        rw [he] at h1
        exact h1
      · rename_i x s hs
        rw [hs] at h1
        exact ih h1 _

/-- A payload within the limit whose first values cannot be decoded is malformed input from
the sound server, and nothing else. -/
theorem decodePrefix_error {lim : Limits} {b : ByteArray} {n : Nat} {e : Error}
    (h : Value.decodePrefix lim b n = .error e) (fit : b.size ≤ lim.audioReply) :
    ∃ o m, e = .malformed Frame.source o m := by
  have hc : lim.check .audioReply b.size = .ok () := (Limits.check_eq_ok_iff ..).mpr fit
  have h1 := sound_seq n (r := Value.reader b) rfl []
  unfold Value.decodePrefix Value.within at h
  simp only [hc] at h
  split at h
  · rename_i e' he
    cases h
    rw [he] at h1
    exact h1
  · cases h

/-- A field reader that fails only with a protocol error of the sound server. -/
private def Proper {α : Type} (x : Fields α) : Prop :=
  ∀ vs e, x vs = .error e → ∃ m, e = .protocol Frame.source m

private theorem proper_next {α : Type} (s : String) (pick : Value → Option α) :
    Proper (Fields.next s pick) := fun _ _ h => Fields.next_error h

private theorem proper_pure {α : Type} (a : α) : Proper (pure a : Fields α) :=
  fun _ _ h => by cases h

private theorem proper_bind {α β : Type} {x : Fields α} {f : α → Fields β} (hx : Proper x)
    (hf : ∀ a, Proper (f a)) : Proper (x >>= f) := by
  intro vs e h
  rw [bind_eq] at h
  split at h
  · rename_i e' he
    cases h
    exact hx _ _ he
  · exact hf _ _ _ h

private theorem proper_require (p : Prop) [Decidable p] (m : String) : Proper (require p m) := by
  intro vs e h
  unfold require at h
  split at h
  · cases h
  · cases h
    exact ⟨_, rfl⟩

private theorem proper_header : Proper header :=
  proper_bind (proper_next _ _) fun _ => proper_bind (proper_next _ _) fun _ => proper_pure _

private theorem proper_channel : Proper channel :=
  proper_bind (proper_next _ _) fun _ => proper_bind (proper_require _ _) fun _ => proper_pure _

private theorem proper_channel? : Proper channel? := by
  intro vs e h
  unfold channel? at h
  split at h <;> cases h

private theorem proper_reader (c : ServerCommand) : Proper (reader c) := by
  refine proper_bind proper_header fun ⟨_, tag⟩ => ?_
  cases c <;> unfold body
  case error => exact proper_bind (proper_next _ _) fun _ => proper_pure _
  case reply => exact proper_pure _
  case request =>
    exact proper_bind proper_channel fun _ => proper_bind (proper_next _ _) fun _ => proper_pure _
  case suspended =>
    exact proper_bind proper_channel fun _ => proper_bind (proper_next _ _) fun _ => proper_pure _
  case underflow => exact proper_bind proper_channel? fun _ => proper_pure _
  case started => exact proper_bind proper_channel? fun _ => proper_pure _
  all_goals exact proper_bind proper_channel fun _ => proper_pure _

private theorem proper_reply (s : ReplyShape) : Proper (replyReader s) := by
  refine proper_bind proper_header fun ⟨_, tag⟩ => proper_bind (proper_require _ _) fun _ => ?_
  cases s <;> unfold replyBody
  case auth =>
    exact proper_bind (proper_next _ _) fun _ => proper_bind (proper_require _ _) fun _ =>
      proper_pure _
  case clientName => exact proper_bind (proper_next _ _) fun _ => proper_pure _
  case created =>
    refine proper_bind proper_channel fun _ => ?_
    iterate 6 refine proper_bind (proper_next _ _) fun _ => ?_
    exact proper_bind (proper_require _ _) fun _ => proper_bind (proper_next _ _) fun _ =>
      proper_bind (proper_require _ _) fun _ => proper_pure _
  case latency =>
    iterate 7 refine proper_bind (proper_next _ _) fun _ => ?_
    exact proper_pure _
  case ack => exact proper_pure _

/-- What the error of a decoder of server payloads can be: over the limit exactly when the
payload is, otherwise malformed bytes or a protocol error, both of the sound server. -/
def ErrorOf (lim : Limits) (b : ByteArray) (e : Error) : Prop :=
  (lim.audioReply < b.size ∧ e = .limitExceeded .audioReply b.size lim.audioReply) ∨
  (b.size ≤ lim.audioReply ∧
    ((∃ o m, e = .malformed Frame.source o m) ∨ ∃ m, e = .protocol Frame.source m))

private theorem parse_error {α : Type} {lim : Limits} {b : ByteArray} {n : Nat} {x : Fields α}
    {e : Error} (hx : Proper x) (h : Fields.parse lim b n x = .error e) : ErrorOf lim b e := by
  by_cases big : lim.audioReply < b.size
  · unfold Fields.parse at h
    rw [(Value.decode_oversized big 0 n).2] at h
    exact .inl ⟨big, (Except.error.inj h).symm⟩
  · refine .inr ⟨by omega, ?_⟩
    unfold Fields.parse at h
    split at h
    · rename_i e' he
      cases h
      exact .inl (decodePrefix_error he (by omega))
    · split at h
      · rename_i e' he
        cases h
        exact .inr (hx _ _ he)
      · cases h

end Message

/-! ## Exactly which payloads give which message -/

namespace ServerMessage
open Message

/-- How many values of its payload a message was read from. -/
def count : ServerMessage → Nat
  | .reply _ | .other _ => 2
  | .request _ _ | .suspended _ _ => 4
  | _ => 3

/-- The first `count` values of a payload say this message. -/
def Reads (vs : List Value) : ServerMessage → Prop
  | .reply t => vs = [.u32 2, .u32 t]
  | .error t code => vs = [.u32 0, .u32 t, .u32 code]
  | .request c n =>
    c ≠ Frame.controlChannel ∧ ∃ tag, vs = [.u32 61, .u32 tag, .u32 c, .u32 n]
  | .overflow c => c ≠ Frame.controlChannel ∧ ∃ tag, vs = [.u32 62, .u32 tag, .u32 c]
  | .underflow (some c) =>
    c ≠ Frame.controlChannel ∧ ∃ tag, vs = [.u32 63, .u32 tag, .u32 c]
  | .underflow none =>
    ∃ tag rest, vs = .u32 63 :: .u32 tag :: rest ∧
      ∀ c, rest = [.u32 c] → c = Frame.controlChannel
  | .started (some c) =>
    c ≠ Frame.controlChannel ∧ ∃ tag, vs = [.u32 86, .u32 tag, .u32 c]
  | .started none =>
    ∃ tag rest, vs = .u32 86 :: .u32 tag :: rest ∧
      ∀ c, rest = [.u32 c] → c = Frame.controlChannel
  | .killed c => c ≠ Frame.controlChannel ∧ ∃ tag, vs = [.u32 64, .u32 tag, .u32 c]
  | .suspended c b =>
    c ≠ Frame.controlChannel ∧ ∃ tag, vs = [.u32 76, .u32 tag, .u32 c, .bool b]
  | .moved c => c ≠ Frame.controlChannel ∧ ∃ tag, vs = [.u32 78, .u32 tag, .u32 c]
  | .other n => ServerCommand.ofCode n = none ∧ ∃ tag, vs = [.u32 n, .u32 tag]

/-- A payload whose first values are a listed command, a tag and `mid` is read by the reader
of that command. -/
private theorem decode_listed {lim : Limits} {b : ByteArray} {c : ServerCommand} {tag : UInt32}
    {mid : List Value} {m : ServerMessage}
    (h : Value.decodePrefix lim b c.count = .ok (.u32 c.code :: .u32 tag :: mid)) :
    decode lim b = .ok m ↔ ∃ rest, body tag c mid = .ok (m, rest) := by
  have two : 2 ≤ c.count := by cases c <;> decide
  have h2 : Fields.parse lim b 2 header = .ok (c.code, tag) :=
    parse_ok.mpr ⟨_, [], decodePrefix_take h two, header_ok.mpr rfl⟩
  unfold decode
  simp only [h2, ServerCommand.ofCode_eq_some.mpr rfl]
  rw [parse_ok]
  constructor
  · rintro ⟨vs, rest, e, hr⟩
    obtain rfl := Except.ok.inj (h.symm.trans e)
    obtain ⟨⟨c', t'⟩, mid', e', hb⟩ := bind_ok.mp hr
    have e' := header_ok.mp e'
    simp only [List.cons.injEq, Value.u32.injEq] at e'
    obtain ⟨rfl, rfl, rfl⟩ := e'
    exact ⟨rest, hb⟩
  · rintro ⟨rest, hb⟩
    exact ⟨_, rest, h, bind_ok.mpr ⟨(c.code, tag), mid, header_ok.mpr rfl, hb⟩⟩

private theorem channel?_eq (vs : List Value) : ∃ c rest, channel? vs = .ok (c, rest) ∧
    ((∃ x, c = some x ∧ x ≠ Frame.controlChannel ∧ vs = .u32 x :: rest) ∨
      (c = none ∧ ∀ x r, vs = .u32 x :: r → x = Frame.controlChannel)) := by
  unfold channel?
  split
  · rename_i c rest
    by_cases h : c = Frame.controlChannel
    · exact ⟨none, rest, by simp [h], .inr ⟨rfl, by rintro x r e; cases e; exact h⟩⟩
    · exact ⟨some c, rest, by simp [h], .inl ⟨c, rfl, h, rfl⟩⟩
  · rename_i h
    exact ⟨none, vs, rfl, .inr ⟨rfl, fun x r e => absurd e (h x r)⟩⟩

private theorem channel?_some {vs rest : List Value} {c : UInt32} :
    channel? vs = .ok (some c, rest) ↔ c ≠ Frame.controlChannel ∧ vs = .u32 c :: rest := by
  constructor
  · intro h
    obtain ⟨c', rest', e, h'⟩ := channel?_eq vs
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj (e.symm.trans h))
    rcases h' with ⟨x, hx, h1, h2⟩ | ⟨hx, -⟩
    · cases hx
      exact ⟨h1, h2⟩
    · cases hx
  · rintro ⟨h, rfl⟩
    simp [channel?, h]

private theorem channel?_none {vs : List Value} :
    (∃ rest, channel? vs = .ok (none, rest)) ↔
      ∀ x r, vs = .u32 x :: r → x = Frame.controlChannel := by
  obtain ⟨c, rest, e, h⟩ := channel?_eq vs
  rw [e]
  rcases h with ⟨x, rfl, h1, h2⟩ | ⟨rfl, h⟩
  · constructor
    · rintro ⟨_, h⟩
      cases h
    · intro h
      exact absurd (h x rest h2) h1
  · exact ⟨fun _ => h, fun _ => ⟨rest, rfl⟩⟩

private theorem eq_nil {n : Nat} {a b : Value} {rest : List Value} {lim : Limits} {p : ByteArray}
    (h : Value.decodePrefix lim p 2 = .ok (a :: b :: rest)) (_ : n = 0) : rest = [] := by
  have := (Value.decodePrefix_ok h).1
  simp only [List.length_cons] at this
  exact List.eq_nil_of_length_eq_zero (by omega)

private theorem nameless_rest {lim : Limits} {p : ByteArray} {a b : Value} {rest : List Value}
    (h : Value.decodePrefix lim p 3 = .ok (a :: b :: rest))
    (hr : ∀ c, rest = [.u32 c] → c = Frame.controlChannel) (x : UInt32) (r : List Value)
    (e : rest = .u32 x :: r) : x = Frame.controlChannel := by
  subst e
  have := (Value.decodePrefix_ok h).1
  simp only [List.length_cons] at this
  obtain rfl := List.eq_nil_of_length_eq_zero (l := r) (by omega)
  exact hr x rfl

/-- **What each message is read from (M-6).** A payload decodes to `m` exactly when its first
`m.count` values can be decoded and say `m`. -/
theorem decode_iff {lim : Limits} {b : ByteArray} {m : ServerMessage} :
    decode lim b = .ok m ↔ ∃ vs, Value.decodePrefix lim b m.count = .ok vs ∧ m.Reads vs := by
  constructor
  · intro h
    have h0 := h
    unfold decode at h
    split at h
    · cases h
    · rename_i code tag hh
      obtain ⟨vs, rest, hp, hv⟩ := parse_ok.mp hh
      obtain rfl := header_ok.mp hv
      obtain rfl := eq_nil hp rfl
      split at h
      · rename_i hc
        cases h
        exact ⟨_, hp, hc, tag, rfl⟩
      · rename_i c hc
        obtain rfl := ServerCommand.ofCode_eq_some.mp hc
        obtain ⟨vs, rest, hq, hr⟩ := parse_ok.mp h
        obtain ⟨⟨c', t'⟩, mid, e', hb⟩ := bind_ok.mp hr
        obtain rfl := header_ok.mp e'
        have two : 2 ≤ c.count := by cases c <;> decide
        have e2 := Except.ok.inj (hp.symm.trans (decodePrefix_take hq two))
        simp only [List.take_succ_cons, List.take_zero, List.cons.injEq, Value.u32.injEq,
          and_true] at e2
        obtain ⟨rfl, rfl⟩ := e2
        have len := (Value.decodePrefix_ok hq).1
        dsimp only at hb
        cases c <;>
          simp only [body, bind_ok, pure_ok, channel_ok, u32_ok, bool_ok,
            ServerCommand.count, List.length_cons] at hb len
        case error =>
          obtain ⟨_, _, rfl, rfl, rfl⟩ := hb
          obtain rfl := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (by simpa using len))
          exact ⟨_, hq, rfl⟩
        case reply =>
          obtain ⟨rfl, rfl⟩ := hb
          exact ⟨_, hp, rfl⟩
        case request =>
          obtain ⟨_, _, ⟨hc, rfl⟩, _, _, rfl, rfl, rfl⟩ := hb
          obtain rfl := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (by simpa using len))
          exact ⟨_, hq, hc, _, rfl⟩
        case suspended =>
          obtain ⟨_, _, ⟨hc, rfl⟩, _, _, rfl, rfl, rfl⟩ := hb
          obtain rfl := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (by simpa using len))
          exact ⟨_, hq, hc, _, rfl⟩
        case underflow =>
          obtain ⟨c, r, hc, rfl, rfl⟩ := hb
          cases c with
          | some c =>
            obtain ⟨ne, rfl⟩ := channel?_some.mp hc
            obtain rfl := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (by simpa using len))
            exact ⟨_, hq, ne, _, rfl⟩
          | none =>
            exact ⟨_, hq, _, _, rfl, fun x hx => channel?_none.mp ⟨_, hc⟩ x [] hx⟩
        case started =>
          obtain ⟨c, r, hc, rfl, rfl⟩ := hb
          cases c with
          | some c =>
            obtain ⟨ne, rfl⟩ := channel?_some.mp hc
            obtain rfl := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (by simpa using len))
            exact ⟨_, hq, ne, _, rfl⟩
          | none =>
            exact ⟨_, hq, _, _, rfl, fun x hx => channel?_none.mp ⟨_, hc⟩ x [] hx⟩
        all_goals
          obtain ⟨_, _, ⟨hc, rfl⟩, rfl, rfl⟩ := hb
          obtain rfl := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (by simpa using len))
          exact ⟨_, hq, hc, _, rfl⟩
  · rintro ⟨vs, h, hr⟩
    cases m
    case other n =>
      obtain ⟨hn, tag, rfl⟩ := hr
      have h2 : Fields.parse lim b 2 header = .ok (n, tag) :=
        parse_ok.mpr ⟨_, [], h, header_ok.mpr rfl⟩
      unfold decode
      simp only [h2, hn]
    case reply t =>
      obtain rfl := hr
      exact (decode_listed (c := .reply) h).mpr ⟨[], pure_ok.mpr ⟨rfl, rfl⟩⟩
    case error t code =>
      obtain rfl := hr
      exact (decode_listed (c := .error) h).mpr
        ⟨[], bind_ok.mpr ⟨_, _, u32_ok.mpr rfl, pure_ok.mpr ⟨rfl, rfl⟩⟩⟩
    case request =>
      obtain ⟨hc, tag, rfl⟩ := hr
      exact (decode_listed (c := .request) h).mpr ⟨[], bind_ok.mpr ⟨_, _, channel_ok.mpr ⟨hc, rfl⟩,
        bind_ok.mpr ⟨_, _, u32_ok.mpr rfl, pure_ok.mpr ⟨rfl, rfl⟩⟩⟩⟩
    case suspended =>
      obtain ⟨hc, tag, rfl⟩ := hr
      exact (decode_listed (c := .suspended) h).mpr ⟨[], bind_ok.mpr ⟨_, _,
        channel_ok.mpr ⟨hc, rfl⟩, bind_ok.mpr ⟨_, _, bool_ok.mpr rfl, pure_ok.mpr ⟨rfl, rfl⟩⟩⟩⟩
    case overflow =>
      obtain ⟨hc, tag, rfl⟩ := hr
      exact (decode_listed (c := .overflow) h).mpr
        ⟨[], bind_ok.mpr ⟨_, _, channel_ok.mpr ⟨hc, rfl⟩, pure_ok.mpr ⟨rfl, rfl⟩⟩⟩
    case killed =>
      obtain ⟨hc, tag, rfl⟩ := hr
      exact (decode_listed (c := .killed) h).mpr
        ⟨[], bind_ok.mpr ⟨_, _, channel_ok.mpr ⟨hc, rfl⟩, pure_ok.mpr ⟨rfl, rfl⟩⟩⟩
    case moved =>
      obtain ⟨hc, tag, rfl⟩ := hr
      exact (decode_listed (c := .moved) h).mpr
        ⟨[], bind_ok.mpr ⟨_, _, channel_ok.mpr ⟨hc, rfl⟩, pure_ok.mpr ⟨rfl, rfl⟩⟩⟩
    case underflow c =>
      cases c with
      | some c =>
        obtain ⟨hc, tag, rfl⟩ := hr
        exact (decode_listed (c := .underflow) h).mpr ⟨[], bind_ok.mpr ⟨_, _,
          channel?_some.mpr ⟨hc, rfl⟩, pure_ok.mpr ⟨rfl, rfl⟩⟩⟩
      | none =>
        obtain ⟨tag, rest, rfl, hr⟩ := hr
        obtain ⟨r, hc⟩ := channel?_none.mpr (nameless_rest h hr)
        exact (decode_listed (c := .underflow) h).mpr ⟨r, bind_ok.mpr ⟨_, _, hc,
          pure_ok.mpr ⟨rfl, rfl⟩⟩⟩
    case started c =>
      cases c with
      | some c =>
        obtain ⟨hc, tag, rfl⟩ := hr
        exact (decode_listed (c := .started) h).mpr ⟨[], bind_ok.mpr ⟨_, _,
          channel?_some.mpr ⟨hc, rfl⟩, pure_ok.mpr ⟨rfl, rfl⟩⟩⟩
      | none =>
        obtain ⟨tag, rest, rfl, hr⟩ := hr
        obtain ⟨r, hc⟩ := channel?_none.mpr (nameless_rest h hr)
        exact (decode_listed (c := .started) h).mpr ⟨r, bind_ok.mpr ⟨_, _, hc,
          pure_ok.mpr ⟨rfl, rfl⟩⟩⟩

/-- **The only errors of the message decoder (M-7 (d)).** -/
theorem decode_error {lim : Limits} {b : ByteArray} {e : Error} (h : decode lim b = .error e) :
    ErrorOf lim b e := by
  unfold decode at h
  split at h
  · rename_i e' he
    cases h
    exact parse_error proper_header he
  · split at h
    · cases h
    · exact parse_error (proper_reader _) h

/-- A decoded message is one the model server can send. -/
theorem decode_valid {lim : Limits} {b : ByteArray} {m : ServerMessage}
    (h : decode lim b = .ok m) : m.Valid := by
  obtain ⟨vs, -, hr⟩ := decode_iff.mp h
  cases m
  case underflow c => cases c <;> first | trivial | exact hr.1
  case started c => cases c <;> first | trivial | exact hr.1
  all_goals first | trivial | exact hr.1

/-- A message is read from command and tag at least: ten bytes. -/
theorem decode_size {lim : Limits} {b : ByteArray} {m : ServerMessage}
    (h : decode lim b = .ok m) : 10 ≤ b.size ∧ b.size ≤ lim.audioReply := by
  unfold decode at h
  split at h
  · cases h
  · rename_i code tag hh
    obtain ⟨vs, rest, hp, hv⟩ := parse_ok.mp hh
    obtain rfl := header_ok.mp hv
    obtain rfl := eq_nil hp rfl
    obtain ⟨-, -, h1, h2, -⟩ := Value.decodePrefix_ok hp
    exact ⟨h1, h2⟩

private theorem values_reads {m : ServerMessage} (hv : m.Valid) (tag : UInt32) :
    m.Reads (m.values tag) := by
  cases m
  case underflow c =>
    cases c with
    | none => exact ⟨tag, [], rfl, fun _ h => by cases h⟩
    | some c => exact ⟨hv, tag, rfl⟩
  case started c =>
    cases c with
    | none => exact ⟨tag, [], rfl, fun _ h => by cases h⟩
    | some c => exact ⟨hv, tag, rfl⟩
  all_goals first | exact ⟨hv, tag, rfl⟩ | rfl

private theorem values_length {m : ServerMessage} (hn : ¬ m.Nameless) (tag : UInt32) :
    (m.values tag).length = m.count := by
  cases m
  case underflow c =>
    cases c with
    | none => exact absurd (.inl rfl) hn
    | some c => rfl
  case started c =>
    cases c with
    | none => exact absurd (.inr rfl) hn
    | some c => rfl
  all_goals rfl

/-- The encoder succeeds exactly on a valid message whose values the value encoder takes. -/
theorem encode_ok {lim : Limits} {m : ServerMessage} {tag : UInt32} {extra : List Value}
    {b : ByteArray} : encode lim m tag extra = .ok b ↔
      m.Valid ∧ Value.encodeAll lim (m.values tag ++ extra) = .ok b := by
  unfold encode
  by_cases h : m.Valid <;> simp [h]

/-- **Round trip of a message (M-6, B-2).** It holds for any tag, with any further values and
any bytes after them; a message that names no stream must have nothing after it. -/
theorem decode_encode {lim : Limits} {m : ServerMessage} {tag : UInt32} {extra : List Value}
    {b : ByteArray} (ok : encode lim m tag extra = .ok b) (suf : ByteArray)
    (fit : (b ++ suf).size ≤ lim.audioReply)
    (named : m.Nameless → extra = [] ∧ suf = .empty) : decode lim (b ++ suf) = .ok m := by
  obtain ⟨hv, ok⟩ := encode_ok.mp ok
  refine decode_iff.mpr ⟨m.values tag, ?_, values_reads hv tag⟩
  by_cases hn : m.Nameless
  · obtain ⟨rfl, rfl⟩ := named hn
    rw [ByteArray.append_empty]
    rw [List.append_nil] at ok
    refine Value.decodePrefix_encodeAll_all ok ?_
    rcases hn with rfl | rfl <;> exact Nat.le_succ 2
  · have hl := values_length hn tag
    have := Value.decodePrefix_encodeAll ok suf fit (n := m.count) (by simp [hl])
    rw [← hl, List.take_left] at this
    rw [← hl]
    exact this

/-- Every valid message can be sent by the model server. -/
theorem encode_valid {lim : Limits} {m : ServerMessage} (hv : m.Valid) (tag : UInt32)
    (room : 20 ≤ lim.audioReply) : ∃ b, encode lim m tag = .ok b := by
  refine ⟨_, encode_ok.mpr ⟨hv, Value.encodeAll_valid ⟨?_, ?_⟩ ?_⟩⟩
  · cases m
    case underflow c => cases c <;> simp [values, Value.Valid]
    case started c => cases c <;> simp [values, Value.Valid]
    all_goals simp [values, Value.Valid]
  · cases m
    case underflow c => cases c <;> rfl
    case started c => cases c <;> rfl
    all_goals rfl
  · refine Nat.le_trans ?_ room
    cases m
    case underflow c => cases c <;> simp [values, Value.wireSizeAll, Value.wireSize]
    case started c => cases c <;> simp [values, Value.wireSizeAll, Value.wireSize]
    all_goals simp [values, Value.wireSizeAll, Value.wireSize]

end ServerMessage

/-! ## Exactly which payloads give which reply -/

/-- The values after command and tag say this reply. -/
def Reply.Reads (vs : List Value) : Reply → Prop
  | .auth v => 13 ≤ v ∧ ∃ word, vs = [.u32 word] ∧ v = word.toNat % 65536
  | .clientName i => vs = [.u32 i]
  | .created c => c.Valid ∧
    vs = [.u32 c.channel, .u32 c.index, .u32 c.credit, .u32 c.buffer.cap, .u32 c.buffer.target,
      .u32 c.buffer.prebuffer, .u32 c.buffer.minRequest, .sampleSpec c.spec]
  | .latency p => ∃ v1 v2 v3 v4,
    vs = [v1, v2, .bool p.playing, v3, v4, .s64 p.writeIndex, .s64 p.readIndex]
  | .ack => vs = []

section
open Message

private theorem two_le_replyCount (s : ReplyShape) : 2 ≤ replyCount s := by cases s <;> decide

private theorem replyBody_ok {s : ReplyShape} {vs rest : List Value} {r : Reply} :
    replyBody s vs = .ok (r, rest) ↔ r.shape = s ∧ ∃ ws, vs = ws ++ rest ∧ r.Reads ws := by
  constructor
  · intro h
    cases s <;>
      simp only [replyBody, bind_ok, pure_ok, channel_ok, u32_ok, bool_ok, s64_ok, spec_ok, any_ok,
        require_ok] at h
    case auth =>
      obtain ⟨w, _, rfl, _, _, ⟨h, rfl⟩, rfl, rfl⟩ := h
      exact ⟨rfl, [_], rfl, h, w, rfl, rfl⟩
    case clientName =>
      obtain ⟨w, _, rfl, rfl, rfl⟩ := h
      exact ⟨rfl, [_], rfl, rfl⟩
    case created =>
      obtain ⟨_, _, ⟨hc, rfl⟩, _, _, rfl, _, _, rfl, _, _, rfl, _, _, rfl, _, _, rfl, _, _, rfl,
        _, _, ⟨hb, rfl⟩, _, _, rfl, _, _, ⟨hs, rfl⟩, rfl, rfl⟩ := h
      exact ⟨rfl, [_, _, _, _, _, _, _, _], rfl, ⟨hc, hb, hs⟩, rfl⟩
    case latency =>
      obtain ⟨_, _, rfl, _, _, rfl, _, _, rfl, _, _, rfl, _, _, rfl, _, _, rfl, _, _, rfl,
        rfl, rfl⟩ := h
      exact ⟨rfl, [_, _, _, _, _, _, _], rfl, _, _, _, _, rfl⟩
    case ack =>
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, [], rfl, rfl⟩
  · rintro ⟨rfl, ws, rfl, h⟩
    cases r <;>
      simp only [Reply.shape, replyBody, bind_ok, pure_ok, channel_ok, u32_ok, bool_ok, s64_ok,
        spec_ok, any_ok, require_ok]
    case auth =>
      obtain ⟨h, w, rfl, rfl⟩ := h
      exact ⟨w, _, rfl, (), _, ⟨h, rfl⟩, rfl, rfl⟩
    case clientName =>
      obtain rfl := h
      exact ⟨_, _, rfl, rfl, rfl⟩
    case created =>
      obtain ⟨⟨hc, hb, hs⟩, rfl⟩ := h
      exact ⟨_, _, ⟨hc, rfl⟩, _, _, rfl, _, _, rfl, _, _, rfl, _, _, rfl, _, _, rfl, _, _, rfl,
        (), _, ⟨hb, rfl⟩, _, _, rfl, (), _, ⟨hs, rfl⟩, rfl, rfl⟩
    case latency =>
      obtain ⟨_, _, _, _, rfl⟩ := h
      exact ⟨_, _, rfl, _, _, rfl, _, _, rfl, _, _, rfl, _, _, rfl, _, _, rfl, _, _, rfl, rfl, rfl⟩
    case ack =>
      obtain rfl := h
      exact ⟨trivial, rfl⟩

private theorem Reply.reads_length {r : Reply} {vs : List Value} (h : r.Reads vs) :
    vs.length + 2 = replyCount r.shape := by
  cases r
  case auth => obtain ⟨_, _, rfl, _⟩ := h; rfl
  case clientName => obtain rfl := h; rfl
  case created => obtain ⟨_, rfl⟩ := h; rfl
  case latency => obtain ⟨_, _, _, _, rfl⟩ := h; rfl
  case ack => obtain rfl := h; rfl

/-- **What each reply is read from (M-6).** A payload decodes to `r` for a shape exactly when
`r` has that shape and the first values of the payload are the reply command, a tag, and
values that say `r`. -/
theorem decodeReply_iff {lim : Limits} {s : ReplyShape} {b : ByteArray} {r : Reply} :
    decodeReply lim s b = .ok r ↔ r.shape = s ∧ ∃ tag vs, r.Reads vs ∧
      Value.decodePrefix lim b (replyCount s) = .ok (.u32 2 :: .u32 tag :: vs) := by
  unfold decodeReply
  rw [parse_ok]
  constructor
  · rintro ⟨vs, rest, hp, h⟩
    obtain ⟨⟨c, tag⟩, mid, h1, h'⟩ := bind_ok.mp h
    obtain rfl := header_ok.mp h1
    obtain ⟨_, _, h2, h⟩ := bind_ok.mp h'
    obtain ⟨hc, rfl⟩ := require_ok.mp h2
    have hc : c = 2 := hc
    subst hc
    obtain ⟨hs, ws, rfl, hw⟩ := replyBody_ok.mp h
    have len := (Value.decodePrefix_ok hp).1
    have := Reply.reads_length hw
    rw [hs] at this
    simp only [List.length_cons, List.length_append] at len
    obtain rfl := List.eq_nil_of_length_eq_zero (l := rest) (by omega)
    rw [List.append_nil] at hp
    exact ⟨hs, tag, ws, hw, hp⟩
  · rintro ⟨hs, tag, vs, hw, hp⟩
    exact ⟨_, [], hp, bind_ok.mpr ⟨_, _, header_ok.mpr rfl, bind_ok.mpr ⟨(), _,
      require_ok.mpr ⟨rfl, rfl⟩, replyBody_ok.mpr ⟨hs, vs, by simp, hw⟩⟩⟩⟩

/-- **The only errors of the reply decoder (M-7 (d)).** -/
theorem decodeReply_error {lim : Limits} {s : ReplyShape} {b : ByteArray} {e : Error}
    (h : decodeReply lim s b = .error e) : ErrorOf lim b e := parse_error (proper_reply s) h

/-- A payload that decodes as a reply of any shape is a `reply` message. -/
theorem decodeReply_message {lim : Limits} {s : ReplyShape} {b : ByteArray} {r : Reply}
    (h : decodeReply lim s b = .ok r) : ∃ tag, ServerMessage.decode lim b = .ok (.reply tag) := by
  obtain ⟨-, tag, vs, -, hp⟩ := decodeReply_iff.mp h
  exact ⟨tag, ServerMessage.decode_iff.mpr
    ⟨_, decodePrefix_take hp (two_le_replyCount _), rfl⟩⟩

/-- A decoded reply is one the client accepts. -/
theorem decodeReply_valid {lim : Limits} {s : ReplyShape} {b : ByteArray} {r : Reply}
    (h : decodeReply lim s b = .ok r) : r.Valid := by
  obtain ⟨-, _, _, hr, -⟩ := decodeReply_iff.mp h
  cases r
  case auth =>
    obtain ⟨h, w, -, rfl⟩ := hr
    exact ⟨h, Nat.mod_lt _ (by decide)⟩
  case created => exact hr.1
  all_goals trivial

private theorem Reply.values_reads {r : Reply} (hv : r.Valid) : r.Reads r.values := by
  cases r
  case auth v =>
    obtain ⟨h1, h2⟩ := hv
    refine ⟨h1, _, rfl, ?_⟩
    rw [UInt32.toNat_ofNat_of_lt' (by simp only [UInt32.size]; omega)]
    omega
  case created => exact ⟨hv, rfl⟩
  case latency => exact ⟨_, _, _, _, rfl⟩
  all_goals rfl

/-- The reply encoder succeeds exactly on a valid reply whose values the value encoder
takes. -/
theorem Reply.encode_ok {lim : Limits} {r : Reply} {tag : UInt32} {extra : List Value}
    {b : ByteArray} : Reply.encode lim tag r extra = .ok b ↔
      r.Valid ∧ Value.encodeAll lim (.u32 2 :: .u32 tag :: (r.values ++ extra)) = .ok b := by
  unfold Reply.encode
  by_cases h : r.Valid <;> simp [h]

/-- **Round trip of a reply (M-6, B-2).** Its shape gives it back, whatever values and bytes
follow it, and the message decoder gives its tag. -/
theorem decodeReply_encode {lim : Limits} {r : Reply} {tag : UInt32} {extra : List Value}
    {b : ByteArray} (ok : r.encode lim tag extra = .ok b) (suf : ByteArray)
    (fit : (b ++ suf).size ≤ lim.audioReply) :
    decodeReply lim r.shape (b ++ suf) = .ok r ∧
      ServerMessage.decode lim (b ++ suf) = .ok (.reply tag) := by
  obtain ⟨hv, ok⟩ := Reply.encode_ok.mp ok
  have hr := Reply.values_reads hv
  have hl := Reply.reads_length hr
  have hp := Value.decodePrefix_encodeAll ok suf fit (n := replyCount r.shape) (by
    simp only [List.length_cons, List.length_append]
    omega)
  rw [← hl] at hp
  simp only [List.take_succ_cons, List.take_left] at hp
  rw [hl] at hp
  exact ⟨decodeReply_iff.mpr ⟨rfl, tag, _, hr, hp⟩, ServerMessage.decode_iff.mpr
    ⟨_, decodePrefix_take hp (two_le_replyCount _), rfl⟩⟩

/-- Every valid reply can be sent by the model server. -/
theorem Reply.encode_valid {lim : Limits} {r : Reply} (hv : r.Valid) (tag : UInt32)
    (room : 65 ≤ lim.audioReply) : ∃ b, r.encode lim tag = .ok b := by
  refine ⟨_, Reply.encode_ok.mpr ⟨hv, Value.encodeAll_valid ⟨?_, ?_⟩ ?_⟩⟩
  · cases r <;> simp [Reply.values, Value.Valid]
  · cases r <;> rfl
  · refine Nat.le_trans ?_ room
    cases r <;> simp [Reply.values, Value.wireSizeAll, Value.wireSize]

end

/-! ## A message inside the byte stream -/

/-- **From the socket to the message (M-6).** A valid message in a control frame is found by
the scanner between any other bytes, and gives itself: what stands before or after its frame
has no influence. -/
theorem ServerMessage.ofFrame_scan {lim : Limits} {m : ServerMessage} {tag : UInt32}
    {p f : ByteArray} (okm : encode lim m tag = .ok p) (okf : Frame.encodeControl lim p = .ok f)
    (pre suf : ByteArray) :
    Frame.scan lim (pre ++ f ++ suf) pre.size = .ok (.done (.control p) (pre.size + f.size)) ∧
      ofFrame lim (.control p) = .ok (some m) := by
  refine ⟨Frame.scan_encode_at okf pre suf, ?_⟩
  have fit := (Value.encodeAll_eq_ok.mp (encode_ok.mp okm).2)
  have h := decode_encode okm .empty (by
    rw [ByteArray.append_empty, fit.2.2, Value.layoutAll_size]
    exact fit.2.1) fun _ => ⟨rfl, rfl⟩
  rw [ByteArray.append_empty] at h
  show (decode lim p).map some = _
  rw [h]
  rfl

end LeanGtk.Pulse.Wire
