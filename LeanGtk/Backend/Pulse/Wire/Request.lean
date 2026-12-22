import LeanGtk.Audio.Format
import LeanGtk.Backend.Pulse.Wire.Value

/-!
# Sound-server requests: the closed set (Plan.md §4.15 M-6, M-9; §4.10 B-2; §3.4)

Everything the sound client can send at protocol version 13, written from
`docs/sound-protocol.md` (sections 4.6, 6 and 8); nothing here is ported. `Request` has one
constructor for each of the eight control commands, and `Request.Packet` adds the ninth thing
a client sends, audio data on a stream's channel. No constructor records, loads a module,
uploads a sample, or touches another client, a sink or a default (M-9).

| Constructor | Command | Fields after command and tag |
|---|---|---|
| `auth` | 8 | version word 13, a cookie of 256 bytes |
| `setClientName` | 9 | a property list with `application.name` |
| `create` | 3 | the 21 fields of `Request.Stream.fields` |
| `delete` | 4 | channel |
| `cork` | 41 | channel, true to pause or false to resume |
| `flush` | 42 | channel |
| `drain` | 12 | channel |
| `latency` | 14 | channel, a zero time value |

What the caller chooses is in the constructors; everything else is a constant here, so a
creation request is always a plain playback stream on the server's default sink at unity
volume. Numbers that come from arithmetic (rate, buffer sizes, sync id) are `Nat` and are
checked before they are narrowed; nothing is truncated.

`Request.encode` refuses, writing nothing (`Request.check`, `Request.encode_ok_iff`):

* the tag `0xFFFFFFFF`, which the document reserves for unsolicited messages;
* a name with a NUL character or of more than `Request.maxName` bytes of UTF-8;
* a sound spec outside `Audio.Spec.Valid`, or a rate above the server's 768 000 Hz;
* a buffer size of 0 (the document's two sources disagree about it) or of `0xFFFFFFFF` and
  above (that value means "server default", which is written `none`);
* a sync id that does not fit 32 bits;
* a stream channel equal to `0xFFFFFFFF`, which is not a stream but the control channel;
* a payload above `Limits.audioReply`, which only a limit lowered below 353 bytes can cause.

The model decoder is in `RequestModel.lean`.
-/

namespace LeanGtk.Pulse.Wire

namespace Request

/-! ## The parts of a request -/

/-- The protocol version this client speaks. As a version word it has no flag bits, so it
never asks for shared memory. -/
def version : UInt32 := 13

/-- "None" for an index and "let the server choose" for a buffer size. -/
def unset : UInt32 := 0xFFFFFFFF

/-- The tag of unsolicited messages, which no request may use. -/
def reservedTag : UInt32 := 0xFFFFFFFF

/-- Unity volume. Gain is applied by the toolkit itself (M-2). -/
def unity : UInt32 := 0x10000

/-- The largest client or stream name, in bytes of UTF-8. -/
def maxName : Nat := 256

/-- The highest sample rate a server takes, in Hz. -/
def maxRate : Nat := 768000

/-- An authentication cookie: exactly 256 bytes. It has no `Repr`, so it is not printed by
accident. -/
structure Cookie where
  /-- The secret bytes. -/
  bytes : ByteArray
  /-- There are exactly 256 of them. -/
  size_eq : bytes.size = 256
  deriving DecidableEq

/-- The checked constructor: any other size is refused. -/
def Cookie.ofBytes (b : ByteArray) : Result Cookie :=
  if h : b.size = 256 then .ok ⟨b, h⟩
  else .error (.invalidArgument "sound cookie: not exactly 256 bytes")

/-- A byte string is a cookie exactly when it has 256 bytes, and it is kept unchanged. -/
theorem Cookie.ofBytes_eq_ok {b : ByteArray} {c : Cookie} : ofBytes b = .ok c ↔ b = c.bytes := by
  unfold ofBytes
  constructor
  · intro h
    split at h
    · cases h; rfl
    · cases h
  · rintro rfl
    simp only [c.size_eq, ↓reduceDIte]

/-- The cookie of 256 zero bytes, sent when no cookie can be read. -/
def Cookie.zero : Cookie := ⟨⟨Array.replicate 256 0⟩, by simp [ByteArray.size]⟩

/-- Buffer sizes of a stream, in bytes. `none` lets the server choose. -/
structure Buffer where
  /-- The fill the server aims for: it asks for more only while it holds less. -/
  target : Nat
  /-- The hard cap of the server's buffer. -/
  capacity : Option Nat := none
  /-- Playback starts once this much is buffered; by default the target. -/
  prebuffer : Option Nat := none
  /-- The server never asks for fewer bytes than this at once. -/
  minRequest : Option Nat := none
  deriving DecidableEq, Repr

/-- What a caller chooses about a new playback stream. -/
structure Stream where
  /-- Rate, channel layout and sample format. -/
  spec : Audio.Spec
  /-- The stream's `media.name`. -/
  name : String
  /-- The buffer sizes. -/
  buffer : Buffer
  /-- The synchronisation group. Streams of one connection with equal values are believed to
  start together, so each stream gets its own value. -/
  syncId : Nat
  /-- Whether the stream starts paused. -/
  corked : Bool := false
  deriving DecidableEq, Repr

/-- The eight control commands the client can send. -/
inductive Command where
  /-- Present the protocol version and the cookie. -/
  | auth
  /-- Name this client. -/
  | setClientName
  /-- Open a playback stream. -/
  | create
  /-- Close one of this client's streams. -/
  | delete
  /-- Pause or resume a stream. -/
  | cork
  /-- Drop what the server has buffered for a stream. -/
  | flush
  /-- Ask to be told when everything written has been played. -/
  | drain
  /-- Ask for a stream's read and write positions. -/
  | latency
  deriving DecidableEq, Repr

/-- The command's number on the wire. -/
def Command.code : Command → UInt32
  | .auth => 8
  | .setClientName => 9
  | .create => 3
  | .delete => 4
  | .cork => 41
  | .flush => 42
  | .drain => 12
  | .latency => 14

/-- Different commands have different numbers. -/
theorem Command.code_inj {a b : Command} (h : a.code = b.code) : a = b := by
  cases a <;> cases b <;> first | rfl | (revert h; decide)

end Request

/-- A control request. The set is closed: these are the only commands the client can send. -/
inductive Request where
  /-- Authenticate with protocol version 13. The first packet of a connection. -/
  | auth (cookie : Request.Cookie)
  /-- Set the client's `application.name`. -/
  | setClientName (name : String)
  /-- Open a playback stream on the server's default sink. -/
  | create (stream : Request.Stream)
  /-- Close the stream on `channel`. -/
  | delete (channel : UInt32)
  /-- Pause (`true`) or resume (`false`) the stream on `channel`. -/
  | cork (channel : UInt32) (paused : Bool)
  /-- Drop what the server has buffered for the stream on `channel`. -/
  | flush (channel : UInt32)
  /-- Ask for a reply once the stream on `channel` has played everything. -/
  | drain (channel : UInt32)
  /-- Ask for the read and write positions of the stream on `channel`. -/
  | latency (channel : UInt32)
  deriving DecidableEq

namespace Request

/-- The command of a request. -/
def command : Request → Command
  | .auth _ => .auth
  | .setClientName _ => .setClientName
  | .create _ => .create
  | .delete _ => .delete
  | .cork _ _ => .cork
  | .flush _ => .flush
  | .drain _ => .drain
  | .latency _ => .latency

/-! ## Which requests are acceptable -/

/-- A name the encoder accepts: no zero byte, at most `maxName` bytes. A `String` is always
valid UTF-8. -/
def ValidName (s : String) : Prop := NoZero s.toUTF8 ∧ s.toUTF8.size ≤ maxName

instance (s : String) : Decidable (ValidName s) := by unfold ValidName; infer_instance

/-- A buffer size the encoder accepts: neither 0 nor a value that means "server default" or
does not fit 32 bits. -/
def ValidLength (n : Nat) : Prop := 0 < n ∧ n < 4294967295

instance (n : Nat) : Decidable (ValidLength n) := by unfold ValidLength; infer_instance

/-- Buffer sizes the encoder accepts: every size that is given is a `ValidLength`. -/
def Buffer.Valid (b : Buffer) : Prop :=
  ValidLength b.target ∧ (∀ n ∈ b.capacity, ValidLength n) ∧
    (∀ n ∈ b.prebuffer, ValidLength n) ∧ ∀ n ∈ b.minRequest, ValidLength n

instance (b : Buffer) : Decidable b.Valid := by unfold Buffer.Valid; infer_instance

/-- A stream the encoder accepts. -/
def Stream.Valid (lim : Limits) (s : Stream) : Prop :=
  s.spec.Valid lim ∧ s.spec.rate ≤ maxRate ∧ ValidName s.name ∧ s.buffer.Valid ∧
    s.syncId ≤ maxLength

instance (lim : Limits) (s : Stream) : Decidable (s.Valid lim) := by
  unfold Stream.Valid; infer_instance

/-- A request the encoder accepts. -/
def Valid (lim : Limits) : Request → Prop
  | .auth _ => True
  | .setClientName name => ValidName name
  | .create s => s.Valid lim
  | .delete c | .cork c _ | .flush c | .drain c | .latency c => c ≠ Frame.controlChannel

instance (lim : Limits) (r : Request) : Decidable (r.Valid lim) := by
  cases r <;> unfold Valid <;> infer_instance

/-- Goes on when `p` holds, otherwise refuses the argument. -/
@[inline] def ensure (p : Prop) [Decidable p] (what : String) : Result Unit :=
  if p then .ok () else .error (.invalidArgument what)

/-- Checks a stream before anything is encoded. -/
def Stream.check (lim : Limits) (s : Stream) : Result Unit := do
  let _ ← s.spec.check lim
  ensure (s.spec.rate ≤ maxRate) "sound stream: rate above the server's 768000 Hz"
  ensure (ValidName s.name) "sound stream: name with a NUL or too long"
  ensure s.buffer.Valid "sound stream: buffer size is zero or does not fit 32 bits"
  ensure (s.syncId ≤ maxLength) "sound stream: sync id does not fit 32 bits"

/-- Checks a request before anything is encoded. -/
def check (lim : Limits) : Request → Result Unit
  | .auth _ => .ok ()
  | .setClientName name => ensure (ValidName name) "sound client: name with a NUL or too long"
  | .create s => s.check lim
  | .delete c | .cork c _ | .flush c | .drain c | .latency c =>
    ensure (c ≠ Frame.controlChannel) "sound request: the control channel is not a stream"

private theorem ensure_iff {p : Prop} [Decidable p] {what : String} :
    ensure p what = .ok () ↔ p := by
  unfold ensure
  split <;> simp_all

private theorem seq_iff {α β : Type} {x : Result α} {y : Result β} {b : β} :
    (x >>= fun _ => y) = .ok b ↔ (∃ a, x = .ok a) ∧ y = .ok b := by
  cases x <;> simp [bind, Except.bind]

private theorem unit_iff {x : Result Unit} : (∃ a, x = .ok a) ↔ x = .ok () :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨_, h⟩⟩

/-- The executable check of a stream implements its validity predicate. -/
theorem Stream.check_iff {lim : Limits} {s : Stream} : s.check lim = .ok () ↔ s.Valid lim := by
  have hs : (∃ a, s.spec.check lim = .ok a) ↔ s.spec.Valid lim :=
    ⟨fun ⟨_, h⟩ => ((Audio.Spec.check_eq_ok_iff ..).mp h).1,
      fun h => ⟨_, Audio.Spec.check_of_valid h⟩⟩
  unfold Stream.check Stream.Valid
  simp only [seq_iff, unit_iff, ensure_iff, hs]

/-- The executable check of a request implements its validity predicate. -/
theorem check_iff {lim : Limits} {r : Request} : r.check lim = .ok () ↔ r.Valid lim := by
  cases r <;> simp only [check, Valid, ensure_iff, Stream.check_iff]

/-! ## Fields -/

/-- The wire code of a sample format. -/
def formatCode : Audio.SampleFormat → UInt8
  | .u8 => 0
  | .s16le => 3

/-- The channel positions: mono, or front left and front right. -/
def positions : Audio.Channels → ByteArray
  | .mono => [0].toByteArray
  | .stereo => [1, 2].toByteArray

/-- A buffer size on the wire. -/
def sizeWord : Option Nat → UInt32
  | none => unset
  | some n => n.toUInt32

/-- The 21 fields of a creation request at version 13, in order. -/
def Stream.fields (s : Stream) : List Value :=
  [ .sampleSpec ⟨formatCode s.spec.format, s.spec.channels.count.toUInt8, s.spec.rate.toUInt32⟩,
    .channelMap (positions s.spec.channels),
    .u32 unset,                              -- sink index: none
    .null,                                   -- sink name: the server chooses
    .u32 (sizeWord s.buffer.capacity),
    .bool s.corked,
    .u32 s.buffer.target.toUInt32,
    .u32 (sizeWord s.buffer.prebuffer),
    .u32 (sizeWord s.buffer.minRequest),
    .u32 s.syncId.toUInt32,
    .volumes (List.replicate s.spec.channels.count unity),
    .bool false,                             -- no remap channels
    .bool false,                             -- no remix channels
    .bool false,                             -- fix format
    .bool false,                             -- fix rate
    .bool false,                             -- fix channels
    .bool false,                             -- no move
    .bool false,                             -- variable rate
    .bool false,                             -- start muted
    .bool false,                             -- adjust latency
    .props [.text "media.name" s.name] ]

/-- The fields of a request after its command and tag. -/
def fields : Request → List Value
  | .auth cookie => [.u32 version, .bytes cookie.bytes]
  | .setClientName name => [.props [.text "application.name" name]]
  | .create s => s.fields
  | .delete c | .flush c | .drain c => [.u32 c]
  | .cork c paused => [.u32 c, .bool paused]
  | .latency c => [.u32 c, .time 0 0]

/-- All the values of a control packet: command, tag, fields. -/
def values (tag : UInt32) (r : Request) : List Value :=
  .u32 r.command.code :: .u32 tag :: r.fields

/-- The payload size of a request in bytes, command and tag included. -/
def payloadSize : Request → Nat
  | .auth _ => 276
  | .setClientName name => 41 + name.toUTF8.size
  | .create s => 87 + 5 * s.spec.channels.count + s.name.toUTF8.size
  | .delete _ | .flush _ | .drain _ => 15
  | .cork _ _ => 16
  | .latency _ => 24

/-! ## Encoding -/

/-- Encodes a request with its tag as one whole control frame. Fails, writing nothing, on the
reserved tag, on a request that is not `Valid`, and on a payload above
`Limits.audioReply`. -/
def encode (lim : Limits) (tag : UInt32) (r : Request) : Result ByteArray := do
  ensure (tag ≠ reservedTag) "sound request: reserved tag"
  r.check lim
  let payload ← Value.encodeAll lim (r.values tag)
  Frame.encodeControl lim payload

/-- Everything the client can put on the socket: a control request with its tag, or audio
bytes appended to one of its streams. -/
inductive Packet where
  /-- A control frame. -/
  | control (tag : UInt32) (request : Request)
  /-- An audio frame: `data` is appended to the stream on `channel`. -/
  | audio (channel : UInt32) (data : ByteArray)
  deriving DecidableEq

/-- Encodes one packet as one frame. Audio goes through `Frame.encodeAudio` with offset 0
relative to the write index; it is refused when it is empty, above 64 KiB or above
`Limits.audioReply`, or addressed to the control channel. -/
def Packet.encode (lim : Limits) : Packet → Result ByteArray
  | .control tag r => r.encode lim tag
  | .audio channel data => Frame.encodeAudio lim channel data

/-- A packet the encoder accepts. -/
def Packet.Valid (lim : Limits) : Packet → Prop
  | .control tag r => tag ≠ reservedTag ∧ r.Valid lim ∧ r.payloadSize ≤ lim.audioReply
  | .audio channel data =>
    channel ≠ Frame.controlChannel ∧ 0 < data.size ∧ data.size ≤ Frame.maxSend ∧
      data.size ≤ lim.audioReply

/-! ## The values of a valid request always encode -/

private theorem text_valid {key name : String} (hk : NoZero key.toUTF8) (hn : ValidName name) :
    (Property.text key name).Valid := by
  refine ⟨hk, ?_⟩
  have h : name.toUTF8.size ≤ 256 := hn.2
  show (name.toUTF8.push 0).size ≤ 4294967295
  rw [ByteArray.size_push]
  omega

private theorem mediaName : NoZero "media.name".toUTF8 := by decide +kernel
private theorem applicationName : NoZero "application.name".toUTF8 := by decide +kernel

private theorem positions_size (c : Audio.Channels) : (positions c).size = c.count := by
  cases c <;> rfl

/-- The values of a valid request are ones the value encoder takes: names have no zero byte,
counts and lengths fit, and the property list comes last. -/
theorem values_valid {lim : Limits} {r : Request} (h : r.Valid lim) (tag : UInt32) :
    Value.ValidAll (r.values tag) := by
  cases r with
  | auth c =>
    have := c.size_eq
    simp [Value.ValidAll, values, fields, Value.Valid, Value.Placed, Value.placedAfter,
      Value.isString, Value.isProps, maxLength, this]
  | setClientName name =>
    have := text_valid applicationName h
    simpa [Value.ValidAll, values, fields, Value.Valid, Value.Placed, Value.placedAfter,
      Value.isString, Value.isProps] using this
  | create s =>
    have hn := text_valid mediaName h.2.2.1
    have hc := s.spec.channels.count_le_two
    have hp := positions_size s.spec.channels
    have h1 : s.spec.channels.count ≤ 255 := by omega
    simpa [Value.ValidAll, values, fields, Stream.fields, Value.Valid, Value.Placed,
      Value.placedAfter, Value.isString, Value.isProps, hp, h1] using hn
  | _ =>
    simp [Value.ValidAll, values, fields, Value.Valid, Value.Placed, Value.placedAfter,
      Value.isString, Value.isProps]

private theorem mediaName_size : "media.name".toUTF8.size = 10 := by decide +kernel
private theorem applicationName_size : "application.name".toUTF8.size = 16 := by decide +kernel

/-- `payloadSize` is the size of the encoded values. -/
theorem wireSize_values (tag : UInt32) (r : Request) :
    Value.wireSizeAll (r.values tag) = r.payloadSize := by
  cases r with
  | auth c =>
    simp only [Value.wireSizeAll, values, fields, List.foldl, Value.wireSize, c.size_eq,
      payloadSize]
  | setClientName name =>
    simp only [Value.wireSizeAll, values, fields, List.foldl, Value.wireSize, payloadSize,
      Value.propsSize, Property.wireSize, Property.text, ByteArray.size_push,
      applicationName_size]
    omega
  | create s =>
    simp only [Value.wireSizeAll, values, fields, Stream.fields, List.foldl, Value.wireSize,
      payloadSize, Value.propsSize, Property.wireSize, Property.text, ByteArray.size_push,
      mediaName_size, positions_size, List.length_replicate]
    omega
  | _ => rfl

/-- A valid request's payload is not empty and at most 353 bytes. -/
theorem payloadSize_bounds {lim : Limits} {r : Request} (h : r.Valid lim) :
    0 < r.payloadSize ∧ r.payloadSize ≤ 353 := by
  cases r with
  | setClientName name =>
    have : name.toUTF8.size ≤ 256 := h.2
    simp only [payloadSize]
    omega
  | create s =>
    have : s.name.toUTF8.size ≤ 256 := h.2.2.1.2
    have := s.spec.channels.count_le_two
    simp only [payloadSize]
    omega
  | _ => simp [payloadSize]

/-- **When a request encodes (M-6, B-2).** Exactly when its tag is not the reserved one, the
request is valid and its payload is within `Limits.audioReply`; the result is then the control
frame around the reference layout of the request's values. -/
theorem encode_eq_ok {lim : Limits} {tag : UInt32} {r : Request} {b : ByteArray} :
    r.encode lim tag = .ok b ↔
      (tag ≠ reservedTag ∧ r.Valid lim ∧ r.payloadSize ≤ lim.audioReply) ∧
        Value.encodeAll lim (r.values tag) = .ok (Value.layoutAll (r.values tag)) ∧
        Frame.encode lim (.control (Value.layoutAll (r.values tag))) = .ok b := by
  unfold encode
  rw [seq_iff, seq_iff, unit_iff, unit_iff, ensure_iff, check_iff]
  constructor
  · rintro ⟨ht, hv, h⟩
    cases he : Value.encodeAll lim (r.values tag) with
    | error e => rw [he] at h; cases h
    | ok p =>
      rw [he] at h
      obtain ⟨-, fit, rfl⟩ := Value.encodeAll_eq_ok.mp he
      rw [wireSize_values] at fit
      exact ⟨⟨ht, hv, fit⟩, rfl, h⟩
  · rintro ⟨⟨ht, hv, -⟩, he, h⟩
    refine ⟨ht, hv, ?_⟩
    rw [he]
    exact h

/-- A request encodes exactly when `Packet.Valid` says so. -/
theorem encode_ok_iff {lim : Limits} {tag : UInt32} {r : Request} :
    (∃ b, r.encode lim tag = .ok b) ↔
      tag ≠ reservedTag ∧ r.Valid lim ∧ r.payloadSize ≤ lim.audioReply := by
  constructor
  · rintro ⟨b, h⟩
    exact (encode_eq_ok.mp h).1
  · intro h
    have he := Value.encodeAll_valid (values_valid h.2.1 tag)
      (by rw [wireSize_values]; exact h.2.2)
    have hb := payloadSize_bounds h.2.1
    have hs : (Value.layoutAll (r.values tag)).size = r.payloadSize := by
      rw [Value.layoutAll_size, wireSize_values]
    have hf : (Frame.control (Value.layoutAll (r.values tag))).Valid lim := by
      refine ⟨trivial, ?_, ?_, ?_⟩
      · show 0 < (Value.layoutAll _).size
        omega
      · show (Value.layoutAll _).size ≤ 65536
        omega
      · show (Value.layoutAll _).size ≤ _
        rw [hs]
        exact h.2.2
    exact ⟨_, encode_eq_ok.mpr ⟨h, he, Frame.encode_valid hf⟩⟩

/-- A packet encodes exactly when it is valid. -/
theorem Packet.encode_ok_iff {lim : Limits} {p : Packet} :
    (∃ b, p.encode lim = .ok b) ↔ p.Valid lim := by
  cases p with
  | control tag r => exact Request.encode_ok_iff
  | audio c d => exact ⟨fun ⟨_, h⟩ => (Frame.encoded h).1, fun h => ⟨_, Frame.encode_valid h⟩⟩

/-- The frame a packet travels in. -/
def Packet.frame : Packet → Frame
  | .control tag r => .control (Value.layoutAll (r.values tag))
  | .audio c d => .audio c 0 .relative d

/-- An encoded packet is the encoding of its frame. -/
theorem Packet.encode_frame {lim : Limits} {p : Packet} {b : ByteArray}
    (ok : p.encode lim = .ok b) : Frame.encode lim p.frame = .ok b := by
  cases p with
  | control tag r => exact (encode_eq_ok.mp ok).2.2
  | audio c d => exact ok

/-! ## The first bytes of a control frame -/

private theorem layoutAll_cons (v : Value) (vs : List Value) :
    Value.layoutAll (v :: vs) = v.layout ++ Value.layoutAll vs := by
  have aux : ∀ (vs : List Value) (a : ByteArray),
      vs.foldl (fun acc v => acc ++ v.layout) a = a ++ Value.layoutAll vs := by
    intro vs
    induction vs with
    | nil => intro a; exact ByteArray.append_empty.symm
    | cons v vs ih =>
      intro a
      unfold Value.layoutAll
      simp only [List.foldl_cons]
      rw [ih, ih (ByteArray.empty ++ v.layout), ByteArray.empty_append, ByteArray.append_assoc]
  unfold Value.layoutAll
  rw [List.foldl_cons, aux, ByteArray.empty_append]
  rfl

private theorem extract_mid (pre part post : ByteArray) {i j : Nat} (hi : pre.size = i)
    (hj : i + part.size = j) : (pre ++ part ++ post).extract i j = part := by
  subst hi hj
  rw [show pre.size + part.size = (pre ++ part).size from ByteArray.size_append.symm,
    ByteArray.extract_append_size_left, ByteArray.extract_append_eq_right rfl ByteArray.size_append]

/-- **The first ten payload bytes (M-9).** After the 20-byte descriptor, a control frame of
this client has the tagged command number and then the tagged tag. -/
theorem encode_head {lim : Limits} {tag : UInt32} {r : Request} {b : ByteArray}
    (ok : r.encode lim tag = .ok b) :
    b.extract 20 25 = Value.one 0x4C ++ Value.word r.command.code ∧
      b.extract 25 30 = Value.one 0x4C ++ Value.word tag := by
  obtain ⟨-, eq, -⟩ := Frame.encoded (encode_eq_ok.mp ok).2.2
  have hd := Frame.fixed_size (Frame.control (Value.layoutAll (r.values tag))).descriptor
  generalize (Frame.control (Value.layoutAll (r.values tag))).descriptor.fixed.bytes = d at eq hd
  have el : (Frame.control (Value.layoutAll (r.values tag))).payload =
      (Value.u32 r.command.code).layout ++ ((Value.u32 tag).layout ++
        Value.layoutAll r.fields) := by
    show Value.layoutAll (r.values tag) = _
    unfold values
    rw [layoutAll_cons, layoutAll_cons]
  rw [el] at eq
  have s1 : (Value.u32 r.command.code).layout.size = 5 := Value.layout_size _
  have s2 : (Value.u32 tag).layout.size = 5 := Value.layout_size _
  constructor
  · rw [eq, ← ByteArray.append_assoc]
    exact extract_mid _ _ _ hd (by rw [s1])
  · rw [eq, ← ByteArray.append_assoc, ← ByteArray.append_assoc]
    exact extract_mid _ _ _ (by rw [ByteArray.size_append, hd, s1]) (by rw [s2])

end Request
end LeanGtk.Pulse.Wire
