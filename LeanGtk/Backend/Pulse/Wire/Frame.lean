import LeanGtk.Core.Bytes.Lemmas

/-!
# Sound-server framing: the 20-byte descriptor (Plan.md §4.15 M-6; §4.10 B-1, B-2; §3.4, §3.7)

The framing layer of the PulseAudio native protocol, written from `docs/sound-protocol.md`
(section 4); nothing here is ported. Every frame on the socket is a descriptor of five
big-endian 32-bit words (length, channel, offset high, offset low, flags) followed by `length`
payload bytes. Channel `0xFFFFFFFF` marks a control packet, whose payload is a sequence of
tagged values (task 20.10b; opaque bytes here). Any other channel carries audio bytes for the
stream with that channel number; the offset words and the low bits of the flags say where the
bytes go in the stream's buffer.

The sound server is an untrusted peer (Plan.md §3.4). `Frame.scan` is the incremental,
total, bounded decoder: it reads the descriptor through `Core/Bytes`, decides from those 20
bytes alone whether the frame is acceptable, and only then waits for or copies the payload.
The rules, in the order they are applied (protocol document, section 4.5):

1. a length above `Limits.audioReply` is `Error.limitExceeded` with `LimitKind.audioReply`;
2. a length of zero, or above the protocol's own cap of 16 MiB, is malformed;
3. a control packet whose flags word is not zero is malformed;
4. an audio packet whose flags word is not exactly a seek mode (0 to 3) is malformed. This
   refuses every shared-memory flag: this client never negotiates shared memory.

The offset words of a control packet carry no meaning and are not examined.

`Frame.encode` refuses an empty payload, a payload above the send cap of 64 KiB
(`Frame.maxSend`) or above `Limits.audioReply`, and an audio packet addressed to the control
channel, so every frame it produces is one `Frame.scan` accepts under the same limits
(`Frame.scan_encode`, `Frame.decode_encode`).
-/

namespace LeanGtk.Pulse.Wire
open Bytes

/-- Where the bytes of an audio packet go in the stream's buffer, together with the packet's
64-bit offset. The client only ever sends `relative` with offset 0: append at the write
index. -/
inductive Seek where
  /-- Relative to the write index (code 0). -/
  | relative
  /-- From the start of the buffer queue (code 1). -/
  | absolute
  /-- Relative to the read index (code 2). -/
  | relativeOnRead
  /-- Relative to the end of the buffered data (code 3). -/
  | relativeEnd
  deriving DecidableEq, Repr

namespace Seek

/-- The mode's value in the flags word of the descriptor. -/
def code : Seek → UInt32
  | .relative => 0
  | .absolute => 1
  | .relativeOnRead => 2
  | .relativeEnd => 3

/-- The mode a flags word names, when the whole word is one of the four codes. Any other
bit, including every shared-memory flag, gives `none`. -/
def ofCode (flags : UInt32) : Option Seek :=
  if flags = 0 then some .relative
  else if flags = 1 then some .absolute
  else if flags = 2 then some .relativeOnRead
  else if flags = 3 then some .relativeEnd
  else none

/-- A flags word names a mode exactly when it is that mode's code. -/
theorem ofCode_eq_some {flags : UInt32} {s : Seek} : ofCode flags = some s ↔ flags = s.code := by
  constructor
  · intro h
    unfold ofCode at h
    repeat' split at h
    all_goals first | contradiction | (cases h; assumption)
  · rintro rfl
    cases s <;> rfl

/-- Reading back a mode's own code gives the mode. -/
theorem ofCode_code (s : Seek) : ofCode s.code = some s := ofCode_eq_some.mpr rfl

end Seek

/-- The five words that precede every payload, as they are on the wire. -/
structure Descriptor where
  /-- Number of payload bytes that follow the descriptor. -/
  length : UInt32
  /-- `0xFFFFFFFF` for a control packet, otherwise the channel of a stream. -/
  channel : UInt32
  /-- High word of an audio packet's 64-bit offset. -/
  offsetHi : UInt32
  /-- Low word of an audio packet's 64-bit offset. -/
  offsetLo : UInt32
  /-- Zero for a control packet; the seek mode for an audio packet. -/
  flags : UInt32
  deriving DecidableEq, Repr

/-- One frame of the stream, after validation. -/
inductive Frame where
  /-- A control packet: tagged values, opaque at this layer. -/
  | control (payload : ByteArray)
  /-- Audio bytes for the stream on `channel`, placed by `offset` (two's complement of a
  signed byte count) and `seek`. -/
  | audio (channel : UInt32) (offset : UInt64) (seek : Seek) (data : ByteArray)
  deriving DecidableEq

namespace Frame

/-- Size of the descriptor in bytes. -/
def descriptorSize : Nat := 20

/-- The channel word that marks a control packet. -/
def controlChannel : UInt32 := 0xFFFFFFFF

/-- The protocol's own cap on the payload of one frame: 16 MiB. -/
def maxFrame : Nat := 16777216

/-- The largest payload this client puts in one frame: 64 KiB. -/
def maxSend : Nat := 65536

/-- Names the peer in errors. -/
def source : String := "sound server"

/-- What a descriptor announces besides the length: the kind of frame and, for audio, where
it goes. -/
inductive Head where
  /-- A control packet. -/
  | control
  /-- An audio packet. -/
  | audio (channel : UInt32) (offset : UInt64) (seek : Seek)
  deriving DecidableEq, Repr

/-- The kind and addressing of a frame. -/
def head : Frame → Head
  | .control _ => .control
  | .audio channel offset seek _ => .audio channel offset seek

/-- The bytes that follow the descriptor. -/
def payload : Frame → ByteArray
  | .control p => p
  | .audio _ _ _ data => data

/-- The frame with this head and payload. -/
def Head.frame : Head → ByteArray → Frame
  | .control, p => .control p
  | .audio channel offset seek, p => .audio channel offset seek p

/-- A frame is its head and its payload. -/
theorem frame_head_payload (f : Frame) : f.head.frame f.payload = f := by cases f <;> rfl

/-- The head of a rebuilt frame. -/
theorem Head.head_frame (h : Head) (p : ByteArray) : (h.frame p).head = h := by cases h <;> rfl

/-- The payload of a rebuilt frame. -/
theorem Head.payload_frame (h : Head) (p : ByteArray) : (h.frame p).payload = p := by
  cases h <;> rfl

end Frame

namespace Descriptor
open Frame

/-- The 64-bit offset of an audio packet: the high word, then the low word. -/
def offset (d : Descriptor) : UInt64 := (d.offsetHi.toUInt64 <<< 32) + d.offsetLo.toUInt64

/-- Splitting a 64-bit offset into its two words and joining them gives it back. -/
theorem offset_split (length channel flags : UInt32) (o : UInt64) :
    (Descriptor.mk length channel (o >>> 32).toUInt32 o.toUInt32 flags).offset = o := by
  apply UInt64.toNat.inj
  have := o.toNat_lt
  simp [offset, UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  omega

/-- Appends the five words, big-endian, to a writer. -/
def write (d : Descriptor) (w : Writer) : Writer :=
  ((((w.u32be d.length).u32be d.channel).u32be d.offsetHi).u32be d.offsetLo).u32be d.flags

/-- The descriptor alone: exactly twenty bytes. -/
def fixed (d : Descriptor) : Writer := d.write (.empty 20)

/-- The channel, offset and flags words agree with a kind of frame. The offset words of a
control packet are free. -/
def Matches (d : Descriptor) : Head → Prop
  | .control => d.channel = controlChannel ∧ d.flags = 0
  | .audio channel offset seek =>
    channel ≠ controlChannel ∧ d.channel = channel ∧ d.offset = offset ∧ d.flags = seek.code

/-- The descriptor of an acceptable frame with head `h`: a length that is not zero, within
the local limit and within the protocol's cap, and words that agree with `h`. -/
def Accepts (d : Descriptor) (lim : Limits) (h : Head) : Prop :=
  0 < d.length.toNat ∧ d.length.toNat ≤ lim.audioReply ∧ d.length.toNat ≤ maxFrame ∧
    d.Matches h

/-- Validates an untrusted descriptor read at absolute offset `start`, before any payload
byte is awaited or copied. The local limit is tested first, so an oversized length is always
reported as `limitExceeded`. -/
def head (d : Descriptor) (lim : Limits) (start : Nat) : Result Head :=
  match lim.check .audioReply d.length.toNat with
  | .error e => .error e
  | .ok () =>
    if d.length.toNat = 0 then .error (.malformed source start "empty frame")
    else if maxFrame < d.length.toNat then
      .error (.malformed source start "frame above the 16 MiB protocol cap")
    else if d.channel = controlChannel then
      if d.flags = 0 then .ok .control
      else .error (.malformed source (start + 16) "flags on a control packet")
    else match Seek.ofCode d.flags with
      | some seek => .ok (.audio d.channel d.offset seek)
      | none => .error (.malformed source (start + 16) "unsupported flags on an audio packet")

/-- The executable validator implements the acceptance predicate. -/
theorem head_iff (d : Descriptor) (lim : Limits) (start : Nat) (h : Head) :
    d.head lim start = .ok h ↔ d.Accepts lim h := by
  constructor
  · intro ok
    unfold head at ok
    split at ok
    · contradiction
    rename_i hc
    have le : d.length.toNat ≤ lim.audioReply := (Limits.check_eq_ok_iff ..).mp hc
    split at ok
    · contradiction
    split at ok
    · contradiction
    split at ok
    · split at ok
      · cases ok
        exact ⟨by omega, le, by omega, by assumption, by assumption⟩
      · contradiction
    · split at ok
      · cases ok
        rename_i seek hs
        exact ⟨by omega, le, by omega, by assumption, rfl, rfl, Seek.ofCode_eq_some.mp hs⟩
      · contradiction
  · rintro ⟨pos, le, cap, m⟩
    have hc : lim.check .audioReply d.length.toNat = .ok () :=
      (Limits.check_eq_ok_iff ..).mpr le
    have h0 : ¬ d.length.toNat = 0 := by omega
    have hm : ¬ maxFrame < d.length.toNat := by omega
    unfold head
    cases h with
    | control =>
      obtain ⟨hch, hf⟩ := m
      simp only [hc, h0, hm, hch, hf, ite_true, ite_false]
    | audio c o s =>
      obtain ⟨ne, hch, ho, hf⟩ := m
      simp only [hc, h0, hm, hch, ne, ite_false, Seek.ofCode_eq_some.mpr hf, ho]

end Descriptor

namespace Frame

/-- The words that describe a head and a payload of `length` bytes. A control packet gets
zero offset and flags words. -/
def Head.descriptor (h : Head) (length : Nat) : Descriptor :=
  match h with
  | .control => ⟨length.toUInt32, controlChannel, 0, 0, 0⟩
  | .audio channel offset seek =>
    ⟨length.toUInt32, channel, (offset >>> 32).toUInt32, offset.toUInt32, seek.code⟩

/-- The descriptor of a frame, recomputed from its payload. -/
def descriptor (f : Frame) : Descriptor := f.head.descriptor f.payload.size

/-- A head this client may send: an audio packet is never addressed to the control
channel. -/
def Head.Sendable : Head → Prop
  | .control => True
  | .audio channel _ _ => channel ≠ controlChannel

instance (h : Head) : Decidable h.Sendable := by
  cases h <;> unfold Head.Sendable <;> infer_instance

/-- A frame the encoder accepts: sendable, not empty, within the send cap and within the
limit our own decoder applies. -/
def Valid (f : Frame) (lim : Limits) : Prop :=
  f.head.Sendable ∧ 0 < f.payload.size ∧ f.payload.size ≤ maxSend ∧
    f.payload.size ≤ lim.audioReply

/-- Checks a frame before any byte is written. -/
def check (f : Frame) (lim : Limits) : Result Unit :=
  if ¬ f.head.Sendable then
    .error (.invalidArgument "sound packet: audio addressed to the control channel")
  else if f.payload.size = 0 then .error (.invalidArgument "sound packet: empty payload")
  else if maxSend < f.payload.size then
    .error (.invalidArgument "sound packet: payload above the 64 KiB send cap")
  else lim.check .audioReply f.payload.size

/-- The executable check implements the validity predicate. -/
theorem check_iff (f : Frame) (lim : Limits) : f.check lim = .ok () ↔ f.Valid lim := by
  unfold check Valid
  by_cases hs : f.head.Sendable
  · by_cases h0 : f.payload.size = 0
    · simp only [hs, not_true_eq_false, ite_false, h0, ite_true]
      constructor
      · intro x; cases x
      · intro x; omega
    · by_cases hm : maxSend < f.payload.size
      · simp only [hs, not_true_eq_false, ite_false, h0, hm, ite_true]
        constructor
        · intro x; cases x
        · intro x; omega
      · simp only [hs, not_true_eq_false, ite_false, h0, hm, Limits.check_eq_ok_iff,
          Limits.get, true_and]
        omega
  · simp only [hs, not_false_eq_true, ite_true, false_and]
    constructor
    · intro x; cases x
    · intro x; exact x.elim

/-- Encodes one frame: the descriptor, then the payload unchanged. Fails, writing nothing,
on a frame that is not `Valid`. -/
def encode (lim : Limits) (f : Frame) : Result ByteArray := do
  f.check lim
  return f.descriptor.fixed.bytes ++ f.payload

/-- Encodes a control packet with the given payload of tagged values. -/
def encodeControl (lim : Limits) (payload : ByteArray) : Result ByteArray :=
  encode lim (.control payload)

/-- Encodes an audio packet for the stream on `channel`. By default the bytes are appended
at the stream's write index (offset 0, relative), the only form the client sends. -/
def encodeAudio (lim : Limits) (channel : UInt32) (data : ByteArray) (offset : UInt64 := 0)
    (seek : Seek := .relative) : Result ByteArray :=
  encode lim (.audio channel offset seek data)

/-- The control-packet encoder is the frame encoder on a control frame. -/
theorem encodeControl_eq (lim : Limits) (payload : ByteArray) :
    encodeControl lim payload = encode lim (.control payload) := rfl

/-- The audio-packet encoder is the frame encoder on an audio frame. -/
theorem encodeAudio_eq (lim : Limits) (channel : UInt32) (data : ByteArray) (offset : UInt64)
    (seek : Seek) :
    encodeAudio lim channel data offset seek = encode lim (.audio channel offset seek data) := rfl

private def atPos {α : Type} (read : Reader → Result (α × Reader))
    (b : ByteArray) (pos : Nat) : Result α :=
  (read (.ofBytesAt b pos source)).map Prod.fst

/-- Reads the five words at absolute offset `start`. Nothing is validated here: the caller
passes the result to `Descriptor.head` before using any word. -/
def readDescriptor (b : ByteArray) (start : Nat := 0) : Result Descriptor := do
  let length ← atPos Reader.u32be b start
  let channel ← atPos Reader.u32be b (start + 4)
  let offsetHi ← atPos Reader.u32be b (start + 8)
  let offsetLo ← atPos Reader.u32be b (start + 12)
  let flags ← atPos Reader.u32be b (start + 16)
  return ⟨length, channel, offsetHi, offsetLo, flags⟩

private def slice (b : ByteArray) (pos n : Nat) : Result ByteArray :=
  atPos (fun r => r.bytesN n) b pos

/-- The answer of one scanning step. Both offsets are absolute. `need` gives the smallest
buffer size at which the step can go further; `done` points at the first byte after the
frame. -/
inductive Scan where
  | need (endOffset : Nat)
  | done (frame : Frame) (next : Nat)
  deriving DecidableEq

private def body (b : ByteArray) (start n : Nat) (h : Head) : Result Scan :=
  if b.size < start + 20 + n then .ok (.need (start + 20 + n))
  else match slice b (start + 20) n with
    | .error e => .error e
    | .ok p => .ok (.done (h.frame p) (start + 20 + n))

/-- Incremental framing over a receive buffer, from absolute offset `start`. With fewer than
twenty bytes it asks for the descriptor. With the descriptor it validates the five words and
then either asks for the whole frame or copies its payload out. A frame that is not
acceptable is an error as soon as its descriptor is complete: no payload byte is awaited and
nothing is allocated for it. -/
def scan (lim : Limits) (b : ByteArray) (start : Nat := 0) : Result Scan :=
  if start > b.size then .error (.malformed source start "past end")
  else if b.size < start + 20 then .ok (.need (start + 20))
  else match readDescriptor b start with
    | .error e => .error e
    | .ok d =>
      match d.head lim start with
      | .error e => .error e
      | .ok h => body b start d.length.toNat h

/-- Parses exactly one frame, rejecting truncation and trailing bytes. -/
def decode (lim : Limits) (b : ByteArray) : Result Frame :=
  match scan lim b with
  | .error e => .error e
  | .ok (.need _) => .error (.malformed source b.size "incomplete frame")
  | .ok (.done f next) =>
    if next ≠ b.size then .error (.malformed source next "extra bytes")
    else .ok f

/-- What a successful scanning step guarantees. `need` asks for strictly more input than
the buffer holds, at least a whole descriptor and never beyond the descriptor plus the
per-frame limit. `done` consumed exactly one frame: the descriptor at `start` was read and
accepted, its length word is the payload's size, the payload is exactly the input bytes
after the descriptor, and `next` is inside the input, more than twenty bytes after
`start`. -/
def Progress (lim : Limits) (b : ByteArray) (start : Nat) : Scan → Prop
  | .need n => start ≤ b.size ∧ b.size < n ∧ start + 20 ≤ n ∧ n ≤ start + 20 + lim.audioReply
  | .done f next =>
    ∃ d : Descriptor, readDescriptor b start = .ok d ∧ d.Accepts lim f.head ∧
      d.length.toNat = f.payload.size ∧ f.payload.size ≤ lim.audioReply ∧
      next = start + 20 + f.payload.size ∧ start + 20 < next ∧ next ≤ b.size ∧
      f.payload = b.extract (start + 20) next

private theorem slice_eq {b : ByteArray} {pos n : Nat} (h : pos + n ≤ b.size) :
    slice b pos n = .ok (b.extract pos (pos + n)) := by
  have hp : (Reader.ofBytesAt b pos source).pos = pos := by
    show min pos b.size = pos
    omega
  have hk : (Reader.ofBytesAt b pos source).pos + n ≤ (Reader.ofBytesAt b pos source).stop := by
    rw [hp]
    exact h
  unfold slice atPos Reader.bytesN
  dsimp only
  rw [Reader.take_pos _ _ _ hk]
  simp only [Except.map, hp]
  rfl

private theorem body_ok {lim : Limits} {b : ByteArray} {start : Nat} {d : Descriptor} {h : Head}
    {res : Scan} (hs : start + 20 ≤ b.size) (rd : readDescriptor b start = .ok d)
    (ha : d.Accepts lim h) (ok : body b start d.length.toNat h = .ok res) :
    Progress lim b start res := by
  have ⟨pos, cap, _, _⟩ := ha
  unfold body at ok
  split at ok
  · cases ok
    exact ⟨by omega, by assumption, by omega, by omega⟩
  rename_i full
  rw [slice_eq (by omega)] at ok
  cases ok
  have sz : (b.extract (start + 20) (start + 20 + d.length.toNat)).size = d.length.toNat := by
    rw [ByteArray.size_extract]
    omega
  refine ⟨d, rd, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Head.head_frame]
    exact ha
  · rw [Head.payload_frame, sz]
  · rw [Head.payload_frame, sz]
    exact cap
  · rw [Head.payload_frame, sz]
  · omega
  · omega
  · rw [Head.payload_frame]

/-- Every successful step either asks for strictly more input within the cap or consumes
exactly one accepted frame whose payload is the input's own bytes. -/
theorem scan_progress {lim : Limits} {b : ByteArray} {start : Nat} {res : Scan}
    (h : scan lim b start = .ok res) : Progress lim b start res := by
  unfold scan at h
  split at h
  · contradiction
  rename_i hs
  split at h
  · cases h
    exact ⟨by omega, by assumption, by omega, by omega⟩
  rename_i hd
  split at h
  · contradiction
  rename_i d rd
  split at h
  · contradiction
  rename_i hh hok
  exact body_ok (by omega) rd ((Descriptor.head_iff ..).mp hok) h

/-- The strict decoder accepts exactly one frame that fills the whole buffer. -/
theorem decode_ok {lim : Limits} {b : ByteArray} {f : Frame}
    (h : decode lim b = .ok f) : Progress lim b 0 (.done f b.size) := by
  unfold decode at h
  split at h
  · contradiction
  · contradiction
  rename_i f' n ok
  split at h
  · contradiction
  rename_i hn
  cases h
  rw [← show n = b.size by omega]
  exact scan_progress ok

private theorem atPos_u32be_ok {b : ByteArray} {pos : Nat} (h : pos + 4 ≤ b.size) :
    ∃ x, atPos Reader.u32be b pos = .ok x := by
  have hk : (Reader.ofBytesAt b pos source).pos + 4 ≤ (Reader.ofBytesAt b pos source).stop := by
    show min pos b.size + 4 ≤ b.size
    omega
  unfold atPos Reader.u32be
  rw [Reader.take_pos _ _ _ hk]
  exact ⟨_, rfl⟩

/-- Twenty available bytes always read as a descriptor: the read itself rejects nothing. -/
theorem readDescriptor_ok {b : ByteArray} {start : Nat} (h : start + 20 ≤ b.size) :
    ∃ d, readDescriptor b start = .ok d := by
  obtain ⟨x0, h0⟩ := atPos_u32be_ok (b := b) (pos := start) (by omega)
  obtain ⟨x1, h1⟩ := atPos_u32be_ok (b := b) (pos := start + 4) (by omega)
  obtain ⟨x2, h2⟩ := atPos_u32be_ok (b := b) (pos := start + 8) (by omega)
  obtain ⟨x3, h3⟩ := atPos_u32be_ok (b := b) (pos := start + 12) (by omega)
  obtain ⟨x4, h4⟩ := atPos_u32be_ok (b := b) (pos := start + 16) (by omega)
  exact ⟨⟨x0, x1, x2, x3, x4⟩, by
    simp [readDescriptor, h0, h1, h2, h3, h4, bind, Except.bind, pure, Except.pure]⟩

/-- A length above the per-frame limit is refused from the descriptor alone, whatever the
other words say and whatever follows, with the limit named in the error. -/
theorem scan_oversized {lim : Limits} {b : ByteArray} {start : Nat} {d : Descriptor}
    (hs : start + 20 ≤ b.size) (rd : readDescriptor b start = .ok d)
    (big : lim.audioReply < d.length.toNat) :
    scan lim b start = .error (.limitExceeded .audioReply d.length.toNat lim.audioReply) := by
  have h1 : ¬ start > b.size := by omega
  have h2 : ¬ b.size < start + 20 := by omega
  have h3 : ¬ d.length.toNat ≤ lim.audioReply := by omega
  simp [scan, h1, h2, rd, Descriptor.head, Limits.check, Limits.get, h3]

private theorem word (w : Writer) (x : UInt32) (b : ByteArray) (h : (w.u32be x).Extends b) :
    w.Extends b ∧ atPos Reader.u32be b w.size = .ok x := by
  have hs := h.1
  refine ⟨(w.extends_u32be x).trans h, ?_⟩
  rw [Writer.size_u32be] at hs
  unfold atPos
  rw [Reader.u32be_write (w := w) (x := x) (by simp [Reader.ofBytesAt]; omega) hs h]
  rfl

/-- The descriptor is twenty bytes wherever it is written. -/
theorem write_size (d : Descriptor) (w : Writer) : (d.write w).size = w.size + 20 := by
  simp only [Descriptor.write, Writer.size_u32be]

/-- The descriptor alone is exactly twenty bytes. -/
theorem fixed_size (d : Descriptor) : d.fixed.bytes.size = 20 := by
  change (d.write (.empty 20)).size = 20
  rw [write_size]
  rfl

/-- Reading where a descriptor was written gives it back, whatever bytes follow. -/
theorem read_written (d : Descriptor) (w : Writer) (b : ByteArray)
    (h : (d.write w).Extends b) : readDescriptor b w.size = .ok d := by
  obtain ⟨h4, flags⟩ := word _ _ _ h
  obtain ⟨h3, lo⟩ := word _ _ _ h4
  obtain ⟨h2, hi⟩ := word _ _ _ h3
  obtain ⟨h1, channel⟩ := word _ _ _ h2
  obtain ⟨_, length⟩ := word _ _ _ h1
  simp only [Writer.size_u32be, Nat.add_assoc, Nat.reduceAdd] at flags lo hi channel length
  simp [readDescriptor, flags, lo, hi, channel, length, bind, Except.bind, pure, Except.pure]

private theorem appended (w : Writer) (data : ByteArray) : w.Extends (w.bytes ++ data) := by
  constructor
  · simp [Writer.size]
  · intro i hi
    have hi' : i < w.bytes.size := hi
    simp [getElem?_def, hi']; omega

private theorem push_eq (a : ByteArray) (x : UInt8) : a.push x = a ++ [x].toByteArray :=
  ByteArray.append_toByteArray_singleton.symm

private theorem write_bytes (d : Descriptor) (pre : ByteArray) :
    (d.write ⟨pre⟩).bytes = pre ++ d.fixed.bytes := by
  have e : (Writer.empty 20).bytes = ByteArray.empty := rfl
  simp only [Descriptor.fixed, Descriptor.write, Writer.u32be, Writer.u8, e, push_eq,
    ByteArray.append_assoc, ByteArray.empty_append]

/-- The serialized descriptor reads back exactly, after any prefix and before any data. -/
theorem read_fixed (d : Descriptor) (pre data : ByteArray) :
    readDescriptor (pre ++ d.fixed.bytes ++ data) pre.size = .ok d := by
  have h := appended (d.write ⟨pre⟩) data
  rw [write_bytes] at h
  exact read_written d ⟨pre⟩ _ h

private theorem slice_mid (pre part post : ByteArray) :
    slice (pre ++ part ++ post) pre.size part.size = .ok part := by
  rw [slice_eq (by simp only [ByteArray.size_append]; omega)]
  rw [show pre.size + part.size = (pre ++ part).size from ByteArray.size_append.symm,
    ByteArray.extract_append_size_left, ByteArray.extract_append_eq_right rfl ByteArray.size_append]

/-- The length word of a valid frame's descriptor is the size of its payload. -/
theorem descriptor_length {lim : Limits} {f : Frame} (hv : f.Valid lim) :
    f.descriptor.length.toNat = f.payload.size := by
  have le : f.payload.size ≤ 65536 := hv.2.2.1
  have : f.descriptor.length = f.payload.size.toUInt32 := by
    unfold descriptor Head.descriptor
    cases f.head <;> rfl
  rw [this]
  change (UInt32.ofNat f.payload.size).toNat = f.payload.size
  rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

/-- The descriptor of a valid frame is one our own decoder accepts, with the frame's head. -/
theorem descriptor_accepts {lim : Limits} {f : Frame} (hv : f.Valid lim) :
    f.descriptor.Accepts lim f.head := by
  have len := descriptor_length hv
  obtain ⟨sendable, pos, cap, le⟩ := hv
  have cap' : f.payload.size ≤ 65536 := cap
  refine ⟨by omega, by omega, by rw [len]; show _ ≤ 16777216; omega, ?_⟩
  unfold descriptor
  cases hh : f.head with
  | control => exact ⟨rfl, rfl⟩
  | audio channel offset seek =>
    rw [hh] at sendable
    exact ⟨sendable, rfl, Descriptor.offset_split .., rfl⟩

/-- Every successful encoding is of a valid frame, is the descriptor followed by the
unchanged payload, and is twenty bytes longer than the payload. -/
theorem encoded {lim : Limits} {f : Frame} {b : ByteArray} (ok : encode lim f = .ok b) :
    f.Valid lim ∧ b = f.descriptor.fixed.bytes ++ f.payload ∧ b.size = 20 + f.payload.size := by
  simp only [encode, bind, Except.bind, pure, Except.pure] at ok
  split at ok
  · contradiction
  rename_i u hu
  cases u
  have eq : f.descriptor.fixed.bytes ++ f.payload = b := Except.ok.inj ok
  subst eq
  refine ⟨(check_iff ..).mp hu, rfl, ?_⟩
  rw [ByteArray.size_append, fixed_size]

/-- Every valid frame encodes: the encoder is total on what it promises to accept. -/
theorem encode_valid {lim : Limits} {f : Frame} (hv : f.Valid lim) :
    encode lim f = .ok (f.descriptor.fixed.bytes ++ f.payload) := by
  simp [encode, (check_iff f lim).mpr hv, bind, Except.bind, pure, Except.pure]

/-- Scanning recovers an encoded frame and the offset just after it, wherever the encoding
sits in the buffer: after any prefix and before any suffix. -/
theorem scan_encode_at {lim : Limits} {f : Frame} {b : ByteArray}
    (ok : encode lim f = .ok b) (pre tail : ByteArray) :
    scan lim (pre ++ b ++ tail) pre.size = .ok (.done f (pre.size + b.size)) := by
  obtain ⟨hv, eq, sz⟩ := encoded ok
  have rd : readDescriptor (pre ++ b ++ tail) pre.size = .ok f.descriptor := by
    rw [eq, ← ByteArray.append_assoc, ByteArray.append_assoc]
    exact read_fixed ..
  have hh := (Descriptor.head_iff f.descriptor lim pre.size f.head).mpr (descriptor_accepts hv)
  have len := descriptor_length hv
  have sl : slice (pre ++ b ++ tail) (pre.size + 20) f.payload.size = .ok f.payload := by
    have := slice_mid (pre ++ f.descriptor.fixed.bytes) f.payload tail
    rw [ByteArray.size_append, fixed_size, ByteArray.append_assoc (a := pre), ← eq] at this
    exact this
  have total : (pre ++ b ++ tail).size = pre.size + (20 + f.payload.size) + tail.size := by
    simp only [ByteArray.size_append, sz]
  have h1 : ¬ pre.size > (pre ++ b ++ tail).size := by omega
  have h2 : ¬ (pre ++ b ++ tail).size < pre.size + 20 := by omega
  have h3 : ¬ (pre ++ b ++ tail).size < pre.size + 20 + f.payload.size := by omega
  simp only [scan, h1, h2, ite_false, rd, hh, body, len, h3, sl, frame_head_payload, sz]
  rw [Nat.add_assoc]

/-- Scanning from the start recovers an encoded frame before any suffix. -/
theorem scan_encode {lim : Limits} {f : Frame} {b : ByteArray}
    (ok : encode lim f = .ok b) (tail : ByteArray) :
    scan lim (b ++ tail) = .ok (.done f b.size) := by
  have h := scan_encode_at ok ByteArray.empty tail
  rw [ByteArray.empty_append, ByteArray.size_empty, Nat.zero_add] at h
  exact h

/-- Strict decoding of an encoding recovers the frame. -/
theorem decode_encode {lim : Limits} {f : Frame} {b : ByteArray}
    (ok : encode lim f = .ok b) : decode lim b = .ok f := by
  have h := scan_encode ok ByteArray.empty
  rw [ByteArray.append_empty] at h
  simp [decode, h]

end Frame
end LeanGtk.Pulse.Wire
