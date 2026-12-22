import LeanGtk.Backend.Pulse.Wire.Request

/-!
# Model decoder for sound-server requests (Plan.md §4.15 M-6; §4.10 B-2)

Reads what `Request.Packet.encode` writes, the way a strict server would: the frame, then all
the values of the payload, then the fields of the command that comes first. It is written from
the tables of `docs/sound-protocol.md` (sections 4 and 6), field by field and with its own
literals, not from the encoder's list of values. The proofs, the tests and the scripted peer
use it; the client never does.

It is stricter than a real server: every field this client fixes (version word, sink, volume,
flags, property keys, zero times) must have the documented value, nothing may follow the last
field, and the decoded request must be `Request.Valid`. Any deviation is an error.

`Packet.decodeAt_encode` is the round trip after any prefix and before any suffix.
-/

namespace LeanGtk.Pulse.Wire
namespace Request

/-! ## Reading helpers -/

/-- Refuses the packet unless `p` holds; reads nothing. -/
def demand (p : Prop) [Decidable p] (what : String) : Fields Unit := fun vs =>
  if p then .ok ((), vs) else .error (.protocol "sound client" what)

/-- Goes on with the content of `o`, or refuses the packet; reads nothing. -/
def given {α : Type} (o : Option α) (what : String) : Fields α := fun vs =>
  match o with
  | some a => .ok (a, vs)
  | none => .error (.protocol "sound client" what)

/-- A buffer size: all ones means that the server chooses. -/
def readSize : Fields (Option Nat) := do
  let x ← Fields.u32
  return if x.toNat = 4294967295 then none else some x.toNat

/-- The text of a property value: UTF-8 followed by one zero byte. -/
def textOf (value : ByteArray) : Option String :=
  if value[value.size - 1]? = some 0 then String.fromUTF8? (value.extract 0 (value.size - 1))
  else none

/-- A property list with exactly one entry, the text `key`. -/
def readName (key : String) : Fields String := do
  match ← Fields.props with
  | [e] =>
    demand (e.key = key.toUTF8) "unexpected property"
    given (textOf e.value) "property is not text"
  | _ => given none "expected one property"

/-- The channel of an existing stream. -/
def readChannel : Fields UInt32 := Fields.u32

/-- Reads `n` booleans that must all be false. -/
def readUnset : Nat → Fields Unit
  | 0 => pure ()
  | n + 1 => do
    let flag ← Fields.bool
    demand (flag = false) "unexpected stream flag"
    readUnset n

/-! ## One reader per command -/

/-- Command 8: the version word 13 without flag bits, then the cookie. -/
def readAuth : Fields Request := do
  let word ← Fields.u32
  demand (word.toNat = 13) "unexpected version word"
  let cookie ← Fields.bytes
  if h : cookie.size = 256 then return .auth ⟨cookie, h⟩
  else given none "cookie is not 256 bytes"

/-- The sample format with a wire code. -/
def formatOf (code : UInt8) : Option Audio.SampleFormat :=
  match code.toNat with
  | 0 => some .u8
  | 3 => some .s16le
  | _ => none

/-- The layout with a channel count and a list of positions: mono at 0, or left at 1 and right
at 2. -/
def channelsOf (count : UInt8) (map : ByteArray) : Option Audio.Channels :=
  match count.toNat, map.toList with
  | 1, [0] => some .mono
  | 2, [1, 2] => some .stereo
  | _, _ => none

/-- Command 3: the 21 fields of the document's table, in its order. -/
def readCreate : Fields Request := do
  let sample ← Fields.sampleSpec
  let map ← Fields.channelMap
  let format ← given (formatOf sample.format) "unexpected sample format"
  let channels ← given (channelsOf sample.channels map) "unexpected channel map"
  let sink ← Fields.u32
  demand (sink.toNat = 4294967295) "a sink was chosen by index"
  let sinkName ← Fields.string?
  demand (sinkName = none) "a sink was chosen by name"
  let capacity ← readSize
  let corked ← Fields.bool
  let target ← Fields.u32
  let prebuffer ← readSize
  let minRequest ← readSize
  let syncId ← Fields.u32
  let volumes ← Fields.volumes
  demand (volumes = match channels with | .mono => [65536] | .stereo => [65536, 65536])
    "volume is not unity"
  readUnset 9
  let name ← readName "media.name"
  return .create
    { spec := { rate := sample.rate.toNat, channels, format }, name, corked,
      buffer := { target := target.toNat, capacity, prebuffer, minRequest },
      syncId := syncId.toNat }

/-- Command 14: a channel, then a zero time value. -/
def readLatency : Fields Request := do
  let channel ← readChannel
  let time ← Fields.time
  demand (time = (0, 0)) "client time is not zero"
  return .latency channel

/-- The fields of the command with this number. Any other number is refused. -/
def readFields (command : Nat) : Fields Request :=
  match command with
  | 3 => readCreate
  | 4 => return .delete (← readChannel)
  | 8 => readAuth
  | 9 => return .setClientName (← readName "application.name")
  | 12 => return .drain (← readChannel)
  | 14 => readLatency
  | 41 => return .cork (← readChannel) (← Fields.bool)
  | 42 => return .flush (← readChannel)
  | _ => given none "command outside the closed set"

/-- A whole control payload: command, tag, the command's fields, nothing after them. -/
def readRequest : Fields (UInt32 × Request) := do
  let command ← Fields.u32
  let tag ← Fields.u32
  demand (tag.toNat ≠ 4294967295) "reserved tag"
  let request ← readFields command.toNat
  Fields.done
  return (tag, request)

/-! ## Packets -/

/-- Reads one scanned frame as a packet of this client. -/
def Packet.ofFrame (lim : Limits) : Frame → Result Packet
  | .control payload =>
    match Value.decodeAll lim payload with
    | .error e => .error e
    | .ok vs =>
      match readRequest vs with
      | .error e => .error e
      | .ok ((tag, request), _) =>
        if request.Valid lim then .ok (.control tag request)
        else .error (.protocol "sound client" "a request with values out of range")
  | .audio channel offset seek data =>
    if offset = 0 ∧ seek = .relative then .ok (.audio channel data)
    else .error (.protocol "sound client" "audio that is not appended")

/-- Decodes the packet that starts at absolute offset `start`, and gives the offset just
after it. An incomplete packet is an error. -/
def Packet.decodeAt (lim : Limits) (b : ByteArray) (start : Nat) : Result (Packet × Nat) :=
  match Frame.scan lim b start with
  | .error e => .error e
  | .ok (.need _) => .error (.malformed "sound client" b.size "incomplete packet")
  | .ok (.done frame next) =>
    match Packet.ofFrame lim frame with
    | .error e => .error e
    | .ok p => .ok (p, next)

/-- Decodes exactly one packet with no bytes left over: `decodeRequest` of M-6. -/
def Packet.decode (lim : Limits) (b : ByteArray) : Result Packet :=
  match Packet.decodeAt lim b 0 with
  | .error e => .error e
  | .ok (p, next) =>
    if next = b.size then .ok p
    else .error (.malformed "sound client" next "extra bytes")

/-! ## Round trip -/

private theorem bind_fields {α β : Type} (x : Fields α) (f : α → Fields β) (vs : List Value) :
    (x >>= f) vs = match x vs with
      | .error e => .error e
      | .ok (a, rest) => f a rest := by
  show Except.bind (x vs) _ = _
  cases x vs <;> rfl

private theorem pure_fields {α : Type} (a : α) (vs : List Value) :
    (pure a : Fields α) vs = .ok (a, vs) := rfl

private theorem demand_ok {p : Prop} [Decidable p] (h : p) (what : String) (vs : List Value) :
    demand p what vs = .ok ((), vs) := by simp only [demand, h, ↓reduceIte]

private theorem given_some {α : Type} (a : α) (what : String) (vs : List Value) :
    given (some a) what vs = .ok (a, vs) := rfl

private theorem word_exact {n : Nat} (h : n < 4294967296) : n.toUInt32.toNat = n :=
  Value.length_exact (by unfold maxLength; omega)

private theorem readSize_ok (o : Option Nat) (h : ∀ n ∈ o, ValidLength n) (vs : List Value) :
    readSize (.u32 (sizeWord o) :: vs) = .ok (o, vs) := by
  simp only [readSize, bind_fields, Fields.u32_cons, pure_fields]
  cases o with
  | none => rfl
  | some n =>
    obtain ⟨h1, h2⟩ : 0 < n ∧ n < 4294967295 := h n rfl
    have e : (sizeWord (some n)).toNat = n := word_exact (by omega)
    have ne : n ≠ 4294967295 := by omega
    simp only [e, ne, ↓reduceIte]

private theorem textOf_text (s : String) : textOf (s.toUTF8.push 0) = some s := by
  have e : s.toUTF8.push 0 = s.toUTF8 ++ [0].toByteArray :=
    ByteArray.append_toByteArray_singleton.symm
  have h1 : (s.toUTF8.push 0)[(s.toUTF8.push 0).size - 1]? = some 0 := by
    simp only [ByteArray.size_push, Nat.add_sub_cancel, Nat.lt_add_one, getElem?_pos,
      Option.some.injEq]
    exact Array.getElem_push_eq
  have h2 : (s.toUTF8.push 0).extract 0 ((s.toUTF8.push 0).size - 1) = s.toUTF8 := by
    rw [ByteArray.size_push, Nat.add_sub_cancel, e]
    exact ByteArray.extract_append_eq_left rfl
  have h3 : s.toUTF8.IsValidUTF8 := s.isValidUTF8
  simp only [textOf, h1, ↓reduceIte, h2, String.fromUTF8?, h3, ↓reduceDIte]
  rfl

private theorem readName_ok (key s : String) (vs : List Value) :
    readName key (.props [.text key s] :: vs) = .ok (s, vs) := by
  simp only [readName, bind_fields, Fields.props_cons, Property.text, demand_ok, textOf_text,
    given_some]

private theorem readUnset_ok (n : Nat) (vs : List Value) :
    readUnset n (List.replicate n (.bool false) ++ vs) = .ok ((), vs) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [readUnset, List.replicate_succ, List.cons_append, bind_fields, Fields.bool_cons,
      demand_ok, ih]

private theorem readCreate_ok {lim : Limits} {s : Stream} (h : s.Valid lim) :
    readCreate s.fields = .ok (.create s, []) := by
  obtain ⟨-, hr, -, ⟨ht, hc, hp, hm⟩, hs⟩ := h
  have hr' : s.spec.rate.toUInt32.toNat = s.spec.rate := by
    have : s.spec.rate ≤ 768000 := hr
    exact word_exact (by omega)
  have ht' : s.buffer.target.toUInt32.toNat = s.buffer.target := word_exact (by have := ht.2; omega)
  have hs' : s.syncId.toUInt32.toNat = s.syncId :=
    word_exact (Nat.lt_succ_of_le hs)
  have hf : formatOf (formatCode s.spec.format) = some s.spec.format := by
    cases s.spec.format <;> rfl
  have hch : channelsOf s.spec.channels.count.toUInt8 (positions s.spec.channels) =
      some s.spec.channels := by
    cases s.spec.channels <;> decide +kernel
  have hv : List.replicate s.spec.channels.count unity =
      (match s.spec.channels with | .mono => [65536] | .stereo => [65536, 65536]) := by
    cases s.spec.channels <;> rfl
  have hu := readUnset_ok 9 [.props [.text "media.name" s.name]]
  simp only [List.replicate, List.cons_append, List.nil_append] at hu
  have hx : unset.toNat = 4294967295 := rfl
  simp only [readCreate, Stream.fields, bind_fields, Fields.sampleSpec_cons,
    Fields.channelMap_cons, Fields.u32_cons, Fields.string?_null, Fields.bool_cons,
    Fields.volumes_cons, hf, hch, given_some, demand_ok, hx, readSize_ok _ hc, readSize_ok _ hp,
    readSize_ok _ hm, demand_ok hv, hu, readName_ok, pure_fields, hr', ht', hs']

/-- Reading the values of a valid request gives the tag and the request, with no value left. -/
theorem readRequest_values {lim : Limits} {tag : UInt32} {r : Request} (ht : tag ≠ reservedTag)
    (h : r.Valid lim) : readRequest (r.values tag) = .ok ((tag, r), []) := by
  have ht' : tag.toNat ≠ 4294967295 := fun e => ht (UInt32.toNat.inj e)
  have body : readFields r.command.code.toNat r.fields = .ok (r, []) := by
    cases r with
    | create s => exact readCreate_ok h
    | auth c =>
      show readAuth _ = _
      have hv : version.toNat = 13 := rfl
      simp only [readAuth, fields, bind_fields, Fields.u32_cons, demand_ok hv, Fields.bytes_cons,
        c.size_eq, ↓reduceDIte, pure_fields]
    | setClientName name =>
      show (readName "application.name" >>= fun n => pure (Request.setClientName n)) _ = _
      simp only [fields, bind_fields, readName_ok, pure_fields]
    | _ => rfl
  simp only [readRequest, values, bind_fields, Fields.u32_cons, demand_ok ht', body,
    Fields.done_nil, pure_fields]

/-- The frame of an encoded packet reads back as the packet. -/
theorem Packet.ofFrame_frame {lim : Limits} {p : Packet} {b : ByteArray}
    (ok : p.encode lim = .ok b) : ofFrame lim p.frame = .ok p := by
  cases p with
  | control tag r =>
    obtain ⟨⟨ht, hv, -⟩, he, -⟩ := encode_eq_ok.mp ok
    simp only [frame, ofFrame, Value.decodeAll_encodeAll he, readRequest_values ht hv, hv,
      ↓reduceIte]
  | audio c d => simp only [frame, ofFrame, and_self, ↓reduceIte]

/-- **Round trip in a stream of bytes (M-6, B-2).** Decoding where a packet was encoded gives
the packet and the offset just after it, after any prefix and before any suffix. -/
theorem Packet.decodeAt_encode {lim : Limits} {p : Packet} {b : ByteArray}
    (ok : p.encode lim = .ok b) (pre suf : ByteArray) :
    decodeAt lim (pre ++ b ++ suf) pre.size = .ok (p, pre.size + b.size) := by
  simp only [decodeAt, Frame.scan_encode_at (encode_frame ok) pre suf, ofFrame_frame ok]

/-- **Round trip (M-6, B-2).** Strict decoding of an encoding gives the packet back. -/
theorem Packet.decode_encode {lim : Limits} {p : Packet} {b : ByteArray}
    (ok : p.encode lim = .ok b) : decode lim b = .ok p := by
  have h := decodeAt_encode ok .empty .empty
  rw [ByteArray.empty_append, ByteArray.append_empty, ByteArray.size_empty, Nat.zero_add] at h
  simp only [decode, h, ↓reduceIte]

/-- Packets with the same encoding are equal: different packets never look the same. -/
theorem Packet.encode_inj {lim : Limits} {p q : Packet} {b : ByteArray}
    (hp : p.encode lim = .ok b) (hq : q.encode lim = .ok b) : p = q :=
  Except.ok.inj ((decode_encode hp).symm.trans (decode_encode hq))

/-- What the model decoder accepts: the request of a decoded control packet is valid. -/
theorem Packet.ofFrame_control {lim : Limits} {f : Frame} {tag : UInt32} {r : Request}
    (h : ofFrame lim f = .ok (.control tag r)) : r.Valid lim := by
  unfold ofFrame at h
  split at h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h; assumption
        · cases h
  · split at h <;> cases h

end Request
end LeanGtk.Pulse.Wire
