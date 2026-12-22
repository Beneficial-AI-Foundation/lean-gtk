import LeanGtk.Backend.Pulse.Wire.Value

/-!
# Sound-server tagged value guarantees (Plan.md §4.15 M-6; §4.10 B-1, B-2)

M-6 for the tagged values inside a control packet of the sound-server client
(`docs/sound-protocol.md`, section 5). The 20-byte descriptor and the payload it announces
have their own group (`Stability/PulseFrame`, task 20.10a); requests and server messages
are task 20.11's.
-/

namespace LeanGtk.Spec
open Pulse.Wire Bytes

/-- PRIMARY SPEC
M-6 for tagged values, the total and bounded half (B-1). The decoders of the values in a
sound-server control packet are total functions, and for every input a success means the
following. Reading one value at a cursor keeps the bytes, the end of the window and the
source name, moves the cursor forward by exactly the wire size of the value returned, which
is at least one byte, and leaves it inside the window; the value is well formed. Decoding one
value at an offset of a byte array returns an offset strictly after the start and not beyond
the end of the array, again exactly the wire size later, and the byte at the start was one of
the fourteen tags of this client (`L R r U T t N 1 0 x a m v P`), so an unknown tag is an
error. Decoding the first
`n` values of a payload returns at most `n` values, at most one per byte, whose wire sizes
add up to no more than the payload. Decoding a whole payload returns values whose wire sizes
add up to exactly the payload size, so every byte was consumed, and at most as many values as
the payload has bytes: the count handed to the loop is adequate. Every one of these three
decoders succeeds only on an input of at most `Limits.audioReply` bytes, and answers a larger
one with an error that names that limit. The wire size counts every
byte a value holds: a string, a block of bytes or a channel map of `k` bytes has wire size
`k + 2`, `k + 5` and `k + 2`; `k` volumes have `4k + 2`; a property list has 2 plus, per
entry, the sizes of its key and value plus 12; so a decoded value is never larger than the
bytes read for it. -/
def pulse_value_progress : Prop :=
  (∀ (r r' : Reader) (v : Value), Value.read r = .ok (v, r') →
    r'.bytes = r.bytes ∧ r'.stop = r.stop ∧ r'.source = r.source ∧
      r'.pos = r.pos + v.wireSize ∧ r.pos < r'.pos ∧ r'.pos ≤ r.stop ∧ v.Valid) ∧
  (∀ (lim : Limits) (b : ByteArray) (start next : Nat) (v : Value),
    Value.decodeAt lim b start = .ok (v, next) →
    next = start + v.wireSize ∧ start < next ∧ next ≤ b.size ∧ b.size ≤ lim.audioReply ∧
      v.Valid ∧
      ∃ t ∈ ([0x4C, 0x52, 0x72, 0x55, 0x54, 0x74, 0x4E, 0x31, 0x30, 0x78, 0x61, 0x6D, 0x76,
        0x50] : List UInt8), b[start]? = some t) ∧
  (∀ (lim : Limits) (b : ByteArray) (n : Nat) (vs : List Value),
    Value.decodePrefix lim b n = .ok vs →
    vs.length ≤ n ∧ vs.length ≤ Value.wireSizeAll vs ∧ Value.wireSizeAll vs ≤ b.size ∧
      b.size ≤ lim.audioReply ∧ ∀ v ∈ vs, v.Valid) ∧
  (∀ (lim : Limits) (b : ByteArray) (vs : List Value), Value.decodeAll lim b = .ok vs →
    Value.wireSizeAll vs = b.size ∧ vs.length ≤ b.size ∧ b.size ≤ lim.audioReply ∧
      ∀ v ∈ vs, v.Valid) ∧
  (∀ (lim : Limits) (b : ByteArray), lim.audioReply < b.size →
    (∀ (start : Nat), Value.decodeAt lim b start =
      .error (.limitExceeded .audioReply b.size lim.audioReply)) ∧
    (∀ (n : Nat), Value.decodePrefix lim b n =
      .error (.limitExceeded .audioReply b.size lim.audioReply)) ∧
    Value.decodeAll lim b = .error (.limitExceeded .audioReply b.size lim.audioReply)) ∧
  (∀ (v : Value), 0 < v.wireSize) ∧
  (∀ (s : ByteArray), (Value.string s).wireSize = s.size + 2) ∧
  (∀ (d : ByteArray), (Value.bytes d).wireSize = d.size + 5) ∧
  (∀ (p : ByteArray), (Value.channelMap p).wireSize = p.size + 2) ∧
  (∀ (xs : List UInt32), (Value.volumes xs).wireSize = 4 * xs.length + 2) ∧
  (Value.props []).wireSize = 2 ∧
  (∀ (e : Property) (es : List Property), (Value.props (e :: es)).wireSize =
    e.key.size + e.value.size + 12 + (Value.props es).wireSize) ∧
  Value.wireSizeAll [] = 0 ∧
  (∀ (v : Value) (vs : List Value),
    Value.wireSizeAll (v :: vs) = v.wireSize + Value.wireSizeAll vs)

/-- PRIMARY SPEC
M-6 for tagged values, the round trip (B-2). The encoder of one sound-server value succeeds
exactly on valid values whose wire size is at most `Limits.audioReply`, and the encoder of a
sequence of values exactly on valid sequences within the same limit: every value valid and no
string or null string directly after a property list. An encoding
is the reference layout of the value, or the layouts of the values one after the other, and
its size is the wire size. Decoding where a value was encoded gives back that value and the
offset just after its encoding, after any prefix and before any suffix that keep the whole
input within the limit, so the bytes that follow never change the result; decoding the
encoding alone gives exactly that one value.
Decoding the encoding of a sequence strictly gives back the sequence, and decoding its first
`n` values gives the first `n` values whatever bytes follow the encoding, within the limit.
This is the
identity `decode (encode v) = v` of M-6 against our own decoder, for every value and every
sequence, not for examples. -/
def pulse_value_roundtrip : Prop :=
  (∀ (lim : Limits) (v : Value),
    (v.Valid ∧ v.wireSize ≤ lim.audioReply ↔ ∃ b, Value.encode lim v = .ok b) ∧
    ∀ (b : ByteArray), Value.encode lim v = .ok b →
      b = v.layout ∧ b.size = v.wireSize ∧
      (∀ (pre suf : ByteArray), (pre ++ b ++ suf).size ≤ lim.audioReply →
        Value.decodeAt lim (pre ++ b ++ suf) pre.size = .ok (v, pre.size + b.size)) ∧
      Value.decodeAll lim b = .ok [v]) ∧
  (∀ (lim : Limits) (vs : List Value),
    (Value.ValidAll vs ∧ Value.wireSizeAll vs ≤ lim.audioReply ↔
      ∃ b, Value.encodeAll lim vs = .ok b) ∧
    ∀ (b : ByteArray), Value.encodeAll lim vs = .ok b →
      b = Value.layoutAll vs ∧ b.size = Value.wireSizeAll vs ∧
      Value.decodeAll lim b = .ok vs ∧
      (∀ (suf : ByteArray) (n : Nat), (b ++ suf).size ≤ lim.audioReply → n ≤ vs.length →
        Value.decodePrefix lim (b ++ suf) n = .ok (vs.take n)))

/-- PRIMARY SPEC
M-6 for tagged values, the well-formed half (B-2): what "valid" means, and that every count
and length field of an encoding equals the size of what it announces. A value is valid
exactly when: a string has no zero byte; a block of bytes is at most 2³² − 1 bytes long; a
channel map has at most 255 positions; a volume list has at most 255 volumes; every entry of
a property list has a key without a zero byte and a value of at most 2³² − 1 bytes; every
other kind of value is always valid. A sequence is valid exactly when each value is valid and
no property list in it is directly followed by a string or a null string (the placement rule
of the protocol). For a valid value the reference layout, which is what the encoder emits,
is: for bytes, the tag `x`, a 32-bit length and the bytes, where the length equals the number
of bytes; for a channel map, the tag `m`, a count byte and the positions, where the count
equals the number of positions; for volumes, the tag `v`, a count byte equal to the number of
volumes, and four bytes per volume; for a property list, the tag `P`, the entries and the
tag `N`, where each entry is the tag `t`, the key, a zero byte, the tag `L` with a 32-bit
length, and the tag `x` with the same 32-bit length and the value, and that length equals the
size of the value. No count or length is truncated. -/
def pulse_value_wellformed : Prop :=
  (∀ (x : UInt32), (Value.u32 x).Valid) ∧
  (∀ (x : UInt64), (Value.u64 x).Valid) ∧
  (∀ (x : Int64), (Value.s64 x).Valid) ∧
  (∀ (x : UInt64), (Value.usec x).Valid) ∧
  (∀ (a b : UInt32), (Value.time a b).Valid) ∧
  Value.null.Valid ∧
  (∀ (b : Bool), (Value.bool b).Valid) ∧
  (∀ (s : SampleSpec), (Value.sampleSpec s).Valid) ∧
  (∀ (s : ByteArray), (Value.string s).Valid ↔ ∀ (i : Nat) (h : i < s.size), s[i] ≠ 0) ∧
  (∀ (d : ByteArray), (Value.bytes d).Valid ↔ d.size ≤ 4294967295) ∧
  (∀ (p : ByteArray), (Value.channelMap p).Valid ↔ p.size ≤ 255) ∧
  (∀ (xs : List UInt32), (Value.volumes xs).Valid ↔ xs.length ≤ 255) ∧
  (∀ (es : List Property), (Value.props es).Valid ↔
    ∀ e ∈ es, (∀ (i : Nat) (h : i < e.key.size), e.key[i] ≠ 0) ∧ e.value.size ≤ 4294967295) ∧
  (∀ (vs : List Value), Value.ValidAll vs ↔
    (∀ v ∈ vs, v.Valid) ∧
    ∀ (a : List Value) (es : List Property) (v : Value) (b : List Value),
      vs = a ++ Value.props es :: v :: b → v ≠ Value.null ∧ ∀ s, v ≠ Value.string s) ∧
  (∀ (d : ByteArray), (Value.bytes d).Valid →
    (Value.bytes d).layout =
      Value.one 0x78 ++ (Value.word (UInt32.ofNat d.size) ++ d) ∧
    (UInt32.ofNat d.size).toNat = d.size) ∧
  (∀ (p : ByteArray), (Value.channelMap p).Valid →
    (Value.channelMap p).layout = Value.one 0x6D ++ (Value.one (UInt8.ofNat p.size) ++ p) ∧
    (UInt8.ofNat p.size).toNat = p.size) ∧
  (∀ (xs : List UInt32), (Value.volumes xs).Valid →
    (Value.volumes xs).layout =
      xs.foldl (fun acc x => acc ++ Value.word x)
        (Value.one 0x76 ++ Value.one (UInt8.ofNat xs.length)) ∧
    (UInt8.ofNat xs.length).toNat = xs.length ∧
    (Value.volumes xs).layout.size = 2 + 4 * xs.length) ∧
  (∀ (es : List Property), (Value.props es).Valid →
    (Value.props es).layout =
      es.foldl (fun acc e => acc ++ e.layout) (Value.one 0x50) ++ Value.one 0x4E ∧
    ∀ e ∈ es,
      e.layout = Value.one 0x74 ++ (e.key ++ (Value.one 0 ++ (Value.one 0x4C ++
        (Value.word (UInt32.ofNat e.value.size) ++ (Value.one 0x78 ++
          (Value.word (UInt32.ofNat e.value.size) ++ e.value)))))) ∧
      (UInt32.ofNat e.value.size).toNat = e.value.size)

/-- SECONDARY SPEC
M-6 for tagged values, typed access. Each typed field reader of the sound-server client
succeeds exactly when the next value is of its own kind, and then returns that value's content
and exactly the values after it; the optional string reader returns a string as present and a
null string as absent. A field that is missing or of another kind is a protocol error naming
the sound server. Running a field reader on the first `n` values of a payload that starts with
an encoded sequence of at least `n` values gives the reader's answer on those `n` values,
whatever bytes follow the sequence, as long as the payload is within `Limits.audioReply`. -/
def pulse_value_fields : Prop :=
  (∀ (vs rest : List Value) (x : UInt32), Fields.u32 vs = .ok (x, rest) ↔ vs = .u32 x :: rest) ∧
  (∀ (vs rest : List Value) (x : UInt64), Fields.u64 vs = .ok (x, rest) ↔ vs = .u64 x :: rest) ∧
  (∀ (vs rest : List Value) (x : Int64), Fields.s64 vs = .ok (x, rest) ↔ vs = .s64 x :: rest) ∧
  (∀ (vs rest : List Value) (x : UInt64),
    Fields.usec vs = .ok (x, rest) ↔ vs = .usec x :: rest) ∧
  (∀ (vs rest : List Value) (a b : UInt32),
    Fields.time vs = .ok ((a, b), rest) ↔ vs = .time a b :: rest) ∧
  (∀ (vs rest : List Value) (s : ByteArray),
    Fields.string vs = .ok (s, rest) ↔ vs = .string s :: rest) ∧
  (∀ (vs rest : List Value) (s : ByteArray),
    Fields.string? vs = .ok (some s, rest) ↔ vs = .string s :: rest) ∧
  (∀ (vs rest : List Value), Fields.string? vs = .ok (none, rest) ↔ vs = .null :: rest) ∧
  (∀ (vs rest : List Value) (b : Bool),
    Fields.bool vs = .ok (b, rest) ↔ vs = .bool b :: rest) ∧
  (∀ (vs rest : List Value) (d : ByteArray),
    Fields.bytes vs = .ok (d, rest) ↔ vs = .bytes d :: rest) ∧
  (∀ (vs rest : List Value) (s : SampleSpec),
    Fields.sampleSpec vs = .ok (s, rest) ↔ vs = .sampleSpec s :: rest) ∧
  (∀ (vs rest : List Value) (p : ByteArray),
    Fields.channelMap vs = .ok (p, rest) ↔ vs = .channelMap p :: rest) ∧
  (∀ (vs rest : List Value) (xs : List UInt32),
    Fields.volumes vs = .ok (xs, rest) ↔ vs = .volumes xs :: rest) ∧
  (∀ (vs rest : List Value) (es : List Property),
    Fields.props vs = .ok (es, rest) ↔ vs = .props es :: rest) ∧
  (∀ (α : Type) (expected : String) (pick : Value → Option α) (vs : List Value) (e : Error),
    Fields.next expected pick vs = .error e → ∃ m, e = .protocol Frame.source m) ∧
  (∀ (α : Type) (lim : Limits) (vs : List Value) (b suf : ByteArray) (n : Nat) (x : Fields α),
    Value.encodeAll lim vs = .ok b → (b ++ suf).size ≤ lim.audioReply → n ≤ vs.length →
    Fields.parse lim (b ++ suf) n x = (x (vs.take n)).map Prod.fst)

end LeanGtk.Spec
