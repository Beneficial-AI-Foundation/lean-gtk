import LeanGtk.Backend.Pulse.Wire.Frame

/-!
# Sound-server tagged values (Plan.md §4.15 M-6; §4.10 B-1, B-2; §3.4, §3.7)

The payload of a control packet of the PulseAudio native protocol is a sequence of tagged
values. This module is their codec at protocol version 13, written from
`docs/sound-protocol.md` (section 5, with sections 6.2 and 10); nothing here is ported.

Each value starts with one tag byte. All integers are big-endian; there is no padding.

| Tag | Constructor | After the tag |
|---|---|---|
| `L` `0x4C` | `Value.u32` | 4 bytes |
| `R` `0x52` | `Value.u64` | 8 bytes |
| `r` `0x72` | `Value.s64` | 8 bytes, two's complement |
| `U` `0x55` | `Value.usec` | 8 bytes |
| `T` `0x54` | `Value.time` | two 32-bit words |
| `t` `0x74` | `Value.string` | the bytes, then one zero byte |
| `N` `0x4E` | `Value.null` | nothing |
| `1` `0x31`, `0` `0x30` | `Value.bool` | nothing |
| `x` `0x78` | `Value.bytes` | a 32-bit length, then that many bytes |
| `a` `0x61` | `Value.sampleSpec` | format byte, channel byte, 32-bit rate |
| `m` `0x6D` | `Value.channelMap` | a count byte, then that many position bytes |
| `v` `0x76` | `Value.volumes` | a count byte, then that many 32-bit volumes |
| `P` `0x50` | `Value.props` | entries, then `N` |

One entry of a property list is three values: a string (the key), a `u32` (the length of the
value) and arbitrary bytes whose own length equals that `u32`.

**Decisions where the document leaves a choice.**

1. Tags `B` (`0x42`), `V` (`0x56`) and `f` (`0x66`) are refused as unknown tags. The document
   marks their encodings unconfirmed, no version-13 message of this client carries one, and a
   decoder must not accept bytes it cannot delimit. Tag `0x00` and every byte outside the
   table above are malformed too.
2. The two words of `T` are kept in wire order as `first` and `second`. The document gives
   "seconds, then microseconds" from the fake peer only, so this codec attaches no meaning to
   them.
3. A string is opaque bytes without a zero byte: the document does not promise UTF-8.
4. An empty string, an empty key and an empty property value are accepted: each is delimited
   exactly by the encoding the document describes.
5. The placement rule (a property list is the last value of a packet, or is followed by a
   value that is not a string) is enforced by the sequence encoder, `Value.encodeAll`, and is
   exposed as `Value.Placed`. "A string" is read conservatively as a string or a null
   string. The decoder does not need the rule to delimit a property list, which ends with its
   own `N`, and does not apply it.

**The decoder** treats the sound server as an untrusted peer (Plan.md §3.4). `Value.read`
reads one value at a cursor of `Core/Bytes`; every byte goes through `Reader.take`, or
through `Reader.byte` with its bound proof while looking for the end of a string. Every
count and length is checked against the bytes that remain before anything is copied, and the
two lengths of a property-list entry are compared before the value is copied. A successful
read consumes exactly `Value.wireSize` bytes, at least one, inside the window, and returns a
value the encoder accepts (`Value.read_ok`). The loop over property-list entries terminates
by the remaining bytes (`termination_by`); the loop over a sequence takes a count, and
`Value.decodeAll` passes the size of the payload, which is adequate because every value
consumes at least its tag byte (`Value.decodeAll_ok`: the decoded values fill the payload
exactly). `Value.decodePrefix` reads the first values of a payload and never looks at what
follows them: it is the form for replies and messages, where fields after the ones the
document lists are ignored (section 6.2). Every entry point first refuses an input above
`Limits.audioReply` (`Value.within`), as the framing layer does for a frame, so the number of
values, entries and bytes is bounded by that limit whoever calls the codec.

**The encoder** follows the spec-first pattern (Plan.md §6.3): `Value.layout` is the
encoding written with appends, `Value.write` is the `Writer` form the executable encoder
uses, and `Value.write_bytes` says they agree. `Value.encode` and `Value.encodeAll` succeed
exactly on valid values (`Value.Valid`, `Value.ValidAll`) of at most `Limits.audioReply`
bytes, so that what we encode our own decoder accepts; decoding an encoding gives back
the value (`Value.decodeAt_encode`, `Value.decodeAll_encodeAll`,
`Value.decodePrefix_encodeAll`).

`Fields` reads typed fields in order from a decoded sequence, for the request and message
types of task 20.11; `Fields.parse` runs such a reader on the bytes of a payload, and
`Fields.parse_encodeAll` is its round trip.
-/

namespace LeanGtk.Pulse.Wire
open Bytes

/-- The kinds of tagged value this client reads and writes: one per accepted tag byte. The
two booleans are kinds of their own because each has its own tag. -/
inductive Kind where
  /-- Unsigned 32-bit, tag `L`. -/
  | u32
  /-- Unsigned 64-bit, tag `R`. -/
  | u64
  /-- Signed 64-bit, tag `r`. -/
  | s64
  /-- Microseconds, tag `U`. -/
  | usec
  /-- Time value, tag `T`. -/
  | time
  /-- String, tag `t`. -/
  | string
  /-- Null string, tag `N`. -/
  | null
  /-- Boolean true, tag `1`. -/
  | yes
  /-- Boolean false, tag `0`. -/
  | no
  /-- Arbitrary bytes, tag `x`. -/
  | bytes
  /-- Sample spec, tag `a`. -/
  | sampleSpec
  /-- Channel map, tag `m`. -/
  | channelMap
  /-- Channel volumes, tag `v`. -/
  | volumes
  /-- Property list, tag `P`. -/
  | props
  deriving DecidableEq, Repr

namespace Kind

/-- The tag byte of a kind. -/
def tag : Kind → UInt8
  | .u32 => 0x4C
  | .u64 => 0x52
  | .s64 => 0x72
  | .usec => 0x55
  | .time => 0x54
  | .string => 0x74
  | .null => 0x4E
  | .yes => 0x31
  | .no => 0x30
  | .bytes => 0x78
  | .sampleSpec => 0x61
  | .channelMap => 0x6D
  | .volumes => 0x76
  | .props => 0x50

/-- Every kind, in the order of the table in the module doc. -/
def all : List Kind :=
  [.u32, .u64, .s64, .usec, .time, .string, .null, .yes, .no, .bytes, .sampleSpec, .channelMap,
   .volumes, .props]

/-- The kind a tag byte names: the one kind with that tag. Byte `0x00`, the tags `B`, `V`
and `f`, and every other byte give `none`. -/
def ofTag (t : UInt8) : Option Kind := all.find? fun k => k.tag == t

/-- A tag byte names a kind exactly when it is that kind's tag. So the fourteen tags are
distinct, and no other byte is accepted. -/
theorem ofTag_eq_some {t : UInt8} {k : Kind} : ofTag t = some k ↔ t = k.tag := by
  constructor
  · intro h
    have := List.find?_some h
    simp only [beq_iff_eq] at this
    exact this.symm
  · rintro rfl
    cases k <;> rfl

/-- Reading back a kind's own tag gives the kind. -/
theorem ofTag_tag (k : Kind) : ofTag k.tag = some k := ofTag_eq_some.mpr rfl

/-- The name of a kind in error messages. -/
def name : Kind → String
  | .u32 => "u32"
  | .u64 => "u64"
  | .s64 => "s64"
  | .usec => "microseconds"
  | .time => "time value"
  | .string => "string"
  | .null => "null string"
  | .yes => "boolean"
  | .no => "boolean"
  | .bytes => "bytes"
  | .sampleSpec => "sample spec"
  | .channelMap => "channel map"
  | .volumes => "channel volumes"
  | .props => "property list"

end Kind

/-- A sample spec as it is on the wire: a format code, a channel count and a rate in Hz. The
codec keeps the three numbers; which codes and ranges are acceptable is decided by the
layers above. -/
structure SampleSpec where
  /-- The sample format code. -/
  format : UInt8
  /-- The number of channels. -/
  channels : UInt8
  /-- Frames per second. -/
  rate : UInt32
  deriving DecidableEq, Repr

/-- One entry of a property list: a key and a value. On the wire the key is a string and the
value is arbitrary bytes announced by two equal lengths. -/
structure Property where
  /-- The key: bytes without a zero byte. -/
  key : ByteArray
  /-- The value. A text value ends with one zero byte, which its length counts. -/
  value : ByteArray
  deriving DecidableEq

/-- One tagged value. The type is flat: a property list holds keys and byte values, never
values of this type. -/
inductive Value where
  /-- Unsigned 32-bit, tag `L`. -/
  | u32 (x : UInt32)
  /-- Unsigned 64-bit, tag `R`. -/
  | u64 (x : UInt64)
  /-- Signed 64-bit, tag `r`. -/
  | s64 (x : Int64)
  /-- Microseconds, tag `U`. -/
  | usec (x : UInt64)
  /-- Time value, tag `T`: its two words in wire order. Which is seconds and which is
  microseconds is unconfirmed, so no meaning is attached here. -/
  | time (first second : UInt32)
  /-- String, tag `t`: bytes without a zero byte. -/
  | string (text : ByteArray)
  /-- Null string, tag `N`. -/
  | null
  /-- Boolean, tag `1` or `0`. -/
  | bool (b : Bool)
  /-- Arbitrary bytes, tag `x`. -/
  | bytes (data : ByteArray)
  /-- Sample spec, tag `a`. -/
  | sampleSpec (spec : SampleSpec)
  /-- Channel map, tag `m`: one position code per channel. -/
  | channelMap (positions : ByteArray)
  /-- Channel volumes, tag `v`: one volume per channel. -/
  | volumes (values : List UInt32)
  /-- Property list, tag `P`. -/
  | props (entries : List Property)
  deriving DecidableEq

/-- No byte of `b` is zero: what a string must satisfy, because a zero byte ends it. -/
def NoZero (b : ByteArray) : Prop := ∀ (i : Nat) (h : i < b.size), b[i] ≠ 0

/-- The executable test for `NoZero`: one tail-recursive pass over the bytes. -/
def noZero (b : ByteArray) : Bool := Fold.bytes b true fun ok x => ok && x != 0

/-- The executable test decides `NoZero`. -/
theorem noZero_iff (b : ByteArray) : noZero b = true ↔ NoZero b := by
  have h := Fold.bytes_induction b
    (fun i (acc : Bool) => acc = true ↔ ∀ (j : Nat) (h : j < b.size), j < i → b[j] ≠ 0)
    true (fun ok x => ok && x != 0) (by simp) (by
      intro i hi acc ih
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, ih]
      constructor
      · rintro ⟨h1, h2⟩ j hj hlt
        by_cases hji : j = i
        · subst hji; exact h2
        · exact h1 j hj (by omega)
      · intro h
        exact ⟨fun j hj hlt => h j hj (by omega), h i hi (by omega)⟩)
  unfold noZero NoZero
  rw [h]
  constructor
  · intro h i hi; exact h i hi hi
  · intro h i hi _; exact h i hi

instance (b : ByteArray) : Decidable (NoZero b) := decidable_of_iff _ (noZero_iff b)

/-- The largest length a 32-bit length field can announce. -/
def maxLength : Nat := 4294967295

namespace Property

/-- An entry the encoder accepts: a key without a zero byte and a value whose length fits
its 32-bit length fields. -/
def Valid (e : Property) : Prop := NoZero e.key ∧ e.value.size ≤ maxLength

instance (e : Property) : Decidable e.Valid := by unfold Valid; infer_instance

/-- Bytes an entry takes on the wire: the key with its tag and terminator, a tagged `u32`,
and the value with its tag and length. -/
def wireSize (e : Property) : Nat := e.key.size + e.value.size + 12

/-- A text entry as the document describes it: the value is the text followed by one zero
byte, which both lengths count. -/
def text (key value : String) : Property := ⟨key.toUTF8, value.toUTF8.push 0⟩

end Property

namespace Value

/-- The kind of a value: the tag byte its encoding starts with. -/
def kind : Value → Kind
  | .u32 _ => .u32
  | .u64 _ => .u64
  | .s64 _ => .s64
  | .usec _ => .usec
  | .time _ _ => .time
  | .string _ => .string
  | .null => .null
  | .bool true => .yes
  | .bool false => .no
  | .bytes _ => .bytes
  | .sampleSpec _ => .sampleSpec
  | .channelMap _ => .channelMap
  | .volumes _ => .volumes
  | .props _ => .props

/-- A string value holding the UTF-8 bytes of `s`. It is valid when `s` has no NUL
character. -/
def text (s : String) : Value := .string s.toUTF8

/-- A value the encoder accepts: a string has no zero byte, a length fits its 32-bit field,
a count fits its count byte, and every property-list entry is valid. -/
def Valid : Value → Prop
  | .string s => NoZero s
  | .bytes d => d.size ≤ maxLength
  | .channelMap p => p.size ≤ 255
  | .volumes vs => vs.length ≤ 255
  | .props es => ∀ e ∈ es, e.Valid
  | _ => True

instance (v : Value) : Decidable v.Valid := by
  cases v <;> unfold Valid <;> infer_instance

/-- Bytes all the entries of a property list take on the wire. -/
def propsSize (es : List Property) : Nat := es.foldl (fun n e => n + e.wireSize) 0

/-- Bytes a value takes on the wire, tag included. A decoded value consumed exactly this
many bytes (`Value.read_ok`), and the encoding of a valid value has this size
(`Value.layout_size`). Every byte a value holds is counted, so the value is never larger
than what was read. -/
def wireSize : Value → Nat
  | .u32 _ => 5
  | .u64 _ => 9
  | .s64 _ => 9
  | .usec _ => 9
  | .time _ _ => 9
  | .string s => s.size + 2
  | .null => 1
  | .bool _ => 1
  | .bytes d => d.size + 5
  | .sampleSpec _ => 7
  | .channelMap p => p.size + 2
  | .volumes vs => 4 * vs.length + 2
  | .props es => propsSize es + 2

/-- Bytes a sequence of values takes on the wire. -/
def wireSizeAll (vs : List Value) : Nat := vs.foldl (fun n v => n + v.wireSize) 0

/-- Whether a value is a string or a null string. -/
def isString : Value → Bool
  | .string _ => true
  | .null => true
  | _ => false

/-- Whether a value is a property list. -/
def isProps : Value → Bool
  | .props _ => true
  | _ => false

/-- The placement test, given whether the previous value was a property list. -/
def placedAfter (afterProps : Bool) : List Value → Bool
  | [] => true
  | v :: rest => if afterProps && v.isString then false else placedAfter v.isProps rest

/-- The placement rule of the protocol: a property list is the last value of a packet, or
the value after it is not a string. A null string counts as a string here. -/
def Placed (vs : List Value) : Prop := placedAfter false vs = true

instance (vs : List Value) : Decidable (Placed vs) := by unfold Placed; infer_instance

/-- A sequence the encoder accepts: every value is valid and the placement rule holds. -/
def ValidAll (vs : List Value) : Prop := (∀ v ∈ vs, v.Valid) ∧ Placed vs

instance (vs : List Value) : Decidable (ValidAll vs) := by unfold ValidAll; infer_instance

/-! ## The reference encoding -/

/-- One byte as a byte array. -/
def one (x : UInt8) : ByteArray := [x].toByteArray

/-- A 32-bit word as its four bytes, most significant first. -/
def word (x : UInt32) : ByteArray :=
  one (x >>> 24).toUInt8 ++ (one (x >>> 16).toUInt8 ++ (one (x >>> 8).toUInt8 ++ one x.toUInt8))

/-- A 64-bit word as its eight bytes, most significant first. -/
def word64 (x : UInt64) : ByteArray := word (x >>> 32).toUInt32 ++ word x.toUInt32

end Value

/-- The reference encoding of one property-list entry: the key as a string, the length of
the value as a `u32`, and the value as arbitrary bytes with the same length. -/
def Property.layout (e : Property) : ByteArray :=
  Value.one Kind.string.tag ++ (e.key ++ (Value.one 0 ++ (Value.one Kind.u32.tag ++
    (Value.word e.value.size.toUInt32 ++ (Value.one Kind.bytes.tag ++
      (Value.word e.value.size.toUInt32 ++ e.value))))))

namespace Value

/-- The reference encoding of one value: the tag byte, then the fields of section 5 of the
protocol document, written with appends. Count and length fields are the sizes truncated to
their width; on a valid value nothing is truncated (`Value.count_exact`). -/
def layout : Value → ByteArray
  | .u32 x => one Kind.u32.tag ++ word x
  | .u64 x => one Kind.u64.tag ++ word64 x
  | .s64 x => one Kind.s64.tag ++ word64 x.toUInt64
  | .usec x => one Kind.usec.tag ++ word64 x
  | .time a b => one Kind.time.tag ++ (word a ++ word b)
  | .string s => one Kind.string.tag ++ (s ++ one 0)
  | .null => one Kind.null.tag
  | .bool b => one (if b then Kind.yes.tag else Kind.no.tag)
  | .bytes d => one Kind.bytes.tag ++ (word d.size.toUInt32 ++ d)
  | .sampleSpec s => one Kind.sampleSpec.tag ++ (one s.format ++ (one s.channels ++ word s.rate))
  | .channelMap p => one Kind.channelMap.tag ++ (one p.size.toUInt8 ++ p)
  | .volumes vs =>
    vs.foldl (fun acc x => acc ++ word x) (one Kind.volumes.tag ++ one vs.length.toUInt8)
  | .props es =>
    es.foldl (fun acc e => acc ++ e.layout) (one Kind.props.tag) ++ one Kind.null.tag

/-- The reference encoding of a sequence of values: their encodings one after the other. -/
def layoutAll (vs : List Value) : ByteArray := vs.foldl (fun acc v => acc ++ v.layout) .empty

/-! ## Writing -/

/-- Appends a 64-bit value, big-endian: the high word, then the low word. -/
def put64 (w : Writer) (x : UInt64) : Writer := (w.u32be (x >>> 32).toUInt32).u32be x.toUInt32

end Value

/-- Appends one property-list entry. -/
def Property.write (e : Property) (w : Writer) : Writer :=
  ((((((w.u8 Kind.string.tag).append e.key).u8 0).u8 Kind.u32.tag).u32be
    e.value.size.toUInt32).u8 Kind.bytes.tag).u32be e.value.size.toUInt32 |>.append e.value

namespace Value

/-- Appends the encoding of one value. Nothing is checked here: `encode` checks `Valid`
first. -/
def write : Value → Writer → Writer
  | .u32 x, w => (w.u8 Kind.u32.tag).u32be x
  | .u64 x, w => put64 (w.u8 Kind.u64.tag) x
  | .s64 x, w => put64 (w.u8 Kind.s64.tag) x.toUInt64
  | .usec x, w => put64 (w.u8 Kind.usec.tag) x
  | .time a b, w => ((w.u8 Kind.time.tag).u32be a).u32be b
  | .string s, w => ((w.u8 Kind.string.tag).append s).u8 0
  | .null, w => w.u8 Kind.null.tag
  | .bool b, w => w.u8 (if b then Kind.yes.tag else Kind.no.tag)
  | .bytes d, w => ((w.u8 Kind.bytes.tag).u32be d.size.toUInt32).append d
  | .sampleSpec s, w => (((w.u8 Kind.sampleSpec.tag).u8 s.format).u8 s.channels).u32be s.rate
  | .channelMap p, w => ((w.u8 Kind.channelMap.tag).u8 p.size.toUInt8).append p
  | .volumes vs, w =>
    vs.foldl (fun w x => w.u32be x) ((w.u8 Kind.volumes.tag).u8 vs.length.toUInt8)
  | .props es, w => (es.foldl (fun w e => e.write w) (w.u8 Kind.props.tag)).u8 Kind.null.tag

/-- Appends the encodings of a sequence of values. -/
def writeAll (vs : List Value) (w : Writer) : Writer := vs.foldl (fun w v => v.write w) w

/-- Goes on with `x` only when `size` bytes are within `Limits.audioReply`; otherwise the
answer is `limitExceeded` and `x` does not run. Every entry point of the codec starts here. -/
@[inline] def within {β : Type} (lim : Limits) (size : Nat) (x : Unit → Result β) : Result β :=
  match lim.check .audioReply size with
  | .error e => .error e
  | .ok () => x ()

/-- A guarded step succeeds exactly when the size is within the limit and the step does. -/
theorem within_ok {β : Type} {lim : Limits} {size : Nat} {x : Unit → Result β} {y : β} :
    within lim size x = .ok y ↔ size ≤ lim.audioReply ∧ x () = .ok y := by
  by_cases h : size ≤ lim.audioReply
  · have hc : lim.check .audioReply size = .ok () := (Limits.check_eq_ok_iff ..).mpr h
    simp only [within, hc, h, true_and]
  · simp [within, Limits.check, Limits.get, h]

/-- Encodes one value. Fails, writing nothing, on a value that is not `Valid` (a string with
a zero byte, bytes or a property value longer than a 32-bit length can say, a channel map or
volume list longer than its count byte can say) or larger than `Limits.audioReply`. -/
def encode (lim : Limits) (v : Value) : Result ByteArray :=
  if v.Valid then within lim v.wireSize fun _ => .ok (v.write (.empty v.wireSize)).bytes
  else .error (.invalidArgument s!"sound value: this {v.kind.name} cannot be encoded")

/-- Encodes a sequence of values into the payload of a control packet. Fails, writing
nothing, when a value is not `Valid`, when a string or null string directly follows a
property list (the placement rule), or when the payload would exceed `Limits.audioReply`. The
send cap of a frame is checked by the framing layer. -/
def encodeAll (lim : Limits) (vs : List Value) : Result ByteArray :=
  if ¬ ∀ v ∈ vs, v.Valid then
    .error (.invalidArgument "sound packet: a value cannot be encoded")
  else if ¬ Placed vs then
    .error (.invalidArgument "sound packet: a string directly after a property list")
  else within lim (wireSizeAll vs) fun _ => .ok (writeAll vs (.empty (wireSizeAll vs))).bytes

/-! ## Reading -/

/-- Feeds the value and the advanced cursor of one read to the next step. -/
@[inline] def chain {α β : Type} (x : Result (α × Reader)) (f : α → Reader → Result β) :
    Result β :=
  match x with
  | .error e => .error e
  | .ok (a, s) => f a s

/-- A 64-bit value from its two words. -/
def join64 (hi lo : UInt32) : UInt64 := (hi.toUInt64 <<< 32) + lo.toUInt64

/-- Reads a 64-bit value, big-endian. -/
def read64 (r : Reader) : Result (UInt64 × Reader) :=
  chain r.u32be fun hi s => chain s.u32be fun lo t => .ok (join64 hi lo, t)

/-- The offset from the cursor of the first zero byte in the window, looking from offset `i`
on. Every byte is read with its bound proof; the scan stops at the end of the window. -/
def zeroFrom (r : Reader) (i : Nat) : Option Nat :=
  if h : r.pos + i < r.stop then
    if r.byte i h = 0 then some i else zeroFrom r (i + 1)
  else none
termination_by r.stop - (r.pos + i)

/-- Reads the body of a string: the bytes up to the first zero byte, and that byte. A string
whose terminator is not inside the window is malformed; nothing is copied before the
terminator is found. -/
def readText (r : Reader) : Result (ByteArray × Reader) :=
  match zeroFrom r 0 with
  | none => .error (.malformed r.source r.pos "string without a terminator")
  | some n => r.take (n + 1) fun s _ => s.bytes.extract s.pos (s.pos + n)

/-- Reads the body of arbitrary bytes: a 32-bit length, then that many bytes. The length is
checked against the window before anything is copied. -/
def readBlob (r : Reader) : Result (ByteArray × Reader) :=
  chain r.u32be fun n s => s.bytesN n.toNat

/-- Reads the body of a sample spec. -/
def readSpec (r : Reader) : Result (SampleSpec × Reader) :=
  chain r.u8 fun format s => chain s.u8 fun channels t => chain t.u32be fun rate u =>
    .ok (⟨format, channels, rate⟩, u)

/-- Reads the body of a channel map: a count byte, then that many bytes. -/
def readMap (r : Reader) : Result (ByteArray × Reader) :=
  chain r.u8 fun n s => s.bytesN n.toNat

/-- Reads `n` 32-bit words onto a reversed accumulator. -/
def readWords : Nat → Reader → List UInt32 → Result (List UInt32 × Reader)
  | 0, r, rev => .ok (rev.reverse, r)
  | n + 1, r, rev =>
    match r.u32be with
    | .error e => .error e
    | .ok (x, s) => readWords n s (x :: rev)

/-- Reads the body of channel volumes: a count byte, then that many 32-bit volumes. The
count is checked against the window before the first volume is read. -/
def readVolumes (r : Reader) : Result (List UInt32 × Reader) :=
  chain r.u8 fun n s =>
    if s.remaining < 4 * n.toNat then .error (s.eof (4 * n.toNat))
    else readWords n.toNat s []

/-- Reads one tag byte and requires it to be the tag of `k`. -/
def expect (k : Kind) (r : Reader) : Result (Unit × Reader) :=
  chain r.u8 fun t s =>
    if t = k.tag then .ok ((), s)
    else .error (.malformed r.source r.pos s!"property list entry: expected a {k.name}")

/-- Reads one property-list entry from just after the tag of its key: the key, a tagged
`u32` length, and tagged bytes whose own length must equal it. The two lengths are compared
before the value is copied. -/
def readEntry (r : Reader) : Result (Property × Reader) :=
  chain (readText r) fun key s =>
  chain (expect .u32 s) fun _ s1 =>
  chain s1.u32be fun len s2 =>
  chain (expect .bytes s2) fun _ s3 =>
  chain s3.u32be fun own s4 =>
    if own = len then chain (s4.bytesN own.toNat) fun value t => .ok (⟨key, value⟩, t)
    else .error (.malformed s3.source s3.pos "property list entry: the two lengths disagree")

/-! ### Progress of the field readers -/

/-- A chained read succeeds exactly when both steps do. -/
theorem chain_ok {α β : Type} {x : Result (α × Reader)} {f : α → Reader → Result β} {b : β} :
    chain x f = .ok b ↔ ∃ a s, x = .ok (a, s) ∧ f a s = .ok b := by
  unfold chain
  split
  · simp
  · rename_i a s
    constructor
    · intro h
      exact ⟨a, s, rfl, h⟩
    · rintro ⟨a', s', h1, h2⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h1)
      exact h2

private theorem step_trans {a b c : Reader} {j k : Nat} (h1 : Reader.Step a j b)
    (h2 : Reader.Step b k c) : Reader.Step a (j + k) c :=
  ⟨h2.bytes.trans h1.bytes, by rw [h2.pos, h1.pos, Nat.add_assoc], h2.stop.trans h1.stop,
    h2.source.trans h1.source⟩

private theorem step_refl (r : Reader) : Reader.Step r 0 r := ⟨rfl, rfl, rfl, rfl⟩

/-- A 64-bit read advances by exactly eight bytes. -/
theorem read64_step {r r' : Reader} {x : UInt64} (h : read64 r = .ok (x, r')) :
    Reader.Step r 8 r' := by
  obtain ⟨hi, s, h1, h⟩ := chain_ok.mp h
  obtain ⟨lo, t, h2, h⟩ := chain_ok.mp h
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
  exact step_trans (Reader.u32be_step h1) (Reader.u32be_step h2)

/-- What the scan for a terminator found: a zero byte inside the window, with no zero byte
between the starting offset and it. -/
theorem zeroFrom_some {r : Reader} {i n : Nat} (h : zeroFrom r i = some n) :
    i ≤ n ∧ r.pos + n < r.stop ∧
      ∀ j, i ≤ j → j < n → ∀ hj : r.pos + j < r.stop, r.byte j hj ≠ 0 := by
  fun_induction zeroFrom r i with
  | case1 i hlt hz =>
    cases h
    exact ⟨Nat.le_refl _, hlt, fun j h1 h2 => by omega⟩
  | case2 i hlt hz ih =>
    obtain ⟨h1, h2, h3⟩ := ih h
    refine ⟨by omega, h2, fun j hj hjn hb => ?_⟩
    by_cases e : j = i
    · subst e; exact hz
    · exact h3 j (by omega) hjn hb
  | case3 i hlt => cases h

/-- The scan finds the first zero byte of the window. -/
theorem zeroFrom_eq {r : Reader} {n : Nat} (hn : r.pos + n < r.stop) (h0 : r.byte n hn = 0)
    (hne : ∀ j, j < n → ∀ hj : r.pos + j < r.stop, r.byte j hj ≠ 0) (i : Nat) (hi : i ≤ n) :
    zeroFrom r i = some n := by
  induction hk : n - i generalizing i with
  | zero =>
    have : i = n := by omega
    subst this
    rw [zeroFrom]
    simp [hn, h0]
  | succ k ih =>
    have hlt : r.pos + i < r.stop := by omega
    rw [zeroFrom]
    simp only [hlt, dite_true, hne i (by omega) hlt, ite_false]
    exact ih (i + 1) (by omega) (by omega)

/-- A string read advances over the string and its terminator, and the string has no zero
byte. -/
theorem readText_ok {r r' : Reader} {s : ByteArray} (h : readText r = .ok (s, r')) :
    Reader.Step r (s.size + 1) r' ∧ NoZero s := by
  unfold readText at h
  split at h
  · cases h
  · rename_i n hz
    obtain ⟨_, hlt, hne⟩ := zeroFrom_some hz
    have hk : r.pos + (n + 1) ≤ r.stop := by omega
    rw [Reader.take_pos r _ _ hk] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    have hsz : (r.bytes.extract r.pos (r.pos + n)).size = n := by
      rw [ByteArray.size_extract]
      have := r.stop_le_size
      omega
    refine ⟨by rw [hsz]; exact Reader.step_advance r (n + 1) hk, ?_⟩
    intro i hi
    rw [ByteArray.getElem_extract]
    exact hne i (Nat.zero_le _) (by omega) (by omega)

/-- A read of arbitrary bytes advances over the length and the bytes, and the length
fits. -/
theorem readBlob_ok {r r' : Reader} {d : ByteArray} (h : readBlob r = .ok (d, r')) :
    Reader.Step r (d.size + 4) r' ∧ d.size ≤ maxLength := by
  obtain ⟨n, s, h1, h2⟩ := chain_ok.mp h
  have hs := (Reader.bytesN_ok h2).1
  have hn := n.toNat_lt
  refine ⟨?_, by unfold maxLength; omega⟩
  have := step_trans (Reader.u32be_step h1) (Reader.bytesN_step h2)
  rw [hs, Nat.add_comm]
  exact this

/-- A sample spec read advances by exactly six bytes. -/
theorem readSpec_step {r r' : Reader} {x : SampleSpec} (h : readSpec r = .ok (x, r')) :
    Reader.Step r 6 r' := by
  obtain ⟨_, s, h1, h⟩ := chain_ok.mp h
  obtain ⟨_, t, h2, h⟩ := chain_ok.mp h
  obtain ⟨_, u, h3, h⟩ := chain_ok.mp h
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
  exact step_trans (step_trans (Reader.u8_step h1) (Reader.u8_step h2)) (Reader.u32be_step h3)

/-- A channel map read advances over the count and the positions, and the count fits. -/
theorem readMap_ok {r r' : Reader} {p : ByteArray} (h : readMap r = .ok (p, r')) :
    Reader.Step r (p.size + 1) r' ∧ p.size ≤ 255 := by
  obtain ⟨n, s, h1, h2⟩ := chain_ok.mp h
  have hs := (Reader.bytesN_ok h2).1
  have hn := n.toNat_lt
  refine ⟨?_, by omega⟩
  have := step_trans (Reader.u8_step h1) (Reader.bytesN_step h2)
  rw [hs, Nat.add_comm]
  exact this

/-- Reading `n` words gives exactly `n` words after the accumulated ones and advances by
four bytes each. -/
theorem readWords_ok {n : Nat} {r r' : Reader} {rev vs : List UInt32}
    (h : readWords n r rev = .ok (vs, r')) :
    ∃ xs, vs = rev.reverse ++ xs ∧ xs.length = n ∧ Reader.Step r (4 * n) r' := by
  induction n generalizing r rev with
  | zero =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    exact ⟨[], by simp, rfl, step_refl _⟩
  | succ n ih =>
    unfold readWords at h
    split at h
    · cases h
    · rename_i x s hx
      obtain ⟨xs, rfl, hl, hs⟩ := ih h
      refine ⟨x :: xs, by simp, by simp [hl], ?_⟩
      have := step_trans (Reader.u32be_step hx) hs
      rw [show 4 * (n + 1) = 4 + 4 * n by omega]
      exact this

/-- A volumes read advances over the count and four bytes per volume, and the count
fits. -/
theorem readVolumes_ok {r r' : Reader} {vs : List UInt32} (h : readVolumes r = .ok (vs, r')) :
    Reader.Step r (4 * vs.length + 1) r' ∧ vs.length ≤ 255 := by
  obtain ⟨n, s, h1, h2⟩ := chain_ok.mp h
  split at h2
  · cases h2
  · obtain ⟨xs, rfl, hl, hs⟩ := readWords_ok h2
    have hn := n.toNat_lt
    refine ⟨?_, by omega⟩
    have := step_trans (Reader.u8_step h1) hs
    rw [hl, Nat.add_comm]
    exact this

/-- An expected tag advances by exactly one byte. -/
theorem expect_step {k : Kind} {r r' : Reader} {u : Unit} (h : expect k r = .ok (u, r')) :
    Reader.Step r 1 r' := by
  obtain ⟨t, s, h1, h2⟩ := chain_ok.mp h
  split at h2
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h2)
    exact Reader.u8_step h1
  · cases h2

/-- An entry read advances over everything of the entry but the tag of its key, and the
entry is one the encoder accepts. -/
theorem readEntry_ok {r r' : Reader} {e : Property} (h : readEntry r = .ok (e, r')) :
    Reader.Step r (e.key.size + e.value.size + 11) r' ∧ e.Valid := by
  obtain ⟨key, s, h1, h⟩ := chain_ok.mp h
  obtain ⟨_, s1, h2, h⟩ := chain_ok.mp h
  obtain ⟨len, s2, h3, h⟩ := chain_ok.mp h
  obtain ⟨_, s3, h4, h⟩ := chain_ok.mp h
  obtain ⟨own, s4, h5, h⟩ := chain_ok.mp h
  split at h
  · obtain ⟨value, t, h6, h⟩ := chain_ok.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    obtain ⟨k1, hz⟩ := readText_ok h1
    have hs := (Reader.bytesN_ok h6).1
    have hn := own.toNat_lt
    refine ⟨?_, hz, by show value.size ≤ maxLength; unfold maxLength; omega⟩
    have := step_trans (step_trans (step_trans (step_trans (step_trans k1 (expect_step h2))
      (Reader.u32be_step h3)) (expect_step h4)) (Reader.u32be_step h5)) (Reader.bytesN_step h6)
    rw [hs]
    show Reader.Step r (key.size + own.toNat + 11) _
    rw [show key.size + own.toNat + 11 = key.size + 1 + 1 + 4 + 1 + 4 + own.toNat by omega]
    exact this
  · cases h

private theorem foldl_add {α : Type} (f : α → Nat) (xs : List α) (n : Nat) :
    xs.foldl (fun n x => n + f x) n = n + xs.foldl (fun n x => n + f x) 0 := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih, ih (f x)]
    omega

/-- The wire size of a property list with one more entry in front. -/
theorem propsSize_cons (e : Property) (es : List Property) :
    propsSize (e :: es) = e.wireSize + propsSize es := by
  unfold propsSize
  rw [List.foldl_cons, foldl_add, Nat.zero_add]

/-- The wire size of a sequence with one more value in front. -/
theorem wireSizeAll_cons (v : Value) (vs : List Value) :
    wireSizeAll (v :: vs) = v.wireSize + wireSizeAll vs := by
  unfold wireSizeAll
  rw [List.foldl_cons, foldl_add, Nat.zero_add]

/-- Every value takes at least one byte: its tag. -/
theorem wireSize_pos (v : Value) : 0 < v.wireSize := by
  cases v <;> simp only [wireSize] <;> omega

/-- A sequence takes at least one byte per value. -/
theorem length_le_wireSizeAll (vs : List Value) : vs.length ≤ wireSizeAll vs := by
  induction vs with
  | nil => exact Nat.le_refl _
  | cons v vs ih =>
    have := wireSize_pos v
    rw [wireSizeAll_cons, List.length_cons]
    omega

/-- Reads the entries of a property list and its closing `N`, onto a reversed accumulator.
Each entry consumes bytes, so the loop terminates by the bytes that remain. -/
def readProps (r : Reader) (rev : List Property) : Result (List Property × Reader) :=
  match _h : r.u8 with
  | .error e => .error e
  | .ok (tag, s) =>
    if tag = Kind.null.tag then .ok (rev.reverse, s)
    else if tag = Kind.string.tag then
      match _h2 : readEntry s with
      | .error e => .error e
      | .ok (entry, t) => readProps t (entry :: rev)
    else .error (.malformed r.source r.pos "property list: expected a key or the end")
termination_by r.remaining
decreasing_by
  have h1 := (Reader.u8_step _h).remaining
  have h3 := (readEntry_ok _h2).1.remaining
  omega

/-- A property-list read gives the accumulated entries followed by the ones it read,
advances over those entries and the closing `N`, and every entry it read is one the encoder
accepts. -/
theorem readProps_ok {r r' : Reader} {rev es : List Property}
    (h : readProps r rev = .ok (es, r')) :
    ∃ xs, es = rev.reverse ++ xs ∧ Reader.Step r (propsSize xs + 1) r' ∧ ∀ e ∈ xs, e.Valid := by
  fun_induction readProps r rev with
  | case1 => cases h
  | case2 r rev s hu =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    exact ⟨[], by simp, Reader.u8_step hu, by simp⟩
  | case3 => cases h
  | case4 r rev s entry t h2 hu hnull ih =>
    obtain ⟨xs, rfl, hs, hv⟩ := ih h
    obtain ⟨he, hve⟩ := readEntry_ok h2
    refine ⟨entry :: xs, by simp, ?_, ?_⟩
    · have := step_trans (step_trans (Reader.u8_step hu) he) hs
      rw [propsSize_cons, Property.wireSize]
      rw [show entry.key.size + entry.value.size + 12 + propsSize xs + 1 =
        1 + (entry.key.size + entry.value.size + 11) + (propsSize xs + 1) by omega]
      exact this
    · intro e he
      rcases List.mem_cons.mp he with rfl | h'
      · exact hve
      · exact hv e h'
  | case5 => cases h

/-- Reads what follows the tag of a value of kind `k`. -/
def readBody : Kind → Reader → Result (Value × Reader)
  | .u32, r => chain r.u32be fun x s => .ok (.u32 x, s)
  | .u64, r => chain (read64 r) fun x s => .ok (.u64 x, s)
  | .s64, r => chain (read64 r) fun x s => .ok (.s64 x.toInt64, s)
  | .usec, r => chain (read64 r) fun x s => .ok (.usec x, s)
  | .time, r => chain r.u32be fun a s => chain s.u32be fun b t => .ok (.time a b, t)
  | .string, r => chain (readText r) fun x s => .ok (.string x, s)
  | .null, r => .ok (.null, r)
  | .yes, r => .ok (.bool true, r)
  | .no, r => .ok (.bool false, r)
  | .bytes, r => chain (readBlob r) fun d s => .ok (.bytes d, s)
  | .sampleSpec, r => chain (readSpec r) fun x s => .ok (.sampleSpec x, s)
  | .channelMap, r => chain (readMap r) fun p s => .ok (.channelMap p, s)
  | .volumes, r => chain (readVolumes r) fun vs s => .ok (.volumes vs, s)
  | .props, r => chain (readProps r []) fun es s => .ok (.props es, s)

/-- Reads one tagged value at the cursor: the tag byte, then the body its kind prescribes.
Total and bounded: every byte is read through the cursor's checked reads, an unknown tag and
a value that runs past the window are malformed at the absolute offset of the fault, and
nothing outside the window is looked at. -/
def read (r : Reader) : Result (Value × Reader) :=
  chain r.u8 fun tag s =>
    match Kind.ofTag tag with
    | some k => readBody k s
    | none => .error (.malformed r.source r.pos s!"unknown or unsupported tag {tag}")

/-- A body read gives a value of the kind asked for, advances over the value's wire size
less its tag, and the value is one the encoder accepts. -/
theorem readBody_ok {k : Kind} {r r' : Reader} {v : Value} (h : readBody k r = .ok (v, r')) :
    v.kind = k ∧ v.Valid ∧ ∃ n, v.wireSize = n + 1 ∧ Reader.Step r n r' := by
  cases k with
  | u32 =>
    obtain ⟨x, s, h1, h⟩ := chain_ok.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    exact ⟨rfl, trivial, 4, rfl, Reader.u32be_step h1⟩
  | u64 =>
    obtain ⟨x, s, h1, h⟩ := chain_ok.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    exact ⟨rfl, trivial, 8, rfl, read64_step h1⟩
  | s64 =>
    obtain ⟨x, s, h1, h⟩ := chain_ok.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    exact ⟨rfl, trivial, 8, rfl, read64_step h1⟩
  | usec =>
    obtain ⟨x, s, h1, h⟩ := chain_ok.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    exact ⟨rfl, trivial, 8, rfl, read64_step h1⟩
  | time =>
    obtain ⟨a, s, h1, h⟩ := chain_ok.mp h
    obtain ⟨b, t, h2, h⟩ := chain_ok.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    exact ⟨rfl, trivial, 8, rfl, step_trans (Reader.u32be_step h1) (Reader.u32be_step h2)⟩
  | string =>
    obtain ⟨x, s, h1, h⟩ := chain_ok.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    obtain ⟨hs, hz⟩ := readText_ok h1
    exact ⟨rfl, hz, x.size + 1, rfl, hs⟩
  | null =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    exact ⟨rfl, trivial, 0, rfl, step_refl _⟩
  | yes =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    exact ⟨rfl, trivial, 0, rfl, step_refl _⟩
  | no =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    exact ⟨rfl, trivial, 0, rfl, step_refl _⟩
  | bytes =>
    obtain ⟨d, s, h1, h⟩ := chain_ok.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    obtain ⟨hs, hz⟩ := readBlob_ok h1
    exact ⟨rfl, hz, d.size + 4, rfl, hs⟩
  | sampleSpec =>
    obtain ⟨x, s, h1, h⟩ := chain_ok.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    exact ⟨rfl, trivial, 6, rfl, readSpec_step h1⟩
  | channelMap =>
    obtain ⟨p, s, h1, h⟩ := chain_ok.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    obtain ⟨hs, hz⟩ := readMap_ok h1
    exact ⟨rfl, hz, p.size + 1, rfl, hs⟩
  | volumes =>
    obtain ⟨vs, s, h1, h⟩ := chain_ok.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    obtain ⟨hs, hz⟩ := readVolumes_ok h1
    exact ⟨rfl, hz, 4 * vs.length + 1, rfl, hs⟩
  | props =>
    obtain ⟨es, s, h1, h⟩ := chain_ok.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    obtain ⟨xs, rfl, hs, hz⟩ := readProps_ok h1
    exact ⟨rfl, hz, _, rfl, hs⟩

/-- **Progress and bounds of one read (M-6, B-1).** A successful read keeps the bytes, the
end of the window and the source, advances the cursor by exactly the wire size of the value
it returns, and that value is one the encoder accepts. -/
theorem read_ok {r r' : Reader} {v : Value} (h : read r = .ok (v, r')) :
    Reader.Step r v.wireSize r' ∧ v.Valid := by
  unfold read at h
  obtain ⟨tag, s, h1, h⟩ := chain_ok.mp h
  split at h
  · obtain ⟨_, hv, n, hw, hs⟩ := readBody_ok h
    refine ⟨?_, hv⟩
    have := step_trans (Reader.u8_step h1) hs
    rw [hw, Nat.add_comm]
    exact this
  · cases h

/-- A successful read consumes at least one byte and stays inside the window. -/
theorem read_bounds {r r' : Reader} {v : Value} (h : read r = .ok (v, r')) :
    r.pos < r'.pos ∧ r'.pos ≤ r.stop := by
  have hs := (read_ok h).1
  have := wireSize_pos v
  have := r'.pos_le_stop
  rw [hs.pos, hs.stop] at *
  omega

/-- Reads values one after the other onto a reversed accumulator, until `count` values were
read or the window is exhausted. -/
def readSeq : Nat → Reader → List Value → Result (List Value × Reader)
  | 0, r, rev => .ok (rev.reverse, r)
  | n + 1, r, rev =>
    if r.atEnd then .ok (rev.reverse, r)
    else
      match read r with
      | .error e => .error e
      | .ok (v, s) => readSeq n s (v :: rev)

/-- A sequence read gives the accumulated values followed by at most `n` values it read,
advances by exactly their wire size, and every value it read is one the encoder accepts.
**Adequacy of the count:** when `n` is at least the number of bytes that remain, the read
stops only at the end of the window, because every value consumes at least its tag byte. -/
theorem readSeq_ok {n : Nat} {r r' : Reader} {rev vs : List Value}
    (h : readSeq n r rev = .ok (vs, r')) :
    ∃ xs, vs = rev.reverse ++ xs ∧ xs.length ≤ n ∧ Reader.Step r (wireSizeAll xs) r' ∧
      (∀ v ∈ xs, v.Valid) ∧ (r.remaining ≤ n → r'.remaining = 0) := by
  induction n generalizing r rev with
  | zero =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    exact ⟨[], by simp, Nat.le_refl _, step_refl _, by simp, fun h => by omega⟩
  | succ n ih =>
    unfold readSeq at h
    split at h
    · rename_i hend
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
      refine ⟨[], by simp, Nat.zero_le _, step_refl _, by simp, fun _ => ?_⟩
      simp only [Reader.atEnd, decide_eq_true_eq] at hend
      unfold Reader.remaining
      omega
    · split at h
      · cases h
      · rename_i v s hv
        obtain ⟨xs, rfl, hl, hs, hvalid, hend⟩ := ih h
        obtain ⟨h1, hv1⟩ := read_ok hv
        have hpos := wireSize_pos v
        refine ⟨v :: xs, by simp, by simp only [List.length_cons]; omega, ?_, ?_, ?_⟩
        · rw [wireSizeAll_cons]
          exact step_trans h1 hs
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | h'
          · exact hv1
          · exact hvalid x h'
        · intro hr
          have := h1.remaining
          exact hend (by omega)

/-! ## Decoding a payload -/

/-- A cursor over a whole control payload. Offsets in errors are offsets in the payload. -/
def reader (payload : ByteArray) : Reader := .ofBytes payload Frame.source

/-- Decodes one value at absolute offset `pos` of `b` and returns it with the offset just
after it. What follows the value is not looked at. An input above `Limits.audioReply` is
refused before any byte is read. -/
def decodeAt (lim : Limits) (b : ByteArray) (pos : Nat) : Result (Value × Nat) :=
  within lim b.size fun _ =>
  match read (.ofBytesAt b pos Frame.source) with
  | .error e => .error e
  | .ok (v, r) => .ok (v, r.pos)

/-- Decodes the first `count` values of a payload, or all of them when it holds fewer. What
follows them is not looked at: this is the decoder for replies and messages, whose trailing
fields are ignored. A value among the first `count` that is malformed or cut short is an
error, and so is a payload above `Limits.audioReply`, before any byte is read. -/
def decodePrefix (lim : Limits) (payload : ByteArray) (count : Nat) : Result (List Value) :=
  within lim payload.size fun _ =>
  match readSeq count (reader payload) [] with
  | .error e => .error e
  | .ok (vs, _) => .ok vs

/-- Decodes a whole payload into its values, strictly: every byte belongs to a value. The
count passed to the loop is the size of the payload, which is adequate because every value
consumes at least one byte (`decodeAll_ok`). The empty payload is the empty sequence. -/
def decodeAll (lim : Limits) (payload : ByteArray) : Result (List Value) :=
  decodePrefix lim payload payload.size

/-- **Progress and bounds of one decoded value (M-6, B-1).** The returned offset is the
start plus the wire size of the value, strictly after the start and inside the input, the
input is within the limit, and the value is one the encoder accepts. -/
theorem decodeAt_ok {lim : Limits} {b : ByteArray} {pos next : Nat} {v : Value}
    (h : decodeAt lim b pos = .ok (v, next)) :
    next = pos + v.wireSize ∧ pos < next ∧ next ≤ b.size ∧ b.size ≤ lim.audioReply ∧ v.Valid := by
  obtain ⟨cap, h⟩ := within_ok.mp h
  split at h
  · cases h
  · rename_i v' r' hr
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    obtain ⟨hs, hv⟩ := read_ok hr
    have hpos := wireSize_pos v'
    have h1 := hs.pos
    have h2 := hs.stop
    have h3 := r'.pos_le_stop
    have e1 : (Reader.ofBytesAt b pos Frame.source).pos = min pos b.size := rfl
    have e2 : (Reader.ofBytesAt b pos Frame.source).stop = b.size := rfl
    rw [e1] at h1
    rw [e2] at h2
    refine ⟨by omega, by omega, by omega, cap, hv⟩

/-- **Bounds of a decoded prefix (M-6, B-1).** At most `n` values are returned; they take at
least one byte each and no more bytes than the payload holds; each is one the encoder
accepts; the payload is within the limit; and when `n` is at least the size of the
payload they fill it exactly. -/
theorem decodePrefix_ok {lim : Limits} {b : ByteArray} {n : Nat} {vs : List Value}
    (h : decodePrefix lim b n = .ok vs) :
    vs.length ≤ n ∧ vs.length ≤ wireSizeAll vs ∧ wireSizeAll vs ≤ b.size ∧
      b.size ≤ lim.audioReply ∧ (∀ v ∈ vs, v.Valid) ∧ (b.size ≤ n → wireSizeAll vs = b.size) := by
  obtain ⟨cap, h⟩ := within_ok.mp h
  split at h
  · cases h
  · rename_i vs' r' hr
    obtain rfl := Except.ok.inj h
    obtain ⟨xs, rfl, hl, hs, hv, hend⟩ := readSeq_ok hr
    have h1 := hs.pos
    have h2 := hs.stop
    have h3 := r'.pos_le_stop
    have e1 : (reader b).pos = 0 := rfl
    have e2 : (reader b).stop = b.size := rfl
    have e3 : (reader b).remaining = b.size := rfl
    rw [e1] at h1
    rw [e2] at h2
    rw [e3] at hend
    refine ⟨hl, length_le_wireSizeAll _, by omega, cap, hv, fun hn => ?_⟩
    have := hend hn
    unfold Reader.remaining at this
    omega

/-- **Adequacy and strictness of the whole-payload decoder (M-6, B-1).** The decoded values
fill the payload exactly, there are at most as many as the payload has bytes, and each is
one the encoder accepts. -/
theorem decodeAll_ok {lim : Limits} {b : ByteArray} {vs : List Value}
    (h : decodeAll lim b = .ok vs) :
    wireSizeAll vs = b.size ∧ vs.length ≤ b.size ∧ b.size ≤ lim.audioReply ∧
      ∀ v ∈ vs, v.Valid := by
  obtain ⟨hl, _, _, cap, hv, hfill⟩ := decodePrefix_ok h
  exact ⟨hfill (Nat.le_refl _), hl, cap, hv⟩

/-- An input above `Limits.audioReply` is refused with that limit named, whatever it holds. -/
theorem decode_oversized {lim : Limits} {b : ByteArray} (big : lim.audioReply < b.size)
    (pos count : Nat) :
    decodeAt lim b pos = .error (.limitExceeded .audioReply b.size lim.audioReply) ∧
      decodePrefix lim b count = .error (.limitExceeded .audioReply b.size lim.audioReply) := by
  have h : ¬ b.size ≤ lim.audioReply := by omega
  simp [decodeAt, decodePrefix, within, Limits.check, Limits.get, h]

/-- **Closed set of tags (M-6, B-1).** A value is decoded only where the byte at the start is
the tag of its kind, so every other byte is an error. -/
theorem decodeAt_tag {lim : Limits} {b : ByteArray} {pos next : Nat} {v : Value}
    (h : decodeAt lim b pos = .ok (v, next)) : b[pos]? = some v.kind.tag := by
  obtain ⟨-, hlt, hle, -, -⟩ := decodeAt_ok h
  obtain ⟨-, h⟩ := within_ok.mp h
  split at h
  · cases h
  · rename_i v' r' hr
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Except.ok.inj h)
    obtain ⟨t, s, h1, h2⟩ := chain_ok.mp hr
    split at h2
    · rename_i k hk
      have hp : (Reader.ofBytesAt b pos Frame.source).pos = pos := by
        show min pos b.size = pos
        omega
      have hfit : (Reader.ofBytesAt b pos Frame.source).pos + 1 ≤
          (Reader.ofBytesAt b pos Frame.source).stop := by
        rw [hp]
        show pos + 1 ≤ b.size
        omega
      unfold Reader.u8 at h1
      rw [Reader.take_pos _ _ _ hfit] at h1
      obtain ⟨ht, -⟩ := Prod.mk.inj (Except.ok.inj h1)
      rw [(readBody_ok h2).1, ← Kind.ofTag_eq_some.mp hk, ← ht]
      have hb : pos < b.size := by omega
      simp [Reader.byte, Reader.ofBytesAt, hb, Nat.min_eq_left (Nat.le_of_lt hb)]
    · cases h2

/-! ## The writer agrees with the reference encoding -/

private theorem u8_bytes (w : Writer) (x : UInt8) : (w.u8 x).bytes = w.bytes ++ one x :=
  ByteArray.append_toByteArray_singleton.symm

private theorem u32be_bytes (w : Writer) (x : UInt32) : (w.u32be x).bytes = w.bytes ++ word x := by
  simp only [Writer.u32be, u8_bytes, word, ByteArray.append_assoc]

private theorem append_bytes (w : Writer) (d : ByteArray) : (w.append d).bytes = w.bytes ++ d := by
  obtain ⟨hs, he, hd⟩ := Writer.append_spec w d
  have hs' : (w.append d).bytes.size = w.bytes.size + d.size := hs
  apply ByteArray.ext_getElem (by rw [ByteArray.size_append]; exact hs')
  intro i h1 h2
  by_cases hi : i < w.bytes.size
  · have e := he.2 i hi
    rw [ByteArray.getElem_append_left hi]
    simp only [getElem?_def, h1, hi, dite_true, Option.some.injEq] at e
    exact e
  · have hj : i - w.bytes.size < d.size := by omega
    have e := hd (i - w.bytes.size) hj
    have hidx : w.size + (i - w.bytes.size) = i := by
      show w.bytes.size + (i - w.bytes.size) = i
      omega
    rw [ByteArray.getElem_append_right (by omega)]
    simp only [hidx, getElem?_def, h1, hj, dite_true, Option.some.injEq] at e
    exact e

private theorem foldl_write_bytes {α : Type} (wr : α → Writer → Writer) (lay : α → ByteArray)
    (hw : ∀ a w, (wr a w).bytes = w.bytes ++ lay a) (xs : List α) (w : Writer) :
    (xs.foldl (fun w a => wr a w) w).bytes = xs.foldl (fun acc a => acc ++ lay a) w.bytes := by
  induction xs generalizing w with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih, hw]

private theorem foldl_append_prefix {α : Type} (f : α → ByteArray) (xs : List α)
    (pre a : ByteArray) :
    xs.foldl (fun acc x => acc ++ f x) (pre ++ a) =
      pre ++ xs.foldl (fun acc x => acc ++ f x) a := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ByteArray.append_assoc, ih]

/-- An entry is written as its reference encoding, after whatever was written before. -/
theorem _root_.LeanGtk.Pulse.Wire.Property.write_bytes (e : Property) (w : Writer) :
    (e.write w).bytes = w.bytes ++ e.layout := by
  simp only [Property.write, Property.layout, u8_bytes, u32be_bytes, append_bytes,
    ByteArray.append_assoc]

/-- **The writer is the reference encoding.** Writing a value appends exactly its
`layout`. -/
theorem write_bytes (v : Value) (w : Writer) : (v.write w).bytes = w.bytes ++ v.layout := by
  cases v with
  | volumes vs =>
    simp only [write, layout]
    rw [foldl_write_bytes (fun x w => w.u32be x) word (fun x w => u32be_bytes w x)]
    simp only [u8_bytes, ByteArray.append_assoc]
    rw [foldl_append_prefix]
  | props es =>
    simp only [write, layout, u8_bytes]
    rw [foldl_write_bytes (fun e w => e.write w) Property.layout Property.write_bytes]
    simp only [u8_bytes]
    rw [foldl_append_prefix, ByteArray.append_assoc]
  | _ =>
    simp only [write, layout, put64, word64, u8_bytes, u32be_bytes, append_bytes,
      ByteArray.append_assoc]

/-- Writing a sequence appends the reference encodings of its values in order. -/
theorem writeAll_bytes (vs : List Value) (w : Writer) :
    (writeAll vs w).bytes = w.bytes ++ layoutAll vs := by
  unfold writeAll layoutAll
  rw [foldl_write_bytes (fun v w => v.write w) layout write_bytes]
  have := foldl_append_prefix layout vs w.bytes .empty
  rw [ByteArray.append_empty] at this
  exact this

private theorem one_size (x : UInt8) : (one x).size = 1 := rfl

private theorem word_size (x : UInt32) : (word x).size = 4 := by
  simp only [word, ByteArray.size_append, one_size]

private theorem foldl_append_size {α : Type} (f : α → ByteArray) (g : α → Nat)
    (hfg : ∀ a, (f a).size = g a) (xs : List α) (a : ByteArray) :
    (xs.foldl (fun acc x => acc ++ f x) a).size = a.size + xs.foldl (fun n x => n + g x) 0 := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih, ByteArray.size_append, hfg, foldl_add g xs (g x)]
    omega

private theorem foldl_const (xs : List UInt32) :
    xs.foldl (fun n _ => n + 4) 0 = 4 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add, List.length_cons]
    rw [foldl_add (fun _ => 4) xs 4, ih]
    omega

/-- The reference encoding of an entry has the entry's wire size. -/
theorem _root_.LeanGtk.Pulse.Wire.Property.layout_size (e : Property) :
    e.layout.size = e.wireSize := by
  simp only [Property.layout, Property.wireSize, ByteArray.size_append, one_size, word_size]
  omega

/-- The reference encoding of a value has the value's wire size. -/
theorem layout_size (v : Value) : v.layout.size = v.wireSize := by
  cases v with
  | volumes vs =>
    simp only [layout, wireSize]
    rw [foldl_append_size word (fun _ => 4) word_size, foldl_const]
    simp only [ByteArray.size_append, one_size]
    omega
  | props es =>
    simp only [layout, wireSize, ByteArray.size_append, one_size]
    rw [foldl_append_size Property.layout Property.wireSize Property.layout_size]
    simp only [one_size, propsSize]
    omega
  | bool b => rfl
  | _ =>
    simp only [layout, wireSize, word64, ByteArray.size_append, one_size, word_size]
    try omega

/-- The reference encoding of a sequence has the sequence's wire size. -/
theorem layoutAll_size (vs : List Value) : (layoutAll vs).size = wireSizeAll vs := by
  unfold layoutAll wireSizeAll
  rw [foldl_append_size layout wireSize layout_size]
  simp

/-- A length within `maxLength` is announced exactly by its 32-bit field. -/
theorem length_exact {n : Nat} (h : n ≤ maxLength) : n.toUInt32.toNat = n := by
  unfold maxLength at h
  show (UInt32.ofNat n).toNat = n
  rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

/-- A count of at most 255 is announced exactly by its count byte. -/
theorem count_exact {n : Nat} (h : n ≤ 255) : n.toUInt8.toNat = n := by
  show (UInt8.ofNat n).toNat = n
  rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

private theorem extends_append (w : Writer) (data : ByteArray) : w.Extends (w.bytes ++ data) := by
  constructor
  · simp [Writer.size]
  · intro i hi
    have hi' : i < w.bytes.size := hi
    simp [getElem?_def, hi']; omega

private theorem extends_of_bytes {w w' : Writer} {data : ByteArray}
    (h : w'.bytes = w.bytes ++ data) : w.Extends w'.bytes := h ▸ extends_append w data

private theorem extends_foldl {α : Type} (wr : α → Writer → Writer)
    (hw : ∀ (a : α) (w : Writer), w.Extends (wr a w).bytes) (xs : List α) (w : Writer) :
    w.Extends (xs.foldl (fun w a => wr a w) w).bytes := by
  induction xs generalizing w with
  | nil => exact Writer.Extends.refl w
  | cons a xs ih => exact (hw a w).trans (ih (wr a w))

/-- Writing a value keeps what was written before. -/
theorem extends_write (v : Value) (w : Writer) : w.Extends (v.write w).bytes :=
  extends_of_bytes (write_bytes v w)

/-- Writing a sequence keeps what was written before. -/
theorem extends_writeAll (vs : List Value) (w : Writer) : w.Extends (writeAll vs w).bytes :=
  extends_of_bytes (writeAll_bytes vs w)

/-! ## Reading back what was written -/

/-- Splitting a 64-bit value into its two words and joining them gives it back. -/
theorem join64_split (x : UInt64) : join64 (x >>> 32).toUInt32 x.toUInt32 = x := by
  apply UInt64.toNat.inj
  have := x.toNat_lt
  simp [join64, UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  omega

/-- The property-list loop without its termination evidence: one step, then the rest. -/
theorem readProps_eq (r : Reader) (rev : List Property) :
    readProps r rev = chain r.u8 fun tag s =>
      if tag = Kind.null.tag then .ok (rev.reverse, s)
      else if tag = Kind.string.tag then
        chain (readEntry s) fun entry t => readProps t (entry :: rev)
      else .error (.malformed r.source r.pos "property list: expected a key or the end") := by
  rw [readProps]
  split
  · rename_i e he
    rw [he]
    rfl
  · rename_i tag s hu
    rw [hu]
    simp only [chain]
    split
    · rfl
    · split
      · split
        · rename_i e he
          rw [he]
        · rename_i entry t he
          rw [he]
      · rfl

/-- The state of a read-back: the cursor `r` descends from `r0`, stands where the writer `w`
ends, and the final writer `wf` is a prefix of the bytes that lies inside the window. -/
private structure Sync (wf : Writer) (r0 : Reader) (w : Writer) (r : Reader) : Prop where
  bytes : r.bytes = r0.bytes
  stop : r.stop = r0.stop
  source : r.source = r0.source
  pos : r.pos = w.size
  ext : wf.Extends r0.bytes
  fits : wf.size ≤ r0.stop

private theorem extends_app (w : Writer) (d : ByteArray) : w.Extends (w.append d).bytes :=
  (Writer.append_spec w d).2.1

private theorem extends_put64 (w : Writer) (x : UInt64) : w.Extends (put64 w x).bytes :=
  (Writer.extends_u32be _ _).trans (Writer.extends_u32be _ _)

private theorem Sync.u8 {wf w : Writer} {r0 r : Reader} (h : Sync wf r0 w r) (x : UInt8)
    (hp : (w.u8 x).Extends wf.bytes) : ∃ r', r.u8 = .ok (x, r') ∧ Sync wf r0 (w.u8 x) r' := by
  have hsz : (w.u8 x).size ≤ wf.size := hp.1
  have hfit := h.fits
  rw [Writer.size_u8] at hsz
  have hs : w.size + 1 ≤ r.stop := by rw [h.stop]; omega
  have hb : (w.u8 x).Extends r.bytes := by rw [h.bytes]; exact hp.trans h.ext
  refine ⟨_, Reader.u8_write h.pos hs hb, ⟨h.bytes, h.stop, h.source, ?_, h.ext, h.fits⟩⟩
  show r.pos + 1 = (w.u8 x).size
  rw [Writer.size_u8, h.pos]

private theorem Sync.u32be {wf w : Writer} {r0 r : Reader} (h : Sync wf r0 w r) (x : UInt32)
    (hp : (w.u32be x).Extends wf.bytes) :
    ∃ r', r.u32be = .ok (x, r') ∧ Sync wf r0 (w.u32be x) r' := by
  have hsz : (w.u32be x).size ≤ wf.size := hp.1
  have hfit := h.fits
  rw [Writer.size_u32be] at hsz
  have hs : w.size + 4 ≤ r.stop := by rw [h.stop]; omega
  have hb : (w.u32be x).Extends r.bytes := by rw [h.bytes]; exact hp.trans h.ext
  refine ⟨_, Reader.u32be_write h.pos hs hb, ⟨h.bytes, h.stop, h.source, ?_, h.ext, h.fits⟩⟩
  show r.pos + 4 = (w.u32be x).size
  rw [Writer.size_u32be, h.pos]

/-- The bytes a writer appended are in the window at the cursor. -/
private theorem Sync.data {wf w : Writer} {r0 r : Reader} (h : Sync wf r0 w r) (d : ByteArray)
    (hp : (w.append d).Extends wf.bytes) :
    r.pos + d.size ≤ r.stop ∧
      (∀ (i : Nat) (hi : i < d.size) (hb : r.pos + i < r.bytes.size), r.bytes[r.pos + i] = d[i]) ∧
      r.bytes.extract r.pos (r.pos + d.size) = d := by
  obtain ⟨hsize, -, hdata⟩ := Writer.append_spec w d
  have hsz : (w.append d).size ≤ wf.size := hp.1
  have hfit := h.fits
  rw [hsize] at hsz
  have hk : r.pos + d.size ≤ r.stop := by rw [h.pos, h.stop]; omega
  have hb : (w.append d).Extends r.bytes := by rw [h.bytes]; exact hp.trans h.ext
  have hle := r.stop_le_size
  have elem : ∀ (i : Nat) (hi : i < d.size) (hb : r.pos + i < r.bytes.size),
      r.bytes[r.pos + i] = d[i] := by
    intro i hi h3
    have e1 := hb.2 (r.pos + i) (by rw [h.pos, hsize]; omega)
    have e2 := hdata i hi
    rw [← h.pos] at e2
    rw [e2] at e1
    simp only [getElem?_def, h3, hi, dite_true, Option.some.injEq] at e1
    exact e1
  refine ⟨hk, elem, ?_⟩
  apply ByteArray.ext_getElem (by rw [ByteArray.size_extract]; omega)
  intro i h1 h2
  rw [ByteArray.getElem_extract]
  exact elem i h2 (by omega)

private theorem Sync.bytesN {wf w : Writer} {r0 r : Reader} (h : Sync wf r0 w r) (d : ByteArray)
    (hp : (w.append d).Extends wf.bytes) :
    ∃ r', r.bytesN d.size = .ok (d, r') ∧ Sync wf r0 (w.append d) r' := by
  obtain ⟨hk, -, hext⟩ := h.data d hp
  refine ⟨r.advance d.size hk, ?_, ⟨h.bytes, h.stop, h.source, ?_, h.ext, h.fits⟩⟩
  · unfold Reader.bytesN
    rw [Reader.take_pos r _ _ hk, hext]
  · show r.pos + d.size = (w.append d).size
    rw [(Writer.append_spec w d).1, h.pos]

private theorem Sync.text {wf w : Writer} {r0 r : Reader} (h : Sync wf r0 w r) {s : ByteArray}
    (hz : NoZero s) (hp : ((w.append s).u8 0).Extends wf.bytes) :
    ∃ r', readText r = .ok (s, r') ∧ Sync wf r0 ((w.append s).u8 0) r' := by
  have hp1 : (w.append s).Extends wf.bytes := (Writer.extends_u8 _ _).trans hp
  obtain ⟨hk, elem, hext⟩ := h.data s hp1
  have hsize := (Writer.append_spec w s).1
  have hsz : ((w.append s).u8 0).size ≤ wf.size := hp.1
  have hfit := h.fits
  rw [Writer.size_u8, hsize] at hsz
  have hn : r.pos + s.size < r.stop := by rw [h.pos, h.stop]; omega
  have hle := r.stop_le_size
  have hb : ((w.append s).u8 0).Extends r.bytes := by rw [h.bytes]; exact hp.trans h.ext
  have h0 : r.byte s.size hn = 0 :=
    Reader.byte_of_extends hb hn (by rw [Writer.size_u8, hsize, h.pos]; omega) (by
      rw [Writer.getElem?_u8, h.pos, ← hsize]
      simp)
  have hne : ∀ j, j < s.size → ∀ hj : r.pos + j < r.stop, r.byte j hj ≠ 0 := by
    intro j hj hlt
    show r.bytes[r.pos + j]'_ ≠ 0
    rw [elem j hj (by omega)]
    exact hz j hj
  have hk1 : r.pos + (s.size + 1) ≤ r.stop := by omega
  refine ⟨r.advance (s.size + 1) hk1, ?_, ⟨h.bytes, h.stop, h.source, ?_, h.ext, h.fits⟩⟩
  · unfold readText
    rw [zeroFrom_eq hn h0 hne 0 (Nat.zero_le _)]
    show r.take (s.size + 1) _ = _
    rw [Reader.take_pos r _ _ hk1, hext]
  · show r.pos + (s.size + 1) = ((w.append s).u8 0).size
    rw [Writer.size_u8, hsize, h.pos]
    omega

private theorem Sync.u64 {wf w : Writer} {r0 r : Reader} (h : Sync wf r0 w r) (x : UInt64)
    (hp : (put64 w x).Extends wf.bytes) :
    ∃ r', read64 r = .ok (x, r') ∧ Sync wf r0 (put64 w x) r' := by
  obtain ⟨r1, e1, h1⟩ := h.u32be (x >>> 32).toUInt32 ((Writer.extends_u32be _ _).trans hp)
  obtain ⟨r2, e2, h2⟩ := h1.u32be x.toUInt32 hp
  refine ⟨r2, ?_, h2⟩
  simp only [Value.read64, chain, e1, e2, join64_split]

private theorem Sync.words {wf w : Writer} {r0 r : Reader} (h : Sync wf r0 w r)
    (vs rev : List UInt32) (hp : (vs.foldl (fun w x => w.u32be x) w).Extends wf.bytes) :
    ∃ r', readWords vs.length r rev = .ok (rev.reverse ++ vs, r') ∧
      Sync wf r0 (vs.foldl (fun w x => w.u32be x) w) r' := by
  induction vs generalizing w r rev with
  | nil => exact ⟨r, by simp [readWords], h⟩
  | cons x xs ih =>
    have hpx : (w.u32be x).Extends wf.bytes :=
      (extends_foldl (fun x w => w.u32be x) (fun x w => Writer.extends_u32be w x) xs
        (w.u32be x)).trans hp
    obtain ⟨r1, e1, h1⟩ := h.u32be x hpx
    obtain ⟨r2, e2, h2⟩ := ih h1 (x :: rev) hp
    refine ⟨r2, ?_, h2⟩
    simp only [List.length_cons, readWords, e1, e2, List.reverse_cons, List.append_assoc,
      List.singleton_append]

private theorem Sync.entry {wf w : Writer} {r0 r : Reader} (h : Sync wf r0 w r) (e : Property)
    (hv : e.Valid) (hp : (e.write w).Extends wf.bytes) :
    ∃ r1 r', r.u8 = .ok (Kind.string.tag, r1) ∧ readEntry r1 = .ok (e, r') ∧
      Sync wf r0 (e.write w) r' := by
  have hp' : ((((((((w.u8 Kind.string.tag).append e.key).u8 0).u8 Kind.u32.tag).u32be
      e.value.size.toUInt32).u8 Kind.bytes.tag).u32be e.value.size.toUInt32).append
      e.value).Extends wf.bytes := hp
  have p6 := (extends_app _ _).trans hp'
  have p5 := (Writer.extends_u32be _ _).trans p6
  have p4 := (Writer.extends_u8 _ _).trans p5
  have p3 := (Writer.extends_u32be _ _).trans p4
  have p2 := (Writer.extends_u8 _ _).trans p3
  have p1 := ((extends_app _ _).trans (Writer.extends_u8 _ _)).trans p2
  obtain ⟨r1, e1, h1⟩ := h.u8 Kind.string.tag p1
  obtain ⟨r2, e2, h2⟩ := h1.text hv.1 p2
  obtain ⟨r3, e3, h3⟩ := h2.u8 Kind.u32.tag p3
  obtain ⟨r4, e4, h4⟩ := h3.u32be e.value.size.toUInt32 p4
  obtain ⟨r5, e5, h5⟩ := h4.u8 Kind.bytes.tag p5
  obtain ⟨r6, e6, h6⟩ := h5.u32be e.value.size.toUInt32 p6
  obtain ⟨r7, e7, h7⟩ := h6.bytesN e.value hp'
  refine ⟨r1, r7, e1, ?_, h7⟩
  simp only [readEntry, chain, e2, expect, e3, e4, e5, e6, ite_true, length_exact hv.2, e7]

private theorem Sync.props {wf w : Writer} {r0 r : Reader} (h : Sync wf r0 w r)
    (es : List Property) (hv : ∀ e ∈ es, e.Valid) (rev : List Property)
    (hp : ((es.foldl (fun w e => e.write w) w).u8 Kind.null.tag).Extends wf.bytes) :
    ∃ r', readProps r rev = .ok (rev.reverse ++ es, r') ∧
      Sync wf r0 ((es.foldl (fun w e => e.write w) w).u8 Kind.null.tag) r' := by
  induction es generalizing w r rev with
  | nil =>
    obtain ⟨r1, e1, h1⟩ := h.u8 Kind.null.tag hp
    refine ⟨r1, ?_, h1⟩
    rw [readProps_eq, e1]
    simp [chain]
  | cons e es ih =>
    have hpe : (e.write w).Extends wf.bytes :=
      ((extends_foldl (fun e w => e.write w)
        (fun e w => extends_of_bytes (Property.write_bytes e w)) es (e.write w)).trans
        (Writer.extends_u8 _ _)).trans hp
    obtain ⟨r1, r2, e1, e2, h2⟩ := h.entry e (hv e (List.mem_cons_self ..)) hpe
    obtain ⟨r3, e3, h3⟩ := ih h2 (fun x hx => hv x (List.mem_cons_of_mem _ hx)) (e :: rev) hp
    refine ⟨r3, ?_, h3⟩
    rw [readProps_eq, e1]
    have hne : ¬ Kind.string.tag = Kind.null.tag := by decide
    simp only [chain, hne, ite_false, ite_true, e2, e3, List.reverse_cons, List.append_assoc,
      List.singleton_append]

/-- **Reading back one value.** Where a writer wrote a valid value, the reader returns that
value and stands just after it, whatever bytes follow. -/
private theorem Sync.value {wf w : Writer} {r0 r : Reader} (h : Sync wf r0 w r) (v : Value)
    (hv : v.Valid) (hp : (v.write w).Extends wf.bytes) :
    ∃ r', read r = .ok (v, r') ∧ Sync wf r0 (v.write w) r' := by
  cases v with
  | u32 x =>
    have hp' : ((w.u8 Kind.u32.tag).u32be x).Extends wf.bytes := hp
    obtain ⟨r1, e1, h1⟩ := h.u8 Kind.u32.tag ((Writer.extends_u32be _ _).trans hp')
    obtain ⟨r2, e2, h2⟩ := h1.u32be x hp'
    exact ⟨r2, by simp only [read, chain, e1, Kind.ofTag_tag, readBody, e2], h2⟩
  | u64 x =>
    have hp' : (put64 (w.u8 Kind.u64.tag) x).Extends wf.bytes := hp
    obtain ⟨r1, e1, h1⟩ := h.u8 Kind.u64.tag ((extends_put64 _ _).trans hp')
    obtain ⟨r2, e2, h2⟩ := h1.u64 x hp'
    exact ⟨r2, by simp only [read, chain, e1, Kind.ofTag_tag, readBody, e2], h2⟩
  | s64 x =>
    have hp' : (put64 (w.u8 Kind.s64.tag) x.toUInt64).Extends wf.bytes := hp
    obtain ⟨r1, e1, h1⟩ := h.u8 Kind.s64.tag ((extends_put64 _ _).trans hp')
    obtain ⟨r2, e2, h2⟩ := h1.u64 x.toUInt64 hp'
    exact ⟨r2, by simp [read, chain, e1, Kind.ofTag_tag, readBody, e2], h2⟩
  | usec x =>
    have hp' : (put64 (w.u8 Kind.usec.tag) x).Extends wf.bytes := hp
    obtain ⟨r1, e1, h1⟩ := h.u8 Kind.usec.tag ((extends_put64 _ _).trans hp')
    obtain ⟨r2, e2, h2⟩ := h1.u64 x hp'
    exact ⟨r2, by simp only [read, chain, e1, Kind.ofTag_tag, readBody, e2], h2⟩
  | time a b =>
    have hp' : (((w.u8 Kind.time.tag).u32be a).u32be b).Extends wf.bytes := hp
    have p2 := (Writer.extends_u32be _ _).trans hp'
    obtain ⟨r1, e1, h1⟩ := h.u8 Kind.time.tag ((Writer.extends_u32be _ _).trans p2)
    obtain ⟨r2, e2, h2⟩ := h1.u32be a p2
    obtain ⟨r3, e3, h3⟩ := h2.u32be b hp'
    exact ⟨r3, by simp only [read, chain, e1, Kind.ofTag_tag, readBody, e2, e3], h3⟩
  | string s =>
    have hp' : (((w.u8 Kind.string.tag).append s).u8 0).Extends wf.bytes := hp
    obtain ⟨r1, e1, h1⟩ := h.u8 Kind.string.tag
      (((extends_app _ _).trans (Writer.extends_u8 _ _)).trans hp')
    obtain ⟨r2, e2, h2⟩ := h1.text hv hp'
    exact ⟨r2, by simp only [read, chain, e1, Kind.ofTag_tag, readBody, e2], h2⟩
  | null =>
    have hp' : (w.u8 Kind.null.tag).Extends wf.bytes := hp
    obtain ⟨r1, e1, h1⟩ := h.u8 Kind.null.tag hp'
    exact ⟨r1, by simp only [read, chain, e1, Kind.ofTag_tag, readBody], h1⟩
  | bool b =>
    cases b with
    | true =>
      have hp' : (w.u8 Kind.yes.tag).Extends wf.bytes := hp
      obtain ⟨r1, e1, h1⟩ := h.u8 Kind.yes.tag hp'
      exact ⟨r1, by simp only [read, chain, e1, Kind.ofTag_tag, readBody], h1⟩
    | false =>
      have hp' : (w.u8 Kind.no.tag).Extends wf.bytes := hp
      obtain ⟨r1, e1, h1⟩ := h.u8 Kind.no.tag hp'
      exact ⟨r1, by simp only [read, chain, e1, Kind.ofTag_tag, readBody], h1⟩
  | bytes d =>
    have hp' : (((w.u8 Kind.bytes.tag).u32be d.size.toUInt32).append d).Extends wf.bytes := hp
    have p2 := (extends_app _ _).trans hp'
    obtain ⟨r1, e1, h1⟩ := h.u8 Kind.bytes.tag ((Writer.extends_u32be _ _).trans p2)
    obtain ⟨r2, e2, h2⟩ := h1.u32be d.size.toUInt32 p2
    obtain ⟨r3, e3, h3⟩ := h2.bytesN d hp'
    have hn : d.size.toUInt32.toNat = d.size := length_exact hv
    exact ⟨r3, by simp only [read, chain, e1, Kind.ofTag_tag, readBody, readBlob, e2, hn, e3], h3⟩
  | sampleSpec s =>
    have hp' : ((((w.u8 Kind.sampleSpec.tag).u8 s.format).u8 s.channels).u32be
      s.rate).Extends wf.bytes := hp
    have p3 := (Writer.extends_u32be _ _).trans hp'
    have p2 := (Writer.extends_u8 _ _).trans p3
    obtain ⟨r1, e1, h1⟩ := h.u8 Kind.sampleSpec.tag ((Writer.extends_u8 _ _).trans p2)
    obtain ⟨r2, e2, h2⟩ := h1.u8 s.format p2
    obtain ⟨r3, e3, h3⟩ := h2.u8 s.channels p3
    obtain ⟨r4, e4, h4⟩ := h3.u32be s.rate hp'
    exact ⟨r4, by simp only [read, chain, e1, Kind.ofTag_tag, readBody, readSpec, e2, e3, e4],
      h4⟩
  | channelMap p =>
    have hp' : (((w.u8 Kind.channelMap.tag).u8 p.size.toUInt8).append p).Extends wf.bytes := hp
    have p2 := (extends_app _ _).trans hp'
    obtain ⟨r1, e1, h1⟩ := h.u8 Kind.channelMap.tag ((Writer.extends_u8 _ _).trans p2)
    obtain ⟨r2, e2, h2⟩ := h1.u8 p.size.toUInt8 p2
    obtain ⟨r3, e3, h3⟩ := h2.bytesN p hp'
    have hn : p.size.toUInt8.toNat = p.size := count_exact hv
    exact ⟨r3, by simp only [read, chain, e1, Kind.ofTag_tag, readBody, readMap, e2, hn, e3], h3⟩
  | volumes vs =>
    have hp' : (vs.foldl (fun w x => w.u32be x)
      ((w.u8 Kind.volumes.tag).u8 vs.length.toUInt8)).Extends wf.bytes := hp
    have hfold := extends_foldl (fun x w => w.u32be x) (fun x w => Writer.extends_u32be w x) vs
      ((w.u8 Kind.volumes.tag).u8 vs.length.toUInt8)
    obtain ⟨r1, e1, h1⟩ := h.u8 Kind.volumes.tag
      (((Writer.extends_u8 _ _).trans hfold).trans hp')
    obtain ⟨r2, e2, h2⟩ := h1.u8 vs.length.toUInt8 (hfold.trans hp')
    obtain ⟨r3, e3, h3⟩ := h2.words vs [] hp'
    have hn : vs.length.toUInt8.toNat = vs.length := count_exact hv
    have hroom : ¬ r2.remaining < 4 * vs.length := by
      obtain ⟨_, -, -, hs⟩ := readWords_ok e3
      have := hs.remaining
      omega
    exact ⟨r3, by
      simp only [read, chain, e1, Kind.ofTag_tag, readBody, readVolumes, e2, hn, hroom,
        ite_false, e3, List.reverse_nil, List.nil_append], h3⟩
  | props es =>
    have hp' : ((es.foldl (fun w e => e.write w) (w.u8 Kind.props.tag)).u8
      Kind.null.tag).Extends wf.bytes := hp
    have hfold := extends_foldl (fun e w => e.write w)
      (fun e w => extends_of_bytes (Property.write_bytes e w)) es (w.u8 Kind.props.tag)
    obtain ⟨r1, e1, h1⟩ := h.u8 Kind.props.tag
      ((hfold.trans (Writer.extends_u8 _ _)).trans hp')
    obtain ⟨r2, e2, h2⟩ := h1.props es hv [] hp'
    exact ⟨r2, by
      simp only [read, chain, e1, Kind.ofTag_tag, readBody, e2, List.reverse_nil,
        List.nil_append], h2⟩

/-- A sequence read that starts at the end of the window returns what it accumulated. -/
private theorem readSeq_atEnd {r : Reader} (hend : r.atEnd = true) (m : Nat) (rev : List Value) :
    readSeq m r rev = .ok (rev.reverse, r) := by
  cases m with
  | zero => rfl
  | succ m => simp only [readSeq, hend, ite_true]

private theorem Sync.seq {wf w : Writer} {r0 r : Reader} (h : Sync wf r0 w r) (vs : List Value)
    (hv : ∀ v ∈ vs, v.Valid) (rev : List Value) (m : Nat)
    (hp : (writeAll vs w).Extends wf.bytes) :
    ∃ r', readSeq (vs.length + m) r rev = readSeq m r' (vs.reverse ++ rev) ∧
      Sync wf r0 (writeAll vs w) r' := by
  induction vs generalizing w r rev with
  | nil => exact ⟨r, by simp, h⟩
  | cons v vs ih =>
    have hp' : (writeAll vs (v.write w)).Extends wf.bytes := hp
    have hpv : (v.write w).Extends wf.bytes := (extends_writeAll vs (v.write w)).trans hp'
    obtain ⟨r1, e1, h1⟩ := h.value v (hv v (List.mem_cons_self ..)) hpv
    obtain ⟨r2, e2, h2⟩ := ih h1 (fun x hx => hv x (List.mem_cons_of_mem _ hx)) (v :: rev) hp'
    refine ⟨r2, ?_, h2⟩
    have hb := read_bounds e1
    have hne : r.atEnd = false := by
      simp only [Reader.atEnd, decide_eq_false_iff_not]
      omega
    rw [show (v :: vs).length + m = (vs.length + m) + 1 by simp only [List.length_cons]; omega]
    simp only [readSeq, hne, e1, e2, List.reverse_cons, List.append_assoc, List.singleton_append]
    rfl

private theorem sync_start {wf w : Writer} {r0 : Reader} {suf : ByteArray}
    (hb : r0.bytes = wf.bytes ++ suf) (hpos : r0.pos = w.size) (hstop : r0.stop = r0.bytes.size) :
    Sync wf r0 w r0 :=
  ⟨rfl, rfl, rfl, hpos, hb ▸ extends_append wf suf, by
    rw [hstop, hb, ByteArray.size_append]
    exact Nat.le_add_right _ _⟩

/-! ## Encoding succeeds exactly on valid values; decoding gives them back -/

/-- **Encoding one value (M-6, B-2).** The encoder succeeds exactly on valid values within the
limit, and its output is the reference encoding. -/
theorem encode_eq_ok {lim : Limits} {v : Value} {b : ByteArray} :
    encode lim v = .ok b ↔ v.Valid ∧ v.wireSize ≤ lim.audioReply ∧ b = v.layout := by
  have e : (v.write (.empty v.wireSize)).bytes = v.layout := by
    rw [write_bytes]
    exact ByteArray.empty_append
  unfold encode
  by_cases hv : v.Valid
  · simp only [hv, ite_true, true_and, e, within_ok, Except.ok.injEq]
    exact and_congr_right fun _ => eq_comm
  · simp only [hv, ite_false, false_and]
    constructor
    · intro h
      cases h
    · exact False.elim

/-- Every valid value within the limit encodes, to its reference encoding. -/
theorem encode_valid {lim : Limits} {v : Value} (hv : v.Valid)
    (fit : v.wireSize ≤ lim.audioReply) : encode lim v = .ok v.layout :=
  encode_eq_ok.mpr ⟨hv, fit, rfl⟩

/-- **Encoding a sequence (M-6, B-2).** The sequence encoder succeeds exactly on valid
sequences within the limit, and its output is the reference encodings of the values one after
the other. -/
theorem encodeAll_eq_ok {lim : Limits} {vs : List Value} {b : ByteArray} :
    encodeAll lim vs = .ok b ↔
      ValidAll vs ∧ wireSizeAll vs ≤ lim.audioReply ∧ b = layoutAll vs := by
  have e : (writeAll vs (.empty (wireSizeAll vs))).bytes = layoutAll vs := by
    rw [writeAll_bytes]
    exact ByteArray.empty_append
  unfold encodeAll ValidAll
  split
  · rename_i hnv
    constructor
    · intro h
      cases h
    · rintro ⟨⟨hv, _⟩, _⟩
      exact absurd hv hnv
  · rename_i hv
    split
    · rename_i hnp
      constructor
      · intro h
        cases h
      · rintro ⟨⟨_, hp⟩, _⟩
        exact absurd hp hnp
    · rename_i hp
      rw [e, within_ok]
      constructor
      · rintro ⟨fit, h⟩
        exact ⟨⟨Decidable.of_not_not hv, Decidable.of_not_not hp⟩, fit, (Except.ok.inj h).symm⟩
      · rintro ⟨_, fit, rfl⟩
        exact ⟨fit, rfl⟩

/-- Every valid sequence within the limit encodes, to its reference encoding. -/
theorem encodeAll_valid {lim : Limits} {vs : List Value} (hv : ValidAll vs)
    (fit : wireSizeAll vs ≤ lim.audioReply) : encodeAll lim vs = .ok (layoutAll vs) :=
  encodeAll_eq_ok.mpr ⟨hv, fit, rfl⟩

/-- A value alone is a sequence of one value, with the same encoding. -/
theorem encodeAll_singleton {lim : Limits} {v : Value} {b : ByteArray}
    (ok : encode lim v = .ok b) : encodeAll lim [v] = .ok b := by
  obtain ⟨hv, fit, rfl⟩ := encode_eq_ok.mp ok
  refine encodeAll_eq_ok.mpr ⟨⟨fun x hx => ?_, ?_⟩, by simpa [wireSizeAll] using fit, ?_⟩
  · rw [List.mem_singleton.mp hx]
    exact hv
  · simp [Placed, placedAfter]
  · exact ByteArray.empty_append.symm

/-- **Round trip of one value (M-6, B-2).** Decoding where a value was encoded gives the
value and the offset just after its encoding, after any prefix and before any suffix, as long
as the whole input is within the limit. -/
theorem decodeAt_encode {lim : Limits} {v : Value} {b : ByteArray} (ok : encode lim v = .ok b)
    (pre suf : ByteArray) (fit : (pre ++ b ++ suf).size ≤ lim.audioReply) :
    decodeAt lim (pre ++ b ++ suf) pre.size = .ok (v, pre.size + b.size) := by
  obtain ⟨hv, -, rfl⟩ := encode_eq_ok.mp ok
  have hb : (v.write ⟨pre⟩).bytes = pre ++ v.layout := write_bytes v ⟨pre⟩
  have hs : Sync (v.write ⟨pre⟩) (Reader.ofBytesAt (pre ++ v.layout ++ suf) pre.size Frame.source)
      ⟨pre⟩ (Reader.ofBytesAt (pre ++ v.layout ++ suf) pre.size Frame.source) :=
    sync_start (by rw [hb]; rfl) (by
      show min pre.size (pre ++ v.layout ++ suf).size = pre.size
      simp only [ByteArray.size_append]
      omega) rfl
  obtain ⟨r', e, h'⟩ := hs.value v hv (Writer.Extends.refl _)
  have hpos : r'.pos = pre.size + v.layout.size := by
    rw [h'.pos]
    show (v.write ⟨pre⟩).bytes.size = _
    rw [hb, ByteArray.size_append]
  refine within_ok.mpr ⟨fit, ?_⟩
  rw [e]
  simp only [hpos]

/-- Decoding the first `n` values of an encoded sequence gives the whole sequence as soon as
`n` reaches its length, when nothing follows the encoding. -/
theorem decodePrefix_encodeAll_all {lim : Limits} {vs : List Value} {b : ByteArray}
    (ok : encodeAll lim vs = .ok b) {n : Nat} (hn : vs.length ≤ n) :
    decodePrefix lim b n = .ok vs := by
  obtain ⟨⟨hv, _⟩, fit, rfl⟩ := encodeAll_eq_ok.mp ok
  have hb : (writeAll vs ⟨.empty⟩).bytes = layoutAll vs := by
    rw [writeAll_bytes]
    exact ByteArray.empty_append
  have hs : Sync (writeAll vs ⟨.empty⟩) (reader (layoutAll vs)) ⟨.empty⟩ (reader (layoutAll vs)) :=
    sync_start (suf := .empty) (by rw [hb, ByteArray.append_empty]; rfl) rfl rfl
  obtain ⟨r', e, h'⟩ := hs.seq vs hv [] (n - vs.length) (Writer.Extends.refl _)
  have hend : r'.atEnd = true := by
    simp only [Reader.atEnd, decide_eq_true_eq]
    rw [h'.stop, h'.pos]
    show (layoutAll vs).size ≤ (writeAll vs ⟨.empty⟩).bytes.size
    rw [hb]
    exact Nat.le_refl _
  rw [Nat.add_sub_of_le hn, readSeq_atEnd hend] at e
  refine within_ok.mpr ⟨by rw [layoutAll_size]; exact fit, ?_⟩
  rw [e]
  simp

/-- **Round trip of a sequence (M-6, B-2).** Strict decoding of an encoded sequence gives the
sequence back. -/
theorem decodeAll_encodeAll {lim : Limits} {vs : List Value} {b : ByteArray}
    (ok : encodeAll lim vs = .ok b) : decodeAll lim b = .ok vs := by
  refine decodePrefix_encodeAll_all ok ?_
  obtain ⟨-, -, rfl⟩ := encodeAll_eq_ok.mp ok
  rw [layoutAll_size]
  exact length_le_wireSizeAll vs

/-- **Round trip of a prefix (M-6, B-2).** The first `n` values of an encoded sequence are
recovered whatever bytes follow the encoding, as long as the payload is within the limit. -/
theorem decodePrefix_encodeAll {lim : Limits} {vs : List Value} {b : ByteArray}
    (ok : encodeAll lim vs = .ok b) (suf : ByteArray) (fit : (b ++ suf).size ≤ lim.audioReply)
    {n : Nat} (hn : n ≤ vs.length) :
    decodePrefix lim (b ++ suf) n = .ok (vs.take n) := by
  obtain ⟨⟨hv, _⟩, -, rfl⟩ := encodeAll_eq_ok.mp ok
  have hb : (writeAll vs ⟨.empty⟩).bytes = layoutAll vs := by
    rw [writeAll_bytes]
    exact ByteArray.empty_append
  have hsplit : writeAll vs ⟨.empty⟩ = writeAll (vs.drop n) (writeAll (vs.take n) ⟨.empty⟩) := by
    unfold writeAll
    rw [← List.foldl_append, List.take_append_drop]
  have hs : Sync (writeAll vs ⟨.empty⟩) (reader (layoutAll vs ++ suf)) ⟨.empty⟩
      (reader (layoutAll vs ++ suf)) := sync_start (by rw [hb]; rfl) rfl rfl
  obtain ⟨r', e, -⟩ := hs.seq (vs.take n) (fun v hv' => hv v (List.mem_of_mem_take hv')) [] 0 (by
    rw [hsplit]
    exact extends_writeAll _ _)
  have hl : (vs.take n).length = n := by
    rw [List.length_take]
    omega
  rw [hl, Nat.add_zero] at e
  refine within_ok.mpr ⟨fit, ?_⟩
  rw [e]
  simp [readSeq]

/-- Strict decoding of one encoded value gives exactly that value. -/
theorem decodeAll_encode {lim : Limits} {v : Value} {b : ByteArray} (ok : encode lim v = .ok b) :
    decodeAll lim b = .ok [v] := decodeAll_encodeAll (encodeAll_singleton ok)

/-! ## The placement rule -/

private theorem placedAfter_iff (flag : Bool) (vs : List Value) :
    placedAfter flag vs = true ↔
      (flag = true → ∀ v rest, vs = v :: rest → v.isString = false) ∧
      ∀ a es v b, vs = a ++ .props es :: v :: b → v.isString = false := by
  induction vs generalizing flag with
  | nil => simp [placedAfter]
  | cons x xs ih =>
    unfold placedAfter
    by_cases hc : (flag && x.isString) = true
    · simp only [hc, ite_true]
      constructor
      · intro h
        cases h
      · rintro ⟨h1, _⟩
        simp only [Bool.and_eq_true] at hc
        have := h1 hc.1 x xs rfl
        rw [this] at hc
        cases hc.2
    · simp only [hc, Bool.false_eq_true, ite_false]
      rw [ih]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨fun hf v rest e => ?_, fun a es v b e => ?_⟩
        · obtain ⟨rfl, rfl⟩ := List.cons.inj e
          simpa [hf] using hc
        · cases a with
          | nil =>
            obtain ⟨rfl, rfl⟩ := List.cons.inj e
            exact h1 rfl v b rfl
          | cons y a' =>
            obtain ⟨rfl, rfl⟩ := List.cons.inj e
            exact h2 a' es v b rfl
      · rintro ⟨_, h2⟩
        refine ⟨fun hx v rest e => ?_, fun a es v b e => ?_⟩
        · cases x <;> simp [isProps] at hx
          subst e
          exact h2 [] _ v rest rfl
        · exact h2 (x :: a) es v b (by rw [e]; rfl)

/-- A value is not string-like exactly when it is neither a null string nor a string. -/
theorem isString_eq_false_iff (v : Value) :
    v.isString = false ↔ v ≠ .null ∧ ∀ s, v ≠ .string s := by
  cases v <;> simp [isString]

/-- **The placement rule, spelled out.** A sequence is `Placed` exactly when no property
list in it is directly followed by a string or a null string. -/
theorem placed_iff (vs : List Value) :
    Placed vs ↔ ∀ a es v b, vs = a ++ .props es :: v :: b → v.isString = false := by
  unfold Placed
  rw [placedAfter_iff]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨fun hf => absurd hf (by decide), h⟩

/-- The wire size of a property list with one more entry in front. -/
theorem wireSize_props_cons (e : Property) (es : List Property) :
    (Value.props (e :: es)).wireSize =
      e.key.size + e.value.size + 12 + (Value.props es).wireSize := by
  simp only [wireSize, propsSize_cons, Property.wireSize]
  omega

end Value

/-! ## Typed access to a decoded sequence -/

/-- A reader of typed fields from a decoded sequence: it takes the values not yet read and
gives a field together with the values after it. Field readers compose in `do` notation;
`x.run' vs` runs one on a sequence and drops the values that are left, as the rule for
replies and messages asks. -/
abbrev Fields (α : Type) := StateT (List Value) Result α

namespace Fields

/-- The error for a field that is missing or of the wrong kind: a protocol error (protocol
document, section 6.2). -/
def mismatch (expected : String) (found : Option Value) : Error :=
  match found with
  | none => .protocol Frame.source s!"missing field: expected {expected}"
  | some v => .protocol Frame.source s!"wrong field: expected {expected}, found {v.kind.name}"

/-- The next value as read by `pick`. A missing value, or one `pick` refuses, is an error
naming what was expected. -/
def next {α : Type} (expected : String) (pick : Value → Option α) : Fields α := fun vs =>
  match vs with
  | [] => .error (mismatch expected none)
  | v :: rest =>
    match pick v with
    | some a => .ok (a, rest)
    | none => .error (mismatch expected (some v))

/-- The next value must be a `u32`. -/
def u32 : Fields UInt32 := next "u32" fun
  | .u32 x => some x
  | _ => none

/-- The next value must be an unsigned 64-bit value. -/
def u64 : Fields UInt64 := next "u64" fun
  | .u64 x => some x
  | _ => none

/-- The next value must be a signed 64-bit value. -/
def s64 : Fields Int64 := next "s64" fun
  | .s64 x => some x
  | _ => none

/-- The next value must be a number of microseconds. -/
def usec : Fields UInt64 := next "microseconds" fun
  | .usec x => some x
  | _ => none

/-- The next value must be a time value; its two words come in wire order. -/
def time : Fields (UInt32 × UInt32) := next "time value" fun
  | .time a b => some (a, b)
  | _ => none

/-- The next value must be a string. -/
def string : Fields ByteArray := next "string" fun
  | .string s => some s
  | _ => none

/-- The next value must be a string or a null string; a null string gives `none`. -/
def string? : Fields (Option ByteArray) := next "string or null string" fun
  | .string s => some (some s)
  | .null => some none
  | _ => none

/-- The next value must be a boolean. -/
def bool : Fields Bool := next "boolean" fun
  | .bool b => some b
  | _ => none

/-- The next value must be arbitrary bytes. -/
def bytes : Fields ByteArray := next "bytes" fun
  | .bytes d => some d
  | _ => none

/-- The next value must be a sample spec. -/
def sampleSpec : Fields SampleSpec := next "sample spec" fun
  | .sampleSpec s => some s
  | _ => none

/-- The next value must be a channel map. -/
def channelMap : Fields ByteArray := next "channel map" fun
  | .channelMap p => some p
  | _ => none

/-- The next value must be channel volumes. -/
def volumes : Fields (List UInt32) := next "channel volumes" fun
  | .volumes vs => some vs
  | _ => none

/-- The next value must be a property list. -/
def props : Fields (List Property) := next "property list" fun
  | .props es => some es
  | _ => none

/-- Succeeds only when no value is left. For our own strict model decoders; replies and
messages from the server ignore trailing values instead. -/
def done : Fields Unit := fun vs =>
  match vs with
  | [] => .ok ((), [])
  | v :: _ => .error (.protocol Frame.source s!"unexpected field: {v.kind.name}")

/-- A `u32` at the head of the sequence is read. -/
@[simp] theorem u32_cons (x : UInt32) (vs : List Value) : u32 (.u32 x :: vs) = .ok (x, vs) := rfl

/-- An unsigned 64-bit value at the head of the sequence is read. -/
@[simp] theorem u64_cons (x : UInt64) (vs : List Value) : u64 (.u64 x :: vs) = .ok (x, vs) := rfl

/-- A signed 64-bit value at the head of the sequence is read. -/
@[simp] theorem s64_cons (x : Int64) (vs : List Value) : s64 (.s64 x :: vs) = .ok (x, vs) := rfl

/-- Microseconds at the head of the sequence are read. -/
@[simp] theorem usec_cons (x : UInt64) (vs : List Value) :
    usec (.usec x :: vs) = .ok (x, vs) := rfl

/-- A time value at the head of the sequence is read. -/
@[simp] theorem time_cons (a b : UInt32) (vs : List Value) :
    time (.time a b :: vs) = .ok ((a, b), vs) := rfl

/-- A string at the head of the sequence is read. -/
@[simp] theorem string_cons (s : ByteArray) (vs : List Value) :
    string (.string s :: vs) = .ok (s, vs) := rfl

/-- A string at the head of the sequence is read as a present name. -/
@[simp] theorem string?_cons (s : ByteArray) (vs : List Value) :
    string? (.string s :: vs) = .ok (some s, vs) := rfl

/-- A null string at the head of the sequence is read as an absent name. -/
@[simp] theorem string?_null (vs : List Value) : string? (.null :: vs) = .ok (none, vs) := rfl

/-- A boolean at the head of the sequence is read. -/
@[simp] theorem bool_cons (b : Bool) (vs : List Value) : bool (.bool b :: vs) = .ok (b, vs) := rfl

/-- Arbitrary bytes at the head of the sequence are read. -/
@[simp] theorem bytes_cons (d : ByteArray) (vs : List Value) :
    bytes (.bytes d :: vs) = .ok (d, vs) := rfl

/-- A sample spec at the head of the sequence is read. -/
@[simp] theorem sampleSpec_cons (s : SampleSpec) (vs : List Value) :
    sampleSpec (.sampleSpec s :: vs) = .ok (s, vs) := rfl

/-- A channel map at the head of the sequence is read. -/
@[simp] theorem channelMap_cons (p : ByteArray) (vs : List Value) :
    channelMap (.channelMap p :: vs) = .ok (p, vs) := rfl

/-- Channel volumes at the head of the sequence are read. -/
@[simp] theorem volumes_cons (xs : List UInt32) (vs : List Value) :
    volumes (.volumes xs :: vs) = .ok (xs, vs) := rfl

/-- A property list at the head of the sequence is read. -/
@[simp] theorem props_cons (es : List Property) (vs : List Value) :
    props (.props es :: vs) = .ok (es, vs) := rfl

/-- The end of the sequence is accepted as the end. -/
@[simp] theorem done_nil : done [] = .ok ((), []) := rfl

/-- A reader made with `next` succeeds exactly when the sequence starts with a value `pick`
takes, and leaves exactly the values after it. -/
theorem next_eq_ok {α : Type} {expected : String} {pick : Value → Option α}
    {vs rest : List Value} {a : α} :
    next expected pick vs = .ok (a, rest) ↔ ∃ v, vs = v :: rest ∧ pick v = some a := by
  cases vs with
  | nil => simp [next]
  | cons v vs =>
    unfold next
    dsimp only
    split
    · rename_i a' h
      constructor
      · intro ok
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj ok)
        exact ⟨v, rfl, h⟩
      · rintro ⟨v', e, h'⟩
        obtain ⟨rfl, rfl⟩ := List.cons.inj e
        rw [h] at h'
        cases h'
        rfl
    · rename_i h
      constructor
      · intro ok
        cases ok
      · rintro ⟨v', e, h'⟩
        obtain ⟨rfl, rfl⟩ := List.cons.inj e
        rw [h] at h'
        cases h'

/-- A reader made with `next` that fails does so with a protocol error. -/
theorem next_error {α : Type} {expected : String} {pick : Value → Option α} {vs : List Value}
    {e : Error} (h : next expected pick vs = .error e) : ∃ m, e = .protocol Frame.source m := by
  unfold next at h
  split at h
  · cases h
    exact ⟨_, rfl⟩
  · split at h
    · cases h
    · cases h
      exact ⟨_, rfl⟩

/-- Runs a field reader on the first `count` values of a control payload and drops what
follows them: how a reply or message with `count` known fields is read. A payload with fewer
values gives the reader a shorter sequence, so a missing field is a protocol error. -/
def parse {α : Type} (lim : Limits) (payload : ByteArray) (count : Nat) (x : Fields α) :
    Result α :=
  match Value.decodePrefix lim payload count with
  | .error e => .error e
  | .ok vs =>
    match x vs with
    | .error e => .error e
    | .ok (a, _) => .ok a

/-- **Typed round trip (M-6, B-2).** A field reader applied to an encoded sequence, whatever
bytes follow it, answers as it does on the first `n` values themselves. -/
theorem parse_encodeAll {α : Type} {lim : Limits} {vs : List Value} {b : ByteArray}
    (ok : Value.encodeAll lim vs = .ok b) (suf : ByteArray)
    (fit : (b ++ suf).size ≤ lim.audioReply) {n : Nat} (hn : n ≤ vs.length) (x : Fields α) :
    parse lim (b ++ suf) n x = (x (vs.take n)).map Prod.fst := by
  unfold parse
  rw [Value.decodePrefix_encodeAll ok suf fit hn]
  dsimp only
  cases x (vs.take n) <;> rfl

/-- A field reader never returns more values than it was given: reading consumes. -/
theorem next_length {α : Type} {expected : String} {pick : Value → Option α} {vs rest : List Value}
    {a : α} (h : next expected pick vs = .ok (a, rest)) : rest.length + 1 = vs.length := by
  unfold next at h
  split at h
  · cases h
  · split at h
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
      rfl
    · cases h

end Fields
end LeanGtk.Pulse.Wire
