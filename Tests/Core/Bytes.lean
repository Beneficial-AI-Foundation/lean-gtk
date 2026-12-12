import Tests.Kit.Suite
import Tests.Kit.Gen
import Tests.Kit.Prop
import LeanGtk.Core.Bytes.Reader
import LeanGtk.Core.Bytes.Writer

/-!
# Tests for the byte cursor

Task 1.7 (Plan.md §3.4, §3.7): known-answer reads in both byte orders, signed reads,
end-of-input errors with their offsets, slices, padding, `bytesN`, `expectEnd`, decoders in
`do` notation, and property tests (seeded, via `Tests.Kit.check`):

* a random sequence of fields of every width, endianness and signedness written with
  `Writer` reads back field by field with `Reader` and ends exactly at the end;
* every strict prefix of such an encoding fails with a `malformed` error whose offset lies
  inside the prefix (never a crash, never a value);
* `Writer.align` and `Reader.align` agree and land on multiples of `k`.
-/

namespace Tests.Core.Bytes

open Tests.Kit
open LeanGtk LeanGtk.Bytes

/-- Equality of results (`Except` has no `BEq` instance). -/
def same {α : Type} [BEq α] : Result α → Result α → Bool
  | .ok a, .ok b => a == b
  | .error e, .error e' => e == e'
  | _, _ => false

/-- Results compare with `same`. -/
instance {α : Type} [BEq α] : BEq (Result α) := ⟨same⟩

/-- Number of field kinds (`u8`, `u16be`, `u16le`, `u32be`, `u32le`, `i8`, `i16be`, `i16le`,
`i32be`, `i32le`). -/
def kinds : Nat := 10

/-- Bit width of field kind `t`. -/
def width (t : Nat) : Nat :=
  match t % kinds with
  | 0 | 5 => 8
  | 1 | 2 | 6 | 7 => 16
  | _ => 32

/-- The value a field `(t, v)` stands for: `v` reduced to its width (raw bits). -/
def norm (f : Nat × Nat) : Nat := f.2 % 2 ^ width f.1

/-- Writes field `(t, v)`. Signed kinds write the two's complement reading of the bits. -/
def writeField (w : Writer) (f : Nat × Nat) : Writer :=
  let v := f.2
  match f.1 % kinds with
  | 0 => w.u8 (UInt8.ofNat v)
  | 1 => w.u16be (UInt16.ofNat v)
  | 2 => w.u16le (UInt16.ofNat v)
  | 3 => w.u32be (UInt32.ofNat v)
  | 4 => w.u32le (UInt32.ofNat v)
  | 5 => w.i8 (UInt8.ofNat v).toInt8
  | 6 => w.i16be (UInt16.ofNat v).toInt16
  | 7 => w.i16le (UInt16.ofNat v).toInt16
  | 8 => w.i32be (UInt32.ofNat v).toInt32
  | _ => w.i32le (UInt32.ofNat v).toInt32

/-- Reads a field of kind `t`, returning its raw bits as a `Nat`. -/
def readField (r : Reader) (t : Nat) : Result (Nat × Reader) :=
  let up {α : Type} (g : α → Nat) (x : Result (α × Reader)) : Result (Nat × Reader) :=
    x.map fun p => (g p.1, p.2)
  match t % kinds with
  | 0 => up (·.toNat) r.u8
  | 1 => up (·.toNat) r.u16be
  | 2 => up (·.toNat) r.u16le
  | 3 => up (·.toNat) r.u32be
  | 4 => up (·.toNat) r.u32le
  | 5 => up (·.toUInt8.toNat) r.i8
  | 6 => up (·.toUInt16.toNat) r.i16be
  | 7 => up (·.toUInt16.toNat) r.i16le
  | 8 => up (·.toUInt32.toNat) r.i32be
  | _ => up (·.toUInt32.toNat) r.i32le

/-- Encodes a list of fields. -/
def encode (fs : List (Nat × Nat)) : ByteArray :=
  (fs.foldl writeField (Writer.empty 64)).bytes

/-- Decodes fields of the given kinds in order, then requires the end of input. -/
def decode (b : ByteArray) (kindsList : List Nat) : Result (List Nat) := do
  let mut r := Reader.ofBytes b "test"
  let mut out := #[]
  for t in kindsList do
    let (v, r') ← readField r t
    out := out.push v
    r := r'
  let _ ← r.expectEnd
  return out.toList

/-- Generator: up to 40 fields with arbitrary kinds and 32-bit values. -/
def genFields : Gen (List (Nat × Nat)) :=
  Gen.listOf 40 (Gen.pair (Gen.nat (kinds - 1)) (Gen.nat (2 ^ 32 - 1)))

/-- Total encoded length of fields. -/
def encLen (fs : List (Nat × Nat)) : Nat := fs.foldl (fun n f => n + width f.1 / 8) 0

/-- Property: write then read gives back every field and ends exactly at the end. -/
def roundTrip (fs : List (Nat × Nat)) : Bool :=
  let b := encode fs
  b.size == encLen fs && same (decode b (fs.map (·.1))) (.ok (fs.map norm))

/-- Property: every strict prefix of an encoding fails with a `malformed` error at an offset
inside the prefix. -/
def truncated (fs : List (Nat × Nat)) : Bool :=
  let b := encode fs
  (List.range b.size).all fun n =>
    match decode (b.extract 0 n) (fs.map (·.1)) with
    | .error (.malformed "test" off _) => off ≤ n
    | _ => false

/-- Property: writer and reader alignment agree, on multiples of `k`. -/
def alignAgree (p : Nat × Nat) : Bool :=
  let pre := p.1 % 50
  let k := p.2 % 9 + 1
  let w := (Writer.empty).zeros pre |>.align k |>.u8 0xAB
  match (Reader.ofBytes w.bytes).skip pre with
  | .ok ((), r) =>
    match r.align k with
    | .ok ((), r') => r'.pos % k == 0 && r'.pos + 1 == w.size && same (r'.u8.map (·.1)) (.ok 0xAB)
    | .error _ => false
  | .error _ => false

/-- A two-field header decoded in `do` notation (reads compose as `Decoder`). -/
def header : Decoder (UInt16 × UInt32) := do
  let a ← Reader.u16be
  let b ← Reader.u32le
  return (a, b)

/-- Known-answer and error-path checks. -/
def unitChecks : IO Nat := do
  let mut fails := 0
  let b := ByteArray.mk #[0x12, 0x34, 0x56, 0x78]
  let r := Reader.ofBytes b "t"
  fails := fails + (← expect "u8" (r.u8.map (·.1) == .ok 0x12))
  fails := fails + (← expect "u16be" (r.u16be.map (·.1) == .ok 0x1234))
  fails := fails + (← expect "u16le" (r.u16le.map (·.1) == .ok 0x3412))
  fails := fails + (← expect "u32be" (r.u32be.map (·.1) == .ok 0x12345678))
  fails := fails + (← expect "u32le" (r.u32le.map (·.1) == .ok 0x78563412))
  fails := fails + (← expect "u32be advances by 4"
    (r.u32be.map (fun p => (p.2.pos, p.2.remaining, p.2.atEnd)) == .ok (4, 0, true)))
  let neg := Reader.ofBytes (ByteArray.mk #[0xff, 0xfe, 0xff, 0xff, 0xff, 0xff]) "t"
  fails := fails + (← expect "i8 -1" (neg.i8.map (·.1.toInt) == .ok (-1)))
  fails := fails + (← expect "i16be -2" (neg.i16be.map (·.1.toInt) == .ok (-2)))
  fails := fails + (← expect "i16le -257" (neg.i16le.map (·.1.toInt) == .ok (-257)))
  fails := fails + (← expect "i32le" (neg.i32le.map (·.1.toInt) == .ok (-257)))
  fails := fails + (← expect "i32be" (neg.i32be.map (·.1.toInt) == .ok (-65537)))
  -- End of input: error at the absolute offset, with the counts.
  let short := Reader.ofBytesAt b 1 "t"
  fails := fails + (← expect "u32be past end is malformed at offset 1"
    (short.u32be.map (·.1) == .error (.malformed "t" 1 "need 4 byte(s), 3 left")))
  fails := fails + (← expect "empty reader u8 fails"
    ((Reader.ofBytes ByteArray.empty "t").u8.map (·.1) ==
      .error (.malformed "t" 0 "need 1 byte(s), 0 left")))
  fails := fails + (← expect "ofBytesAt clamps" ((Reader.ofBytesAt b 99).pos == 4))
  -- Slices: the sub-reader cannot read past its window.
  match r.slice 2 with
  | .ok (sub, rest) =>
    fails := fails + (← expect "slice window" (sub.pos == 0 && sub.stop == 2 && rest.pos == 2))
    fails := fails + (← expect "slice reads inside" (sub.u16be.map (·.1) == .ok 0x1234))
    fails := fails + (← expect "slice blocks reads outside"
      (sub.u32be.map (·.1) == .error (.malformed "t" 0 "need 4 byte(s), 2 left")))
    fails := fails + (← expect "rest continues" (rest.u16be.map (·.1) == .ok 0x5678))
  | .error _ => fails := fails + (← expect "slice 2 succeeds" false)
  fails := fails + (← expect "slice too long fails" ((r.slice 5).toBool == false))
  -- bytesN, skip, expectEnd.
  fails := fails + (← expect "bytesN copies the window"
    ((r.bytesN 3).map (·.1.toList) == .ok [0x12, 0x34, 0x56]))
  fails := fails + (← expect "skip then u8" (((r.skip 3).bind (fun p => p.2.u8)).map (·.1) == .ok 0x78))
  fails := fails + (← expect "expectEnd rejects trailing bytes"
    (r.expectEnd.map (·.1) == .error (.malformed "t" 0 "4 trailing byte(s)")))
  -- Alignment relative to offset 0.
  fails := fails + (← expect "align 4 from 1 lands on 4"
    (((r.skip 1).bind (fun p => p.2.align 4)).map (·.2.pos) == .ok 4))
  fails := fails + (← expect "align 0 is a no-op" ((r.align 0).map (·.2.pos) == .ok 0))
  -- Decoder in do notation.
  let hb := (((Writer.empty).u16be 0xBEEF).u32le 0xDEADBEEF).bytes
  fails := fails + (← expect "Decoder do-notation"
    ((header.run (Reader.ofBytes hb)).map (·.1) == .ok (0xBEEF, 0xDEADBEEF)))
  -- Writer byte layout.
  fails := fails + (← expect "writer u32be layout"
    (((Writer.empty).u32be 0x01020304).bytes.toList == [1, 2, 3, 4]))
  fails := fails + (← expect "writer u32le layout"
    (((Writer.empty).u32le 0x01020304).bytes.toList == [4, 3, 2, 1]))
  fails := fails + (← expect "writer append"
    (((Writer.empty).append (ByteArray.mk #[7, 8, 9])).bytes.toList == [7, 8, 9]))
  fails := fails + (← expect "writer align" (((Writer.empty).u8 1 |>.align 4).size == 4))
  return fails

/-- The suite. -/
def suite : Suite where
  name := "core/bytes"
  run := do
    let mut fails ← unitChecks
    fails := fails + (← check "bytes: write then read gives the fields back" genFields roundTrip)
    fails := fails + (← check "bytes: truncated input fails inside the prefix" genFields truncated
      (trials := 40))
    fails := fails + (← check "bytes: writer and reader alignment agree"
      (Gen.pair (Gen.nat 1000) (Gen.nat 1000)) alignAgree)
    return fails

end Tests.Core.Bytes
