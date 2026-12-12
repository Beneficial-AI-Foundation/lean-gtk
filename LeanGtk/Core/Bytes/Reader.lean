import LeanGtk.Core.Error

/-!
# Bounded byte cursor: `Reader`

The decoder side of the trust boundary (Plan.md §3.4, §3.7; S-1, S-3, S-6 of §4.1): every
untrusted byte stream (fonts, PNG, X11 replies, D-Bus and Wayland messages) is read through a
`Reader`, a position `pos` inside a window `[pos, stop)` of a `ByteArray` with
`pos ≤ stop ≤ bytes.size` carried as proofs.

* Every read is total: it returns `.ok (value, reader')` or a `LeanGtk.Error.malformed`
  naming the reader's `source` and the absolute byte offset where input ran out.
* A successful read of `k` bytes advances `pos` by exactly `k` and changes nothing else
  (`Reader.Step`, proved in `Core/Bytes/Lemmas.lean`).
* Reads never look at bytes outside `[pos, stop)` (`Reader.Agree`, same file). Every byte
  access carries its bound proof (`r.bytes[i]'h`); there is no `!` accessor.

All reads are built from one primitive, `Reader.take`, so the lemmas are proved once.
A read has the type `Reader → Result (α × Reader)`, which is `Decoder α`
(`StateT Reader Result α`), so decoders compose in `do` notation.

Multi-byte integers are decoded arithmetically on `Nat` (`b₀ * 256 + b₁`), which keeps the
round-trip proofs to `omega`; signed integers reinterpret the unsigned bits (two's complement).
Alignment (`Reader.align`) is relative to offset `0` of the underlying `ByteArray`: create the
reader over the whole message whose start the protocol aligns to.
-/

namespace LeanGtk
namespace Bytes

/-- A bounded cursor over `bytes`: the readable window is `[pos, stop)`. `source` (for example
`"font"`, `"png"`, `"x11"`) names the input in error messages. -/
structure Reader where
  /-- The underlying bytes (never modified by reading). -/
  bytes : ByteArray
  /-- Absolute offset of the next byte to read. -/
  pos : Nat
  /-- Absolute offset one past the last readable byte. -/
  stop : Nat
  /-- Names the input in errors. -/
  source : String
  /-- The position is inside the window. -/
  pos_le_stop : pos ≤ stop
  /-- The window is inside the bytes. -/
  stop_le_size : stop ≤ bytes.size

/-- A decoder: a read that consumes from a `Reader`. Every `Reader` read has this type. -/
abbrev Decoder (α : Type) := StateT Reader Result α

namespace Reader

/-- A reader over all of `b`, starting at offset `0`. -/
def ofBytes (b : ByteArray) (source : String := "bytes") : Reader :=
  { bytes := b, pos := 0, stop := b.size, source, pos_le_stop := Nat.zero_le _,
    stop_le_size := Nat.le_refl _ }

/-- A reader over `b` from offset `min p b.size` to the end. -/
def ofBytesAt (b : ByteArray) (p : Nat) (source : String := "bytes") : Reader :=
  { bytes := b, pos := min p b.size, stop := b.size, source,
    pos_le_stop := Nat.min_le_right _ _, stop_le_size := Nat.le_refl _ }

/-- Number of bytes left in the window. -/
def remaining (r : Reader) : Nat := r.stop - r.pos

/-- Whether the window is exhausted. -/
def atEnd (r : Reader) : Bool := r.stop ≤ r.pos

/-- The byte at offset `i` from the current position (bound proved by the caller). -/
@[inline] def byte (r : Reader) (i : Nat) (h : r.pos + i < r.stop) : UInt8 :=
  r.bytes[r.pos + i]'(Nat.lt_of_lt_of_le h r.stop_le_size)

/-- The reader moved forward by `k` bytes (bound proved by the caller). -/
@[inline] def advance (r : Reader) (k : Nat) (h : r.pos + k ≤ r.stop) : Reader :=
  { r with pos := r.pos + k, pos_le_stop := h }

/-- The error for a read of `k` bytes when fewer remain: malformed input at the current
absolute offset. -/
def eof (r : Reader) (k : Nat) : Error :=
  .malformed r.source r.pos s!"need {k} byte(s), {r.remaining} left"

/-- The one primitive: if `k` bytes remain, returns `f r h` (which may read the bytes at
offsets `0 … k-1`) and the reader advanced by `k`; otherwise `eof`. -/
@[inline] def take {α : Type} (r : Reader) (k : Nat)
    (f : (s : Reader) → s.pos + k ≤ s.stop → α) : Result (α × Reader) :=
  if h : r.pos + k ≤ r.stop then .ok (f r h, r.advance k h) else .error (r.eof k)

/-! ## Decoding functions (bound proofs supplied by `take`) -/

/-- Big-endian 16-bit value of the two bytes at the position. -/
@[inline] def be16 (s : Reader) (h : s.pos + 2 ≤ s.stop) : UInt16 :=
  UInt16.ofNat ((s.byte 0 (by omega)).toNat * 256 + (s.byte 1 (by omega)).toNat)

/-- Little-endian 16-bit value of the two bytes at the position. -/
@[inline] def le16 (s : Reader) (h : s.pos + 2 ≤ s.stop) : UInt16 :=
  UInt16.ofNat ((s.byte 1 (by omega)).toNat * 256 + (s.byte 0 (by omega)).toNat)

/-- Big-endian 32-bit value of the four bytes at the position. -/
@[inline] def be32 (s : Reader) (h : s.pos + 4 ≤ s.stop) : UInt32 :=
  UInt32.ofNat
    ((((s.byte 0 (by omega)).toNat * 256 + (s.byte 1 (by omega)).toNat) * 256
      + (s.byte 2 (by omega)).toNat) * 256 + (s.byte 3 (by omega)).toNat)

/-- Little-endian 32-bit value of the four bytes at the position. -/
@[inline] def le32 (s : Reader) (h : s.pos + 4 ≤ s.stop) : UInt32 :=
  UInt32.ofNat
    ((((s.byte 3 (by omega)).toNat * 256 + (s.byte 2 (by omega)).toNat) * 256
      + (s.byte 1 (by omega)).toNat) * 256 + (s.byte 0 (by omega)).toNat)

/-- The window `[pos, pos + n)` as a reader of its own (same bytes, same absolute offsets). -/
@[inline] def sub (s : Reader) (n : Nat) (h : s.pos + n ≤ s.stop) : Reader :=
  { s with stop := s.pos + n, pos_le_stop := Nat.le_add_right _ _,
           stop_le_size := Nat.le_trans h s.stop_le_size }

/-! ## Reads -/

/-- One byte. -/
def u8 (r : Reader) : Result (UInt8 × Reader) := r.take 1 fun s h => s.byte 0 (by omega)

/-- Unsigned 16-bit, big-endian. -/
def u16be (r : Reader) : Result (UInt16 × Reader) := r.take 2 be16

/-- Unsigned 16-bit, little-endian. -/
def u16le (r : Reader) : Result (UInt16 × Reader) := r.take 2 le16

/-- Unsigned 32-bit, big-endian. -/
def u32be (r : Reader) : Result (UInt32 × Reader) := r.take 4 be32

/-- Unsigned 32-bit, little-endian. -/
def u32le (r : Reader) : Result (UInt32 × Reader) := r.take 4 le32

/-- One signed byte (two's complement). -/
def i8 (r : Reader) : Result (Int8 × Reader) :=
  r.take 1 fun s h => (s.byte 0 (by omega)).toInt8

/-- Signed 16-bit, big-endian (two's complement). -/
def i16be (r : Reader) : Result (Int16 × Reader) := r.take 2 fun s h => (be16 s h).toInt16

/-- Signed 16-bit, little-endian (two's complement). -/
def i16le (r : Reader) : Result (Int16 × Reader) := r.take 2 fun s h => (le16 s h).toInt16

/-- Signed 32-bit, big-endian (two's complement). -/
def i32be (r : Reader) : Result (Int32 × Reader) := r.take 4 fun s h => (be32 s h).toInt32

/-- Signed 32-bit, little-endian (two's complement). -/
def i32le (r : Reader) : Result (Int32 × Reader) := r.take 4 fun s h => (le32 s h).toInt32

/-- Skips `n` bytes (padding). -/
def skip (r : Reader) (n : Nat) : Result (Unit × Reader) := r.take n fun _ _ => ()

/-- Number of padding bytes from absolute offset `p` to the next multiple of `k`
(`0` when `k = 0` or `p` is aligned). -/
def padTo (p k : Nat) : Nat := if k = 0 then 0 else (k - p % k) % k

/-- Skips to the next absolute offset that is a multiple of `k` (no-op for `k = 0`). -/
def align (r : Reader) (k : Nat) : Result (Unit × Reader) := r.skip (padTo r.pos k)

/-- The next `n` bytes, copied out. -/
def bytesN (r : Reader) (n : Nat) : Result (ByteArray × Reader) :=
  r.take n fun s _ => s.bytes.extract s.pos (s.pos + n)

/-- Splits off the next `n` bytes as a bounded sub-reader (window `[pos, pos + n)`, same
absolute offsets) and returns it with the reader advanced past them. -/
def slice (r : Reader) (n : Nat) : Result (Reader × Reader) := r.take n fun s h => s.sub n h

/-- Succeeds only when the window is exhausted (no trailing bytes). -/
def expectEnd (r : Reader) : Result (Unit × Reader) :=
  if r.atEnd then .ok ((), r)
  else .error (.malformed r.source r.pos s!"{r.remaining} trailing byte(s)")

end Reader

end Bytes
end LeanGtk
