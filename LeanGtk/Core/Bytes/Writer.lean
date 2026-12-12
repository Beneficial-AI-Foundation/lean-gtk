import LeanGtk.Core.Fold

/-!
# Byte builder: `Writer`

The encoder side of the byte layer (Plan.md §3.4; used by the PNG encoder and the X11,
D-Bus and Wayland requests). A `Writer` wraps a `ByteArray` that only grows by `push`, so a
uniquely held writer is updated in place (Gotchas "In-place updates", "Boxing"): start from
`Writer.empty capacity` with a pre-sized buffer.

Every write appends exactly its width and leaves earlier bytes unchanged (`Writer.Extends`,
proved in `Core/Bytes/Lemmas.lean`), and each multi-byte write is read back exactly by the
matching `Reader` read (`read (write x) = x`, same file). Multi-byte values are split with
shifts and truncation (`(x >>> 8).toUInt8`); signed values are written as their two's
complement bits.
-/

namespace LeanGtk
namespace Bytes

/-- An append-only byte buffer. -/
structure Writer where
  /-- The bytes written so far. -/
  bytes : ByteArray

namespace Writer

/-- An empty writer whose buffer has room for `capacity` bytes before reallocating. -/
def empty (capacity : Nat := 256) : Writer := ⟨ByteArray.emptyWithCapacity capacity⟩

/-- Number of bytes written. -/
def size (w : Writer) : Nat := w.bytes.size

/-- Appends one byte. -/
@[inline] def u8 (w : Writer) (x : UInt8) : Writer := ⟨w.bytes.push x⟩

/-- Appends an unsigned 16-bit value, big-endian. -/
def u16be (w : Writer) (x : UInt16) : Writer := (w.u8 (x >>> 8).toUInt8).u8 x.toUInt8

/-- Appends an unsigned 16-bit value, little-endian. -/
def u16le (w : Writer) (x : UInt16) : Writer := (w.u8 x.toUInt8).u8 (x >>> 8).toUInt8

/-- Appends an unsigned 32-bit value, big-endian. -/
def u32be (w : Writer) (x : UInt32) : Writer :=
  (((w.u8 (x >>> 24).toUInt8).u8 (x >>> 16).toUInt8).u8 (x >>> 8).toUInt8).u8 x.toUInt8

/-- Appends an unsigned 32-bit value, little-endian. -/
def u32le (w : Writer) (x : UInt32) : Writer :=
  (((w.u8 x.toUInt8).u8 (x >>> 8).toUInt8).u8 (x >>> 16).toUInt8).u8 (x >>> 24).toUInt8

/-- Appends a signed byte (two's complement). -/
def i8 (w : Writer) (x : Int8) : Writer := w.u8 x.toUInt8

/-- Appends a signed 16-bit value, big-endian (two's complement). -/
def i16be (w : Writer) (x : Int16) : Writer := w.u16be x.toUInt16

/-- Appends a signed 16-bit value, little-endian (two's complement). -/
def i16le (w : Writer) (x : Int16) : Writer := w.u16le x.toUInt16

/-- Appends a signed 32-bit value, big-endian (two's complement). -/
def i32be (w : Writer) (x : Int32) : Writer := w.u32be x.toUInt32

/-- Appends a signed 32-bit value, little-endian (two's complement). -/
def i32le (w : Writer) (x : Int32) : Writer := w.u32le x.toUInt32

/-- Appends `n` zero bytes (padding); a tail-recursive fold. -/
def zeros (w : Writer) (n : Nat) : Writer := Fold.range 0 n w fun w _ => w.u8 0

/-- Number of padding bytes from offset `p` to the next multiple of `k` (`0` when `k = 0`);
the same formula as `Reader.padTo`. -/
def padTo (p k : Nat) : Nat := if k = 0 then 0 else (k - p % k) % k

/-- Appends zero bytes up to the next offset that is a multiple of `k` (no-op for `k = 0`). -/
def align (w : Writer) (k : Nat) : Writer := w.zeros (padTo w.size k)

/-- Appends the bytes of `b`; a tail-recursive fold of `push`. -/
def append (w : Writer) (b : ByteArray) : Writer := Fold.bytes b w fun w x => w.u8 x

end Writer

end Bytes
end LeanGtk
