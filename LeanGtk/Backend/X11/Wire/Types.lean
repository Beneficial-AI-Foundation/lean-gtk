import LeanGtk.Core.Bytes.Lemmas

/-! # X11 wire primitives (Plan.md §3.4, §4.10 B-1)

The client selects least-significant byte first. STRING8 is a byte sequence,
without UTF-8 validation or a terminator. A STR carries its own octet count.
-/

namespace LeanGtk.X11.Wire

open Bytes

/-- Check the current window before interpreting any length or copying bytes.
Use a sub-reader for an individual message on a larger transport buffer. -/
def bounded {α : Type} (lim : Limits) (read : Decoder α) : Decoder α :=
  fun r => if r.remaining ≤ lim.displayReply then read r
    else .error (.limitExceeded .displayReply r.remaining lim.displayReply)

/-- Recover the outer byte budget and the successful inner read. -/
theorem bounded_ok {α : Type} {lim : Limits} {read : Decoder α} {r s : Reader} {a : α}
    (h : bounded lim read r = .ok (a,s)) :
    r.remaining ≤ lim.displayReply ∧ read r = .ok (a,s) := by
  unfold bounded at h
  split at h
  · exact ⟨by assumption,h⟩
  · contradiction

/-- Concatenate the exact cursor advances of two consecutive reads. -/
theorem chain {r s t : Reader} {m n : Nat} (a : r.Step m s) (b : s.Step n t) :
    r.Step (m + n) t :=
  ⟨b.bytes.trans a.bytes, by rw [b.pos, a.pos, Nat.add_assoc],
   b.stop.trans a.stop, b.source.trans a.source⟩

/-- Unsigned CARD8. -/
def card8 (lim : Limits) : Decoder UInt8 := bounded lim Reader.u8

/-- Unsigned little-endian CARD16. -/
def card16 (lim : Limits) : Decoder UInt16 := bounded lim Reader.u16le

/-- Unsigned little-endian CARD32. -/
def card32 (lim : Limits) : Decoder UInt32 := bounded lim Reader.u32le

/-- Number of trailing bytes to align a field of length n to a four-byte unit. -/
def pad4 (n : Nat) : Nat := Reader.padTo n 4

/-- Read exactly n opaque bytes plus their padding. This is a field of an enclosing
message, possibly empty. The caller has already consumed the length header. -/
def paddedField (lim : Limits) (n : Nat) : Decoder ByteArray :=
  bounded lim fun r => r.take (n + pad4 n) fun s _ => s.bytes.extract s.pos (s.pos + n)

/-- A STR with its own one-byte count, with no padding between consecutive STRs. -/
def str (lim : Limits) : Decoder ByteArray :=
  bounded lim fun r =>
    match r.u8 with
    | .error e => .error e
    | .ok (n,s) => s.bytesN n.toNat

/-- Write a CARD8. -/
def put8 (w : Writer) (x : UInt8) : Writer := w.u8 x

/-- Write a little-endian CARD16. -/
def put16 (w : Writer) (x : UInt16) : Writer := w.u16le x

/-- Write a little-endian CARD32. -/
def put32 (w : Writer) (x : UInt32) : Writer := w.u32le x

/-- Pad the field itself, even if its starting offset is unaligned. -/
def putPadded (w : Writer) (bytes : ByteArray) : Writer :=
  (w.append bytes).zeros (pad4 bytes.size)

/-- Reject a STR that would wrap the eight-bit count. -/
def putStr (w : Writer) (bytes : ByteArray) : Result Writer :=
  if bytes.size ≤ 255 then .ok ((w.u8 bytes.size.toUInt8).append bytes)
  else .error (.invalidArgument "X11 STR exceeds CARD8 length")

end LeanGtk.X11.Wire
