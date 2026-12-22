import LeanGtk.Graphics.Inflate

/-!
# Word-sized Huffman probe for inflate (Plan.md §4.12 P-1, §8.4)

Nine consecutive bits occupy exactly two bytes at every alignment. Check
that pair once and use direct byte reads. Only the three low bits of the
bit position enter the shift, even when the position exceeds a machine
word. Table entries and cursor updates remain unrestricted naturals.
-/

namespace LeanGtk.FastInflate

open Inflate

/-- Little-endian nine-bit table index from a byte pair and an absolute cursor. -/
@[inline] def index9 (lo hi : UInt8) (pos : Nat) : Nat :=
  (((lo.toUInt16 ||| hi.toUInt16 * 256) >>> (pos.toUInt16 % 8)) % 512).toNat

/-- Narrowing the cursor leaves its alignment unchanged. The high byte
fits even after multiplication by 256. -/
theorem index9_eq (lo hi : UInt8) (pos : Nat) :
    index9 lo hi pos = ((lo.toNat ||| hi.toNat * 256) >>> (pos % 8)) % 512 := by
  have high : hi.toNat * 256 < 65536 := by have := hi.toNat_lt; omega
  have shift : (pos.toUInt16 % 8).toNat % 16 = pos % 8 := by
    rw [UInt16.toNat_mod, UInt16.toNat_ofNat']
    change (pos % 65536 % 8) % 16 = pos % 8
    omega
  rw [index9, UInt16.toNat_mod, UInt16.toNat_shiftRight, shift,
    UInt16.toNat_or, UInt16.toNat_mul, UInt8.toNat_toUInt16, UInt8.toNat_toUInt16]
  change ((lo.toNat ||| hi.toNat * 256 % 65536) >>> (pos % 8)) % 512 = _
  rw [Nat.mod_eq_of_lt high]

/-- Probe the existing primary table with two proved in-bounds loads.
Missing entries, long codes and short tails use the bit decoder directly. -/
@[inline] def decodeSym (input : ByteArray) (h : Huffman) (pos : Nat) :
    Except Error (Nat × Nat) :=
  let i := pos / 8
  if pair : i + 1 < input.size then
    let v := index9 (input[i]'(by omega)) input[i + 1] pos
    if valid : v < h.table.size then
      let e := h.table[v]
      let len := e % 16
      if len == 0 then decodeGo input h 15 1 0 0 0 pos
      else .ok (e / 16, pos + len)
    else decodeGo input h 15 1 0 0 0 pos
  else decodeGo input h 15 1 0 0 0 pos

/-- Unconditional equality at the symbol decoder boundary for a local
compiler substitution, including malformed and truncated streams. -/
theorem decodeSym_eq_fast : Inflate.decodeSym = decodeSym := by
  funext input h pos
  unfold Inflate.decodeSym decodeSym
  dsimp only
  split
  · rename_i enough
    have pair : pos / 8 + 1 < input.size := by omega
    have first : pos / 8 < input.size := by omega
    rw [dite_eq_left pair]
    simp only [peek9, getElem?_pos input (pos / 8) first, getElem?_pos input (pos / 8 + 1) pair,
      Option.getD_some, index9_eq]
    let v := ((input[pos / 8].toNat ||| input[pos / 8 + 1].toNat * 256) >>> (pos % 8)) % 512
    by_cases valid : v < h.table.size
    · rw [getElem?_pos h.table v valid, dite_eq_left valid]
    · rw [getElem?_neg h.table v valid, dite_eq_right valid]
  · rw [dite_eq_right (by omega)]

end LeanGtk.FastInflate
