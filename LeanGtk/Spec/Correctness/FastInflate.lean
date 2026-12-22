import LeanGtk.Graphics.Fast.Inflate

/-! # Exact Huffman decoding (Plan.md §4.12 P-1, §8.4) -/

namespace LeanGtk.Spec

/-- PRIMARY SPEC
P-1. Replacing the production table decoder by the word-sized probe
preserves every symbol, cursor and rejection for all inputs and codes. -/
def fast_inflate_decode : Prop :=
  Inflate.decodeSym = FastInflate.decodeSym

/-- SECONDARY SPEC
P-1. Every probe, including a missing or zero-length table entry, agrees
with reading the code one input bit at a time. -/
def fast_inflate_bits : Prop :=
  ∀ input h pos, FastInflate.decodeSym input h pos =
    Inflate.decodeGo input h 15 1 0 0 0 pos

/-- SECONDARY SPEC
P-1. The narrowed index is in the primary table range and is exactly the
nine-bit window for every byte pair and arbitrary absolute bit position. -/
def fast_inflate_index : Prop :=
  ∀ (lo hi : UInt8) (pos : Nat), FastInflate.index9 lo hi pos < 512 ∧
    FastInflate.index9 lo hi pos = ((lo.toNat ||| hi.toNat * 256) >>> (pos % 8)) % 512

end LeanGtk.Spec
