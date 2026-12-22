import LeanGtk.Spec.Correctness.FastInflate

/-! # Exact Huffman decoding (Plan.md §4.12 P-1, §8.4) -/

namespace LeanGtk.Proofs

/-- The two-byte guard is equivalent to having nine remaining bits. -/
theorem fast_inflate_decode : Spec.fast_inflate_decode :=
  FastInflate.decodeSym_eq_fast

/-- Transfer the table decoder's bit-by-bit semantics. -/
theorem fast_inflate_bits : Spec.fast_inflate_bits := by
  intro input h pos
  rw [← FastInflate.decodeSym_eq_fast, Inflate.decodeSym_eq]

/-- Reduction modulo 512 bounds the exact index. -/
theorem fast_inflate_index : Spec.fast_inflate_index := by
  intro lo hi pos
  rw [FastInflate.index9_eq]
  exact ⟨Nat.mod_lt _ (by decide), rfl⟩

end LeanGtk.Proofs
