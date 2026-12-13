import LeanGtk.Spec.Stability.Utf8

/-! # UTF-8 trust-boundary proofs (Plan.md §4.4, T-1) -/

namespace LeanGtk.Proofs

/-- The fold accepts all four encoded scalar widths, and validation agrees. -/
theorem utf8_preservation : Spec.utf8_preservation :=
  ⟨Utf8.decode_encode, Utf8.validate_iff⟩

/-- Each incomplete sequence remains pending until a rejection or end of input. -/
theorem utf8_replacement : Spec.utf8_replacement :=
  fun s _ _ h => Utf8.decode_malformed s h

/-- Counting a pending replacement in the fold bounds the final byte size. -/
theorem utf8_bounds : Spec.utf8_bounds :=
  ⟨Utf8.decode_size, fun _ _ _ h => Utf8.paragraph_size h⟩

end LeanGtk.Proofs
