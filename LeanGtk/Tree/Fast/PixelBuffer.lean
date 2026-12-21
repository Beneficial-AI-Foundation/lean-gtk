import LeanGtk.Tree.PixelStore

/-! # Packed conversion (P-1)

The proven conversion now lives beside its reference in PixelStore so that
its local compiler substitution applies before the private store is built.
This import preserves the standalone module used by the tests and proofs. -/
