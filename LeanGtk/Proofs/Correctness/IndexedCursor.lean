import LeanGtk.Spec.Correctness.IndexedCursor

/-! # Indexed byte cursor proof (Plan.md §4.12 P-1, §8.4, R-NES-8) -/

namespace LeanGtk.Proofs

/-- Checked machine-word reads refine the existing packed decoder for all inputs. -/
theorem indexed_cursor_decode : Spec.indexed_cursor_decode :=
  PixelBuffer.Fast.decodeCursor_eq

end LeanGtk.Proofs
