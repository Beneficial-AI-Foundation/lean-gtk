import LeanGtk.Spec.Correctness.TripleCursor

/-! # Bounded triple-row cursor (Plan.md §4.3 R-8, §8.4 P-1, R-NES-8) -/

namespace LeanGtk.Proofs

/-- Exact row equality follows from alignment, safe reads and the opaque
channel identity, with the original row for oversized offsets. -/
theorem triple_cursor : Spec.triple_cursor := Image.Fast.TripleCursor.row_eq

end LeanGtk.Proofs
