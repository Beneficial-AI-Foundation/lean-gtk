import LeanGtk.Spec.Correctness.PropertyStartup

/-! # Deferred Unicode property tables (Plan.md §4.4 T-2, T-4, T-8, §8.4 P-1, P-3) -/

namespace LeanGtk.Proofs
open Unicode

/-- Each index selects the thunk built from that same scalar. -/
theorem property_startup_slots : Spec.property_startup_slots :=
  fun f => ⟨AsciiCache.size f,AsciiCache.slot f⟩

/-- ASCII hits and direct fallback both implement the reference lookup. -/
theorem property_startup_read : Spec.property_startup_read := @AsciiCache.read_eq

end LeanGtk.Proofs
