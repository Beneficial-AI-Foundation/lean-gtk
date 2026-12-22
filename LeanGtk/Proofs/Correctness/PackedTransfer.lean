import LeanGtk.Spec.Correctness.PackedTransfer

/-! # Packed server uploads (Plan.md §4.3 R-10, §8.4 P-1) -/

namespace LeanGtk.Proofs

/-- Each cursor step implements four reference byte emissions. -/
theorem packed_transfer : Spec.packed_transfer := Transfer.rectBytes_eq_fast

end LeanGtk.Proofs
