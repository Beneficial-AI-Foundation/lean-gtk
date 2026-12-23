import LeanGtk.Spec.Correctness.TransferFast

/-! # In-place conversion to server pixel formats (Plan.md §4.3 R-10, §4.12 P-1, §8.4) -/

namespace LeanGtk.Proofs

/-- Rows and blocks both reduce to `appendRow_eq`. -/
theorem transfer_fast : Spec.transfer_fast :=
  ⟨fun fmt s r => (congrFun (congrFun (congrFun Transfer.rectBytes_eq_fast fmt) s) r).symm,
    fun fmt row => (congrFun (congrFun PixelFormat.Fast.toServerRow_eq_fast fmt) row).symm⟩

/-- The loop exchanges each pixel once and leaves every other byte. -/
theorem transfer_fast_row : Spec.transfer_fast_row := PixelFormat.Fast.appendRow_eq

end LeanGtk.Proofs
