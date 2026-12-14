import LeanGtk.Spec.Correctness.Bidi

/-! # Visual order and level bounds (Plan.md §4.4 T-8, T-3) -/

namespace LeanGtk.Proofs

/-- Each reversal pass preserves the index multiset. Reading shaped clusters
at those indices transports the permutation to the actual painted lines. -/
theorem bidi_reordering : Spec.bidi_reordering :=
  ⟨fun _ => ⟨fun item _ => Nat.le_of_lt_succ item.level.isLt,
             fun level _ => Nat.le_of_lt_succ level.isLt⟩,
   fun line => ⟨line.order_perm,line.level_bound⟩,
   fun _ r => ⟨r.order_perm,r.visual_perm,fun i => Nat.le_of_lt_succ (r.level i).isLt⟩,
   fun _ => BidiLayout.move_valid⟩

end LeanGtk.Proofs
