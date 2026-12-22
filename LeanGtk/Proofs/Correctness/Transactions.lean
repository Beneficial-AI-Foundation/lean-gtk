import LeanGtk.Spec.Correctness.Transactions

/-! # Exact changed attributes and scope selection (Plan.md §4.8 A-6) -/

namespace LeanGtk.Proofs

open Transactions

/-- Link the computed list and channel filter to actual laid-out occurrences
in both trees, in both directions. -/
theorem transaction_channels : Spec.transaction_channels := by
  intro μ lim prior next before after p q old current ho hc explicit owner k
  constructor
  · rintro ⟨tx,hm,hk⟩
    obtain ⟨x,hx,y,hy,hl,he,rfl⟩ := (mem_compute _ _ _ _ _).mp hm
    have h := (Anim.Transaction.mem_channels _ _).mp hk
    exact ⟨x,y,(snapshot_entries _ _ _ _ ho x).mp hx,(snapshot_entries _ _ _ _ hc y).mp hy,
      hl,he,h.1,(requested explicit x y).mp h.2⟩
  · rintro ⟨x,y,hx,hy,hl,he,diff,req⟩
    refine ⟨transaction explicit x y,(mem_compute _ _ _ _ _).mpr ?_,
      (Anim.Transaction.mem_channels _ _).mpr ⟨diff,(requested explicit x y).mpr req⟩⟩
    exact ⟨x,(snapshot_entries _ _ _ _ ho x).mpr hx,y,(snapshot_entries _ _ _ _ hc y).mpr hy,
      hl,he,rfl⟩

/-- A changed implicit key selects the new descriptor at that slot. -/
theorem transaction_scope : Spec.transaction_scope :=
  fun x y explicit k a =>
    ⟨implicit_iff x y a,(transaction explicit x y).animation_iff k a⟩

/-- Every surviving owner can distinguish continuation from removal. -/
theorem transaction_matches : Spec.transaction_matches := mem_compute

end LeanGtk.Proofs
