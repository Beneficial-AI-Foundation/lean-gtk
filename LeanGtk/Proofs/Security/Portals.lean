import LeanGtk.Spec.Security.Portals

/-! # Portal payload and activation trace proofs (Plan.md §4.11 C-1) -/

namespace LeanGtk.Proofs

/-- Recover the original payload and a current mint from the actual
request constructor without trusting a decision supplied by the caller. -/
theorem portal_creation : Spec.portal_creation := by
  intro μ ε lim history peer receipt r ledger ok
  obtain ⟨decision,checked,payload⟩ := Portal.Commands.prepare_ok lim ledger peer receipt r ok
  exact ⟨(Cmd.execute_checked _ _ _ _ _ checked).1,decision,payload,
    Activation.dispatch_recent lim history _ _ _ checked⟩

/-- The scheduler's receipt identifies a source in the original batch.
A second execution check at preparation covers the intervening history. -/
theorem portal_source : Spec.portal_source := by
  intro μ ε lim history delay session owner state batch peer receipt r before after mem ok
  obtain ⟨decision,checked,_⟩ := Portal.Commands.prepare_ok lim after peer receipt r ok
  have projected : (r.token,r.operation) ∈ (Commands.run before session state batch owner).guarded := by
    exact List.mem_filterMap.mpr ⟨receipt,mem,by simp [decision]⟩
  obtain ⟨source,first⟩ := Commands.guarded_source before session owner state batch _ _ projected
  exact ⟨source,first,(Cmd.execute_checked _ _ _ _ _ checked).2⟩

end LeanGtk.Proofs
