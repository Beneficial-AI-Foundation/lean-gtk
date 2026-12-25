import LeanGtk.Spec.Correctness.MacLoop

/-! # The AppKit loop (Plan.md §3.4, §4.10 B-9)

What concerns the private state of the scheduler is proved next to it, in `Backend/Mac/Loop.lean`.
-/

namespace LeanGtk.Proofs
open Mac.Loop

/-- A comparison, a frame or the settings come first, and none of them is a wait or the end. -/
theorem mac_settings_followed : Spec.mac_settings_followed := by
  intro σ μ ε ρ τ lim s
  refine ⟨fun b o out n one h => s.install_asks n b o out one h,
    fun t => ⟨fun w h o u => s.plan_unset t w h o u,fun h => ?_⟩⟩
  cases k : s.unset with
  | none => rfl
  | some w =>
    exfalso
    have no : (∃ g r, s.plan t = .ok (.readback g r)) ∨ (∃ f r, s.plan t = .ok (.present f r)) ∨
        ∃ v n, s.plan t = .ok (.configure v n) := by
      have p := s.plan_frame t w k
      cases u : s.unchecked with
      | some g => obtain ⟨r,e⟩ := p.1 g u; exact .inl ⟨g,r,e⟩
      | none =>
        cases o : s.owed with
        | some f => obtain ⟨r,e⟩ := p.2 u f o; exact .inr (.inl ⟨f,r,e⟩)
        | none => obtain ⟨n,e,_⟩ := s.plan_unset t w k o u; exact .inr (.inr ⟨w,_,e⟩)
    rcases no with ⟨_,_,e⟩ | ⟨_,_,e⟩ | ⟨_,_,e⟩ <;> rcases h with ⟨_,_,h⟩ | ⟨_,h⟩ <;>
      rw [e] at h <;> cases h

end LeanGtk.Proofs
