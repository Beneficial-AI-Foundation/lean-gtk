import LeanGtk.Spec.Correctness.Shortcuts

/-! # One keyboard consumer (Plan.md §4.6 H-7) -/

namespace LeanGtk.Proofs

open Shortcut

/-- Counting canonical addresses diagnoses conflicts independently per scope. -/
theorem shortcut_conflicts : Spec.shortcut_conflicts := fun _ => reported

/-- First eligibility in both orders determines a unique command. -/
theorem shortcut_resolution : Spec.shortcut_resolution := by
  intro μ t scopes k
  have h : ∀ b, resolve t scopes k = some b ↔ Spec.Winning t scopes k b := by
    intro b
    rw [Shortcut.first]
    simp [Spec.Winning,lookup,List.find?_eq_none]
  exact ⟨h,fun a b ha hb => Option.some.inj (((h a).mpr ha).symm.trans ((h b).mpr hb))⟩

/-- Both the executable route and its declarative rules agree on a single result. -/
theorem shortcut_consumer : Spec.shortcut_consumer := by
  intro μ t scopes text widget k
  have hw := (shortcut_resolution μ t scopes k).1
  have h : ∀ d, route t scopes text widget k = some d ↔
      Spec.Consumes t scopes text widget k d := by
    intro d
    cases ht : text k <;> cases hr : resolve t scopes k <;> cases hm : widget k <;>
      simp [route,Spec.Consumes,ht,← hw,hr,hm,eq_comm]
  exact ⟨h,fun a b ha hb => Option.some.inj (((h a).mpr ha).symm.trans ((h b).mpr hb))⟩

end LeanGtk.Proofs
