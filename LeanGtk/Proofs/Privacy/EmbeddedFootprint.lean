import LeanGtk.Spec.Privacy.EmbeddedFootprint

/-! # Native embedding preserves the closed host boundary (Plan.md §4.11 C-0, R-PDF-10) -/

namespace LeanGtk.Proofs

/-- Compare startup and each successful step to the corresponding native
call. Rejected input never crosses into the runtime. -/
theorem embedded_footprint : Spec.embedded_footprint := by
  intro σ μ ε ρ lim
  constructor
  · intro p cfg model commands
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  · intro s input
    cases h : s.select input with
    | error e => simp [Embed.Session.step, h]
    | ok next =>
      rw [Embed.Session.step_eq,h]
      cases v : s.verdict next with
      | error => simp [Except.bind,v]
      | ok => simp only [Except.bind,v]; exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Projection commutes with the ordered receipt filter for every request. -/
theorem embedded_effects : Spec.embedded_effects := by
  intro μ ε o
  unfold Embed.batch
  dsimp only
  rw [List.filterMap_filterMap]
  congr 1
  funext r
  cases r.request <;> rfl

end LeanGtk.Proofs
