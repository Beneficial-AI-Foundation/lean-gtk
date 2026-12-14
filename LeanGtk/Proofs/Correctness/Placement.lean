import LeanGtk.Spec.Correctness.Placement

/-! # In-window layers (Plan.md §4.6 H-1) -/

namespace LeanGtk.Proofs

/-- The two axes clamp independently, including inverted windows. -/
theorem place_inside : Spec.place_inside := by
  intro w a s side gap rtl
  exact ⟨Placement.place_inside w a s side gap rtl,Placement.place_size w a s side gap rtl⟩

/-- Decompose the actual input router's search and retain its path witnesses. -/
theorem layer_hits : Spec.layer_hits := by
  intro μ lim root p accept back front h
  refine ⟨Layer.hit_split root p accept back front h, ?_⟩
  intro n hn
  have hh := (HitTarget.hit_iff root p accept n).mp hn
  exact ⟨HitTarget.route root p accept n hn,hh.1,(HitTarget.visible n accept p hh.1).1,hh.2⟩

end LeanGtk.Proofs
