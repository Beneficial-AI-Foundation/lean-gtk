import LeanGtk.Spec.Stability.LazyWork

/-! # LazyVStack construction cost (Plan.md §4.7 V-11, §8.4 S2) -/

namespace LeanGtk.Proofs
open LazyRows LazyRows.Fast

/-- Identify the installed callback, then use the grid's eager equivalence. -/
theorem lazyWork_draw : Spec.lazyWork_draw := by
  intro μ count height size paint offset adjust label frame scale ink
  dsimp only
  rw [measured_eq, Fast.draw_eq _ _ (cols_one ..)]
  exact ⟨rfl, Layout.draw_eq _ _⟩

/-- The start index is computed directly. Even partial rows occur only once. -/
theorem lazyWork_bound : Spec.lazyWork_bound := by
  intro count height offset frame scale paint
  let l := Fast.layout count height offset frame scale
  have rows : l.rows = count := by
    rw [Layout.rows, show l.cols = 1 from cols_one ..]
    simp [l, Fast.layout]
  dsimp only
  rw [measured_eq]
  refine ⟨fun i => ?_, ?_, ?_, ?_⟩
  · have h := visible_iff l i
    rw [rows] at h
    exact h
  · exact List.nodup_range' 1
  · simp [work, Layout.visible]
  · have h := visible_bound l
    rw [Layout.visible, List.length_range'] at h
    exact h

end LeanGtk.Proofs
