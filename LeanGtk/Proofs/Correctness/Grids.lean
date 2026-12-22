import LeanGtk.Spec.Correctness.Grids

/-! # Grid track totals, placement and separation (Plan.md §4.5 L-3, L-12) -/

namespace LeanGtk.Proofs

/-- The driver returns the constrained geometry used to select the tracks. -/
theorem grid_budget : Spec.grid_budget := by
  intro g ns e c
  dsimp only [Box.w,Box.h]
  rw [(g.actual ns e c).1]
  unfold Grid.resolved
  have ht := g.geometry_fit (LinearStack.summaries ns e) c
  have hl := g.geometry_count (LinearStack.summaries ns e) c
  unfold Grid.Tracks.used at ht
  rwa [hl.1,hl.2] at ht

/-- The tight proposal fixes the measured size at the difference of the cached
prefix sums. Each selected track and gap contributes once. -/
theorem grid_span : Spec.grid_span := by
  intro g ns e c
  dsimp only
  intro i v hi hv
  have hm := Array.mem_of_getElem? hv
  let xs := LinearStack.summaries ns e
  let r := g.resolved ns e c
  refine ⟨r.frame g.rtl v,g.placed ns e c hi hv,rfl,?_,?_⟩
  · unfold Box.bounds Box.w Box.h
    rw [(g.actual ns e c).1]
    exact g.cell_inside xs c v hm
  · have h := r.frame_size g.rtl v (g.valid_cell xs c v hm)
    simp only [GRect.size,GSize.mk.injEq] at h
    rw [h.1,h.2]
    simp only [r,Grid.Tracks.span,Int.natCast_add,Int.natCast_mul,and_self]

/-- Validation forces a separating axis for each pair of cells. -/
theorem grid_disjoint : Spec.grid_disjoint := Grid.separated

/-- A span ending at another's start leaves one gap, and ordered indices never
reduce the separation. -/
theorem grid_gaps : Spec.grid_gaps := by
  intro t i j hi hij hj
  exact ⟨t.separate hi hij hj,fun h => h ▸ t.adjacent i hi⟩

end LeanGtk.Proofs
