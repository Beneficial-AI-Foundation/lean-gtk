import LeanGtk.Spec.Correctness.Stacks

/-! # Actual frame order and sums in linear stacks (Plan.md §4.5 L-3, L-4) -/

namespace LeanGtk.Proofs

open LinearStack Distribute

private theorem distances (s : LinearStack) (ns : List LayoutNode) (e : LayoutEnv)
    (c : Constraints) :
    s.start (layout (s.node ns) e c) = s.start (s.parentBox c (s.measured ns e c)) ∧
    s.stop (layout (s.node ns) e c) = s.stop (s.parentBox c (s.measured ns e c)) := by
  have hw : (layout (s.node ns) e c).w = (s.parentBox c (s.measured ns e c)).w := by
    simp only [layout_eq,Box.w,finish,parentBox,Box.leaf,Box.constrain,Constraints.constrain_idem]
  constructor <;> funext p <;> simp only [start,stop,hw]

/-- Use the child's actual size and the parent's final width for RTL distance. -/
theorem stack_order : Spec.stack_order := by
  intro s ns e c
  dsimp only
  rw [s.children_eq,(distances s ns e c).1,(distances s ns e c).2]
  exact (s.ordered _ _ _ (s.measured_nonneg ns e c)).2

/-- Placement advances by exactly the measured length plus the gap. -/
theorem stack_spacing : Spec.stack_spacing := by
  intro s ns e c
  dsimp only
  intro left p q right h
  rw [s.children_eq] at h
  rw [(distances s ns e c).1,(distances s ns e c).2]
  exact s.spacing_exact _ _ _ left p q right h

/-- The measured batch consumed exactly the main proposals in source order. -/
theorem stack_grants : Spec.stack_grants := fun s ns e c =>
  ⟨s.actual_sizes ns e c, s.used_eq ns e c⟩

/-- Rewrite the sum of the actual placements to the exact allocation total. -/
theorem stack_fill : Spec.stack_fill := by
  intro s ns e c
  dsimp only
  intro hfit
  have h := s.used_eq ns e c
  rw [grants, occupied_eq] at h
  have le : s.used (layout (s.node ns) e c) ≤ (s.available (summaries ns e) c).units.toNat := by
    split at h <;> omega
  have hf := le
  rw [layout_eq] at hf
  have ht := s.finish_fit c (s.measured ns e c) (summaries ns e) hf
  rw [← layout_eq] at ht
  refine ⟨le,ht.1,?_⟩
  intro flex
  have eq : s.used (layout (s.node ns) e c) = (s.available (summaries ns e) c).units.toNat := by
    split at h <;> omega
  exact ⟨eq,ht.2 eq⟩

end LeanGtk.Proofs
