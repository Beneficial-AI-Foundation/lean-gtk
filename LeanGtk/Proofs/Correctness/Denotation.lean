import LeanGtk.Spec.Correctness.Denotation

/-! # Proofs of display-list algebra (Plan.md §4.3 R-0, R-1, R-6 (d)) -/

namespace LeanGtk.Proofs

/-- From the clear-layer interpretation of groups and the identity for full coverage. -/
theorem opacity_group_layer : Spec.opacity_group_layer := DisplayList.denote_opacityGroup

/-- By induction over the list of commands in the first container. -/
theorem container_composition : Spec.container_composition := DisplayList.denote_append

/-- Rectangular coverage is zero or full at every pixel. -/
theorem rectangular_clip : Spec.rectangular_clip := DisplayList.denote_clip_rect

end LeanGtk.Proofs
