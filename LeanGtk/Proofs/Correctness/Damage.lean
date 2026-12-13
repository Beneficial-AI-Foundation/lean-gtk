import LeanGtk.Spec.Correctness.Damage

/-! # Damage and frame proofs (Plan.md §4.3 R-4) -/

namespace LeanGtk.Proofs

/-- By agreement of corresponding siblings outside the union of changed extents. -/
theorem damage_sound : Spec.damage_sound := LeanGtk.damage_sound

/-- Use the rendering equation and extensionality of premultiplied surfaces. -/
theorem frame_equation : Spec.frame_equation := LeanGtk.frame_equation

end LeanGtk.Proofs
