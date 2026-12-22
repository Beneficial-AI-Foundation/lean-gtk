import LeanGtk.Spec.Correctness.Culling

/-! # Display-list bounds, culling and occlusion proofs (Plan.md §4.3 R-2, R-3, R-5) -/

namespace LeanGtk.Proofs

/-- By induction over commands under the accumulated map and clip coverage. -/
theorem bounds_sound : Spec.bounds_sound := DisplayList.bounds_sound

/-- The denotations agree inside the clip, so the renderer writes identical bytes. -/
theorem render_cull : Spec.render_cull := DisplayList.render_cull

/-- Monotonicity of all four output channels makes the two extreme backgrounds sufficient. -/
theorem opaque_region : Spec.opaque_region := DisplayList.opaqueRegion_iff

/-- Composition with a constant colour function erases the earlier siblings. -/
theorem skip_opaque_prefix : Spec.skip_opaque_prefix := DisplayList.skip_opaque_prefix

end LeanGtk.Proofs
