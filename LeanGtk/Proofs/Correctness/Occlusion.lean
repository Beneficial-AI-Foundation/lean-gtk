import LeanGtk.Spec.Correctness.Occlusion

/-! # Occlusion culling preserves both span paths (Plan.md §4.3 R-5, §8.4 P-1) -/

namespace LeanGtk.Proofs

/-- Apply the exact opaque-region criterion to every pixel of the requested view. -/
theorem occlusion_select : Spec.occlusion_select := by
  intro d view p inside
  exact ⟨fun ok => Occlusion.covers_opaque view d ok p inside,
    fun out ok => Occlusion.select_eq d view out ok p inside⟩

/-- Both raster entry points delegate to the original span kernels after selection. -/
theorem occlusion_render : Spec.occlusion_render :=
  fun t clip => ⟨Occlusion.renderPremul_eq t clip, Occlusion.renderFresh_eq t clip⟩

end LeanGtk.Proofs
