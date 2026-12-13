import LeanGtk.Spec.Stability.Stroke

/-!
# Proofs of `LeanGtk.Spec.Stability.Stroke` (S-6, S-7)

Each theorem restates a lemma proved next to the code in `Graphics/StrokeLemmas.lean` (the size
bound ported from safe-pdf `SafePdf/Core/Raster/Stroke.lean`).
-/

namespace LeanGtk.Proofs

open LeanGtk LeanGtk.Raster LeanGtk.Raster.Stroke

/-- Restates `Raster.Stroke.strokePath_size_le` (from `strokeDPath_size_le`, `subpaths_bound`,
`Geo.make_polyCap`). -/
theorem stroke_size_bound : LeanGtk.Spec.stroke_size_bound := strokePath_size_le

/-- Restates `Raster.Stroke.strokePathC_fst` and `Raster.Stroke.strokePathC_steps_le` (from
`strokeDPathC_spec`, `dashLoopC_spec`, `subpaths_bound`). -/
theorem stroke_work_bound : LeanGtk.Spec.stroke_work_bound :=
  fun cfg t style p => ⟨strokePathC_fst cfg t style p, strokePathC_steps_le cfg t style p⟩

end LeanGtk.Proofs
