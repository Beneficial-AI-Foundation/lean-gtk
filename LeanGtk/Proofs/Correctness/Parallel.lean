import LeanGtk.Spec.Correctness.Parallel

/-! # Parallel rasterisation proofs (Plan.md §4.12 P-4, §8.4 "cores") -/

namespace LeanGtk.Proofs

/-- Disjoint bands covering the clip reassemble the sequential surface. -/
theorem parallel_sequential : Spec.parallel_sequential := fun _ _ _ =>
  ⟨fun _ _ => Parallel.render_eq .., fun _ => Parallel.raster_eq ..⟩

/-- Both renderers agree with the reference renderer. -/
theorem parallel_spans : Spec.parallel_spans := by
  intro t clip s hp
  have e : Spans.renderPremul t clip s hp = render t.displayList clip s := by
    rw [← Spans.renderPremul_eq,PaintedTree.render_eq]
  exact ⟨fun _ _ => (Parallel.renderPremul_eq ..).trans e.symm,
    fun _ => (Parallel.raster_eq ..).trans e.symm⟩

/-- Only pixel locality of the painter is used. -/
theorem parallel_painter : Spec.parallel_painter := fun _ _ paint heights clip s hs =>
  Parallel.raster_eq paint heights clip s hs

/-- Count one possible remainder after the listed bands. -/
theorem parallel_bounded : Spec.parallel_bounded :=
  ⟨Parallel.bands_length,fun workers grain clip s lo hi h =>
    Parallel.even_length workers grain clip s lo hi h⟩

/-- By `Parallel.even_length` and `Parallel.even_rows`. -/
theorem parallel_bands_bounded : Spec.parallel_bands_bounded :=
  fun workers grain clip s lo hi h =>
    ⟨Parallel.even_length workers grain clip s lo hi h,Parallel.even_rows workers grain clip s lo hi h⟩

end LeanGtk.Proofs
