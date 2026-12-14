import LeanGtk.Spec.Correctness.Contrast

/-! # Contrast guarantees for every built-in palette (Plan.md §4.9 X-5, §5.5) -/

namespace LeanGtk.Proofs

/-- Exhaustive byte-domain proof for the sRGB lookup table. -/
theorem wcag_channels : Spec.wcag_channels := by
  refine ⟨WCAG.table_size, fun c => ?_⟩
  exact of_decide_eq_true (show decide _ = true from WCAG.certified_all c)

/-- Both weighted bounds hold for the exact transfer. -/
theorem wcag_luminance : Spec.wcag_luminance := by
  intro R _ _ _ _ _ _ f h c
  exact WCAG.weighted_bounds f h c

/-- X-5 for every foreground, background and use in the declaration list. -/
theorem theme_contrast : Spec.theme_contrast := by
  intro t pair hp
  have ok := WCAG.all_pairs t pair hp
  refine ⟨WCAG.twice_eq _, Theme.opaque_color .., Theme.opaque_color .., ok, ?_⟩
  intro R _ _ _ _ _ _ f h
  exact (WCAG.sound f h (t.color pair.foreground) (t.color pair.background) pair.usage ok).2.2

end LeanGtk.Proofs
