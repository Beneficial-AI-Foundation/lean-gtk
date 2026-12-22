import LeanGtk.Spec.Correctness.TextLayout

/-! # Scale-independent label layout (Plan.md §4.5 L-8) -/

namespace LeanGtk.Proofs

/-- The checked leaf reflows once at the selected width and retains all graphemes. -/
theorem text_layout : Spec.text_layout := by
  intro lim t e c
  have h := (t.height_for_width e c).2
  refine ⟨layout_valid _ _ _, ?_, t.paragraph_eq e c, ?_⟩
  · rw [t.layout_eq]; rfl
  · rw [t.paragraph_eq]
    exact ⟨h.1, h.2, t.resolve_text e c⟩

/-- Its intrinsic natural size admits the complete unwrapped paragraph. -/
theorem text_natural : Spec.text_natural := by
  intro lim t e
  obtain ⟨hp, hs, ho, hc⟩ := t.fits_natural e _ (t.tight_natural e)
  exact ⟨(t.paragraph_eq e _).trans hp, hs.trans (congrArg Intrinsics.natural
    (t.intrinsic_eq e).symm), ho, hc⟩

end LeanGtk.Proofs
