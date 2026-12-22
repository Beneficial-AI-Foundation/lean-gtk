import LeanGtk.Spec.Correctness.Compositing

/-! # Proofs of `LeanGtk.Spec.Correctness.Compositing` (R-6 (a)–(c)) -/

namespace LeanGtk.Proofs

/-- Restates `LeanGtk.over₈_round`. -/
theorem over8_correctly_rounded : LeanGtk.Spec.over8_correctly_rounded :=
  LeanGtk.over₈_round

/-- From `LeanGtk.overChan_le_alpha` and `LeanGtk.overChan_alpha_le`. -/
theorem over8_preserves_premultiplied : LeanGtk.Spec.over8_preserves_premultiplied :=
  fun _ _ _ _ hs hsa hd hda =>
    ⟨LeanGtk.overChan_le_alpha hs hd, LeanGtk.overChan_alpha_le hsa hda⟩

/-- Restates `LeanGtk.over₈_transparent`. -/
theorem over8_transparent_source : LeanGtk.Spec.over8_transparent_source :=
  LeanGtk.over₈_transparent

/-- Restates `LeanGtk.over₈_opaque`. -/
theorem over8_opaque_source : LeanGtk.Spec.over8_opaque_source :=
  LeanGtk.over₈_opaque

end LeanGtk.Proofs
