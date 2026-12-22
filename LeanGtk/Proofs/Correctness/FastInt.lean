import LeanGtk.Spec.Correctness.FastInt

/-! # Proofs of fixed-width raster arithmetic (Plan.md §8.4, G-4, P-1) -/

namespace LeanGtk.Proofs

open FastInt

/-- Apply the limit-derived offset and row-end lemmas. -/
theorem fast_int_row_range : LeanGtk.Spec.fast_int_row_range :=
  ⟨fits_default, fun _ _ _ _ _ h hw hy order last =>
    ⟨offset_bound h hw last hy, span_end h hw hy order last⟩⟩

/-- Apply the sample product bound before the exact quotient lemma. -/
theorem fast_int_sample_range : LeanGtk.Spec.fast_int_sample_range :=
  fun _ _ _ _ h hx hs hd =>
    ⟨sample_bound h (Nat.lt_of_lt_of_le hx hd) hs, sample64_exact h hx hs hd⟩

/-- Both inputs and the widened result survive conversion. -/
theorem fast_int_coord_range : LeanGtk.Spec.fast_int_coord_range :=
  fun _ _ _ h ha hb => ⟨coord_exact h ha, coord_exact h hb, delta64_exact h ha hb⟩

/-- Restates the total byte-offset equality. -/
theorem fast_int_offset : LeanGtk.Spec.fast_int_offset := FastInt.offset_eq

/-- Restates the total row-span equality. -/
theorem fast_int_span : LeanGtk.Spec.fast_int_span := FastInt.span_eq

/-- Restates the total pixel-centre equality. -/
theorem fast_int_sample : LeanGtk.Spec.fast_int_sample := FastInt.sample_eq

/-- Restates the total signed displacement equality. -/
theorem fast_int_delta : LeanGtk.Spec.fast_int_delta := FastInt.delta_eq

end LeanGtk.Proofs
