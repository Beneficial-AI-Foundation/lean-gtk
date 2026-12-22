import LeanGtk.Spec.Correctness.Sampling

/-!
# Proofs of `LeanGtk.Spec.Correctness.Sampling` (R-8, S-7)

Each theorem restates lemmas proved next to the code in `Graphics/Image.lean` and
`Graphics/Paint.lean`.
-/

namespace LeanGtk.Proofs

open LeanGtk

/-- Restates `Image.scaleNearest_spec`. -/
theorem scale_nearest_samples_source : LeanGtk.Spec.scale_nearest_samples_source :=
  fun _ _ _ _ hk hs => Image.scaleNearest_spec hk hs

/-- Restates `Image.letterbox_spec` and `Image.fitBox_spec`. -/
theorem letterbox_maps_to_source_or_border :
    LeanGtk.Spec.letterbox_maps_to_source_or_border :=
  ⟨fun _ _ _ _ _ _ hs => Image.letterbox_spec hs, Image.fitBox_spec⟩

/-- Restates `Image.bilinWeights_sum`. -/
theorem bilinear_weights_sum : LeanGtk.Spec.bilinear_weights_sum :=
  fun _ _ hx hy => Image.bilinWeights_sum hx hy

/-- Restates `Image.bilerp_spec` and `Image.sampleBilinear_bounds`. -/
theorem bilinear_within_taps : LeanGtk.Spec.bilinear_within_taps :=
  ⟨fun _ _ c00 c10 c01 c11 _ hx hy hk => Image.bilerp_spec hx hy c00 c10 c01 c11 hk,
    fun img u v _ hk => Image.sampleBilinear_bounds img u v hk⟩

/-- From `Image.generate_eq_ok` and `Image.generate_isOk`. -/
theorem resampling_respects_side_limit : LeanGtk.Spec.resampling_respects_side_limit := by
  intro lim img
  refine ⟨fun k => ⟨fun ⟨s, hs⟩ => ?_, fun ⟨hw, hh⟩ => ⟨_, Image.generate_isOk _ hw hh⟩⟩,
    fun tw th border => ⟨fun ⟨s, hs⟩ => ?_, fun ⟨hw, hh⟩ => ⟨_, Image.generate_isOk _ hw hh⟩⟩,
    fun tw th => ⟨fun ⟨s, hs⟩ => ?_, fun ⟨hw, hh⟩ => ⟨_, Image.generate_isOk _ hw hh⟩⟩⟩
  · exact (Image.generate_eq_ok hs).2
  · exact (Image.generate_eq_ok hs).2
  · exact (Image.generate_eq_ok hs).2

/-- Restates `Image.scaleBilinear_spec` and `Image.sampleBilinear_centre`. -/
theorem bilinear_scale_samples_centres : LeanGtk.Spec.bilinear_scale_samples_centres :=
  ⟨fun _ _ _ _ _ hs => Image.scaleBilinear_spec hs,
    fun img _ _ hi hj => Image.sampleBilinear_centre img hi hj⟩

/-- Restates `Gradient.ramp16_eq_round` and `Paint.color8_eq_round`. -/
theorem gradient_fixed_point_is_rounded_ramp :
    LeanGtk.Spec.gradient_fixed_point_is_rounded_ramp :=
  ⟨fun stops t _ hk => Gradient.ramp16_eq_round stops t hk,
    fun g x y _ hk => Paint.color8_eq_round g x y hk⟩

/-- Restates `Gradient.param16_radial`. -/
theorem gradient_radial_parameter_exact : LeanGtk.Spec.gradient_radial_parameter_exact :=
  fun c q _ hr => Gradient.param16_radial c q hr

/-- Restates `Paint.color8_at_stop` and `Paint.color8_linear_at_stop`. -/
theorem gradient_stop_colours : LeanGtk.Spec.gradient_stop_colours :=
  ⟨fun g x y k hk hT hb => Paint.color8_at_stop g x y k hk hT hb,
    fun g p0 p1 hs x y k hk ht hb => Paint.color8_linear_at_stop g p0 p1 hs x y k hk ht hb⟩

end LeanGtk.Proofs
