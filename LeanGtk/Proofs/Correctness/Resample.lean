import LeanGtk.Spec.Correctness.Resample

/-!
# Proofs of `LeanGtk.Spec.Correctness.Resample` (M-3)

Each theorem restates lemmas proved next to the code in `Audio/Resample.lean`. The counts in
the statements are `Audio.Ratio.outputs` and `Audio.Ratio.phaseAfter` unfolded, and the larger
of num and den is `Audio.Resample.total`.
-/

namespace LeanGtk.Proofs

open LeanGtk LeanGtk.Audio LeanGtk.Audio.Resample

/-- The count from the start, without the zero phase. -/
private theorem outputs_start (r : Ratio) (n : Nat) : r.outputs 0 n = n * r.num / r.den := by
  unfold Ratio.outputs; rw [Nat.zero_add]

/-- The denominator of the weights is the larger part of the ratio. -/
private theorem total_eq_max (r : Ratio) : total r = max r.num r.den := by
  unfold total; split <;> omega

/-- The cross product of a ratio in lowest terms. -/
private theorem cross_mul {out inp g a b : Nat} (h1 : out = g * a) (h2 : inp = g * b) :
    a * inp = out * b := by
  subst h1 h2; rw [Nat.mul_left_comm, Nat.mul_assoc]

/-- Restates `Resample.run_count`. -/
theorem resample_count_exact : LeanGtk.Spec.resample_count_exact :=
  ⟨fun r _ xs h => ⟨(run_count r h xs).2, (run_count r h xs).1, run_phase_lt r h xs⟩, rfl⟩

/-- Restates `Resample.run_append`. -/
theorem resample_chunks_equal_whole : LeanGtk.Spec.resample_chunks_equal_whole :=
  fun r s xs ys => run_append r s xs ys

/-- Restates `Pcm.resampleChunk_append` and `Pcm.frames_resampleChunk`. -/
theorem resample_buffer_chunks_equal_whole :
    LeanGtk.Spec.resample_buffer_chunks_equal_whole :=
  fun r rate _ p q h hs =>
    ⟨(Pcm.frames_resampleChunk r rate hs p).1, (Pcm.frames_resampleChunk r rate hs p).2, rfl,
      Pcm.resampleChunk_append r rate hs p q h⟩

/-- From `Resample.run_start` and `Resample.sum_weights`. -/
theorem resample_output_is_weighted_average :
    LeanGtk.Spec.resample_output_is_weighted_average := by
  intro r xs k hk
  rw [← outputs_start] at hk
  rw [← total_eq_max]
  refine ⟨total_pos r, sum_weights r hk, ?_⟩
  rw [run_start]
  simp [reference, hk, average]

/-- By the definition of `Resample.weight`. -/
theorem resample_down_is_box_average : LeanGtk.Spec.resample_down_is_box_average := by
  intro r k i h
  simp only [weight, h, ↓reduceIte]

/-- From `Resample.run_start` and `Resample.average_up`. -/
theorem resample_up_is_linear_interpolation :
    LeanGtk.Spec.resample_up_is_linear_interpolation := by
  intro r xs k i t hu hi h0 ht hk
  have e1 : (i + 1) * r.num = i * r.num + r.num := Nat.succ_mul _ _
  have hle : (i + 1) * r.num ≤ xs.length * r.num := Nat.mul_le_mul_right _ hi
  have hk' : k < r.outputs 0 xs.length := (Nat.le_div_iff_mul_le r.den_pos).mpr
    (show (k + 1) * r.den ≤ 0 + xs.length * r.num by omega)
  have ha := average_up r (by omega) (fun i => xs.getD i 0) hi (k := k) (by omega) (by omega)
  have et : (k + 1) * r.den - i * r.num = t := by omega
  rw [et, Int.ofNat_sub ht] at ha
  rw [run_start]
  simp only [reference, List.getElem?_map, List.getElem?_range hk', Option.map_some, ha]

/-- From `Resample.average_bounds` and `Resample.run_bounds`. -/
theorem resample_output_between_inputs : LeanGtk.Spec.resample_output_between_inputs := by
  refine ⟨?_, fun r xs h => run_bounds r h⟩
  intro r xs k y lo hi hy h
  rw [run_start] at hy
  by_cases hk : k < r.outputs 0 xs.length
  · simp only [reference, List.getElem?_map, List.getElem?_range hk, Option.map_some,
      Option.some.injEq] at hy
    subst hy
    exact average_bounds r hk h
  · rw [List.getElem?_eq_none (by simpa [reference] using hk)] at hy
    cases hy

/-- Restates `Resample.run_one`, `Pcm.resampleChunk_one` and `Pcm.resample_self`. -/
theorem resample_ratio_one_is_identity : LeanGtk.Spec.resample_ratio_one_is_identity :=
  ⟨fun r xs h => run_one r h xs, fun r p h => Pcm.resampleChunk_one r h p,
    fun _ _ _ hv hl => Pcm.resample_self hv hl⟩

/-- Restates `Resample.run_const`. -/
theorem resample_constant_is_constant : LeanGtk.Spec.resample_constant_is_constant := by
  intro r n c
  rw [run_const, outputs_start]

/-- From `Pcm.resample_ok_iff`, `Pcm.frames_resampleChunk`, `Pcm.sample_resampleChunk_exact`
and `Pcm.resampleChunk_bounds`. -/
theorem resample_buffer : LeanGtk.Spec.resample_buffer := by
  intro lim kind rate p q h
  obtain ⟨hv, ho, _, r, hr, rfl⟩ := (Pcm.resample_ok_iff lim kind rate p q).mp h
  have hp : 0 < rate := hv.rate_pos
  obtain ⟨r', hr', hg, e1, e2⟩ := Ratio.ofRates_of_pos hp ho
  rw [hr] at hr'
  have hr' := Except.ok.inj hr'
  subst hr'
  have hf := (Pcm.frames_resampleChunk r rate (s := {}) r.den_pos p).1
  refine ⟨rfl, hf.trans (Pcm.outputs_ofRates hp ho hr p.frames), r, cross_mul e1 e2, hg, ?_⟩
  intro f c hfr hc
  rw [hf] at hfr
  have hx := Pcm.sample_resampleChunk_exact r rate p hc hfr
  refine ⟨fun e => ?_, fun e => ?_, fun lo hi h => Pcm.resampleChunk_bounds r rate p hc hfr h⟩
  · rw [e] at hx; exact hx
  · rw [e] at hx; exact hx

/-- From `Pcm.resample_ok_iff` and `Pcm.resample_eq`. -/
theorem resample_buffer_bounded : LeanGtk.Spec.resample_buffer_bounded := by
  intro lim kind rate p size
  have hsize : p.spec.bytesOfFrames (p.resampledFrames rate) = size :=
    p.spec.bytesOfFrames_eq _
  constructor
  · constructor
    · rintro ⟨q, h⟩
      obtain ⟨hv, ho, hl, _⟩ := (Pcm.resample_ok_iff lim kind rate p q).mp h
      exact ⟨hv, ho, hsize ▸ hl⟩
    · rintro ⟨hv, ho, hl⟩
      obtain ⟨r, hr, _⟩ := Ratio.ofRates_of_pos (show 0 < rate by omega) ho
      exact ⟨_, (Pcm.resample_ok_iff lim kind rate p _).mpr
        ⟨hv, ho, hsize.symm ▸ hl, r, hr, rfl⟩⟩
  · intro h1 h2 ho hl
    obtain ⟨r, _, e⟩ := Pcm.resample_eq (lim := lim) (kind := kind) (rate := rate) (p := p)
      ⟨h1, h2⟩ ho
    rw [e, hsize]
    simp only [Nat.not_le.mpr hl, ↓reduceIte]

/-- Restates `Ratio.check_eq_ok_iff`, `Ratio.ofRates_of_pos` and `Ratio.ofRates_of_zero`. -/
theorem resample_ratio_checked : LeanGtk.Spec.resample_ratio_checked := by
  refine ⟨Ratio.check_eq_ok_iff, fun out inp ho hi => ?_, fun _ _ h => Ratio.ofRates_of_zero h⟩
  obtain ⟨r, hr, hg, e1, e2⟩ := Ratio.ofRates_of_pos ho hi
  exact ⟨r, hr, cross_mul e1 e2, hg⟩

/-- Restates `Ratio.inputsFor_le_iff` with `Resample.run_count`. -/
theorem resample_inputs_needed : LeanGtk.Spec.resample_inputs_needed := by
  intro r s xs m h
  rw [(run_count r h xs).2]
  exact (r.inputsFor_le_iff s.phase m xs.length).symm

end LeanGtk.Proofs
