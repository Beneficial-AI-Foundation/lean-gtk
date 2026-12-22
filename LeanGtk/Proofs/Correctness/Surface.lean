import LeanGtk.Spec.Correctness.Surface

/-!
# Proofs of `LeanGtk.Spec.Correctness.Surface` (S-7, R-10)

Each theorem restates lemmas proved next to the code in `Graphics/Surface.lean` and
`Graphics/PixelFormat.lean`.
-/

namespace LeanGtk.Proofs

open LeanGtk

/-- From `Surface.new_isOk`, `Surface.new_eq_ok` and `Surface.new_eq_error`. -/
theorem surface_new_respects_side_limit : LeanGtk.Spec.surface_new_respects_side_limit := by
  intro lim w h
  refine ⟨⟨fun ⟨s, hs⟩ => (Surface.new_eq_ok hs).2.2.1 |>.elim fun hw hh => ?_,
    fun ⟨hw, hh⟩ => Surface.new_isOk hw hh⟩,
    fun s hs => have := Surface.new_eq_ok hs; ⟨this.1, this.2.1, this.2.2.1⟩,
    fun e he => ?_⟩
  · have ⟨ew, eh, _⟩ := Surface.new_eq_ok hs
    exact ⟨ew ▸ hw, eh ▸ hh⟩
  · rcases Surface.new_eq_error he with ⟨_, e1⟩ | ⟨_, _, e2⟩
    · exact Or.inl e1
    · exact Or.inr e2

/-- Restates `Surface.size_le_of_bounded`. -/
theorem surface_size_bounded : LeanGtk.Spec.surface_size_bounded :=
  fun _ _ hb => Surface.size_le_of_bounded hb

/-- From `Surface.set_w`/`set_h`, `fillRect_w`/`fillRect_h`, `copyRows_w`/`copyRows_h`. -/
theorem surface_ops_keep_size : LeanGtk.Spec.surface_ops_keep_size := by
  intro lim s hb
  refine ⟨fun x y c => ⟨Surface.set_w .., Surface.set_h .., ?_⟩,
    fun r c => ⟨Surface.fillRect_w .., Surface.fillRect_h .., ?_⟩,
    fun src r d => ⟨Surface.copyRows_w .., Surface.copyRows_h .., ?_⟩⟩ <;>
    unfold Surface.Bounded <;> simp only [Surface.set_w, Surface.set_h, Surface.fillRect_w,
      Surface.fillRect_h, Surface.copyRows_w, Surface.copyRows_h] <;> exact hb

/-- Restates `Surface.fromServerRow_toServerRow_row`. -/
theorem surface_row_server_round_trip : LeanGtk.Spec.surface_row_server_round_trip :=
  fun fmt s _ hy hop => Surface.fromServerRow_toServerRow_row fmt s hy hop

/-- Restates `Surface.rectBytes_spec`. -/
theorem surface_rect_bytes_exact : LeanGtk.Spec.surface_rect_bytes_exact :=
  fun fmt s r hp => Surface.rectBytes_spec fmt s r hp

end LeanGtk.Proofs
