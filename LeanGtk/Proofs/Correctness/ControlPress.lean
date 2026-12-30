import LeanGtk.Spec.Correctness.ControlPress

/-! # Proofs of `LeanGtk.Spec.Correctness.ControlPress` (H-4) -/

namespace LeanGtk.Proofs

open Route

/-- Restates `LaidOut.control_pressed` and `LaidOut.control_disabled`. -/
theorem control_pressed_while_held : Spec.control_pressed_while_held :=
  fun _ _ _ s t => ⟨t.control_pressed s,t.control_disabled s⟩

/-- From `Route.native_release`, `present_lost`, `cancelPointer_ends`,
`native_keyup` and `native_reset`. -/
theorem control_press_ends : Spec.control_press_ends := by
  intro μ α lim cfg s now t byKey
  refine ⟨?_,?_,?_,?_,?_,t.control_idle _ rfl rfl⟩
  · intro p h shown held up down out
    obtain ⟨root,shown⟩ := Option.isSome_iff_exists.mp shown
    exact t.control_released _ (native_release cfg s now root p h shown held up down)
  · intro root fresh session lost out
    exact t.control_released _ (present_lost cfg s now root lost)
  · intro shown held out
    obtain ⟨root,shown⟩ := Option.isSome_iff_exists.mp shown
    exact t.control_released _ (cancelPointer_ends cfg s now root shown held)
  · intro k up out drawn
    obtain ⟨_,⟨held,_⟩ | ⟨_,key⟩⟩ := (t.control_pressed _).mp drawn
    · exact .inl held
    · obtain ⟨⟨id,code⟩,found,rfl⟩ := Option.map_eq_some_iff.mp key
      exact .inr ⟨code,native_keyup cfg s now k up _ found,found⟩
  · intro raw lost
    obtain ⟨grab,keys,_⟩ := native_reset cfg s now raw lost
    exact t.control_idle _ grab keys

end LeanGtk.Proofs
