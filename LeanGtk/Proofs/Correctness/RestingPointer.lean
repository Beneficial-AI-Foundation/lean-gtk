import LeanGtk.Spec.Correctness.RestingPointer

/-! # Input under a pointer that does not move (Plan.md §4.6 H-3, H-4, H-8, §4.10 B-6) -/

namespace LeanGtk.Proofs
open X11 X11.Translate

/-- Induct over the messages. Each one keeps the translator and the validator in agreement. -/
theorem resting_pointer_motion : Spec.resting_pointer_motion := by
  intro lim s v msgs n seq hint p start last now here kind birth id
  have go : ∀ (msgs : List Client.Message) (s : State) (v : Validator.State), Agrees s v →
      let t := msgs.foldl (init := (s,v)) fun (s,v) msg =>
        let b := step lim s msg
        (b.state,(Validator.run lim v b.events).state)
      Agrees t.1 t.2 := by
    intro msgs
    induction msgs with
    | nil => exact fun _ _ h => h
    | cons m ms ih => exact fun s v h => ih _ _ (step_agrees lim s v m h)
  exact step_motion lim now last.2 n seq hint p (go msgs s v (by simp [Agrees,start]))
    kind birth id here

/-- Unfold one accepted packet. -/
theorem resting_pointer_focus : Spec.resting_pointer_focus := by
  intro lim s n seq kind birth
  exact ⟨fun d m p f id d2 => step_enter lim s n seq d m p f kind birth id d2,
    fun d m d2 m1 m2 => step_blur lim s n seq d m kind birth d2 m1 m2⟩

/-- Read both outcomes of the policy off the router's press theorem. -/
theorem resting_pointer_press : Spec.resting_pointer_press := by
  intro μ α lim cfg s now root p q b r shown free still down up clamped ctx time gate owner hit
  have h := Route.native_press cfg s now root p q b r shown free still down up clamped hit
  change owner = _ at h
  rw [h]
  refine ⟨fun open' ok => ite_eq_left ?_,fun ⟨a,mem,bad⟩ => ite_eq_right ?_,
    fun secure bad => ite_eq_right ?_⟩
  · simp only [Route.allowed,Bool.and_eq_true,Bool.not_eq_true',List.any_eq_false,Bool.or_eq_true]
    refine ⟨fun a mem => by simp [open' a mem],?_⟩
    cases hs : cfg.secure r.target.id
    · exact .inl rfl
    · exact .inr (ok hs)
  · intro h
    exact Bool.false_ne_true (((Route.allowed_press _ _ _ _ _ h).1 a mem).symm.trans bad)
  · intro h
    exact Bool.false_ne_true (bad.symm.trans ((Route.allowed_press _ _ _ _ _ h).2 secure))

end LeanGtk.Proofs
