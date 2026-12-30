import LeanGtk.Spec.Privacy.LoginRelation
import LeanGtk.Text.Unicode.TableFacts

/-! # Proofs for `Spec.Privacy.LoginRelation` (Plan.md §4.9 X-6, §4.11 C-5, review/PLAN.md §4b) -/

namespace LeanGtk.Proofs

open Windows

theorem login_relation_start : Spec.login_relation_start := by
  intro lim account c d profile cfg mode serialize
  have same := Login.launch_same account c d profile cfg mode serialize
  exact ⟨same,fun m out ok => ⟨m,same ▸ ok,.refl m⟩⟩

theorem login_relation_focus : Spec.login_relation_focus := by
  intro lim m n o same
  have typing := same.typing o
  refine ⟨?_,?_⟩
  · cases x : Login.typing m o <;> cases y : Login.typing n o <;> rw [x,y] at typing <;> cases typing
    · trivial
    · rename_i a b alike
      refine ⟨alike.owner,?_⟩
      cases hidden : a.input.secret with
      | false => rw [alike.plain hidden]
      | true => exact (alike.secret hidden).1.outline
  · intro e f input away
    cases input with
    | same => exact .inl rfl
    | native _ left right event =>
      have quiet : ∀ {v}, m.state.windows[o]? = some v → v.host.route.secretField = none := by
        intro v h
        simpa [Login.typing,h] using away
      cases event with
      | same => exact .inl rfl
      | press l => rw [quiet left] at l; cases l
      | text l => rw [quiet left] at l; cases l
      | release key up =>
        rcases key.other with eq | ⟨p,q,free,_⟩
        · exact .inl (by rw [eq])
        · refine .inr ⟨_,_,rfl,rfl,up,key.down ▸ up,p,q,fun w h => ?_⟩
          cases left.symm.trans h
          exact free

theorem login_relation_reflexive : Spec.login_relation_reflexive :=
  fun _ m => ⟨.refl m,.refl m,.refl m⟩

theorem login_relation_plain : Spec.login_relation_plain := by
  refine ⟨?_,by decide,by decide,Unicode.ascii_plain⟩
  intro lim a b s t room char left right shape new new' long
  obtain ⟨text,back,forward⟩ := Login.plain_alike left right shape new new' long room char
  refine ⟨text,back,forward,fun e next kind ok => ?_⟩
  rcases kind with rfl | deletes
  · rw [new.singleLine] at ok
    exact (Shape.insert_plain left new room char).2 next ok
  · exact (Shape.delete_plain left).2.2 e next deletes ok

theorem login_answers : Spec.login_answers :=
  fun _ c d a b xs ys msgs shown answer => Login.steps_alike c d xs ys a b msgs shown answer

end LeanGtk.Proofs
