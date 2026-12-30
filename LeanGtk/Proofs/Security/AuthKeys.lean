import LeanGtk.Spec.Security.AuthKeys

/-! # Proofs about the keys around a question (Plan.md §4.11 C-1, C-5, §4.10 B-6) -/

namespace LeanGtk.Proofs
open Authentication Authentication.Hold

private theorem snoc (lim : Limits) (s : Hold) (xs : List Input) (i : Input) :
    s.run lim (xs ++ [i]) = (s.run lim xs).step lim i := by simp [Hold.run]

private theorem along (held : Bool) (lim : Limits) (pre post : List Input) (x : Input) :
    (start held).run lim (pre ++ x :: post) = (((start held).run lim pre).step lim x).run lim post := by simp [Hold.run]

/-- Whoever keeps keys away was asked before, or began that way. -/
private theorem armed_of_holding {held : Bool} {lim : Limits} {xs : List Input}
    (h : ((start held).run lim xs).holding = true) : ((start held).run lim xs).armed = true := by
  cases held with
  | true => exact run_armed lim xs rfl
  | false =>
    cases a : ((start false).run lim xs).armed with
    | true => rfl
    | false =>
      have := (run_clean lim xs a).1
      rw [Hold.holding,show ((start false).run lim xs).since = none from this] at h
      cases h

/-- By the definition of `shown`, and `Hold.seen_append` for the groups. -/
theorem auth_modifiers_kept : Spec.auth_modifiers_kept :=
  fun lim s now => ⟨fun h e => ⟨shown_bare h e,fun _ => shown_plain h⟩,fun h e => shown_free h e,
    fun pre e post => by rw [seen_append,seen_cons]⟩

/-- By `Hold.pass_holding`, and `Hold.run_down` for the key. -/
theorem auth_keys_kept : Spec.auth_keys_kept := by
  intro held lim xs
  refine ⟨rfl,rfl,fun ids now some_ => by rw [snoc]; exact asked_holds some_,fun h now e key pass => ?_⟩
  obtain ⟨k,rfl,up,off | got⟩ := pass_holding h key pass
  · rw [armed_of_holding h] at off; cases off
  · exact ⟨k,rfl,up,run_down held lim _ xs got⟩

/-- By `Hold.step_ends`. The quiet time never goes back (`Hold.step_since`), and a question waits for its answer
(`Hold.step_questions`). -/
theorem auth_keys_end : Spec.auth_keys_end := by
  intro held lim xs i before after
  rw [snoc] at after
  obtain ⟨free,how⟩ := step_ends before after
  refine ⟨?_,how.imp_right ?_⟩
  · rintro pre ids now post id rfl mem
    apply Classical.byContradiction
    intro none_
    have none_ : ∀ t, .answered id t ∉ post := fun t here => none_ ⟨t,here⟩
    have waits : ∀ (post : List Input) (s : Hold), id ∈ s.questions → (∀ t, .answered id t ∉ post) →
        id ∈ (s.run lim post).questions := by
      intro post
      induction post with
      | nil => exact fun _ h _ => h
      | cons x post ih =>
        exact fun s h no => ih _ (step_questions h fun t eq => no t (by simp [eq]))
          fun t mem => no t (List.mem_cons_of_mem _ mem)
    have open_ : id ∈ (((start held).run lim pre).step lim (.asked ids now)).questions := by
      simp only [Hold.step,Hold.asked]
      rw [ite_eq_right (by simpa using List.ne_nil_of_mem mem)]
      exact List.mem_append_right _ mem
    have := waits post _ open_ none_
    rw [← along,free] at this
    cases this
  · rintro ⟨now,since,rfl,focus,hit,le⟩
    have later : ∀ (post : List Input) (s : Hold) (a : Instant), s.since = some a →
        (∀ ys, ys <+: post → (s.run lim ys).holding = true) → ∀ b, (s.run lim post).since = some b → a ≤ b := by
      intro post
      induction post with
      | nil => intro s a eq _ b hit; cases eq.symm.trans hit; exact Nat.le_refl _
      | cons y post ih =>
        intro s a eq all b hit
        have one : (s.step lim y).holding = true := all [y] ⟨post,rfl⟩
        obtain ⟨c,mid⟩ := Option.isSome_iff_exists.mp one
        exact Nat.le_trans ((step_since mid).1 a eq)
          (ih _ c mid (fun ys sub => all (y :: ys) (List.cons_prefix_cons.mpr ⟨rfl,sub⟩)) b hit)
    refine ⟨now,rfl,focus,?_,?_⟩
    · rintro rfl still
      have := later xs (start true) 0 rfl still since hit
      exact Nat.le_trans (Nat.le_add_left ..) le
    rintro pre x post rfl still t wake
    have first := still [] (List.nil_prefix)
    rw [along] at first hit
    obtain ⟨c,mid⟩ := Option.isSome_iff_exists.mp (show (((start held).run lim pre).step lim x).since.isSome = true from first)
    have a := (step_since mid).2 t wake
    have b := later post _ c mid (fun ys sub => by rw [← along]; exact still ys sub) since hit
    exact Nat.le_trans (Nat.add_le_add_right (Nat.le_trans a b) _) le

/-- By computing the step. -/
theorem auth_keys_back : Spec.auth_keys_back := by
  intro held lim xs s before free
  refine ⟨fun now p b down => ?_,fun focus => ?_,fun i after now k down fresh => ?_⟩
  · simp only [Hold.step,Hold.event,Hold.pressed,down,free,List.isEmpty_nil,Bool.and_self,ite_true]
    rfl
  · obtain ⟨since,hit⟩ := Option.isSome_iff_exists.mp before
    have due : s.due lim = some (since + lim.promptQuiet) := by simp [Hold.due,free,focus,hit]
    refine ⟨since,hit,due,fun now le => ?_⟩
    simp only [Hold.step,Hold.rest,due]
    rw [ite_eq_left (by simpa using le)]
    rfl
  · have none_ : (s.step lim i).since = none := by simpa [Hold.holding] using after
    simp [Hold.event,down,fresh,Hold.touch,Hold.holding,none_]

/-- By `Hold.unarmed`. -/
theorem auth_keys_unasked : Spec.auth_keys_unasked := by
  intro lim xs quiet now e
  have off : (initial.run lim xs).armed = false := by
    suffices ∀ (xs : List Input) (s : Hold), s.armed = false → (∀ ids now, .asked ids now ∈ xs → ids = []) →
        (s.run lim xs).armed = false from this xs _ rfl quiet
    intro xs
    induction xs with
    | nil => exact fun _ h _ => h
    | cons i xs ih =>
      refine fun s h all => ih _ ?_ fun ids now mem => all ids now (List.mem_cons_of_mem _ mem)
      cases i with
      | asked ids now => rw [all ids now (by simp)]; exact h
      | answered id now => simp only [Hold.step,Hold.answered]; split <;> exact h
      | rest now => simp only [Hold.step,Hold.rest]; split <;> exact h
      | event now e =>
        cases e with
        | key k => simp only [Hold.step,Hold.event]; split <;> exact h
        | pointer p => simp only [Hold.step,Hold.event]; split <;> exact h
        | window w => cases w with
          | focus on => cases on <;> exact h
          | _ => simp only [Hold.step,Hold.event]; split <;> exact h
        | _ => exact h
  exact unarmed off ⟨(run_clean lim xs off).1,(run_clean lim xs off).2.1⟩ now e

/-- By `Hold.run_release`. -/
theorem auth_keys_released : Spec.auth_keys_released :=
  fun _ _ _ _ got room now _ up same => run_release got room up same now

open Wayland.Backend Wayland.Backend.History in
/-- By `Call.keeps` and `Call.ends`, which go through every call. -/
theorem wayland_keys_kept : Spec.wayland_keys_kept := by
  intro σ μ ε ρ lim p cfg mode startTime
  refine ⟨fun _ _ _ _ ok => ⟨(start_keys ok).1,(start_keys ok).2,fun _ h => h.keys ok⟩,fun calls s last run => ⟨run.keys,fun op t out ok => ?_⟩⟩
  obtain ⟨asks,typed,bare,asked,waits⟩ := Call.keeps run.configured ok
  refine ⟨asks,asked,waits,fun h host mem e here key => ?_,bare,
    fun now eq busy => by subst eq; exact repeated_silent ok busy,Call.ends ok⟩
  obtain ⟨o,now,seen,pass⟩ := typed host mem e here key
  rw [seen,shown_typed] at key
  obtain ⟨k,rfl,up,off | got⟩ := pass_holding h key pass
  · obtain ⟨_,xs,same⟩ := run.keys
    rw [same] at h off
    rw [armed_of_holding h] at off
    cases off
  · rw [seen,shown,ite_eq_left h]
    exact ⟨_,rfl,up,got⟩

end LeanGtk.Proofs
