import LeanGtk.Spec.Security.MenuActivation

/-! # User activation from the system menu (Plan.md §4.11 C-1) -/

namespace LeanGtk.Proofs
open Activation

private theorem user {cause : Cause} (h : cause = .mouse ∨ cause = .key) : cause.byUser = true := by
  rcases h with rfl | rfl <;> rfl

private theorem ofUser {cause : Cause} (h : cause.byUser = true) : cause = .mouse ∨ cause = .key := by
  cases cause <;> simp_all [Cause.byUser]

/-- A menu choice of the user issues what a key issues (C-1). -/
theorem menu_activation_mint : Spec.menu_activation_mint := by
  intro s lim cause
  refine ⟨fun h => ⟨fun e g => s.choose_observe e cause g (user h),s.choose_minted lim cause (user h)⟩,
    fun m k => ?_⟩
  cases cause
  · rfl
  · exact absurd rfl m
  · exact absurd rfl k

/-- The three outcomes of a choice in the installed menu (C-1, H-7). -/
theorem menu_choice : Spec.menu_choice := by
  intro μ lim s ledger revision tag cause
  refine ⟨s.lookup_stale revision tag,fun h => ?_,fun message activated h => ⟨?_,fun c => ?_,?_⟩⟩
  · simp only [Mac.Menu.Snapshot.lookup,Option.map_eq_none_iff] at h
    simp [Mac.Menu.Snapshot.choose,h]
  · simp [Mac.Menu.Snapshot.lookup,h]
  · rcases c with rfl | rfl
    · simp [Mac.Menu.Snapshot.choose,h]
    · cases activated <;> simp [Mac.Menu.Snapshot.choose,h,State.choose,Cause.byUser]
  · rintro f rfl other
    have by' : cause.byUser = true := by cases cause <;> simp_all [Cause.byUser]
    obtain ⟨_,token,issued,_⟩ := ledger.choose_minted lim cause by'
    refine ⟨token,issued,?_⟩
    have pair : ledger.choose cause = ((ledger.choose cause).1,some token) := by rw [← issued]
    simp only [Mac.Menu.Snapshot.choose,h]
    rw [pair]

/-- The decoder reads nothing but the exact record as a menu choice (C-1, B-6). -/
theorem menu_record : Spec.menu_record := fun _ _ _ _ _ => Mac.Service.decode_menu

private theorem mono (lim : Limits) (s : State) (h : Happening) : s.now ≤ (s.after lim h).now := by
  cases h with
  | clock t => exact Nat.le_max_left _ _
  | input e => simp only [State.after,State.observe]; split <;> exact Nat.le_refl _
  | choice c => simp only [State.after,State.choose]; split <;> exact Nat.le_refl _

private theorem monoAll (lim : Limits) (later : List Happening) (s : State) :
    s.now ≤ (later.foldl (·.after lim) s).now := by
  induction later generalizing s with
  | nil => exact Nat.le_refl _
  | cons h rest ih => exact Nat.le_trans (mono lim s h) (ih _)

private theorem clocked (lim : Limits) (all : List Happening) (t : Instant)
    (h : .clock t ∈ all) : t ≤ (State.history lim all).now := by
  obtain ⟨before,later,rfl⟩ := List.append_of_mem h
  simp only [State.history,List.foldl_append,List.foldl_cons]
  have here : ∀ s : State, t ≤ (s.after lim (.clock t)).now := fun s => Nat.le_max_right _ _
  exact Nat.le_trans (here _) (monoAll lim later _)

/-- Who issued the token, and that the ledger before it had this time. -/
private def By (lim : Limits) (all : List Happening) (token : UserActivation) (time : Instant) : Prop :=
  ∃ before action later, all = before ++ action :: later ∧
    ((∃ e, action = .input e ∧ genuine e = true ∧
        ((State.history lim before).observe e).2 = some token) ∨
     (∃ cause, action = .choice cause ∧ (cause = .mouse ∨ cause = .key) ∧
        ((State.history lim before).choose cause).2 = some token)) ∧
    (State.history lim before).now = time

private theorem issued (lim : Limits) (all : List Happening) (token : UserActivation) (time : Instant)
    (h : (State.history lim all).Recorded token time) : By lim all token time := by
  suffices aux : ∀ rev : List Happening, (State.history lim rev.reverse).Recorded token time →
      By lim rev.reverse token time by simpa using aux all.reverse (by simpa using h)
  intro rev
  induction rev with
  | nil => exact fun h => absurd h (State.initial_empty token time)
  | cons a rev ih =>
    rw [List.reverse_cons]
    intro h
    have step : ((State.history lim rev.reverse).after lim a).Recorded token time := by
      simpa only [State.history,List.foldl_append,List.foldl_cons,List.foldl_nil] using h
    have old (h : (State.history lim rev.reverse).Recorded token time) :
        By lim (rev.reverse ++ [a]) token time := by
      obtain ⟨before,action,later,eq,rest⟩ := ih h
      exact ⟨before,action,later ++ [a],by simp [eq],rest⟩
    cases a with
    | clock t => exact old (State.tick_recorded _ lim t step)
    | input e =>
      rcases State.observe_recorded _ e step with h | ⟨g,m,t⟩
      · exact old h
      · exact ⟨rev.reverse,_,[],rfl,.inl ⟨e,rfl,g,m⟩,t.symm⟩
    | choice c =>
      rcases State.choose_recorded _ c step with h | ⟨g,m,t⟩
      · exact old h
      · exact ⟨rev.reverse,_,[],rfl,.inr ⟨c,rfl,ofUser g,m⟩,t.symm⟩

/-- Every guarded command follows an action of the user, in the window or in the menu (C-1). -/
theorem menu_activation_trace : Spec.menu_activation_trace := by
  intro μ ε lim all cmd token op h
  obtain ⟨guarded,accepted⟩ := Cmd.execute_checked lim _ cmd token op h
  obtain ⟨time,recorded,start,deadline⟩ := (State.accepts_iff _ _ _).mp accepted
  obtain ⟨before,action,later,eq,who,rfl⟩ := issued lim all token time recorded
  exact ⟨guarded,clocked lim all,before,action,later,eq,who,start,deadline⟩

end LeanGtk.Proofs
