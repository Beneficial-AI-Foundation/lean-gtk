import LeanGtk.Spec.Correctness.WindowSubs

/-! # Proofs of `LeanGtk.Spec.Correctness.WindowSubs`

The invariant of the window runtime is `Windows.heard_kept`, beside the code. -/

namespace LeanGtk.Proofs

open LeanGtk.Windows WindowRoster

variable {μ : Type}

/-- The shortcut of `Sub.resolve`, and a filter that only removes the application's sources. -/
theorem window_subs_plain : Spec.window_subs_plain :=
  fun _ _ plain => ⟨fun here => Sub.resolve_plain here plain,fun key => windowSubs_plain key plain⟩

private theorem subscribed_cons (s : Sub μ) (ss : List (Sub μ)) (e : Event)
    (token : Option UserActivation) : Route.subscribed (s :: ss) e token =
      Route.subscribed [s] e token ++ Route.subscribed ss e token := by
  unfold Route.subscribed
  split
  · rfl
  · simp only [List.filterMap_cons,List.filterMap_nil]
    split <;> rfl

private theorem subscribed_nil (e : Event) (token : Option UserActivation) :
    Route.subscribed ([] : List (Sub μ)) e token = [] := by
  simp [Route.subscribed]

-- Nobody reads an application's source or a wrapper as a subscription to input.
private theorem subscribed_other (s : Sub μ) (e : Event) (token : Option UserActivation)
    (h : (s.shared || s.wrapped) = true) : Route.subscribed [s] e token = [] := by
  unfold Route.subscribed
  split
  · rfl
  · cases s <;> first | rfl | contradiction

private theorem subscribed_within (key : WindowKey) (s : Sub μ) (e : Event)
    (token : Option UserActivation) : Route.subscribed [s.within (· == key)] e token =
      if s.heard (· == key) then Route.subscribed [s.bare] e token else [] := by
  unfold Sub.within
  by_cases h : s.heard (· == key) = true
  · simp only [h,Bool.or_true,↓reduceIte]
  · simp only [h,Bool.or_false,Bool.false_eq_true,↓reduceIte]
    split
    · rename_i shared
      exact subscribed_other _ _ _ (by simp [shared])
    · refine subscribed_other _ _ _ ?_
      cases s <;> first | exact absurd rfl h | exact Bool.or_true _

/-- Entry by entry, along the list. -/
theorem window_subs_events : Spec.window_subs_events := by
  intro μ key subs e token
  refine ⟨?_,?_,?_⟩
  · induction subs with
    | nil => exact subscribed_nil ..
    | cons s ss ih =>
      rw [List.flatMap_cons,← ih,← subscribed_within]
      unfold windowSubs
      rw [List.filterMap_cons]
      generalize s.within (· == key) = x
      cases x
      case rawKeys | windowEvents | activated | scale | fullScreen | commands => exact subscribed_cons ..
      all_goals rw [subscribed_other _ _ _ rfl]; rfl
  · rw [Sub.resolve_eq]
    induction subs with
    | nil => exact subscribed_nil ..
    | cons s ss ih => rw [List.map_cons,subscribed_cons,List.flatMap_cons,ih,subscribed_within]
  · intro other sub ne
    simp [Sub.heard,ne]

/-- The invariant, and the drawn windows of a turn. -/
theorem window_subs_installed : Spec.window_subs_installed := by
  intro σ μ ε ρ lim mode p
  refine ⟨(heard_kept mode p).1,fun m => ⟨(heard_kept mode p).2 m,?_⟩⟩
  obtain ⟨_,drawn,latest⟩ := resume_heard mode p m
  exact ⟨drawn,fun some go changed key => by rw [latest some go changed,windowSubs_resolve]⟩

/-- One step is an update, which keeps the list, and a publication. -/
theorem window_subs_single : Spec.window_subs_single := by
  intro σ μ ε ρ lim mode p s e commands
  have := Runtime.publish_subs mode p (Runtime.receiveInput p s e)
    (Runtime.update mode p s (Runtime.receiveInput p s e) commands e)
  rw [Runtime.update_subs] at this
  exact this

/-- Both installed lists have a `.windowEvents` exactly when one of the program hears the window. -/
theorem window_subs_close : Spec.window_subs_close := by
  intro σ μ lim key subs s e raw kept installed
  have one (x : Sub μ) : (x.within (· == key) matches .windowEvents _) =
      (x.heard (· == key) && x.bare matches .windowEvents _) := by
    unfold Sub.within
    by_cases h : x.heard (· == key) = true
    · simp only [h,Bool.or_true,↓reduceIte,Bool.true_and]
    · by_cases shared : x.bare.shared = true
      · simp only [h,shared,Bool.true_or,Bool.false_and,↓reduceIte]
        generalize x.bare = y at shared
        cases y <;> first | rfl | contradiction
      · simp only [h,shared,Bool.or_false,Bool.false_and,Bool.false_eq_true,↓reduceIte]
        cases x <;> first | rfl | exact absurd rfl h
  have both : (s.subscriptions.any fun | .windowEvents _ => true | _ => false) = kept := by
    rcases installed with eq | eq
    · rw [eq]
      show _ = subs.any _
      clear eq kept
      induction subs with
      | nil => rfl
      | cons x xs ih =>
        rw [List.any_cons,← ih]
        refine Eq.trans ?_ (congrArg (· || _) (one x))
        unfold windowSubs
        rw [List.filterMap_cons]
        generalize x.within (· == key) = y
        cases y <;> rfl
    · rw [eq,Sub.resolve_eq,List.any_map]
      exact congrArg (subs.any ·) (funext one)
  unfold Runtime.window
  rw [raw]
  exact congrArg (fun b => s.closing || !b) both

-- Resolving leaves an application's source exactly where one is under the wrappers.
private theorem within_cases (here : WindowKey → Bool) (s : Sub μ) :
    s.within here = s.bare ∨ (s.bare.shared = false ∧ (s.within here).shared = false) := by
  unfold Sub.within
  split
  · exact .inl rfl
  · rename_i h
    simp only [Bool.or_eq_true,not_or,Bool.not_eq_true] at h
    refine .inr ⟨h.1,?_⟩
    cases s <;> first | rfl | exact h.1

/-- Every place of the list has the same source of the application, or on both sides none. -/
theorem window_subs_periodic : Spec.window_subs_periodic := by
  intro μ lim here subs resolved bare
  have eq : resolved = subs.map (Sub.within here) := Sub.resolve_eq here subs
  have pick {β : Type} (f : Sub μ → Option β) (none : ∀ s, s.shared = false → f s = Option.none)
      (s : Sub μ) : f (s.within here) = f s.bare := by
    rcases within_cases here s with h | ⟨a,b⟩
    · rw [h]
    · rw [none _ a,none _ b]
  have periodic : Route.periodic resolved = Route.periodic bare := by
    rw [eq]
    unfold Route.periodic
    simp only [bare,List.zipIdx_map,List.filterMap_map]
    refine congrArg (List.filterMap · _) (funext fun x => ?_)
    exact pick (fun s => match (s,x.2) with
      | (.every d m,i) => some (i,d,m)
      | _ => none) (fun s h => by cases s <;> first | rfl | contradiction) x.1
  have frames (info) : Route.frames resolved info = Route.frames bare info := by
    rw [eq]
    simp only [Route.frames,bare,List.filterMap_map]
    exact congrArg (List.filterMap · _) (funext fun s =>
      pick (fun | .frames f => some (f info) | _ => none) (fun s h => by cases s <;> first | rfl | contradiction) s)
  have retain (t : Scheduler.Timer μ) : Host.retain resolved t = Host.retain bare t := by
    unfold Host.retain
    split
    · rfl
    · rename_i i d _
      rw [eq,List.getElem?_map,List.getElem?_map]
      cases subs[i]? with
      | none => rfl
      | some s =>
        exact pick (fun s => match some s with
          | some (.every period m) => if d == max 1 period then some {t with message := m} else none
          | _ => none) (fun s h => by cases s <;> first | rfl | contradiction) s
  refine ⟨periodic,frames,?_,?_,?_⟩
  · intro look
    rw [eq]
    simp only [Route.appearance,bare,List.filterMap_map]
    exact congrArg (List.filterMap · _) (funext fun s =>
      pick (fun | .appearance f => some (f look) | _ => none) (fun s h => by cases s <;> first | rfl | contradiction) s)
  · rw [eq]
    simp only [Host.animation,bare,List.any_map]
    refine congrArg (subs.any ·) (funext fun s => ?_)
    have := pick (fun s => match s with | .frames _ => some () | _ => none)
      (fun s h => by cases s <;> first | rfl | contradiction) s
    dsimp only [Function.comp_apply] at this ⊢
    generalize s.within here = x at *
    generalize s.bare = y at *
    cases x <;> cases y <;> first | rfl | contradiction
  · intro timers now
    have same : Host.retain resolved = Host.retain bare := funext retain
    unfold Host.reconcile
    simp only [same,periodic]

end LeanGtk.Proofs
