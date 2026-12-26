import LeanGtk.Spec.Correctness.ScaleReport

/-! # Proofs of `LeanGtk.Spec.Correctness.ScaleReport`

What a publication tells is `Runtime.Told`, proved beside the code in `App/Runtime.lean`. -/

namespace LeanGtk.Proofs

open LeanGtk.Windows WindowRoster

variable {σ μ ε ρ : Type} {lim : Limits}

-- A state with a published view was drawn with an empty queue.
private theorem step_told (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (s : Runtime.State σ μ lim)
    (e : HostInput μ ρ) (cs : List (Cmd μ ε)) (h : (Runtime.stepWith mode p s e cs).2.published = true) :
    let drawn := (Runtime.update mode p s (Runtime.receiveInput p s e) cs e).state
    let r := Runtime.stepWith mode p s e cs
    r.1.cfg.context.scale = drawn.cfg.context.scale ∧ r.1.front.isSome ∧
    r.1.reported = (if Route.hearsScale r.1.subscriptions then some drawn.cfg.context.scale else none) ∧
    ∃ root, r.1.host.route.root = some root ∧ r.1.host.queue.items.toList ++ r.2.retry =
      (drawn.scaleNews r.1.subscriptions).map ({message := ·}) ++ drawn.lifecycleNews r.1.subscriptions root := by
  intro drawn r
  have h : (Runtime.publish mode p (Runtime.receiveInput p s e)
    (Runtime.update mode p s (Runtime.receiveInput p s e) cs e)).published = true := h
  have told := Runtime.publish_told mode p _ (Runtime.update mode p s (Runtime.receiveInput p s e) cs e) h
  have subs := Runtime.publish_subs mode p (Runtime.receiveInput p s e)
    (Runtime.update mode p s (Runtime.receiveInput p s e) cs e)
  have model := Runtime.publish_model mode p (Runtime.receiveInput p s e)
    (Runtime.update mode p s (Runtime.receiveInput p s e) cs e)
  dsimp only at subs
  rw [ite_eq_left h,model] at subs
  rw [← subs] at told
  have settled := (Runtime.publish_snapshot mode p _ _ h).1
  simp only [Bool.and_eq_true,Array.isEmpty_iff] at settled
  obtain ⟨root,there,queue⟩ := told.queue
  rw [settled.2] at queue
  exact ⟨told.scale,told.front,told.reported,root,there,queue⟩

private theorem window_told (mode : Runtime.Mode μ) (s : Runtime.State Unit μ lim) (w : WindowSpec μ)
    (subs : List (Sub μ)) (h : (Runtime.publishWindow mode s w subs).published = true) :
    let post := Runtime.publishWindow mode s w subs
    post.state.cfg.context.scale = s.cfg.context.scale ∧
    post.state.reported = (if Route.hearsScale post.state.subscriptions then some s.cfg.context.scale else none) ∧
    ∃ root, post.state.host.route.root = some root ∧ post.state.host.queue.items.toList ++ post.retry =
      (s.scaleNews post.state.subscriptions).map ({message := ·}) ++
        s.lifecycleNews post.state.subscriptions root := by
  intro post
  have told := Runtime.publishWindow_told mode s w subs h
  have installed := Runtime.publishWindow_subs mode s w subs
  dsimp only at installed
  rw [ite_eq_left h] at installed
  rw [← installed] at told
  obtain ⟨root,there,queue⟩ := told.queue
  rw [Runtime.publishWindow_settled mode s w subs h] at queue
  exact ⟨told.scale,told.reported,root,there,queue⟩

/-- The view is built and painted with the context whose scale is told. -/
theorem scale_report_view : Spec.scale_report_view := by
  refine ⟨?_,?_⟩
  · intro σ μ ε ρ lim mode p s e cs drawn next out h
    obtain ⟨_,view,a,built,prepared,_,_,_,_,_,_,_,b,front,_,surface,_⟩ :=
      Runtime.publish_snapshot mode p _ _ h
    exact ⟨(step_told mode p s e cs h).1,view,a,b,built,prepared,front,surface⟩
  · intro μ lim mode s w subs post h
    have scale := (window_told mode s w subs h).1
    obtain ⟨view⟩ := Runtime.publishWindow_frame mode s w subs h
    exact ⟨scale,view,view.scale.trans scale.symm⟩

private theorem news_map (s : Runtime.State σ μ lim) (subs : List (Sub μ)) :
    (s.scaleNews subs).map (fun m => ({message := m} : Host.Pending μ)) =
      if s.front.isSome && s.reported == some s.cfg.context.scale then []
      else (Route.scale subs s.cfg.context.scale).map ({message := ·}) := by
  unfold Runtime.State.scaleNews
  split <;> rfl

/-- `Runtime.Told`, with the queue empty before. -/
theorem scale_report_messages : Spec.scale_report_messages := by
  intro μ lim mode exact'
  refine ⟨?_,?_⟩
  · intro σ ε ρ p s e cs r h
    obtain ⟨_,_,reported,root,there,queue⟩ := step_told mode p s e cs h
    rw [news_map] at queue
    exact ⟨reported,root,there,queue⟩
  · intro s w subs post h
    obtain ⟨_,reported,root,there,queue⟩ := window_told mode s w subs h
    rw [news_map] at queue
    exact ⟨reported,root,there,queue⟩

/-- Without a view before, the scale is news. -/
theorem scale_report_first : Spec.scale_report_first := by
  intro μ lim mode told
  have one (σ ε ρ : Type) (p : Program σ μ ε ρ) (s : Runtime.State σ μ lim) (e : HostInput μ ρ)
      (cs : List (Cmd μ ε)) (new : s.front = none)
      (h : (Runtime.stepWith mode p s e cs).2.published = true) :
      told (Runtime.stepWith mode p s e cs).1 (Runtime.stepWith mode p s e cs).2.retry := by
    obtain ⟨scale,_,_,root,_,queue⟩ := step_told mode p s e cs h
    have front := (Runtime.update_told mode p s (Runtime.receiveInput p s e) cs e .grid).2.trans new
    rw [news_map,front] at queue
    show _ <+: _
    rw [queue,scale]
    exact List.prefix_append ..
  refine ⟨?_,one,?_⟩
  · intro σ ε ρ p cfg r h
    exact one _ _ _ p _ _ _ rfl h
  · intro s w subs new post h
    obtain ⟨scale,_,root,_,queue⟩ := window_told mode s w subs h
    rw [news_map,new] at queue
    show _ <+: _
    rw [queue,scale]
    exact List.prefix_append ..

/-- A told scale is remembered with the view, and an update changes neither. -/
theorem scale_report_once : Spec.scale_report_once := by
  refine ⟨?_,?_⟩
  · intro σ μ ε ρ lim mode p s e cs drawn r
    have kept := Runtime.update_told mode p s (Runtime.receiveInput p s e) cs e .grid
    split
    · rename_i h
      obtain ⟨scale,front,reported,root,there,queue⟩ := step_told mode p s e cs h
      refine ⟨front,fun hears => ?_,fun shown same => ⟨root,there,?_⟩⟩
      · rw [show r.1.reported = _ from reported,ite_eq_left hears,scale]
      · rw [news_map,kept.1,kept.2,shown,same,scale] at queue
        simpa using queue
    · rename_i h
      have := Runtime.publish_untold mode p (Runtime.receiveInput p s e)
        (Runtime.update mode p s (Runtime.receiveInput p s e) cs e) (Bool.not_eq_true _ ▸ h)
      dsimp only at this
      rwa [kept.1,kept.2] at this
  · intro μ lim mode s w subs post h shown same
    obtain ⟨scale,_,root,there,queue⟩ := window_told mode s w subs h
    refine ⟨root,there,?_⟩
    rw [news_map,shown,same,scale] at queue
    simpa using queue

/-- Entry by entry: a resolved entry is the bare one, or one that is read by nobody. -/
theorem scale_report_window : Spec.scale_report_window := by
  intro μ key subs mine list mem
  -- Any reader of single entries that ignores the application's sources and wrappers.
  have read {β : Type} (f : Sub μ → Option β)
      (deaf : ∀ s : Sub μ, (s.shared || s.wrapped) = true → f s = none) :
      list.filterMap f = mine.filterMap f := by
    have entry (s : Sub μ) : f (s.within (· == key)) =
        if s.heard (· == key) then f s.bare else none := by
      unfold Sub.within
      by_cases h : s.heard (· == key) = true
      · simp only [h,Bool.or_true,↓reduceIte]
      · simp only [h,Bool.or_false,Bool.false_eq_true,↓reduceIte]
        split
        · rename_i shared
          exact deaf _ (by simp [shared])
        · refine deaf _ ?_
          cases s <;> first | exact absurd rfl h | exact Bool.or_true _
    have right : mine.filterMap f = subs.filterMap fun s => f (s.within (· == key)) := by
      simp only [mine,List.filterMap_map,List.filterMap_filter]
      exact congrArg (List.filterMap · subs) (funext fun s => (entry s).symm)
    rw [right]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · unfold windowSubs
      rw [List.filterMap_filterMap]
      refine congrArg (List.filterMap · subs) (funext fun s => ?_)
      generalize s.within (· == key) = x
      cases x <;> first | rfl | exact (deaf _ rfl).symm
    · rw [Sub.resolve_eq,List.filterMap_map]
      rfl
  have scale (value : Scale) : Route.scale list value = Route.scale mine value :=
    read _ fun s h => by cases s <;> first | rfl | contradiction
  refine ⟨scale,?_,fun on => read _ fun s h => by cases s <;> first | rfl | contradiction⟩
  have hears (xs : List (Sub μ)) : Route.hearsScale xs = !(Route.scale xs .one).isEmpty := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      unfold Route.hearsScale Route.scale at *
      rw [List.any_cons,ih,List.filterMap_cons]
      cases x <;> rfl
  rw [hears,hears,scale]

/-- Each reader looks at single entries and skips the new ones. -/
theorem scale_report_plain : Spec.scale_report_plain := by
  intro μ subs isNew
  refine ⟨fun plain => ?_,?_⟩
  · have scale (value : Scale) : Route.scale subs value = [] :=
      List.filterMap_eq_nil_iff.mpr fun x mem => by
        have := plain x mem
        cases x <;> first | rfl | contradiction
    refine ⟨scale,fun on => List.filterMap_eq_nil_iff.mpr fun x mem => ?_,fun σ lim s => ?_⟩
    · have := plain x mem
      cases x <;> first | rfl | contradiction
    · have none : s.scaleNews subs = [] := by
        unfold Runtime.State.scaleNews
        split
        · rfl
        · exact scale _
      refine ⟨none,by rw [none]; exact Host.enqueue_nil _,?_⟩
      unfold Route.hearsScale
      rw [List.any_eq_false]
      intro x mem
      have := plain x mem
      cases x <;> first | exact Bool.false_ne_true | contradiction
  · intro rest
    have read {β : Type} (f : Sub μ → Option β) (deaf : ∀ x, isNew x = true → f x = none) :
        subs.filterMap f = rest.filterMap f := by
      simp only [rest,List.filterMap_filter]
      refine congrArg (List.filterMap · subs) (funext fun x => ?_)
      cases h : isNew x
      · rfl
      · exact deaf x h
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro e token
      unfold Route.subscribed
      split
      · rfl
      · exact read _ fun x h => by cases x <;> first | rfl | contradiction
    · exact fun info => read _ fun x h => by cases x <;> first | rfl | contradiction
    · exact fun look => read _ fun x h => by cases x <;> first | rfl | contradiction
    · have flat (xs : List (Sub μ)) (n : Nat) :
          (((xs.zipIdx n).filterMap fun
            | (.every interval msg,i) => some (i,interval,msg)
            | _ => none).map Prod.snd : List (Duration × μ)) =
          xs.filterMap fun | .every interval msg => some (interval,msg) | _ => none := by
        induction xs generalizing n with
        | nil => rfl
        | cons x xs ih =>
          rw [List.zipIdx_cons,List.filterMap_cons,List.filterMap_cons]
          cases x <;> simp [ih]
      exact (flat subs 0).trans (Eq.trans
        (read _ fun x h => by cases x <;> first | rfl | contradiction) (flat rest 0).symm)
    · simp only [Host.animation,rest,List.any_filter]
      refine congrArg (subs.any ·) (funext fun x => ?_)
      cases x <;> rfl

/-- The input is a retry of ready messages, which routing never sees. -/
theorem scale_report_full_screen : Spec.scale_report_full_screen :=
  fun _ _ _ _ _ _ s _ => ⟨Host.offer_order s.dispatchHost _,rfl,rfl,rfl⟩

end LeanGtk.Proofs
