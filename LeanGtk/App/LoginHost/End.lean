import LeanGtk.App.LoginHost.Update

/-! # The end of a window, a view that is given up and the next wake-up, in two runs
(Plan.md §4.9 X-6, §4.11 C-5, review/PLAN.md §4b.host)

No running code uses this module. -/

namespace LeanGtk

variable {σ μ : Type} {lim : Limits}

namespace Runtime

/-- **Two publications** that nobody can tell apart. (`Publication.Alike` of `App/Runtime.lean` compares the pictures alone.) -/
structure Publication.Related (r : μ → μ → Prop) (x y : Publication σ μ lim) : Prop where
  state : x.state.Alike r y.state
  retry : Pairs (Host.Pending.Alike r) x.retry y.retry
  rest : {x with state := y.state,retry := []} = {y with retry := []}

variable {r : μ → μ → Prop} {s t : State σ μ lim}

/-- **`State.rollbackScale`** -/
theorem rollbackScale_alike (same : s.Alike r t) : s.rollbackScale.Alike r t.rollbackScale := by
  refine ⟨same.host,same.tree,?_⟩
  exact congrArg State.rollbackScale same.rest

/-- **`Runtime.shutdown`**: a window ends. -/
theorem shutdown_alike [Unicode.LineEndsAlone] (refl : ∀ m, r m m) (same : s.Alike r t) (quiet : s.cfg.host.Discreet [])
    (ready : s.host.route.Ready (Route.Speaks lim r)) (every : t.host.route.Every (Route.Speaks lim r)) :
    (shutdown s).Related r (shutdown t) := by
  have cfg : s.cfg = t.cfg := same.part (·.cfg)
  have out := Host.close_alike refl quiet same.host ready every
  unfold shutdown
  dsimp only
  rw [← cfg]
  refine ⟨⟨out.state,rfl,?_⟩,out.retry,?_⟩
  · have back := (rollbackScale_alike same).rest
    dsimp only
    conv => lhs; rw [back]
  · dsimp only
    rw [out.errors,out.cancelTasks]

/-- **`State.keepView`**: the view on the screen stays. -/
theorem keepView_alike (refl : ∀ m, r m m) (same : s.Alike r t) : s.keepView.Related r t.keepView := by
  have news : s.restoredNews = t.restoredNews := same.part (·.restoredNews)
  have told := Host.enqueue_alike same.host (.refl refl t.restoredNews)
  unfold State.keepView
  dsimp only
  rw [news]
  refine ⟨⟨told.state,same.tree,?_⟩,told.retry,rfl⟩
  have back := (rollbackScale_alike same).rest
  dsimp only
  conv => lhs; rw [back]

/-- **`Runtime.schedule`**: both windows want to be woken at the same time. -/
theorem schedule_alike (same : s.Alike r t) {xs ys : List (Host.Pending μ)} (retry : Pairs (Host.Pending.Alike r) xs ys) :
    schedule s xs = schedule t ys := by
  have none : xs.isEmpty = ys.isEmpty := by
    rw [Bool.eq_iff_iff,List.isEmpty_iff_length_eq_zero,List.isEmpty_iff_length_eq_zero,retry.1]
  unfold schedule
  rw [none,show s.cfg = t.cfg from same.part (·.cfg),show s.subscriptions = t.subscriptions from same.part (·.subscriptions),
    show s.animation = t.animation from same.part (·.animation),show s.transitions = t.transitions from same.part (·.transitions),
    show s.dirty = t.dirty from same.part (·.dirty),Host.plan_alike _ _ same.host (Route.deadline_alike same.host.route)]

end Runtime
end LeanGtk
