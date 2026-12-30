import LeanGtk.Spec.Correctness.ScaleResize
import LeanGtk.Proofs.Correctness.ScaleReport
import LeanGtk.Proofs.Correctness.WindowRuntime
import LeanGtk.Proofs.Correctness.WindowSubs

/-! # Proofs of `LeanGtk.Spec.Correctness.ScaleResize`

`Runtime.receive_scale`, beside the code, says what an input with a scale does. -/

namespace LeanGtk.Proofs

open LeanGtk.Windows WindowRoster

variable {σ μ ε ρ : Type} {lim : Limits}

private theorem sizeNews_eq (subs : List (Sub μ)) (old new : Constraints) :
    Runtime.sizeNews subs old new = Spec.resizeNews subs old new := by
  unfold Runtime.sizeNews Spec.resizeNews
  cases h : Runtime.extent new with
  | none => simp
  | some size =>
    by_cases same : Runtime.extent old = some size
    · simp [same]
    · have other : (some size == Runtime.extent old) = false := by
        simpa using fun h => same h.symm
      simp only [other,same,↓reduceIte,Bool.false_eq_true,Route.subscribed]
      refine congrArg (List.filterMap · subs) (funext fun x => ?_)
      cases x <;> rfl

/-- `Runtime.receive_scale` with the queue written out. -/
theorem scale_resize_messages : Spec.scale_resize_messages := by
  intro σ μ ε ρ lim mode p s value cs input told drawn
  obtain ⟨eq,w,h,geometry⟩ := Runtime.receive_scale mode p s value cs .grid
  refine ⟨?_,?_,?_,?_,w,h,geometry⟩
  · rw [← sizeNews_eq]
    refine (congrArg (fun o : Host.Output μ lim => o.state.queue.items.toList ++ o.retry) eq).trans ?_
    exact Host.offer_order s.dispatchHost _
  · exact congrArg (fun o : Host.Output μ lim => o.state.route) eq
  · exact congrArg (fun o : Host.Output μ lim => o.events) eq
  · exact congrArg (fun o : Host.Output μ lim => o.errors) eq

private theorem deliver_all (session : Lifecycle.Session μ) (xs : List μ) :
    (xs.map fun m => ({message := m} : Host.Pending μ)).filterMap (Host.Pending.deliver session) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.filterMap_cons,ih]
    rfl

/-- A published step has emptied the queue, and what it leaves is known from `scale_report_messages`. -/
theorem scale_resize_order : Spec.scale_resize_order := by
  intro σ μ ε ρ lim mode p s value cs input drawn next out shown empty
  have messages := (scale_resize_messages σ μ ε ρ lim mode p s value cs).1
  obtain ⟨settled,_⟩ := Runtime.publish_snapshot mode p _ _ shown
  simp only [Bool.and_eq_true,List.isEmpty_iff,Array.isEmpty_iff] at settled
  have all := (Host.drain_order (Runtime.receiveInput p s input).state).1
  rw [show (Host.drain (Runtime.receiveInput p s input).state).state.queue.items = #[] from settled.2,
    List.append_nil] at all
  rw [settled.1,List.append_nil,empty] at messages
  refine ⟨?_,?_,fun other => ?_⟩
  · show (Host.drain (Runtime.receiveInput p s input).state).items.toList.filterMap _ = _
    rw [all]
    refine (congrArg (List.filterMap _) messages).trans ?_
    exact deliver_all _ _
  · exact Runtime.publish_model mode p _ _
  · obtain ⟨_,root,_,queue⟩ := (scale_report_messages μ lim mode).1 σ ε ρ p s input cs shown
    have scale := ((scale_report_view).1 σ μ ε ρ lim mode p s input cs shown).1
    have kept := Runtime.update_told mode p s (Runtime.receiveInput p s input) cs input .grid
    rw [kept.1,← scale] at queue
    have news : (s.reported == some next.cfg.context.scale) = false := by simpa using other
    rw [show ((Runtime.stepWith mode p s input cs).1.cfg.context.scale) = next.cfg.context.scale from rfl,
      news,Bool.and_false] at queue
    show _ <+: _
    rw [queue]
    exact List.prefix_append ..

private theorem heard_mine (key : WindowKey) (subs : List (Sub μ)) {β : Type} (f : Sub μ → Option β) :
    ((subs.filter (·.heard (· == key))).map Sub.bare).filterMap f =
      subs.flatMap fun s => if s.heard (· == key) then [s.bare].filterMap f else [] := by
  induction subs with
  | nil => rfl
  | cons s ss ih =>
    rw [List.flatMap_cons,← ih,List.filter_cons]
    split
    · rw [List.map_cons,← List.singleton_append,List.filterMap_append]
    · rfl

/-- The step gives this window the only turn, and `window_subs_events` says what it hears. -/
theorem scale_resize_window : Spec.scale_resize_window := by
  refine ⟨?_,?_⟩
  · intro σ μ ε ρ lim mode p m next o value out ok
    obtain ⟨_,t,errors,accepted,rfl,rfl⟩ := step_ok ok
    exact resume_owner mode p (accept_addressed accepted rfl).1
  · intro μ key subs old new mine list mem
    simp only [← sizeNews_eq,Runtime.sizeNews]
    have same (e : Event) : Route.subscribed list e none = Route.subscribed mine e none := by
      obtain ⟨many,one,_⟩ := window_subs_events μ key subs e none
      have here : Route.subscribed mine e none = subs.flatMap fun s =>
          if s.heard (· == key) then Route.subscribed [s.bare] e none else [] := by
        unfold Route.subscribed
        split
        · simp
        · exact heard_mine key subs _
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl
      · exact many.trans here.symm
      · exact one.trans here.symm
    simp only [same]

private theorem restored_eq (s : Runtime.State σ μ lim) : s.restoredNews =
    match s.beforeScale with
      | some old => if old.scale = s.cfg.context.scale then []
        else Spec.resizeNews s.subscriptions s.cfg.context.constraints old.constraints
      | none => [] := by
  unfold Runtime.State.restoredNews
  cases s.beforeScale with
  | none => rfl
  | some old => simp only [beq_iff_eq,sizeNews_eq]

/-- Every way to fail ends in `Runtime.State.keepView`. -/
theorem scale_resize_failed : Spec.scale_resize_failed := by
  intro μ lim back
  have kept {σ : Type} (s : Runtime.State σ μ lim) : back s s.keepView := by
    refine ⟨rfl,rfl,rfl,[],fun _ => ⟨rfl,rfl⟩,?_⟩
    refine (Host.offer_order s.host _).trans ?_
    rw [restored_eq,List.append_nil]
    rfl
  have same {σ : Type} {s : Runtime.State σ μ lim} {post : Runtime.Publication σ μ lim}
      (h : Runtime.Failed s post) : back s post := by
    obtain ⟨cfg,scale,_,_,_,order⟩ := kept s
    obtain ⟨more,waits⟩ := h.waits
    refine ⟨(congrArg (·.context) h.cfg).trans cfg,h.scale.trans scale,h.picture,more,fun stays => ?_,?_⟩
    · obtain ⟨front,queue,retry⟩ := h.kept stays
      rw [queue,retry] at waits
      exact ⟨List.append_cancel_left (waits.trans (List.append_nil _).symm),front⟩
    · rw [← waits]
      refine congrArg (· ++ more) ((Host.offer_order s.host _).trans ?_)
      rw [restored_eq]
      rfl
  exact ⟨fun σ ε ρ mode p incoming w retry queue closed closing due failed =>
      same (Runtime.publish_failed mode p incoming w retry queue closed closing due failed),
    fun mode s w subs queue closed closing due failed =>
      same (Runtime.publishWindow_failed mode s w subs queue closed closing due failed),
    fun _ => kept⟩

private theorem deaf_news (subs : List (Sub μ)) (deaf : ∀ f, Sub.windowEvents f ∉ subs)
    (old new : Constraints) : Runtime.sizeNews subs old new = [] := by
  rw [sizeNews_eq]
  unfold Spec.resizeNews
  split
  · split
    · rfl
    · refine List.filterMap_eq_nil_iff.mpr fun x mem => ?_
      cases x <;> first | rfl | exact absurd mem (deaf _)
  · rfl

/-- Without news `Runtime.State.heed` returns its input. -/
theorem scale_resize_plain : Spec.scale_resize_plain := by
  intro σ μ ε ρ lim p s deaf
  refine ⟨fun e plain => ?_,fun plain => ?_⟩
  · have : s.heed e = e := by
      cases e with
      | scale value =>
        rcases plain with none | same
        · exact Runtime.heed_silent s value fun _ => deaf_news _ none _ _
        · exact Runtime.heed_same s (same value rfl)
      | _ => rfl
    unfold Runtime.receiveInput
    rw [this]
  · have : s.restoredNews = [] := by
      unfold Runtime.State.restoredNews
      rcases plain with none | same
      · split
        · rfl
        · split
          · rfl
          · exact deaf_news _ none _ _
      · split
        · rfl
        · rename_i old eq
          simp [same old eq]
    unfold Runtime.State.keepView
    rw [this,Host.enqueue_nil]
    rfl

end LeanGtk.Proofs
