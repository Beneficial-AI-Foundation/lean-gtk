import LeanGtk.Spec.Correctness.LateEffects

/-! # Effects that the host answers later (Plan.md §3.3–4, §4.11 C-2; docs/requests-plan.md §5.6) -/

namespace LeanGtk.Proofs
open Backend.Jobs Spec.LateEffects

variable {κ μ ε ρ τ α : Type} {lim : Limits}

private theorem over {k : LimitKind} {n : Nat} (h : lim.get k < n) :
    lim.check k n = .error (.limitExceeded k n (lim.get k)) := by
  simp [Limits.check,Nat.not_le.mpr h]

private theorem fits {k : LimitKind} {n : Nat} (h : n ≤ lim.get k) : lim.check k n = .ok () :=
  (Limits.check_eq_ok_iff ..).mpr h

/-- The registry counts the effect replies as `answers` lists them. -/
private theorem size_eq (s : State κ μ ρ τ lim) :
    (s.queued.countP fun r => r.effect?.isSome) = (answers s).length := by
  rw [answers,List.length_filterMap_eq_countP]

private theorem issue_effect [BEq κ] (s : State κ μ ρ τ lim) (o : κ) (i : EffectId) (e : ε)
    (resume : State κ μ ρ τ lim → α) :
    s.issue (.effect o i e) resume =
      match lim.check .eventQueue (1 + s.waiting.length + (answers s).length) with
      | .error r => if s.deferred then match lim.check .eventQueue (1 + (answers s).length) with
          | .error full => .error full
          | .ok _ => .ok (.ready (resume ((s.refuse r).answer o i (.now none))))
        else .error r
      | .ok _ => .ok (.effect (late := some (i,fun _ => resume (s.answer o i .later))) e
          fun reply => resume (s.answer o i (.now reply))) := by
  rw [← size_eq]
  simp only [State.issue,State.waiting,State.queued,State.deferred]
  split
  · rename_i h
    rw [h]
    simp only
    by_cases d : s.deferred = true
    · simp only [State.deferred] at d
      simp only [d,Bool.not_true,Bool.false_eq_true,ite_true,ite_false]
      generalize lim.check _ (1 + List.countP _ _) = c
      cases c <;> rfl
    · simp only [State.deferred] at d
      simp only [d,Bool.not_false,ite_true]
      rfl
  · rename_i h; rw [h]; rfl

theorem late_effect_issue : Spec.late_effect_issue := by
  intro κ μ ε ρ τ α _ lim s o i e resume size
  refine ⟨fun h => ⟨s.answer o i,?_,fun _ => ⟨rfl,rfl⟩,rfl,rfl,rfl,?_⟩,fun h d => ?_,fun h room d => ?_⟩
  · rw [issue_effect,fits h]
  · intro a; cases a <;> exact ⟨rfl,rfl,rfl,rfl⟩
  · have full : lim.get .eventQueue < 1 + s.waiting.length + (answers s).length := by
      show lim.eventQueue < _; omega
    have more : lim.get .eventQueue < 1 + (answers s).length := by show lim.eventQueue < _; omega
    rw [issue_effect,over full,over more]
    simp only [d,ite_true]
    rfl
  · refine ⟨(s.refuse (.limitExceeded .eventQueue size lim.eventQueue)).answer o i (.now none),
      ?_,rfl,rfl,rfl,rfl,d,rfl⟩
    rw [issue_effect,over h,fits (show 1 + (answers s).length ≤ lim.eventQueue by omega)]
    simp only [d,ite_true]
    rfl

/-- The two outcomes of a late reply. -/
private theorem deliver (s : State κ μ ρ τ lim) (i : EffectId) (reply : Option ρ) :
    (∃ (before after : List (κ × EffectId)) (o : κ), s.waiting = before ++ (o,i) :: after ∧ (∀ x ∈ before, x.2 ≠ i) ∧
        (s.deliver i reply).waiting = before ++ after ∧
        (s.deliver i reply).queued = s.queued ++ [.effect o i reply] ∧
        (s.deliver i reply).refused = s.refused ∧ (s.deliver i reply).refusal = s.refusal) ∨
      ((∀ x ∈ s.waiting, x.2 ≠ i) ∧
        s.deliver i reply = s.refuse (.notFound "effect waiting for this late reply")) := by
  simp only [State.waiting,State.deliver]
  split
  · rename_i h
    exact .inr ⟨by simpa using h,rfl⟩
  · rename_i o j h
    obtain ⟨hj,before,after,hs,hb⟩ := List.find?_eq_some_iff_append.mp h
    have hj : j = i := by simpa using hj
    subst hj
    have hb : ∀ x ∈ before, x.2 ≠ j := by simpa using hb
    refine .inl ⟨before,after,o,hs,hb,?_,rfl,rfl,rfl⟩
    show List.eraseP _ _ = _
    rw [hs,List.eraseP_append_right _ (by simpa using hb)]
    simp

theorem late_effect_arrival : Spec.late_effect_arrival := by
  intro κ μ ε ρ τ α m _ lim s ops resume work
  refine ⟨fun h => ?_,fun fetch h => ?_,fun i reply => ?_⟩
  · simp only [work,State.arrive,perform,h]
  · simp only [work,State.arrive,perform,h]
    congr 1
    funext x
    cases x <;> rfl
  · have keep : (s.deliver i reply).handles = s.handles ∧
        (s.deliver i reply).deferred = s.deferred := by
      simp only [State.deliver]; split <;> exact ⟨rfl,rfl⟩
    refine ⟨keep.1,keep.2,?_⟩
    rcases deliver s i reply with h | ⟨h,e⟩
    · exact .inl h
    · rw [e]
      exact .inr ⟨h,rfl,rfl,rfl,rfl⟩

theorem late_effect_end : Spec.late_effect_end := by
  intro κ μ ε ρ τ lim s gone
  refine ⟨rfl,rfl,rfl,?_,fun m _ ops => rfl⟩
  simp [State.forget,State.awaiting]

/-- With this host a look at the tasks finds the first one, or nothing. -/
private theorem probe_host (handle : τ) (result : Option μ) (l : List EffectId)
    (active : List ((κ × TaskId) × τ)) (resume : Option ((κ × TaskId) × μ) → α) :
    ∃ r, (perform (ε := ε) (ρ := ρ) (host handle (result := result)) (.probe active resume)).run l =
      (resume r,l) := by
  cases result with
  | none =>
    refine ⟨none,?_⟩
    induction active with
    | nil => rfl
    | cons x xs ih => simpa [perform,host] using ih
  | some v =>
    cases active with
    | nil => exact ⟨none,rfl⟩
    | cons x xs => exact ⟨some (x.1,v),rfl⟩

/-- What every step without an effect leaves alone. -/
private structure Calm (s n : State κ μ ρ τ lim) : Prop where
  waiting : n.waiting = s.waiting
  answers : answers n = answers s
  refused : n.refused = s.refused

/-- A look at the tasks as a function of what it finds. -/
private theorem probe_eq [BEq κ] (s : State κ μ ρ τ lim) :
    ∃ after : Option ((κ × TaskId) × μ) → State κ μ ρ τ lim,
      (∀ (α : Type) (resume : State κ μ ρ τ lim → α),
        s.probe (ε := ε) resume = .probe s.handles fun x => resume (after x)) ∧
      after none = s ∧
      (∀ key msg, (s.handles.lookup key).isNone = true → after (some (key,msg)) = s) ∧
      ∀ key msg, ¬(s.handles.lookup key).isNone = true → ∃ n, after (some (key,msg)) = n ∧
        n.handles = s.handles.eraseP (·.1 == key) ∧
        n.queued = s.queued ++ [.task key.1 key.2 msg] ∧ n.waiting = s.waiting ∧
        n.deferred = s.deferred ∧ n.refused = s.refused ∧ n.refusal = s.refusal := by
  let after : Option ((κ × TaskId) × μ) → State κ μ ρ τ lim := fun x =>
    match s.probe (ε := ε) (id : State κ μ ρ τ lim → _) with
    | .probe _ f => f x
    | _ => s
  refine ⟨after,fun α resume => ?_,rfl,fun key msg h => ite_eq_left_of_eq_true _ _ (eq_true h),
    fun key msg h => ⟨_,ite_eq_right_of_eq_false _ _ (eq_false h),rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
  refine congrArg (Work.probe s.handles) (funext fun x => ?_)
  rcases x with _ | ⟨key,msg⟩
  · rfl
  · simp only [after,State.probe,Id.run]
    split <;> rfl

private theorem probe_step [BEq κ] (handle : τ) (r : Run κ μ ρ τ lim) (result : Option μ) :
    ∃ jobs, Run.step (ε := ε) handle r (.probe result) = {r with jobs} ∧
      Calm r.jobs jobs ∧
      (jobs.queued = r.jobs.queued ∨ ∃ o i x, jobs.queued = r.jobs.queued ++ [.task o i x]) := by
  obtain ⟨after,heq,h0,h1,h2⟩ := probe_eq (ε := ε) r.jobs
  obtain ⟨x,h⟩ := probe_host (ε := ε) (ρ := ρ) handle result r.later r.jobs.handles
    fun x => id (after x)
  refine ⟨after x,by simp only [Run.step,heq,h]; rfl,?_⟩
  rcases x with _ | ⟨key,msg⟩
  · rw [h0]; exact ⟨⟨rfl,rfl,rfl⟩,.inl rfl⟩
  · by_cases c : (r.jobs.handles.lookup key).isNone = true
    · rw [h1 key msg c]; exact ⟨⟨rfl,rfl,rfl⟩,.inl rfl⟩
    · obtain ⟨n,hn,_,hq,hw,_,hr,_⟩ := h2 key msg c
      rw [hn]
      exact ⟨⟨hw,by simp [answers,hq,Reply.effect?],hr⟩,.inr ⟨_,_,_,hq⟩⟩

/-- A cancellation reaches one state, with or without a handle to cancel. -/
private theorem cancel_eq [BEq κ] (s : State κ μ ρ τ lim) (o : κ) (i : TaskId) :
    ∃ n : State κ μ ρ τ lim, (∀ (α : Type) (resume : State κ μ ρ τ lim → α),
        s.issue (ε := ε) (.cancel o i) resume = match s.handles.lookup (o,i) with
          | none => .ok (.ready (resume n))
          | some h => .ok (.cancel h (resume n))) ∧
      n.handles = s.handles.eraseP (·.1 == (o,i)) ∧
      n.queued = s.queued.filter (fun x => x.task? != some (o,i)) ∧ n.waiting = s.waiting ∧
      n.deferred = s.deferred ∧ n.refused = s.refused ∧ n.refusal = s.refusal :=
  ⟨_,fun _ _ => rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem cancel_step [BEq κ] (handle : τ) (r : Run κ μ ρ τ lim) (o : κ) (i : TaskId)
    (answer : Answer ρ) :
    ∃ jobs, Run.step (ε := ε) handle r (.issue (.cancel o i) answer) = {r with jobs} ∧
      Calm r.jobs jobs ∧ jobs.queued = r.jobs.queued.filter fun x => x.task? != some (o,i) := by
  obtain ⟨n,h,_,hq,hw,_,hr,_⟩ := cancel_eq (ε := ε) r.jobs o i
  refine ⟨n,?_,⟨hw,?_,hr⟩,hq⟩
  · simp only [Run.step,h]
    cases r.jobs.handles.lookup (o,i) <;> rfl
  · rw [answers,answers,hq,List.filterMap_filter]
    congr 1
    funext x
    cases x with
    | effect => rfl
    | task => simp only [Reply.effect?,ite_self]

private theorem launch_step [BEq κ] (handle : τ) (r : Run κ μ ρ τ lim) (o : κ) (i : TaskId)
    (job : Task μ) (answer : Answer ρ) :
    ∃ jobs, Run.step (ε := ε) handle r (.issue (.launch o i job) answer) = {r with jobs} ∧
      Calm r.jobs jobs := by
  have shape : (∃ e, r.jobs.issue (ε := ε) (.launch o i job) id = .error e) ∨
      ∃ f, r.jobs.issue (ε := ε) (.launch o i job) id = .ok (.launch job f) ∧
        ∀ h, Calm r.jobs (f h) := by
    simp only [State.issue]
    split
    · exact .inl ⟨_,by rfl⟩
    · generalize lim.check _ _ = c
      cases c with
      | error e => exact .inl ⟨e,rfl⟩
      | ok _ => exact .inr ⟨_,rfl,fun _ => ⟨rfl,rfl,rfl⟩⟩
  rcases shape with ⟨e,h⟩ | ⟨f,h,c⟩
  · exact ⟨r.jobs,by simp only [Run.step,h],⟨rfl,rfl,rfl⟩⟩
  · exact ⟨f handle,by simp only [Run.step,h]; rfl,c _⟩

private theorem pop_nil (s : State κ μ ρ τ lim) (h : s.queued = []) : s.pop = none := by
  simp only [State.queued] at h
  simp only [State.pop,h]

private theorem pop_cons (s : State κ μ ρ τ lim) (first : Reply κ μ ρ) (rest)
    (h : s.queued = first :: rest) : ∃ next, s.pop = some (first,next) ∧
      next.queued = rest ∧ next.waiting = s.waiting ∧ next.refused = s.refused := by
  simp only [State.queued] at h
  simp only [State.pop,h]
  exact ⟨_,rfl,rfl,rfl,rfl⟩

theorem late_effect_order : Spec.late_effect_order := by
  intro κ μ ε ρ τ _ _ lim s handle
  refine ⟨pop_nil s,fun first rest h => ?_,fun result => ?_,fun o i answer => ?_⟩
  · obtain ⟨n,h,hq,hw,_⟩ := pop_cons s first rest h
    exact ⟨n,h,hq,hw⟩
  · obtain ⟨j,h,c,q⟩ := probe_step (ε := ε) handle ({jobs := s} : Run κ μ ρ τ lim) result
    simp only [h]
    exact ⟨c.waiting,q⟩
  · obtain ⟨j,h,c,q⟩ := cancel_step (ε := ε) handle ({jobs := s} : Run κ μ ρ τ lim) o i answer
    simp only [h]
    refine ⟨c.waiting,q.trans (List.filter_congr fun x _ => ?_)⟩
    cases x <;> simp [Reply.task?]

/-- What a step that issues an effect does, in the three cases. -/
private theorem effect_step [BEq κ] (handle : τ) (r : Run κ μ ρ τ lim) (o : κ) (i : EffectId)
    (e : ε) (answer : Answer ρ) :
    let size := 1 + r.jobs.waiting.length + (answers r.jobs).length
    let next := Run.step handle r (.issue (.effect o i e) answer)
    next = r ∨
    (lim.eventQueue < size ∧ 1 + (answers r.jobs).length ≤ lim.eventQueue ∧ ∃ x, next = {r with
      jobs := (r.jobs.refuse x).answer o i (.now none),issued := i :: r.issued}) ∨
    (size ≤ lim.eventQueue ∧ next = {r with
      jobs := r.jobs.answer o i answer,issued := i :: r.issued
      later := if answer matches .later then i :: r.later else r.later}) := by
  intro size next
  simp only [next,Run.step,issue_effect]
  by_cases h : size ≤ lim.eventQueue
  · rw [fits h]
    refine .inr (.inr ⟨h,?_⟩)
    cases answer <;> rfl
  · have h := Nat.not_le.mp h
    rw [over h]
    by_cases d : r.jobs.deferred
    · simp only [d,ite_true]
      by_cases room : 1 + (answers r.jobs).length ≤ lim.eventQueue
      · rw [fits room]
        exact .inr (.inl ⟨h,room,_,rfl⟩)
      · rw [over (Nat.not_le.mp room)]
        exact .inl rfl
    · simp only [d]
      exact .inl rfl

private theorem arrive_step [BEq κ] (handle : τ) (r : Run κ μ ρ τ lim)
    (found : Option (EffectId × Option ρ)) :
    Run.step (ε := ε) handle r (.arrive found) = match found with
      | none => r
      | some (i,reply) => {r with
          jobs := r.jobs.deliver i reply
          taken := if r.jobs.queued.length < (r.jobs.deliver i reply).queued.length
            then i :: r.taken else r.taken} := by
  rcases found with _ | ⟨i,reply⟩ <;> rfl

/-- Induction over the steps of a run. -/
private theorem run_induct [BEq κ] {P : Run κ μ ρ τ lim → Prop} (handle : τ) (start : P {})
    (step : ∀ r (x : Step κ μ ε ρ), P r → P (Run.step handle r x)) (steps : List (Step κ μ ε ρ)) :
    P (run lim handle steps) := by
  have go : ∀ r, P r → P (steps.foldl (Run.step handle) r) := by
    induction steps with
    | nil => exact fun _ h => h
    | cons x xs ih => exact fun r h => ih _ (step r x h)
  exact go _ start

theorem late_effect_bounded : Spec.late_effect_bounded := by
  intro κ μ ε ρ τ _ lim handle steps
  refine run_induct (P := fun r => r.jobs.waiting.length ≤ lim.eventQueue ∧
    r.jobs.waiting.length + (answers r.jobs).length ≤ lim.eventQueue + r.jobs.refused ∧
    r.jobs.waiting.length + (answers r.jobs).length ≤ 2 * lim.eventQueue) handle
    (by simp [State.waiting,answers,State.queued]) (fun r x ih => ?_) steps
  have calm : ∀ n, Calm r.jobs n → n.waiting.length ≤ lim.eventQueue ∧
      n.waiting.length + (answers n).length ≤ lim.eventQueue + n.refused ∧
      n.waiting.length + (answers n).length ≤ 2 * lim.eventQueue := by
    intro n c; rw [c.waiting,c.answers,c.refused]; exact ih
  cases x with
  | issue cmd answer =>
    cases cmd with
    | effect o i e =>
      rcases effect_step handle r o i e answer with h | ⟨_,room,x,h⟩ | ⟨fit,h⟩ <;> rw [h]
      · exact ih
      · simp [State.answer,State.refuse,State.waiting,State.queued,answers,Reply.effect?] at ih room ⊢
        omega
      · cases answer <;>
          simp [State.answer,State.waiting,State.queued,answers,Reply.effect?] at ih fit ⊢ <;> omega
    | launch o i job =>
      obtain ⟨n,h,c⟩ := launch_step (ε := ε) handle r o i job answer
      rw [h]; exact calm n c
    | cancel o i =>
      obtain ⟨n,h,c,_⟩ := cancel_step (ε := ε) handle r o i answer
      rw [h]; exact calm n c
  | arrive found =>
    rw [arrive_step]
    rcases found with _ | ⟨i,reply⟩
    · exact ih
    · rcases deliver r.jobs i reply with ⟨a,b,o,hs,_,hw,hq,hr,_⟩ | ⟨_,h⟩
      · simp only [answers,hw,hq,hr,hs] at ih ⊢
        simp [Reply.effect?] at ih ⊢
        omega
      · simp only [h]
        exact ⟨ih.1,Nat.le_succ_of_le ih.2.1,ih.2.2⟩
  | probe result =>
    obtain ⟨n,h,c,_⟩ := probe_step (ε := ε) handle r result
    rw [h]; exact calm n c
  | pop =>
    cases hq : r.jobs.queued with
    | nil => simp only [Run.step,pop_nil _ hq]; exact ih
    | cons first rest =>
      obtain ⟨n,h,hn,hw,hr⟩ := pop_cons _ _ _ hq
      simp only [Run.step,h]
      simp only [answers,hn,hw,hr,hq] at ih ⊢
      have := (List.sublist_cons_self first rest).filterMap (Reply.effect?) |>.length_le
      omega
  | forget gone =>
    have : (r.jobs.forget gone).waiting.length ≤ r.jobs.waiting.length := List.length_filter_le ..
    exact ⟨Nat.le_trans this ih.1,Nat.le_trans (Nat.add_le_add_right this _) ih.2.1,
      Nat.le_trans (Nat.add_le_add_right this _) ih.2.2⟩

/-- The tasks that a registry holds: those that run and the results that wait. -/
private def held (s : State κ μ ρ τ lim) : Nat :=
  s.handles.length + (s.queued.filterMap Reply.task?).length

private theorem launch_held [BEq κ] (handle : τ) (r : Run κ μ ρ τ lim) (o : κ) (i : TaskId)
    (job : Task μ) (answer : Answer ρ) (h : held r.jobs ≤ lim.eventQueue) :
    held (Run.step (ε := ε) handle r (.issue (.launch o i job) answer)).jobs ≤ lim.eventQueue := by
  have shape : (∃ e, r.jobs.issue (ε := ε) (.launch o i job) id = .error e) ∨
      ∃ f, r.jobs.issue (ε := ε) (.launch o i job) id = .ok (.launch job f) ∧
        ∀ h, held (f h) ≤ lim.eventQueue := by
    simp only [State.issue]
    split
    · exact .inl ⟨_,by rfl⟩
    · cases c : lim.check .eventQueue _ with
      | error e => exact .inl ⟨e,rfl⟩
      | ok _ =>
        have room := (Limits.check_eq_ok_iff ..).mp c
        refine .inr ⟨_,rfl,fun x => ?_⟩
        show (_ ++ [_]).length + _ ≤ _
        rw [List.length_append,List.length_singleton]
        have room : 1 + r.jobs.handles.length + (r.jobs.queued.filterMap Reply.task?).length ≤
          lim.eventQueue := room
        show r.jobs.handles.length + 1 + (r.jobs.queued.filterMap Reply.task?).length ≤ _
        omega
  rcases shape with ⟨e,fail⟩ | ⟨f,ok,fits⟩
  · simp only [Run.step,fail]; exact h
  · simp only [Run.step,ok]; exact fits handle

private theorem lookup_there {γ ν : Type} [BEq γ] [LawfulBEq γ] {key : γ} (xs : List (γ × ν))
    (c : ¬(xs.lookup key).isNone = true) : ∃ y ∈ xs, (y.1 == key) = true := by
  induction xs with
  | nil => simp at c
  | cons y ys ih =>
    by_cases same : key = y.1
    · exact ⟨y,.head _,by simp [same]⟩
    · rw [List.lookup_cons,show (key == y.1) = false by simpa using same] at c
      obtain ⟨z,mem,eq⟩ := ih c
      exact ⟨z,.tail _ mem,eq⟩

theorem task_registry_bounded : Spec.task_registry_bounded := by
  intro κ μ ε ρ τ _ _ lim handle steps
  refine run_induct (P := fun r => held r.jobs ≤ lim.eventQueue) handle
    (by simp [held,State.handles,State.queued]) (fun r x ih => ?_) steps
  cases x with
  | issue cmd answer =>
    cases cmd with
    | effect o i e =>
      rcases effect_step handle r o i e answer with h | ⟨_,_,x,h⟩ | ⟨_,h⟩ <;> rw [h]
      · exact ih
      · simpa [held,State.answer,State.refuse,State.handles,State.queued,Reply.task?,List.filterMap_cons] using ih
      · cases answer <;>
          simpa [held,State.answer,State.handles,State.queued,Reply.task?,List.filterMap_cons] using ih
    | launch o i job => exact launch_held handle r o i job answer ih
    | cancel o i =>
      obtain ⟨n,h,hh,hq,_⟩ := cancel_eq (ε := ε) r.jobs o i
      have less : held n ≤ held r.jobs := by
        have a := (List.eraseP_sublist (p := fun x : (κ × TaskId) × τ => x.1 == (o,i))
          (l := r.jobs.handles)).length_le
        have b := ((List.filter_sublist (p := fun x : Reply κ μ ρ => x.task? != some (o,i))
          (l := r.jobs.queued)).filterMap Reply.task?).length_le
        simp only [held,hh,hq]
        omega
      have eq : (Run.step (ε := ε) handle r (.issue (.cancel o i) answer)).jobs = n := by
        simp only [Run.step,h]
        cases r.jobs.handles.lookup (o,i) <;> rfl
      rw [eq]
      exact Nat.le_trans less ih
  | arrive found =>
    rw [arrive_step]
    rcases found with _ | ⟨i,reply⟩
    · exact ih
    · have keep : (r.jobs.deliver i reply).handles = r.jobs.handles := by
        simp only [State.deliver]; split <;> rfl
      rcases deliver r.jobs i reply with ⟨_,_,_,_,_,_,hq,_⟩ | ⟨_,h⟩
      · simpa [held,keep,hq,Reply.task?,List.filterMap_cons] using ih
      · simp only [h]; exact ih
  | probe result =>
    obtain ⟨after,heq,h0,h1,h2⟩ := probe_eq (ε := ε) r.jobs
    obtain ⟨x,h⟩ := probe_host (ε := ε) (ρ := ρ) handle result r.later r.jobs.handles
      fun x => id (after x)
    have eq : (Run.step (ε := ε) handle r (.probe result)).jobs = after x := by
      simp only [Run.step,heq,h]; rfl
    rw [eq]
    rcases x with _ | ⟨key,msg⟩
    · rw [h0]; exact ih
    · by_cases c : (r.jobs.handles.lookup key).isNone = true
      · rw [h1 key msg c]; exact ih
      · obtain ⟨n,hn,hh,hq,_⟩ := h2 key msg c
        obtain ⟨y,mem,same⟩ := lookup_there _ c
        have one := List.length_eraseP_of_mem (p := fun x : (κ × TaskId) × τ => x.1 == key) mem same
        have some_ := List.length_pos_of_mem mem
        rw [hn]
        simp only [held,hh,hq,List.filterMap_append,List.length_append] at ih ⊢
        simp [Reply.task?,List.filterMap_cons] at ih one ⊢
        omega
  | pop =>
    cases hq : r.jobs.queued with
    | nil => simp only [Run.step,pop_nil _ hq]; exact ih
    | cons first rest =>
      have hh : ∃ next, r.jobs.pop = some (first,next) ∧ next.queued = rest ∧
          next.handles = r.jobs.handles := by
        simp only [State.queued] at hq
        simp only [State.pop,hq]
        exact ⟨_,rfl,rfl,rfl⟩
      obtain ⟨n,h,hn,hh⟩ := hh
      simp only [Run.step,h]
      have less := (List.sublist_cons_self first rest).filterMap (Reply.task?) |>.length_le
      simp only [held,hn,hh,hq] at ih ⊢
      omega
  | forget gone => exact ih

theorem late_effect_once : Spec.late_effect_once := by
  intro κ μ ε ρ τ _ _ lim handle steps i
  refine run_induct (P := fun r =>
    let rest := (r.jobs.waiting.map Prod.snd).count i + r.forgotten.count i
    r.delivered.count i + ((answers r.jobs).map Prod.fst).count i + rest = r.issued.count i ∧
    r.taken.count i + rest = r.later.count i) handle
    (by simp [State.waiting,answers,State.queued]) (fun r x ih => ?_) steps
  dsimp only at ih ⊢
  have calm : ∀ n, Calm r.jobs n →
      r.delivered.count i + ((answers n).map Prod.fst).count i +
        ((n.waiting.map Prod.snd).count i + r.forgotten.count i) = r.issued.count i ∧
      r.taken.count i + ((n.waiting.map Prod.snd).count i + r.forgotten.count i) =
        r.later.count i := by
    intro n c; rw [c.waiting,c.answers]; exact ih
  cases x with
  | issue cmd answer =>
    cases cmd with
    | effect o j e =>
      rcases effect_step handle r o j e answer with h | ⟨_,_,x,h⟩ | ⟨fit,h⟩ <;> rw [h]
      · exact ih
      · simp [State.answer,State.refuse,State.waiting,State.queued,answers,Reply.effect?,
          List.count_cons] at ih ⊢
        omega
      · cases answer <;> simp [State.answer,State.waiting,State.queued,answers,Reply.effect?,
          List.count_cons] at ih ⊢ <;> omega
    | launch o i job =>
      obtain ⟨n,h,c⟩ := launch_step (ε := ε) handle r o i job answer
      rw [h]; exact calm n c
    | cancel o i =>
      obtain ⟨n,h,c,_⟩ := cancel_step (ε := ε) handle r o i answer
      rw [h]; exact calm n c
  | arrive found =>
    rw [arrive_step]
    rcases found with _ | ⟨j,reply⟩
    · exact ih
    · rcases deliver r.jobs j reply with ⟨a,b,o,hs,_,hw,hq,_,_⟩ | ⟨_,h⟩
      · simp only [answers,hw,hq,hs] at ih ⊢
        simp [Reply.effect?,List.count_cons] at ih ⊢
        omega
      · simp only [h]
        simp only [State.refuse,State.queued,Nat.lt_irrefl,ite_false]
        exact ih
  | probe result =>
    obtain ⟨n,h,c,_⟩ := probe_step (ε := ε) handle r result
    rw [h]; exact calm n c
  | pop =>
    cases hq : r.jobs.queued with
    | nil => simp only [Run.step,pop_nil _ hq]; exact ih
    | cons first rest =>
      obtain ⟨n,h,hn,hw,hr⟩ := pop_cons _ _ _ hq
      simp only [Run.step,h]
      simp only [answers,hn,hw,hq] at ih ⊢
      cases first <;> simp [Reply.effect?,List.count_cons,List.filterMap_cons] at ih ⊢ <;> omega
  | forget gone =>
    have split : ∀ l : List (κ × EffectId),
        ((l.filter fun x => !gone x.1).map Prod.snd).count i +
          ((l.filter fun x => gone x.1).map Prod.snd).count i = (l.map Prod.snd).count i := by
      intro l
      induction l with
      | nil => rfl
      | cons x xs ih =>
        cases h : gone x.1 <;> simp [h,List.count_cons] at ih ⊢ <;> omega
    have := split r.jobs.waiting
    have hw : (r.jobs.forget gone).waiting = r.jobs.waiting.filter fun x => !gone x.1 := rfl
    have ha : answers (r.jobs.forget gone) = answers r.jobs := rfl
    simp only [Run.step,List.count_append,hw,ha]
    omega

theorem late_effect_unused : Spec.late_effect_unused := by
  intro κ μ ε ρ τ α _ m _ lim ops none_
  refine ⟨rfl,fun s old h => ?_⟩
  obtain ⟨hw,hd,hr,he,rfl⟩ : s.waiting = [] ∧ s.deferred = false ∧ s.refused = 0 ∧
      s.refusal = none ∧ old = ⟨s.handles,s.queued⟩ := by
    simp only [plain] at h
    split at h
    · rename_i c
      simp at c
      exact ⟨c.1.1.1,c.1.1.2,c.1.2,c.2,(Option.some.inj h).symm⟩
    · cases h
  have again : ∀ n : State κ μ ρ τ lim, n.waiting = s.waiting → n.deferred = s.deferred →
      n.refused = s.refused → n.refusal = s.refusal → plain n = some ⟨n.handles,n.queued⟩ := by
    intro n a b c d
    simp [plain,a,b,c,d,hw,hd,hr,he]
  refine ⟨rfl,rfl,?_,?_,rfl,fun resume => ⟨fun cmd => ?_,?_⟩⟩
  · simp only [State.waiting] at hw
    simp [State.awaiting,hw]
  · cases hq : s.queued with
    | nil => rw [pop_nil s hq]; rfl
    | cons first rest =>
      simp only [State.queued] at hq
      simp only [State.pop,hq,Before.State.pop]
      exact congrArg (fun x => some (first,x)) (again _ rfl rfl rfl rfl)
  · cases cmd with
    | effect o i e =>
      have count : ((s.queued.countP fun r => (Before.taskKey r).isNone)) = (answers s).length := by
        rw [← size_eq]
        refine List.countP_congr fun r _ => ?_
        cases r <;> simp [Before.taskKey,Reply.effect?]
      simp only [issue_effect,Before.State.issue,count,hw,hd,List.length_nil,Nat.add_zero]
      cases lim.check .eventQueue (1 + (answers s).length) with
      | error r => rfl
      | ok _ =>
        show Except.ok _ = Except.ok _
        congr 1
        simp only [perform,none_,Before.perform]
        congr 1
        funext reply
        exact congrArg (fun x => pure (resume x)) (again _ rfl rfl rfl rfl)
    | launch o i job =>
      have keys : s.queued.filterMap Before.taskKey = s.queued.filterMap Reply.task? := by
        congr 1
      simp only [State.issue,Before.State.issue,keys]
      by_cases c : ((s.handles.lookup (o,i)).isSome ||
          (s.queued.filterMap Reply.task?).contains (o,i)) = true <;>
        simp only [State.handles,State.queued] at c ⊢ <;> simp only [c]
      · rfl
      · generalize lim.check _ _ = c
        cases c with
        | error r => rfl
        | ok _ =>
          show Except.ok _ = Except.ok _
          congr 1
          simp only [perform,Before.perform]
          congr 1
          funext handle
          exact congrArg (fun x => pure (resume x)) (again _ rfl rfl rfl rfl)
    | cancel o i =>
      have keys : (s.queued.filter fun r => Before.taskKey r != some (o,i)) =
          s.queued.filter fun r => r.task? != some (o,i) :=
        List.filter_congr fun x _ => by cases x <;> rfl
      obtain ⟨n,h,hh,hq,h1,h2,h3,h4⟩ := cancel_eq (ε := ε) s o i
      rw [h,again n h1 h2 h3 h4,hh,hq]
      simp only [Before.State.issue,keys]
      cases s.handles.lookup (o,i) <;> rfl
  · obtain ⟨after,heq,h0,h1,h2⟩ := probe_eq (ε := ε) s
    have same : ∀ active (f g : Option ((κ × TaskId) × μ) → α), (∀ x, f x = g x) →
        perform ops (.probe active f) = Before.perform ops (.probe active g) := by
      intro active f g h
      rw [show f = g from funext h]
      rfl
    rw [heq]
    refine same _ _ _ fun x => ?_
    rcases x with _ | ⟨key,msg⟩
    · rw [h0]
      exact congrArg resume h
    · by_cases c : (s.handles.lookup key).isNone = true
      · rw [h1 key msg c]
        exact (congrArg resume h).trans (ite_eq_left_of_eq_true _ _ (eq_true c)).symm
      · obtain ⟨n,hn,hh,hq,a,b,d,e⟩ := h2 key msg c
        rw [hn,again n a b d e,hh,hq]
        exact (ite_eq_right_of_eq_false _ _ (eq_false c)).symm

end LeanGtk.Proofs
