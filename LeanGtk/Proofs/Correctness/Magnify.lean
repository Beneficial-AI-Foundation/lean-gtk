import LeanGtk.Spec.Correctness.Magnify

/-! # Proofs of `LeanGtk.Spec.Correctness.Magnify`

The choice of the view and the grammar of its history are in `Event/Magnify.lean`, the operations of a
window at the end of `App/Route.lean`. -/

namespace LeanGtk.Proofs

open Validator Spec

private theorem phase_some {e : Event} {phase : MagnifyPhase} (h : magnifyPhase e = some phase) :
    ∃ m, e.raw = .magnify m ∧ m.phase = phase := by
  obtain ⟨raw,y⟩ := e
  cases raw <;> simp_all [magnifyPhase,Event.magnify?]

private theorem allowed {s : State} {e : Event} {phase : MagnifyPhase} (ok : s.Allows e.raw)
    (h : magnifyPhase e = some phase) : s.pinch = none ↔ phase = .began := by
  obtain ⟨m,eq,rfl⟩ := phase_some h
  rw [eq] at ok
  simp only [State.Allows] at ok
  cases at' : s.pinch <;> cases p : m.phase <;> simp_all

private theorem advance_some {s : State} {e : Event} {phase : MagnifyPhase}
    (h : magnifyPhase e = some phase) : (s.advance e).pinch = none ↔ phase.last = true := by
  obtain ⟨m,eq,rfl⟩ := phase_some h
  simp only [State.advance,eq]
  split <;> simp_all

private theorem advance_none {s : State} {e : Event} (h : magnifyPhase e = none) :
    (s.advance e).pinch = s.pinch := by
  obtain ⟨raw,y⟩ := e
  cases raw with
  | pointer p => obtain ⟨a,_,_,_⟩ := p; cases a <;> cases y <;> rfl
  | magnify m => simp [magnifyPhase,Event.magnify?] at h
  | _ => rfl

-- Without an open gesture and without a new one, nothing of a pinch is delivered.
private theorem quiet {lim : Limits} {s t : State} {es : List Event} (v : Valid lim s es t)
    (closed : s.pinch = none) (none : ∀ e ∈ es, magnifyPhase e ≠ some .began) :
    ∀ e ∈ es, magnifyPhase e = Option.none := by
  induction v with
  | nil => simp
  | @cons s t e es _ ok _ ih =>
    have here : magnifyPhase e = Option.none := by
      cases h : magnifyPhase e with
      | none => rfl
      | some phase => exact absurd (((allowed ok h).mp closed) ▸ h) (none e List.mem_cons_self)
    exact List.forall_mem_cons.mpr ⟨here,ih ((advance_none here).trans closed)
      fun e mem => none e (List.mem_cons_of_mem _ mem)⟩

private theorem ends {lim : Limits} {s t : State} {es : List Event} (v : Valid lim s es t)
    (going : s.pinch ≠ none) (over : t.pinch = none)
    (single : ∀ e ∈ es, magnifyPhase e ≠ some .began) :
    ∃ before last after, es = before ++ last :: after ∧
      (magnifyPhase last = some .ended ∨ magnifyPhase last = some .cancelled) ∧
      (∀ e ∈ before, magnifyPhase e = none ∨ magnifyPhase e = some .changed) ∧
      ∀ e ∈ after, magnifyPhase e = none := by
  induction v with
  | nil => exact absurd over going
  | @cons s t e es _ ok rest ih =>
    have later : ∀ e ∈ es, magnifyPhase e ≠ some .began :=
      fun e mem => single e (List.mem_cons_of_mem _ mem)
    have more (keep : (s.advance e).pinch ≠ none)
        (mild : magnifyPhase e = none ∨ magnifyPhase e = some .changed) :
        ∃ before last after, e :: es = before ++ last :: after ∧
          (magnifyPhase last = some .ended ∨ magnifyPhase last = some .cancelled) ∧
          (∀ e ∈ before, magnifyPhase e = none ∨ magnifyPhase e = some .changed) ∧
          ∀ e ∈ after, magnifyPhase e = none := by
      obtain ⟨before,last,after,eq,fin,all,silent⟩ := ih keep over later
      exact ⟨e :: before,last,after,by rw [eq]; rfl,fin,List.forall_mem_cons.mpr ⟨mild,all⟩,silent⟩
    cases h : magnifyPhase e with
    | none => exact more (by rw [advance_none h]; exact going) (.inl h)
    | some phase =>
      cases phase with
      | began => exact absurd h (single e List.mem_cons_self)
      | changed => exact more (fun none => by cases (advance_some h).mp none) (.inr h)
      | ended =>
        exact ⟨[],e,es,rfl,.inl h,by simp,quiet rest ((advance_some h).mpr rfl) later⟩
      | cancelled =>
        exact ⟨[],e,es,rfl,.inr h,by simp,quiet rest ((advance_some h).mpr rfl) later⟩

theorem magnify_paired : Spec.magnify_paired := by
  intro lim s raw events
  have valid := run_valid lim s raw
  refine ⟨?_,?_⟩
  · intro pre mid post x y eq first next single
    rw [show (run lim s raw).events = _ from eq] at valid
    obtain ⟨u,_,_,_,tail⟩ := valid.before pre x _
    obtain ⟨w,inside,_,ok,_⟩ := tail.before mid y post
    refine ends inside (fun none => ?_) ((allowed ok next).mpr rfl) single
    cases (advance_some first).mp none
  · intro pre post e phase eq h
    rw [show (run lim s raw).events = _ from eq] at valid
    obtain ⟨u,before,_,ok,_⟩ := valid.before pre e post
    rw [before.state]
    exact allowed ok h

theorem magnify_bounded : Spec.magnify_bounded := by
  refine ⟨?_,?_,fun m scale low high l h => ?_⟩
  · intro lim s raw e mem m eq
    obtain ⟨pre,post,split⟩ := List.append_of_mem mem
    have valid := run_valid lim s raw
    rw [split] at valid
    obtain ⟨_,_,range,_⟩ := valid.before pre e post
    obtain ⟨r,y⟩ := e
    cases r <;> simp only [Event.magnify?,Option.some.injEq,reduceCtorEq] at eq
    subst eq
    obtain ⟨place,change⟩ := range
    have factor := MagnifyEvent.factor_bounds _ change
    exact ⟨change.1,change.2.1,change.2.2,factor.1,factor.2,place⟩
  · intro lim m lo hi phase
    obtain ⟨p,eq⟩ : ∃ p, RawEvent.clamp lim (.magnify m) = .magnify {m.bounded with position := p} :=
      ⟨_,rfl⟩
    exact ⟨p,by rw [eq,MagnifyEvent.bounded_same m ⟨lo,hi,fun h => absurd h phase⟩]⟩
  · have limits := m.zoom_bounds scale low high l h
    exact ⟨limits.1,limits.2,m.zoom_near scale low high⟩

theorem magnify_choice : Spec.magnify_choice := by
  intro μ α lim cfg s p r h
  unfold Route.magnifyTarget at h
  split at h
  · cases h
  · rename_i free
    obtain ⟨ctx,here,picked⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨root,shown,eq⟩ := Option.map_eq_some_iff.mp here
    cases eq
    obtain ⟨route,ok,live,front,hit,inner,path,none⟩ := Magnify.pick_some _ p r picked
    refine ⟨by simpa using free,root,shown,live,route,ok,front,hit,inner,path,fun i mem inside => ?_⟩
    have := none i mem
    simpa [Magnify.names,inside] using this

theorem magnify_owner : Spec.magnify_owner := by
  intro μ α lim cfg s now
  refine ⟨fun raw => ⟨Route.batch_follows cfg s now raw,Route.batch_followed cfg s now raw⟩,?_,?_,
    fun ratio => (Route.ended_follows cfg s ratio).1,Route.cancelPointer_follows cfg s now,
    (Route.ended_follows cfg s 1).2,(Route.idle_pinch cfg s now ⟨.root,.group,none⟩).1,
    fun id => (Route.idle_pinch cfg s now id).2⟩
  · intro raw lost followed
    have open' := Route.batch_followed cfg s now [raw] followed
    have stream : (Route.native cfg s now raw).state.stream = (step lim s.stream raw).state :=
      run_state lim s.stream [raw]
    unfold Route.State.Followed at open'
    rw [show (Route.batch cfg s now [raw]).state.stream = _ from stream,
      step_reset lim s.stream raw lost] at open'
    exact Option.not_isSome_iff_eq_none.mp fun some => by cases open' some
  · intro root fresh out
    obtain ⟨pinch,stream,follows⟩ := Route.present_follows (fresh := fresh) cfg s now root
    refine ⟨follows,?_,?_⟩
    · intro followed some
      rw [stream]
      refine followed ?_
      cases h : s.pinch with
      | none =>
        rw [show out.state.pinch = _ from pinch,h] at some
        cases some
      | some _ => rfl
    · intro h kept
      exact Magnify.repair_live _ _ h (pinch.symm.trans kept)

theorem magnify_alone : Spec.magnify_alone := fun _ _ _ cfg s now m => Route.native_magnify cfg s now m

theorem magnify_silent : Spec.magnify_silent := by
  intro μ α lim cfg s now m idle none
  obtain ⟨pinch,messages,_⟩ := Route.native_magnify cfg s now m
  have nobody : ∀ p, Route.magnifyTarget cfg s p = Option.none := by
    intro p
    unfold Route.magnifyTarget Route.context
    split
    · rfl
    · cases shown : s.root with
      | none => rfl
      | some root =>
        exact Magnify.pick_silent _ p fun n mem => by simp [Magnify.names,none root shown n mem]
  rw [idle,Magnify.run_silent _ nobody] at pinch messages
  exact ⟨messages,pinch⟩

theorem magnify_passive : Spec.magnify_passive := fun _ _ _ => ⟨rfl,rfl⟩

theorem magnify_kept : Spec.magnify_kept := by
  refine ⟨fun mode s events => ?_,fun α view a m h => by simp [Latency.barrier,Latency.move?,h]⟩
  have same (xs : List Event) :
      (xs.filter Coalesce.barrier).filterMap Event.magnify? = xs.filterMap Event.magnify? := by
    rw [List.filterMap_filter]
    congr 1
    funext e
    obtain ⟨raw,y⟩ := e
    cases raw with
    | pointer p => simp [Event.magnify?]
    | _ => simp [Coalesce.barrier,Event.magnify?]
  rw [← same,(Coalesce.trace mode s events).order,same]

end LeanGtk.Proofs
