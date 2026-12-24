import LeanGtk.Spec.Correctness.Latency

/-! # Late pointer latching (Plan.md §4.1 S-7, §4.6 H-3, H-8, H-9, §8.4) -/

namespace LeanGtk.Proofs
open LeanGtk.Latency

variable {α : Type} {lim : Limits} {view : α → Option RawEvent}

private theorem absorb_none {h : Held α} {b : α} (e : h.absorb lim view b = none)
    (room : h.skipped + 1 < lim.eventQueue) : supersedes view h.event b = false := by
  unfold Held.absorb at e
  split at e
  · contradiction
  · rename_i c
    simpa [room] using c

private theorem newest_head (h : Held α) (xs : List α)
    (room : h.skipped + 1 + xs.length ≤ lim.eventQueue) :
    ∀ b ∈ (newest lim view h xs).rest.head?,
      supersedes view (newest lim view h xs).held.event b = false := by
  induction xs generalizing h with
  | nil => simp [newest]
  | cons b rest ih =>
    simp only [List.length_cons] at room
    simp only [newest]
    split
    · rename_i next e
      obtain ⟨_,_,rfl⟩ := absorb_some e
      exact ih _ (by simp only; omega)
    · rename_i e
      intro c mem
      obtain rfl : b = c := by simpa using mem
      exact absorb_none (h := h) e (by omega)

private theorem latch_split {ok : Bool} {queue : List α} {l : Latched α}
    (h : latch lim ok view queue = some l) :
    ∃ skipped, queue = skipped ++ l.held.event :: l.rest ∧
      skipped.length = l.held.skipped ∧ ∀ x ∈ skipped, supersedes view x l.held.event := by
  cases queue with
  | nil => contradiction
  | cons a rest =>
    obtain rfl := Option.some.inj h
    cases ok
    · exact ⟨[],by simp⟩
    · simpa using newest_split (lim := lim) (view := view) ⟨a,0⟩ rest

private theorem position_append (p : Option Point) (xs ys : List α) :
    position view p (xs ++ ys) = position view (position view p xs) ys := by
  simp [position]

private theorem position_drop (skipped rest : List α) (e : α)
    (all : ∀ x ∈ skipped, supersedes view x e) (p : Option Point) :
    position view p (e :: rest) = position view p (skipped ++ e :: rest) := by
  cases skipped with
  | nil => rfl
  | cons x xs =>
    obtain ⟨_,q,_,hq,_⟩ := supersedes_iff.mp (all x List.mem_cons_self)
    obtain ⟨hv,ha⟩ := view_move hq
    rw [position_append]
    simp [position,hv,Coalesce.track,ha,RawEvent.resets]

private theorem filter_drop (skipped rest : List α) (e : α)
    (all : ∀ x ∈ skipped, supersedes view x e) :
    (e :: rest).filter (barrier view) = (skipped ++ e :: rest).filter (barrier view) := by
  have none : skipped.filter (barrier view) = [] :=
    List.filter_eq_nil_iff.mpr fun x mem => by simp [(supersedes_barrier (all x mem)).1]
  rw [List.filter_append,none,List.nil_append]

/-- Skipped samples form a prefix of moves replaced by the chosen one. -/
theorem latency_order : Spec.latency_order := by
  intro α lim ok view queue l h
  obtain ⟨skipped,eq,len,all⟩ := latch_split h
  exact ⟨skipped,eq,len,all,by rw [eq]; exact filter_drop _ _ _ all,
    by rw [eq]; exact position_drop _ _ _ all⟩

/-- The pass stops early only at an input that must not be overtaken. -/
theorem latency_newest : Spec.latency_newest := by
  intro α lim view queue l h len
  cases queue with
  | nil => contradiction
  | cons a rest =>
    have head : ∀ b ∈ l.rest.head?, supersedes view l.held.event b = false := by
      obtain rfl := Option.some.inj h
      exact newest_head ⟨a,0⟩ rest (by simp only [List.length_cons] at len; simp only; omega)
    refine ⟨head,fun all => ?_⟩
    obtain ⟨skipped,eq,_,_⟩ := latch_split h
    have empty : l.rest = [] := by
      cases hr : l.rest with
      | nil => rfl
      | cons b tail =>
        have no := head b (by simp [hr])
        have yes := all l.held.event (by simp [eq]) b (by simp [eq,hr])
        simp [no] at yes
    exact ⟨empty,by rw [eq,empty]; simp⟩

/-- Each turn removes a prefix of the queue and later arrivals stay behind it. -/
theorem latency_session : Spec.latency_session := by
  intro α lim view turns
  induction turns with
  | nil => intro queue; simp [play]
  | cons turn turns ih =>
    intro queue
    obtain ⟨ok,arrived⟩ := turn
    simp only [play,List.map_cons,List.flatten_cons]
    split
    · rename_i h
      have none : queue ++ arrived = [] := by
        cases hq : queue ++ arrived with
        | nil => rfl
        | cons => rw [hq] at h; contradiction
      rw [← List.append_assoc,none]
      exact ih []
    · rename_i l h
      obtain ⟨skipped,eq,_,all⟩ := latch_split h
      obtain ⟨sub,order,pos⟩ := ih l.rest
      rw [← List.append_assoc,eq]
      simp only [List.append_assoc,List.cons_append]
      refine ⟨(sub.cons_cons _).trans (List.sublist_append_right _ _),?_,fun p => ?_⟩
      · rw [← filter_drop _ _ _ all,List.filter_cons,List.filter_cons,order]
      · rw [← position_drop _ _ _ all]
        exact pos _

/-- Permission reaches the first barrier in one decision. -/
theorem latency_bounded : Spec.latency_bounded := by
  intro α lim view queue ok l h
  obtain ⟨skipped,eq,len,all⟩ := latch_split h
  refine ⟨?_,by simp [eq]; omega,?_,?_⟩
  · cases queue with
    | nil => contradiction
    | cons a rest =>
      obtain rfl := Option.some.inj h
      cases ok
      · simp; omega
      · exact newest_bound _ _ (by simp only; omega)
  · intro w
    simp only [Latched.wants,Bool.and_eq_true,decide_eq_true_eq] at w
    exact w.2
  · rintro run b tail rfl hq ne same stop room
    -- Compare the two splits of one queue around its first barrier.
    have key : ∀ (run : List α) (h : Held α), run ≠ [] ∨ True →
        (∀ x ∈ h.event :: run, ∀ y ∈ h.event :: run, supersedes view x y) →
        h.skipped + 1 + run.length ≤ lim.eventQueue →
        (newest lim view h (run ++ b :: tail)).rest = b :: tail := by
      intro run
      induction run with
      | nil =>
        intro h _ _ _
        have no : h.absorb lim view b = none := by
          unfold Held.absorb
          have : supersedes view h.event b = false := by
            cases hs : supersedes view h.event b with
            | false => rfl
            | true => simp [(supersedes_barrier hs).2] at stop
          simp [this]
        simp [newest,no]
      | cons c run ih =>
        intro h _ same room
        simp only [List.length_cons] at room
        have yes : h.absorb lim view c = some ⟨c,h.skipped+1⟩ := by
          unfold Held.absorb
          rw [same h.event (by simp) c (by simp)]
          simp; omega
        simp only [List.cons_append,newest,yes]
        exact ih _ (.inr trivial)
          (fun x hx y hy => same x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
          (by simp only; omega)
    cases run with
    | nil => contradiction
    | cons a run =>
      subst hq
      obtain rfl := Option.some.inj h
      simp only [List.length_cons] at room
      exact key run ⟨a,0⟩ (.inr trivial) same (by simp only; omega)

/-! ## The validated stream -/

-- Recover the recursion of the validator's private accumulator loop.
private theorem run_acc (f : Validator.State → List Event → List RawEvent → Validator.Batch)
    (run : ∀ s es, Validator.run lim s es = f s [] es)
    (nil : ∀ s rev, f s rev [] = ⟨s,rev.reverse⟩)
    (cons : ∀ s rev e es, f s rev (e :: es) =
      f (Validator.step lim s e).state ((Validator.step lim s e).events.reverseAux rev) es)
    (s : Validator.State) (e : RawEvent) (es : List RawEvent) :
    Validator.run lim s (e :: es) =
      ⟨(Validator.run lim (Validator.step lim s e).state es).state,
        (Validator.step lim s e).events ++
          (Validator.run lim (Validator.step lim s e).state es).events⟩ := by
  have acc : ∀ (es : List RawEvent) s rev,
      f s rev es = ⟨(f s [] es).state,rev.reverse ++ (f s [] es).events⟩ := by
    intro es
    induction es with
    | nil => intro s rev; simp [nil]
    | cons e es ih =>
      intro s rev
      rw [cons,cons,ih,ih _ (List.reverseAux _ [])]
      simp [List.reverseAux_eq]
  rw [run,run,cons,acc]
  simp [List.reverseAux_eq]

private theorem run_cons (lim : Limits) (s : Validator.State) (e : RawEvent) (es : List RawEvent) :
    Validator.run lim s (e :: es) =
      ⟨(Validator.run lim (Validator.step lim s e).state es).state,
        (Validator.step lim s e).events ++
          (Validator.run lim (Validator.step lim s e).state es).events⟩ :=
  run_acc _ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) s e es

-- A move inside overwrites the recorded position, whatever it was.
private theorem step_move (lim : Limits) (s : Validator.State) (q : PointerEvent)
    (inside : s.inside) (act : q.action = .move) :
    ∃ p, RawEvent.clamp lim (.pointer q) = .pointer ⟨.move,p,q.modifiers,q.gestureTimeMs⟩ ∧
      ∀ u, Validator.step lim {s with last := u} (.pointer q) =
        ⟨{s with last := p},[Coalesce.move p q.modifiers q.gestureTimeMs]⟩ := by
  obtain ⟨a,pos,m,t⟩ := q
  subst act
  refine ⟨_,rfl,fun u => ?_⟩
  have ok : Validator.State.Allows {s with last := u}
      (RawEvent.clamp lim (.pointer ⟨.move,pos,m,t⟩)) := Or.inl inside
  exact (ite_eq_right (show ¬ (RawEvent.clamp lim (.pointer ⟨.move,pos,m,t⟩)).resets = true from
    Bool.false_ne_true)).trans (ite_eq_left ok)

private theorem stream_drop (lim : Limits) (skipped : List α) (e : α) (rest : List α)
    (all : ∀ x ∈ skipped, supersedes view x e) (s : Validator.State)
    (inside : s.inside) (free : s.held = []) :
    Coalesce.Trace s (Validator.run lim s ((skipped ++ e :: rest).filterMap view)).events
        (Validator.run lim s ((e :: rest).filterMap view)).events ∧
      (Validator.run lim s ((e :: rest).filterMap view)).state =
        (Validator.run lim s ((skipped ++ e :: rest).filterMap view)).state := by
  induction skipped with
  | nil => exact ⟨Coalesce.trace .everySample _ _,rfl⟩
  | cons x xs ih =>
    have ih := ih fun y mem => all y (List.mem_cons_of_mem _ mem)
    obtain ⟨p,q,hp,hq,mods,clock⟩ := supersedes_iff.mp (all x List.mem_cons_self)
    obtain ⟨hx,ax⟩ := view_move hp
    -- The tail starts with a move that also agrees with the final sample.
    have next : ∃ r tail, (xs ++ e :: rest).filterMap view = .pointer r :: tail ∧
        r.action = .move ∧ r.modifiers = q.modifiers ∧
        r.gestureTimeMs.isSome = q.gestureTimeMs.isSome := by
      cases xs with
      | nil =>
        obtain ⟨he,ae⟩ := view_move hq
        exact ⟨q,rest.filterMap view,by simp only [List.nil_append,List.filterMap_cons,he],ae,rfl,rfl⟩
      | cons y ys =>
        obtain ⟨r,q',hr,hq',m,t⟩ := supersedes_iff.mp (all y (by simp))
        obtain rfl := Option.some.inj (hq.symm.trans hq')
        obtain ⟨hy,ay⟩ := view_move hr
        exact ⟨r,(ys ++ e :: rest).filterMap view,by
          simp only [List.cons_append,List.filterMap_cons,hy],ay,m,t⟩
    obtain ⟨r,tail,eq,ar,rm,rt⟩ := next
    have full : (x :: xs ++ e :: rest).filterMap view = .pointer p :: .pointer r :: tail := by
      rw [List.cons_append,List.filterMap_cons,hx]
      simp only [eq]
    rw [full]
    rw [eq] at ih
    obtain ⟨u,_,hu⟩ := step_move lim s p inside ax
    obtain ⟨v,_,hv⟩ := step_move lim s r inside ar
    have hu : Validator.step lim s (.pointer p) = _ := hu s.last
    have hv' := hv u
    have hv : Validator.step lim s (.pointer r) = _ := hv s.last
    rw [run_cons,hu]
    simp only [run_cons,hv,hv'] at ih ⊢
    refine ⟨?_,ih.2⟩
    have clock' : p.gestureTimeMs.isSome = r.gestureTimeMs.isSome := clock.trans rt.symm
    rw [show p.modifiers = r.modifiers from mods.trans rm.symm]
    exact .skip inside free clock' ih.1

/-- Each skipped sample is one legal contraction of the validated stream. -/
theorem latency_stream : Spec.latency_stream := by
  intro α lim ok view queue l s h inside free
  obtain ⟨skipped,eq,_,all⟩ := latch_split h
  subst eq
  exact stream_drop lim skipped _ _ all s inside free

/-- The pass carries no state other than the held sample. -/
theorem latency_incremental : Spec.latency_incremental := by
  intro α lim view h xs ys
  induction xs generalizing h with
  | nil => intro _; rfl
  | cons b rest ih =>
    simp only [newest,List.cons_append]
    split
    · exact ih _
    · intro none; contradiction

/-! ## The runtime step -/

open LeanGtk.Runtime

private theorem shown_events {σ μ ε ρ : Type} (p : Program σ μ ε ρ) (s : State σ μ lim)
    (q : PointerEvent) (inside : s.host.route.stream.inside) (act : q.action = .move)
    {e : HostInput μ ρ} (event : e = .native (.pointer q)) :
    (receiveInput p (Runtime.Latency.interrupt s) e).events =
      [⟨RawEvent.clamp lim (.pointer q),false⟩] := by
  subst event
  change (Validator.run lim s.host.route.stream [.pointer q]).events = _
  obtain ⟨u,eq,step⟩ := step_move lim s.host.route.stream q inside act
  have step : Validator.step lim s.host.route.stream (.pointer q) = _ := step _
  rw [run_cons,step,eq]
  rfl

/-- The chosen input goes through the unchanged runtime step. -/
theorem latency_frame : Spec.latency_frame := by
  intro σ μ ε ρ lim delivery mode p s queue cs r h
  have plain : ∀ a rest, Runtime.Latency.ordinary mode p s a rest cs = r →
      ∃ ok, latch lim ok Runtime.Latency.view (a :: rest) = some ⟨r.held,r.rest⟩ ∧
        let start := if r.held.skipped = 0 then s else Runtime.Latency.interrupt s
        (r.state,r.output) = stepWith mode p start r.held.event cs ∧
        (r.held.skipped ≠ 0 → ∃ q, r.held.event = .native (.pointer q) ∧ q.action = .move ∧
          let shown : Event := ⟨RawEvent.clamp lim (.pointer q),false⟩
          r.output.events = [shown] ∧
          (receiveInput p start r.held.event).state.route.pointer = Coalesce.track none shown) := by
    rintro a rest rfl
    exact ⟨false,rfl,rfl,fun no => absurd rfl no⟩
  unfold Runtime.Latency.step at h
  split at h
  · contradiction
  · exact plain _ _ (Option.some.inj h)
  · rename_i a b rest
    split at h
    · rename_i go
      dsimp only at h
      split at h
      · exact plain _ _ (Option.some.inj h)
      · rename_i some_skipped
        obtain rfl := Option.some.inj h
        obtain ⟨skipped,eq,len,all⟩ :=
          newest_split (lim := lim) (view := Runtime.Latency.view) ⟨a,0⟩ (b :: rest)
        refine ⟨true,rfl,?_⟩
        simp only [some_skipped,↓reduceIte]
        refine ⟨rfl,fun _ => ?_⟩
        have ne : skipped ≠ [] := by
          rintro rfl
          simp at len
          exact some_skipped len.symm
        obtain ⟨x,mem⟩ := List.exists_mem_of_ne_nil _ ne
        obtain ⟨_,q,_,hq,_⟩ := supersedes_iff.mp (all x mem)
        obtain ⟨hv,act⟩ := view_move hq
        have event : (newest lim Runtime.Latency.view ⟨a,0⟩ (b :: rest)).held.event =
            .native (.pointer q) := by
          revert hv
          cases (newest lim Runtime.Latency.view ⟨a,0⟩ (b :: rest)).held.event <;>
            simp [Runtime.Latency.view]
        have inside : s.host.route.stream.inside := by
          simp only [Bool.and_eq_true,Runtime.Latency.allowed] at go
          exact go.2.1.1
        refine ⟨q,event,act,shown_events p s q inside act event,?_⟩
        simp only [event]
        rw [Runtime.Latency.move_pointer p (Runtime.Latency.interrupt s) q _ act (.inl inside) rfl]
        simp [Coalesce.track,RawEvent.clamp,act,RawEvent.resets]
    · exact plain _ _ (Option.some.inj h)

/-- Any protected condition refuses permission before a sample is chosen. -/
theorem latency_exact : Spec.latency_exact := by
  intro σ μ ε ρ lim delivery mode p s a rest cs h
  have no : Runtime.Latency.allowed delivery s = false := by
    rcases h with rfl | held | out | ⟨root,installed,t,member,sens⟩
    · simp [Runtime.Latency.allowed,Input.eligible]
    · simp [Runtime.Latency.allowed,held]
    · simp [Runtime.Latency.allowed,out]
    · have blocked : (HitTarget.frontToBack root).any (Input.sensitive s) :=
        List.any_eq_true.mpr ⟨t,member,sens⟩
      simp [Runtime.Latency.allowed,Input.eligible,installed,blocked]
  cases rest with
  | nil => rfl
  | cons b rest => simp [Runtime.Latency.step,no]

end LeanGtk.Proofs
