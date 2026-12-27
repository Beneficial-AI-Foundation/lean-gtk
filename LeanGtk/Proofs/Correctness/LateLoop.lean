import LeanGtk.Spec.Correctness.LateLoop

/-! # Proofs about the X11 loop and late answers (Plan.md §3.4, §4.11 C-2, §4.14 S-7) -/

namespace LeanGtk.Proofs
open Backend Driver Spec.LateLoop

/-- Proof of `Spec.late_plan_unchanged`. -/
theorem late_plan_unchanged : Spec.late_plan_unchanged := by
  intro β σ μ ε ρ s x out jobs t
  refine ⟨fun h => by simp [Loop.State.plan,h],?_,?_⟩
  · intro h
    simp only [Loop.State.plan] at h ⊢
    split at h
    · rename_i c
      simp only [Bool.and_eq_true] at c
      simp [c]
    · exact absurd rfl h
  · simp only [Loop.State.plan]
    split <;> rfl

/-- Proof of `Spec.late_only_bell`. -/
theorem late_only_bell : Spec.late_only_bell := by
  intro β σ μ ε ρ s
  have failed : ∀ (s : Loop.State β σ μ ε ρ) e, (s.failed e).rung = s.rung := by
    intro s e
    simp only [Loop.State.failed]
    repeat' split
    all_goals rfl
  refine ⟨rfl,by simp [Loop.State.hear],?_,?_,?_,failed s⟩
  · intro out n stop t critical next h
    simp only [Loop.State.sent,bind,Except.bind,pure,Except.pure,throw,throwThe,
      MonadExceptOf.throw] at h
    repeat' split at h
    all_goals first
      | contradiction
      | (cases h; rfl)
  · exact s.next_rung
  · intro input t
    simp only [Loop.State.serviceStep,Id.run,pure]
    repeat' split
    all_goals first
      | rfl
      | exact failed _ _

/-- Proof of `Spec.late_waiting_no_timeout`. -/
theorem late_waiting_no_timeout : Spec.late_waiting_no_timeout := by
  intro β σ μ ε ρ τ s x out t jobs waiting
  have h : ∀ (waiting : List (WindowRoster.Owner × EffectId)) (jobs : XHost.Registry μ ρ τ),
      (waiting.foldl (fun j w => j.answer w.1 w.2 .later) jobs).running = jobs.running := by
    intro waiting
    induction waiting with
    | nil => intro jobs; rfl
    | cons w rest ih => intro jobs; exact ih _
  rw [h]

namespace LateLoop
variable {ρ : Type} {lim : Limits}

private theorem put_running (q : LateQueue ρ lim) (id : EffectId) (reply : Option ρ)
    (h : q.phase = .running) : q.put id reply = if q.size + 1 ≤ lim.eventQueue then
      .ok {q with back := (id,reply) :: q.back,size := q.size + 1}
    else .error (.limitExceeded .eventQueue (q.size + 1) lim.eventQueue) := by
  by_cases k : q.size + 1 ≤ lim.eventQueue <;>
    simp [LateQueue.put,Limits.check,Limits.get,h,k,bind,Except.bind,pure,Except.pure]

private theorem put_ok {q next : LateQueue ρ lim} {id : EffectId} {reply : Option ρ}
    (h : q.put id reply = .ok next) :
    q.phase = .running ∧ q.size + 1 ≤ lim.eventQueue ∧
      next = {q with back := (id,reply) :: q.back,size := q.size + 1} := by
  by_cases p : q.phase = .running
  · rw [put_running _ _ _ p] at h
    split at h
    · rename_i k; exact ⟨p,k,(Except.ok.inj h).symm⟩
    · contradiction
  · simp [LateQueue.put,p,bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at h

private theorem put_isOk (q : LateQueue ρ lim) (id : EffectId) (reply : Option ρ)
    (h : q.phase = .running) : (q.put id reply).isOk = decide (q.size < lim.eventQueue) := by
  rw [put_running _ _ _ h]
  split
  · rename_i k; exact (decide_eq_true k).symm
  · rename_i k; exact (decide_eq_false k).symm

private theorem take_contents (q : LateQueue ρ lim) :
    q.contents = q.take.1.toList ++ q.take.2.contents := by
  unfold LateQueue.take LateQueue.contents
  repeat' split
  all_goals simp_all

private theorem take_phase (q : LateQueue ρ lim) : q.take.2.phase = q.phase := by
  unfold LateQueue.take
  repeat' split
  all_goals rfl

private theorem take_size (q : LateQueue ρ lim) (h : q.size = q.contents.length) :
    q.take.2.size = q.take.2.contents.length := by
  unfold LateQueue.take LateQueue.contents at *
  repeat' split
  all_goals simp_all

end LateLoop
open LateLoop

/-- Proof of `Spec.late_no_lost_wake`. -/
theorem late_no_lost_wake : Spec.late_no_lost_wake := by
  intro β σ μ ε ρ lim acts
  suffices ∀ (acts : List (Act ρ)) (w : World β σ μ ε ρ lim),
      (w.queue.contents ≠ [] → 0 < w.owed ∨ 0 < w.bytes ∨ w.loop.rung = true) →
      ((acts.foldl World.step w).queue.contents ≠ [] →
        0 < (acts.foldl World.step w).owed ∨ 0 < (acts.foldl World.step w).bytes ∨
          (acts.foldl World.step w).loop.rung = true) from
    this acts {} (fun h => absurd rfl h)
  intro acts
  induction acts with
  | nil => intro w h; exact h
  | cons a rest ih =>
    intro w h
    refine ih _ ?_
    cases a with
    | answer id reply =>
      simp only [World.step]
      split
      · exact h
      · intro _; exact .inl (Nat.succ_pos _)
    | ring full =>
      simp only [World.step]
      split
      · exact h
      · intro _
        refine .inr (.inl ?_)
        dsimp only
        split
        · rename_i c; simp at c; omega
        · omega
    | wait more =>
      intro q
      simp only [World.step,Loop.State.hear] at q ⊢
      rcases h q with h | h | h
      · exact .inl h
      · refine .inr (.inr ?_)
        have : (w.bytes != 0) = true := by simp; omega
        simp [this]
      · exact .inr (.inr (by simp [h]))
    | ask =>
      simp only [World.step]
      split
      · intro q
        refine .inr (.inr ?_)
        simp only [Loop.State.asked]
        have e := take_contents w.queue
        cases k : w.queue.take.1 with
        | some _ => rfl
        | none =>
          exfalso
          apply q
          show w.queue.take.2.contents = []
          unfold LateQueue.take at k ⊢
          split at k
          · contradiction
          · rename_i f
            split at k
            · rename_i b
              simp [LateQueue.contents,f,b]
            · contradiction
      · exact h

/-- Proof of `Spec.late_queue_exact`. -/
theorem late_queue_exact : Spec.late_queue_exact := by
  intro ρ lim uses
  let Good := fun (r : Record ρ lim) => r.queue.phase = .running ∧
    r.queue.size = r.queue.contents.length ∧ r.queue.contents.length ≤ lim.eventQueue ∧
    r.taken ++ r.queue.contents = r.accepted
  suffices ∀ (uses : List (Use ρ)) (r : Record ρ lim), Good r → Good (uses.foldl Record.step r) by
    have ⟨a,b,c,d⟩ := this uses {} ⟨rfl,rfl,Nat.zero_le _,rfl⟩
    refine ⟨d,c,fun id reply => ?_⟩
    rw [put_isOk _ _ _ a,b]
  intro uses
  induction uses with
  | nil => intro r h; exact h
  | cons u rest ih =>
    intro r ⟨a,b,c,d⟩
    refine ih _ ?_
    cases u with
    | put id reply =>
      simp only [Record.step]
      split
      · exact ⟨a,b,c,d⟩
      · rename_i next h
        obtain ⟨_,n,rfl⟩ := put_ok h
        have e : LateQueue.contents ({r.queue with
            back := (id,reply) :: r.queue.back,size := r.queue.size + 1} : LateQueue ρ lim) =
            r.queue.contents ++ [(id,reply)] := by
          simp [LateQueue.contents]
        refine ⟨a,?_,?_,?_⟩
        · show r.queue.size + 1 = _
          rw [e,b]; simp
        · rw [e]; simp; omega
        · show r.taken ++ _ = r.accepted ++ _
          rw [e,← d,List.append_assoc]
    | take =>
      have e := take_contents r.queue
      refine ⟨(take_phase _).trans a,take_size _ b,?_,?_⟩
      · show r.queue.take.2.contents.length ≤ _
        rw [e] at c; simp at c; omega
      · show (r.taken ++ r.queue.take.1.toList) ++ r.queue.take.2.contents = r.accepted
        rw [List.append_assoc,← e,d]

/-- Proof of `Spec.late_one_run`. -/
theorem late_one_run : Spec.late_one_run := by
  intro ρ lim q
  have refused : ∀ (q : LateQueue ρ lim), q.phase ≠ .running → ∀ id reply,
      (q.put id reply).isOk = false := by
    intro q h id reply
    cases k : q.put id reply with
    | error => rfl
    | ok next => exact absurd (put_ok k).1 h
  refine ⟨refused q,?_,⟨rfl,rfl,refused _ (by simp [LateQueue.stop])⟩,?_,take_phase q⟩
  · intro next h
    unfold LateQueue.start at h
    split at h
    · rename_i p; cases h; exact ⟨p,rfl,rfl⟩
    all_goals contradiction
  · intro id reply next h
    obtain ⟨_,_,rfl⟩ := put_ok h
    rfl

end LeanGtk.Proofs
