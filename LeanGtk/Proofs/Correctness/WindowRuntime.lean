import LeanGtk.Spec.Correctness.WindowRuntime

/-! # Proofs of `LeanGtk.Spec.Correctness.WindowRuntime`

The work is done by `Windows.resume_turn`, beside the code. -/

namespace LeanGtk.Proofs

open LeanGtk.Windows WindowRoster

variable {σ μ ε ρ : Type} {lim : Limits} {mode : Runtime.Mode μ} {p : Program σ μ ε ρ}
  {m t next : Machine σ μ ε ρ lim} {out : Windows.Output μ ε}

/-- Both functions end in the same turn. -/
theorem window_runtime_turns : Spec.window_runtime_turns := by
  intro σ μ ε ρ lim mode p
  constructor
  · intro m next input out ok
    obtain ⟨free,t,errors,accepted,eq,eq'⟩ := step_ok ok
    exact ⟨free,t,errors,accepted,accept_admitted accepted,eq,eq'⟩
  · intro cfg serialize next out ok
    obtain ⟨t,first,eq,todo,model,waiting,clip,_,_,_,ledger⟩ := start_ok ok
    exact ⟨t,first,eq,todo,model,waiting,clip,ledger⟩

-- A step gives the turn of a machine that differs from the old one only in its list of turns and
-- in what concerns the whole application.
private theorem step_turn {input : Windows.Input μ ρ} (ok : Windows.step p m input mode = .ok (next,out)) :
    m.busy = false ∧ ∃ t errors, Windows.accept m input = .ok (t,errors) ∧ Admitted m t ∧
      Turn mode p t next out := by
  obtain ⟨free,t,errors,accepted,rfl,rfl⟩ := step_ok ok
  exact ⟨free,t,errors,accepted,accept_admitted accepted,(resume_turn mode p t).report _⟩

private theorem order (turn : Turn mode p t next out) : Spec.WindowOrder mode p t next out := by
  obtain ⟨o,issued,asked,own,mine,all,delivered,authentic,less,last⟩ := turn.commands
  exact ⟨turn.model,o,issued,asked,own,mine,all,fun x mem => (authentic x mem).commanded,less,last,delivered⟩

/-- Read the order off the turn. -/
theorem window_runtime_order : Spec.window_runtime_order := by
  intro σ μ ε ρ lim mode p m
  refine ⟨order (resume_turn mode p m),?_⟩
  intro input next out ok
  obtain ⟨_,t,errors,accepted,admitted,turn⟩ := step_turn ok
  exact ⟨t,errors,accepted,admitted,order turn⟩

/-- By induction over the run. -/
theorem window_runtime_run : Spec.window_runtime_run := by
  intro σ μ ε ρ lim mode p m seen records slots run
  exact run.exact

/-- By induction over the run: a turn keeps the declaration or takes that of its final model. -/
theorem window_runtime_source : Spec.window_runtime_source := by
  intro σ μ ε ρ lim mode p m seen records slots run
  exact run.source

/-- The queue is split by `Host.drain`, as in the single-window runtime. -/
theorem window_runtime_budget : Spec.window_runtime_budget := by
  intro σ μ ε ρ lim mode p m
  have turn := resume_turn mode p m
  refine ⟨turn.budget,?_,fun more => ⟨(turn.unfinished more).1,(turn.unfinished more).2.1⟩,?_⟩
  · intro input next out ok
    obtain ⟨_,_,_,_,_,turn⟩ := step_turn ok
    exact turn.budget
  · intro o e w has
    obtain ⟨processed,events,left⟩ := resume_budget mode p m o e w has
    exact ⟨processed,events,(Host.drain_order _).1,left⟩

private theorem same_kept (kept : m.Kept) (free : m.busy = false) (same : next.state = m.state) :
    next.Kept := by
  intro o w there more
  rw [same] at there
  obtain ⟨e,mem⟩ := kept o w there more
  have : m.todo = [] := by simpa [Machine.busy] using free
  rw [this] at mem
  exact (List.not_mem_nil mem).elim

/-- An idle machine has no queued message at all, so admission cannot lose one. -/
theorem window_runtime_kept : Spec.window_runtime_kept := by
  intro σ μ ε ρ lim mode p
  constructor
  · intro cfg serialize next out ok
    obtain ⟨t,_,eq,_,_,_,_,_,kept,_⟩ := start_ok ok
    rw [show next = (Windows.resume p t mode).1 from congrArg Prod.fst eq]
    exact (resume_turn mode p t).kept kept
  · intro m kept
    refine ⟨(resume_turn mode p m).kept kept,?_,?_,?_,?_,?_⟩
    · intro input next out ok
      obtain ⟨free,_,_,_,admitted,turn⟩ := step_turn ok
      exact turn.kept (admitted.kept free kept)
    · intro o msg next ok
      obtain ⟨free,same,_⟩ := completeClipboard_ok ok
      exact same_kept kept free same
    · intro o text next ok
      obtain ⟨free,same,_⟩ := completePaste_ok ok
      exact same_kept kept free same
    · intro o d next ok
      obtain ⟨same,targets,_,has,_⟩ := Machine.fileDrop_queued m next o d ok
      refine same_kept kept ?_ same
      unfold Machine.fileTargets at has
      cases free : m.busy with
      | false => rfl
      | true => simp [free,guard,failure] at has
    · intro free o w there
      by_cases empty : w.host.queue.items = #[]
      · exact empty
      · obtain ⟨e,mem⟩ := kept o w there empty
        rw [show m.todo = [] by simpa [Machine.busy] using free] at mem
        exact (List.not_mem_nil mem).elim

/-- Every continued budget takes at least one entry out of the queue. -/
theorem window_runtime_progress : Spec.window_runtime_progress := by
  intro σ μ ε ρ lim mode p m o e w turn more capacity budget rest
  exact resume_progress mode p m o e w turn more capacity budget rest

private theorem authority (turn : Turn mode p t next out) :
    Spec.WindowAuthority p t out.records.toList ∧
    (t.clipboard = none → Spec.WindowAuthority p t next.clipboard.toList) := by
  obtain ⟨_,commands,asked,_,_,_,delivered,authentic,less,_⟩ := turn.commands
  generalize eq : commands ++ asked.map (fun x => (x.1,.paste x.2)) = issued at delivered
  have all : Spec.WindowAuthority p t issued := by
    intro x hx
    rw [← eq] at hx
    rcases List.mem_append.mp hx with hx | hx
    case inr =>
      obtain ⟨y,mem,rfl⟩ := List.mem_map.mp hx
      exact ⟨.inr ⟨y.2,less.subset (List.mem_append_left _ mem),rfl⟩,fun _ _ guarded => by cases guarded⟩
    refine ⟨.inl (authentic x hx),fun token op guarded => ?_⟩
    rcases authentic x hx with ⟨route,judge,u,v,ran⟩ | ⟨_,_,_,eq⟩ | ⟨_,eq⟩ | ⟨_,eq⟩
    · rw [guarded] at ran
      have := Cmd.execute_checked _ _ _ _ _ (Commands.issued_guard _ _ _ u v _ token op ran)
      exact ⟨this.1,route,judge,this.2⟩
    all_goals
      rw [guarded] at eq
      contradiction
  clear eq
  rcases delivered with ⟨eq,same⟩ | ⟨_,before,r,after,rfl,eq,taken,_⟩
  · rw [eq]
    refine ⟨all,fun free => ?_⟩
    rw [same,free]
    exact fun _ h => (List.not_mem_nil h).elim
  · rw [eq,taken]
    refine ⟨fun x hx => all x ?_,fun _ x hx => all x ?_⟩
    · simp only [List.mem_append,List.mem_cons] at hx ⊢
      exact hx.imp id .inr
    · cases List.mem_singleton.mp hx
      simp

/-- Trace each receipt back to the ledger check of its command. -/
theorem window_runtime_authority : Spec.window_runtime_authority := by
  intro σ μ ε ρ lim mode p m
  have turn := authority (resume_turn mode p m)
  refine ⟨turn.1,turn.2,?_⟩
  intro input next out ok
  obtain ⟨_,t,errors,accepted,admitted,turn⟩ := step_turn ok
  have done := authority turn
  exact ⟨t,errors,accepted,admitted,done.1,fun free => done.2 (admitted.clipboard.trans free)⟩

private theorem frames (turn : Turn mode p t next out) (changed : t.changed = m.changed)
    (declared : t.state.declared = m.state.declared) : Spec.WindowFrames mode p m next out := by
  refine ⟨?_,?_⟩
  · rw [← changed,← declared]
    exact turn.declared
  · intro f hf
    obtain ⟨spec,mem,key,w,subs,published,there,eq⟩ := turn.frames f hf
    exact ⟨spec,mem,key,w,subs,there,eq,Runtime.publishWindow_frame mode w spec subs published⟩

/-- An unfinished turn has no frames, and each frame is one publication of its window. -/
theorem window_runtime_frame : Spec.window_runtime_frame := by
  intro σ μ ε ρ lim mode p m
  have turn := resume_turn mode p m
  refine ⟨?_,frames turn rfl rfl,?_⟩
  · intro some
    by_cases h : m.settles p
    · exact h
    · exact absurd (turn.unfinished h).2.1 some
  · intro input next out ok
    obtain ⟨_,_,_,_,admitted,turn⟩ := step_turn ok
    exact frames turn admitted.changed admitted.declared

/-- The plan is computed from the state that is returned with it. -/
theorem window_runtime_schedule : Spec.window_runtime_schedule := by
  intro σ μ ε ρ lim mode p m
  refine ⟨?_,?_⟩
  · rw [(resume_turn mode p m).plan]
    exact plan_demand _
  · intro input next out ok
    obtain ⟨_,_,_,_,_,turn⟩ := step_turn ok
    rw [turn.plan]
    exact plan_demand _

private theorem agrees {o : Owner} {e : HostInput μ ρ} {w : WindowState μ lim}
    (turn : Turn mode p t next out) (has : t.turn? = some (o,e,w))
    (same : out.processed = (Windows.resume p t mode).2.processed ∧
      out.events = (Windows.resume p t mode).2.events) :
    Spec.WindowMatches mode p t next out o (Runtime.receiveInput p (t.single w) e).writes
      (Runtime.stepWith mode p (t.single w) e) := by
  obtain ⟨processed,events,_⟩ := resume_budget mode p t o e w has
  have one := Runtime.step_order mode p (t.single w) e []
  have messages : (Runtime.stepWith mode p (t.single w) e).2.processed =
      (Host.drain (Runtime.receiveInput p (t.single w) e).state).messages := rfl
  have proc : out.processed = (Runtime.stepWith mode p (t.single w) e).2.processed.map (o,·) := by
    rw [same.1,messages]; exact processed
  have batch : folded mode p t.state.model out.processed =
      (mode.application (Runtime.stepWith mode p (t.single w) e).2.processed).foldl
        (Snapshot.update p) ⟨t.state.model,[]⟩ := by
    rw [proc]
    simp [folded,Function.comp_def]
  refine ⟨?_,proc,same.2.trans events,?_⟩
  · rw [turn.model,batch]
    exact one.1.symm
  · rw [batch]
    obtain ⟨issued,own,records,all⟩ := one.2.1
    have same : Commands.commanded (Runtime.stepWith mode p (t.single w) e).2.records = issued := by
      split at records
      · rw [records.1]
        exact Commands.commanded_append issued _ own
      · rw [records.1]
        simpa using Commands.commanded_append issued [] own
    rw [same]
    exact all.symm

/-- Both runtimes fold the same portion of the same queue. -/
theorem window_runtime_matches : Spec.window_runtime_matches := by
  intro σ μ ε ρ lim mode p m o e w
  refine ⟨fun has => agrees (resume_turn mode p m) has ⟨rfl,rfl⟩,?_⟩
  intro input next out to there ok
  obtain ⟨_,t,errors,accepted,rfl,rfl⟩ := step_ok ok
  have admitted := accept_admitted accepted
  obtain ⟨todo,windows,_⟩ := accept_addressed accepted to
  have has : t.turn? = some (o,e,w) := by simp [Machine.turn?,todo,windows,there]
  have done := agrees ((resume_turn mode p t).report errors.toArray) has ⟨rfl,rfl⟩
  have single : t.single w = m.single w := by
    simp only [Machine.single,admitted.model,admitted.serial]
  rw [single] at done
  exact ⟨done.1,done.2.1,done.2.2.1,by rw [← admitted.model]; exact done.2.2.2⟩

end LeanGtk.Proofs
