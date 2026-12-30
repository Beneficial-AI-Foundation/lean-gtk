import LeanGtk.App.ScopedHistory

/-! # What a restricted application says and is answered, over a whole run (Plan.md §4.7 V-5, V-10; review/PLAN.md §3b)

`Windows.Run.exact` and `Windows.Run.source` are for the runtime without a profile. Here is the same for the two restricted
launches: the one by classes of requests (`History.Run (some …)`) and the default one on X11, with a grant for each
clipboard transfer (`Scoped.Trail`). Each budget of both is an `Answers`, so the induction is done once. -/

namespace LeanGtk.Windows
open WindowRoster

variable {σ μ ε ρ : Type} {lim : Limits} {commands host : Capability.Policy} {mode : Runtime.Mode μ}
  {p : Program σ μ ε ρ} {m t next : Machine σ μ ε ρ lim} {out : Output μ ε}
  {seen : List (Owner × μ)} {records slots : List (Owner × Commands.Receipt μ ε)}

namespace Restricted

/-- What holds after any part of a run, for all messages that were processed (`seen`), all receipts of the reports
(`records`) and all that were put in the clipboard slot (`slots`). -/
structure Spoken (commands host : Capability.Policy) (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (m : Machine σ μ ε ρ lim) (seen : List (Owner × μ)) (records slots : List (Owner × Commands.Receipt μ ε)) :
    Prop where
  model : m.state.model = (folded mode p p.init.1 seen).model
  answered : ∃ (issued : List (Answer μ ε)) (every : List (Bool × Cmd μ ε)),
    issued.filterMap (·.1) ++ m.waiting.map Prod.snd = every.map Prod.snd ∧
    Mixed every (p.init.2 ++ (folded mode p p.init.1 seen).commands) ∧
    (∀ x ∈ issued, Answered commands host x) ∧
    records.Sublist (issued.map Prod.snd) ∧ slots.Sublist (issued.map Prod.snd) ∧
    issued.length = records.length + slots.length
  declared : ∃ past, past <+: seen ∧ p.windows (folded mode p p.init.1 past).model lim
    m.state.cfg.context.scale = .ok m.state.declared

private theorem silent (mode : Runtime.Mode μ) (p : Program σ μ ε ρ) (model : σ) :
    folded mode p model ([] : List (Owner × μ)) = ⟨model,[]⟩ := by
  cases mode <;> rfl

/-- Before the first budget only the commands of `init` wait. -/
theorem Spoken.seed {cfg : Runtime.Config μ lim} {serialize : Bool} (ok : History.seed p cfg serialize = .ok m) :
    Spoken commands host mode p m [] [] [] := by
  obtain ⟨model,_,_,_,first,_,waiting⟩ := History.seed_commands ok
  refine ⟨by rw [model,silent],⟨[],p.init.2.map (false,·),?_,⟨?_,?_⟩,by simp,by simp,by simp,rfl⟩,
    ⟨[],List.prefix_refl _,?_⟩⟩
  · simp [waiting,Function.comp_def]
  · simp [List.filter_map,Function.comp_def,silent]
  · intro x mem field
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
    cases field
  · rw [silent,(History.seed_blank ok).1]
    exact History.seed_declared ok

/-- One more budget, from a machine that says the same. -/
theorem Spoken.more (h : Spoken commands host mode p m seen records slots)
    (budget : Answers commands host mode p t next out) (model : t.state.model = m.state.model)
    (declared : t.state.declared = m.state.declared)
    (scale : t.state.cfg.context.scale = m.state.cfg.context.scale) (waiting : t.waiting = m.waiting)
    (slot : t.clipboard = m.clipboard) :
    Spoken commands host mode p next (seen ++ out.processed) (records ++ out.records.toList)
      (slots ++ if m.clipboard.isNone then next.clipboard.toList else []) := by
  obtain ⟨old,every,all,mixed,good,a,b,c⟩ := h.answered
  obtain ⟨new,all',good',given⟩ := budget.answered
  have after := budget.model
  rw [model,h.model] at after all'
  rw [waiting] at all'
  rw [slot] at given
  have split : out.records.toList.Sublist (new.map Prod.snd) ∧
      (if m.clipboard.isNone then next.clipboard.toList else []).Sublist (new.map Prod.snd) ∧
      new.length = out.records.toList.length + (if m.clipboard.isNone then next.clipboard.toList else []).length := by
    rw [← List.length_map (f := Prod.snd) (as := new)]
    rcases given with ⟨eq,same⟩ | ⟨free,x,r,y,same,eq,taken,_⟩
    · rw [eq,same]
      cases m.clipboard <;> simp
    · rw [same,eq,free,taken]
      simp
      omega
  obtain ⟨a',b',c'⟩ := split
  refine ⟨by rw [folded_append]; exact after,?_,?_⟩
  · rw [folded_append]
    refine ⟨old ++ new,_,?_,(List.append_assoc ..) ▸ mixed.add p t _,List.forall_mem_append.mpr ⟨good,good'⟩,
      by rw [List.map_append]; exact a.append a',by rw [List.map_append]; exact b.append b',?_⟩
    · rw [List.filterMap_append,List.append_assoc,all',← List.append_assoc,all]
      simp [Function.comp_def]
    · simp only [List.length_append,c,c']
      omega
  · rcases budget.declared with same | fresh
    · obtain ⟨past,before,ok⟩ := h.declared
      exact ⟨past,before.trans (List.prefix_append _ _),by rw [budget.scale,scale,same,declared]; exact ok⟩
    · refine ⟨_,List.prefix_refl _,?_⟩
      rw [folded_append,← after]
      exact fresh

/-- What the host does between two budgets says nothing. -/
theorem Spoken.quiet (h : Spoken commands host mode p m seen records slots) (model : next.state.model = m.state.model)
    (declared : next.state.declared = m.state.declared)
    (scale : next.state.cfg.context.scale = m.state.cfg.context.scale) (waiting : next.waiting = m.waiting) :
    Spoken commands host mode p next seen records slots :=
  ⟨model.trans h.model,by rw [waiting]; exact h.answered,by rw [declared,scale]; exact h.declared⟩

end Restricted

namespace History

/-- All messages that the update function got in a history, in order. -/
def processed (entries : List (Entry σ μ ε ρ lim)) : List (Owner × μ) :=
  (entries.filterMap Entry.report?).flatMap (·.processed)

/-- All receipts that the host got in the reports of a history, in order. -/
def reported (entries : List (Entry σ μ ε ρ lim)) : List (Owner × Commands.Receipt μ ε) :=
  (entries.filterMap Entry.report?).flatMap (·.records.toList)

/-- All receipts that a budget put in the clipboard slot, in order. -/
def slotted (entries : List (Entry σ μ ε ρ lim)) : List (Owner × Commands.Receipt μ ε) :=
  entries.flatMap Entry.slots

end History

namespace Restricted

variable {entries : List (History.Entry σ μ ε ρ lim)}

private theorem reported (h : Spoken commands host mode p next (History.processed entries ++ out.processed)
      (History.reported entries ++ out.records.toList)
      (History.slotted entries ++ if m.clipboard.isNone then next.clipboard.toList else []))
    {e : History.Entry σ μ ε ρ lim} (prior : e.prior = some m) (result : e.result = next)
    (report : ∃ done, e.report? = some done ∧ done.processed = out.processed ∧ done.records = out.records) :
    Spoken commands host mode p next (History.processed (entries ++ [e])) (History.reported (entries ++ [e]))
      (History.slotted (entries ++ [e])) := by
  obtain ⟨done,report,messages,receipts⟩ := report
  simpa [History.processed,History.reported,History.slotted,History.Entry.slots,prior,report,messages,receipts,result] using h

private theorem unreported (h : Spoken commands host mode p next (History.processed entries) (History.reported entries)
      (History.slotted entries))
    {e : History.Entry σ μ ε ρ lim} (prior : e.prior = some m) (report : e.report? = none)
    (result : e.result = next) (slot : next.clipboard = m.clipboard ∨ next.clipboard = none) :
    Spoken commands host mode p next (History.processed (entries ++ [e])) (History.reported (entries ++ [e]))
      (History.slotted (entries ++ [e])) := by
  have none_ : e.slots = [] := by
    simp only [History.Entry.slots,prior,Option.bind_some,result]
    rcases slot with same | same <;> rw [same] <;> cases m.clipboard <;> simp
  simpa [History.processed,History.reported,History.slotted,none_,report,List.filterMap_cons] using h

/-- Every history of an application that is restricted by classes. -/
theorem spoken {cfg : Profile} {rc : Runtime.Config μ lim} {serialize : Bool}
    (run : History.Run (some cfg) p rc mode serialize m entries) :
    Spoken cfg.policy cfg.policy mode p m (History.processed entries) (History.reported entries) (History.slotted entries) := by
  induction run with
  | @start m out ok =>
    rw [History.launch_seed] at ok
    cases found : History.seed p rc serialize with
    | error e => rw [found] at ok; contradiction
    | ok first =>
      rw [found] at ok
      have turn : resumeMachine cfg p first mode = (m,out) := Except.ok.inj ok
      have budget := resumeMachine_answers cfg p first mode
      rw [turn] at budget
      have free := (History.seed_commands found).2.2.1
      have h := (Spoken.seed found).more budget rfl rfl rfl rfl rfl
      simpa [History.processed,History.reported,History.slotted,History.Entry.slots,History.Entry.report?,free] using h
  | @step m entries i next out _ ok ih =>
    obtain ⟨_,u,_,a,got,turn,rfl⟩ := History.advance_accepted ok
    have same := accept_admitted got
    have budget := resumeMachine_answers cfg p u mode
    rw [show resumeMachine cfg p u mode = (next,a) from turn] at budget
    exact reported (ih.more budget same.model same.declared same.scale same.waiting same.clipboard) rfl rfl ⟨_,rfl,rfl,rfl⟩
  | @resume m entries next out _ ok ih =>
    have budget := resumeMachine_answers cfg p m mode
    rw [show resumeMachine cfg p m mode = (next,out) from ok] at budget
    exact reported (ih.more budget rfl rfl rfl rfl rfl) rfl rfl ⟨_,rfl,rfl,rfl⟩
  | host _ change ih =>
    obtain ⟨model,declared,scale,waiting,slot⟩ := change.said
    exact unreported (ih.quiet model declared scale waiting) rfl rfl rfl slot
  | rejected _ _ ih => exact unreported ih rfl rfl rfl (.inl rfl)

/-- Every history of the default restricted launch. -/
theorem Scoped.Trail.spoken {cfg : Profile} {rc : Runtime.Config μ lim} {config : Scoped.Config μ}
    (run : Trail cfg p rc config mode m entries) :
    Spoken (Scoped.commands cfg).policy cfg.policy mode p m (History.processed entries) (History.reported entries)
      (History.slotted entries) := by
  induction run with
  | @start m out ok =>
    obtain ⟨first,found,same,slot,rfl⟩ := startMachine_budget ok
    have budget := Scoped.resumeMachine_answers cfg p first mode
    have free := (History.seed_commands found).2.2.1
    have h := ((Spoken.seed found).more budget rfl rfl rfl rfl rfl).quiet same.model same.declared same.scale same.waiting
    rw [← slot] at h
    simpa [History.processed,History.reported,History.slotted,History.Entry.slots,History.Entry.report?,free] using h
  | @step m next entries i out _ ok ih =>
    obtain ⟨_,u,errors,got,rfl,rfl⟩ := stepMachine_exact ok
    have same := accept_admitted got
    exact reported (ih.more (Scoped.resumeMachine_answers cfg p u mode) same.model same.declared same.scale same.waiting
      same.clipboard) rfl rfl ⟨_,rfl,rfl,rfl⟩
  | @resume m next entries out _ ok ih =>
    have budget := Scoped.resumeMachine_answers cfg p m mode
    rw [ok] at budget
    exact reported (ih.more budget rfl rfl rfl rfl rfl) rfl rfl ⟨_,rfl,rfl,rfl⟩
  | host _ same _ _ ih => exact ih.quiet same.model same.declared same.scale same.waiting
  | interrupt _ change ih =>
    obtain ⟨model,declared,scale,waiting,slot⟩ := change.said
    exact unreported (ih.quiet model declared scale waiting) rfl rfl rfl slot

end Restricted

end LeanGtk.Windows
