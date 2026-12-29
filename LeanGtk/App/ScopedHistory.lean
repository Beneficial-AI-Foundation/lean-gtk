import LeanGtk.App.HistoryIssue
import LeanGtk.App.HistoryReplay

/-! # The gesture behind a scoped clipboard write (Plan.md §4.11 C-1; review/PLAN.md §2, §3b)

`Windows.History` is the history of an ordinary and of a class-only application. A scoped one runs
other functions, which also move reads and grants, so it has the history here. The budgets are the
real ones, from the real launch. Each is kept with the machine before it and its full report.

The two results are those of the other launches. A token that a ledger accepts was issued by one
genuine event of the validated input of one budget, for the same window. A write in the slot was
taken by one budget from the commands that waited, after its checks. -/

namespace LeanGtk.Windows.Restricted.Scoped
open WindowRoster History Activation.Trace

variable {σ μ ε ρ : Type} {lim : Limits} {cfg : Profile} {p : Program σ μ ε ρ}
  {rc : Runtime.Config μ lim} {config : Config μ} {mode : Runtime.Mode μ}
  {m n : Machine σ μ ε ρ lim} {out : Output μ ε} {entries more : List (Entry σ μ ε ρ lim)}
  {o : Owner} {token : UserActivation} {time : Instant}

/-- Every machine of a scoped application, with its budgets in order. Between two budgets the host
may change what no gesture and no route depends on (`Keeps`), and it may empty the slot but not fill
it. This is more than a transport does, so what is proved for these histories holds for each of them.
It may also restart the monitor of protected actions in one window, which the history records. -/
inductive Trail (cfg : Profile) (p : Program σ μ ε ρ) (rc : Runtime.Config μ lim) (config : Config μ)
    (mode : Runtime.Mode μ) : Machine σ μ ε ρ lim → List (Entry σ μ ε ρ lim) → Prop where
  | start {m : Machine σ μ ε ρ lim} {out : Output μ ε} : startMachine cfg p rc config mode = .ok (m,out) →
      Trail cfg p rc config mode m [⟨none,.start out,m⟩]
  | step {m n : Machine σ μ ε ρ lim} {entries : List (Entry σ μ ε ρ lim)} {i : Input μ ρ} {out : Output μ ε} : Trail cfg p rc config mode m entries →
      stepMachine cfg p m i mode = .ok (n,out) →
      Trail cfg p rc config mode n (entries ++ [⟨some m,.step i out,n⟩])
  | resume {m n : Machine σ μ ε ρ lim} {entries : List (Entry σ μ ε ρ lim)} {out : Output μ ε} : Trail cfg p rc config mode m entries →
      resumeMachine cfg p m mode = (n,out) →
      Trail cfg p rc config mode n (entries ++ [⟨some m,.resume out,n⟩])
  | host {m n : Machine σ μ ε ρ lim} {entries : List (Entry σ μ ε ρ lim)} : Trail cfg p rc config mode m entries → Keeps m n →
      (n.clipboard = m.clipboard ∨ n.clipboard = none) → Trail cfg p rc config mode n entries
  | interrupt {m n : Machine σ μ ε ρ lim} {entries : List (Entry σ μ ε ρ lim)} {o : Owner} : Trail cfg p rc config mode m entries →
      Between m (.interrupt o) n →
      Trail cfg p rc config mode n (entries ++ [⟨some m,.host (.interrupt o),n⟩])

/-- The gesture that issued a token. One budget of the history had a native event for this window as
its input, and the window was open. The report of the budget has exactly the events that the
validator made of it. One of them is genuine. When its turn came, the ledger that the window really
had before the budget, after the earlier actions of the same input, issued this token for it, at
this time. It does not say that a person caused the event, or for which action. -/
def Minted (entries : List (Entry σ μ ε ρ lim)) (o : Owner) (token : UserActivation) (time : Instant) :
    Prop :=
  ∃ entry ∈ entries, ∃ prior raw w out left event right,
    entry.prior = some prior ∧ entry.report? = some out ∧ prior.state.windows[o]? = some w ∧
    ((entry.stage = .step (.native o raw) out ∧ prior.state.roster.live o = true) ∨
      (entry.stage = .resume out ∧ prior.turn? = some (o,.native raw,w))) ∧
    out.events = (Validator.run lim w.host.route.stream [raw]).events.map (o,·) ∧
    event ∈ (Validator.run lim w.host.route.stream [raw]).events ∧
    Activation.genuine event = true ∧
    drainActions prior w (.native raw : HostInput μ ρ) = left ++ .input event :: right ∧
    let before := left.foldl (Activation.Trace.advance lim) w.host.route.activation
    (before.observe event).2 = some token ∧ before.now = time

theorem Minted.append (h : Minted entries o token time) (more : List (Entry σ μ ε ρ lim)) :
    Minted (entries ++ more) o token time := by
  obtain ⟨entry,mem,rest⟩ := h
  exact ⟨entry,List.mem_append_left _ mem,rest⟩

/-- Commands and publication add only samples of the clock to a ledger. A new window starts with an
empty one. -/
private theorem published (profile : Option Profile) (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (part : Machine σ μ ε ρ lim × Output μ ε) (born : Born part.1.state) :
    Born (afterStage profile mode p part).1.state ∧
    ∀ o s, ledger? (afterStage profile mode p part).1 o = some s → ∃ samples : List Instant,
      s = (samples.map Action.clock).foldl (Activation.Trace.advance lim)
        ((ledger? part.1 o).getD Activation.State.initial) := by
  have schedule := (output_history profile mode p part).state
  unfold ledger?
  rw [schedule]
  simp only [beforeOutput]
  split
  · refine ⟨born,fun o s found => ⟨[],?_⟩⟩
    rw [found]; rfl
  let b := flushCommands profile part.1 part.2
  have ran := issue_history profile part.1 part.2
  have still : Born b.1.state := born.transfer ran.roster fun o miss => (ran.ledgers o).trans miss
  obtain ⟨_,_,next,all⟩ := publication_ledgers profile mode p b.1 b.2 still
  refine ⟨next,fun o s found => ?_⟩
  have eq := (all o).symm.trans found
  split at eq <;> try contradiction
  obtain ⟨samples,_,clocks⟩ := publication_clocks mode p b.1 o
  refine ⟨samples,?_⟩
  rw [← Option.some.inj eq,clocks,show ledger? b.1 o = _ from ran.ledgers o]
  rfl

private theorem samples_recorded (samples : List Instant) (s : Activation.State)
    (seen : ((samples.map Action.clock).foldl (Activation.Trace.advance lim) s).Recorded token time) :
    s.Recorded token time := by
  induction samples generalizing s with
  | nil => exact seen
  | cons t rest ih => exact s.tick_recorded lim t (ih _ seen)

/-- The first part of a budget adds the actions of its input to the ledger of that window. -/
private theorem staged_ledgers {part : Machine σ μ ε ρ lim × Output μ ε} (h : Staged p m part) (o : Owner) :
    ledger? part.1 o =
      (ledger? m o).map (fun s => (stageActions m o).foldl (Activation.Trace.advance lim) s) := by
  cases turn : m.turn? with
  | none => simp [ledger?,(h.idle turn).1,stageActions,turn,Function.comp_def]
  | some x =>
    obtain ⟨owner,i,w⟩ := x
    obtain ⟨updated,windows,_,_,ledger⟩ := h.turn _ _ _ turn
    have stored : m.state.windows[owner]? = some w := by
      obtain ⟨⟨_,_⟩,_,eq⟩ := Option.bind_eq_some_iff.mp turn
      obtain ⟨_,stored,eq⟩ := Option.map_eq_some_iff.mp eq
      cases eq; exact stored
    simp only [ledger?,windows,Std.HashMap.getElem?_insert,beq_iff_eq,stageActions,turn]
    by_cases same : owner = o
    · subst owner
      simp [stored,ledger,drain_actions]
    · simp [same,Function.comp_def]

/-- One budget. Every ledger is still the replay of some actions. A record in it is an old one of the
same window, or the input of this budget issued it. -/
private theorem budget_ledgers (born : Born m.state) :
    let done := resumeMachine cfg p m mode
    Born done.1.state ∧ ∀ o s, ledger? done.1 o = some s →
      ((∀ old, ledger? m o = some old → ∃ xs, old = replay lim xs) → ∃ xs, s = replay lim xs) ∧
      ∀ token time, s.Recorded token time →
        (∃ old, ledger? m o = some old ∧ old.Recorded token time) ∨
        ∃ raw w left event right, m.turn? = some (o,.native raw,w) ∧
          done.2.events = (Validator.run lim w.host.route.stream [raw]).events.map (o,·) ∧
          drainActions m w (.native raw : HostInput μ ρ) = left ++ .input event :: right ∧
          Activation.genuine event = true ∧
          let before := left.foldl (Activation.Trace.advance lim) w.host.route.activation
          (before.observe event).2 = some token ∧ before.now = time := by
  intro done
  have staged := stageMachine_staged cfg p m mode
  obtain ⟨same,events,_⟩ := resumeMachine_budget cfg p m mode
  let part := stageMachine cfg p m mode
  have mid : Born part.1.state := born.transfer staged.roster fun o miss => by
    rw [staged_ledgers staged,miss]; rfl
  obtain ⟨after,ledgers⟩ := published (some (commands cfg)) mode p part mid
  refine ⟨after.transfer same.roster fun o miss => (same.ledgers o).trans miss,fun o s found => ?_⟩
  obtain ⟨samples,rfl⟩ := ledgers o s ((same.ledgers o).symm.trans found)
  rw [staged_ledgers staged o]
  cases old : ledger? m o with
  | none =>
    refine ⟨fun _ => ⟨samples.map .clock,rfl⟩,fun token time seen => ?_⟩
    exact absurd (samples_recorded samples _ seen) (Activation.State.initial_empty _ _)
  | some first =>
    refine ⟨fun earlier => ?_,fun token time seen => ?_⟩
    · obtain ⟨xs,rfl⟩ := earlier _ rfl
      exact ⟨xs ++ stageActions m o ++ samples.map .clock,by
        simp only [replay,List.foldl_append]; rfl⟩
    · rcases provenance _ _ (samples_recorded samples _ seen) with prior | ⟨left,event,right,eq,real,hit,stamp,_⟩
      · exact .inl ⟨_,rfl,prior⟩
      · right
        have inside : Action.input event ∈ stageActions m o := by rw [eq]; simp
        unfold stageActions at eq inside
        split at eq
        · simp at eq
        rename_i owner i w turn
        split at eq
        · rename_i mine
          subst owner
          simp only [turn,↓reduceIte,drainActions,List.mem_cons,reduceCtorEq,false_or] at inside
          obtain ⟨raw,rfl,validated,_⟩ := input_valid p _ _ _ inside
          have stored : ledger? m o = some w.host.route.activation := by
            obtain ⟨⟨_,_⟩,_,eq⟩ := Option.bind_eq_some_iff.mp turn
            obtain ⟨_,stored,eq⟩ := Option.map_eq_some_iff.mp eq
            cases eq
            simp only [ledger?,stored,Option.map_some]
          cases Option.some.inj (old.symm.trans stored)
          refine ⟨raw,w,left,event,right,turn,?_,eq,real,hit,stamp⟩
          obtain ⟨_,_,_,report,_⟩ := staged.turn _ _ _ turn
          have flow : (afterStage (some (commands cfg)) mode p part).2.events = part.2.events := by
            rw [(output_history (some (commands cfg)) mode p part).events]
            simp only [beforeOutput]
            split
            · rfl
            · exact (publication_map _ mode p _ _).1.events.trans (issue_history _ part.1 part.2).events
          exact events.trans (flow.trans (report.trans (congrArg (List.map (o,·)) validated)))
        · simp at eq

private theorem drained (event : Event) (raw : RawEvent) (w : WindowState μ lim)
    (inside : Action.input event ∈ drainActions m w (.native raw : HostInput μ ρ)) :
    event ∈ (Validator.run lim w.host.route.stream [raw]).events := by
  simpa [drainActions,inputActions,Machine.single] using inside

/-- What holds for every machine of a history. -/
private structure Known (m : Machine σ μ ε ρ lim) (entries : List (Entry σ μ ε ρ lim)) : Prop where
  born : Born m.state
  replayed : ∀ o s, ledger? m o = some s → ∃ xs, s = replay lim xs
  minted : ∀ o s, ledger? m o = some s → ∀ token time, s.Recorded token time →
    Minted entries o token time

private theorem Known.same (h : Known m entries) (roster : n.state.roster = m.state.roster)
    (ledgers : ∀ o, ledger? n o = ledger? m o) : Known n entries :=
  ⟨h.born.transfer roster fun o miss => (ledgers o).trans miss,
    fun o s found => h.replayed o s ((ledgers o).symm.trans found),
    fun o s found => h.minted o s ((ledgers o).symm.trans found)⟩

private theorem Known.keeps (h : Known m entries) (same : Keeps m n) : Known n entries :=
  h.same same.roster same.ledgers

private theorem known (run : Trail cfg p rc config mode m entries) : Known m entries := by
  induction run with
  | @start m out ok =>
    obtain ⟨first,seeded,same,_,_⟩ := startMachine_budget ok
    have opened := seed_opened seeded
    have empty : first.turn? = none := by simp [Machine.turn?,opened.todo]
    obtain ⟨born,ledgers⟩ := budget_ledgers (cfg := cfg) (p := p) (mode := mode) opened.born
    have fresh {o s} (found : ledger? first o = some s) : s = replay lim [.clock 0] := by
      obtain ⟨w,stored,rfl⟩ := Option.map_eq_some_iff.mp found
      exact (opened.fresh o w stored).2.2
    refine Known.keeps ⟨born,fun o s found => (ledgers o s found).1 fun old at_ => ⟨_,fresh at_⟩,
      fun o s found token time seen => ?_⟩ same
    rcases (ledgers o s found).2 token time seen with ⟨old,at_,seen⟩ | ⟨_,_,_,_,_,turn,_⟩
    · rw [fresh at_] at seen
      exact absurd seen ((Activation.Trace.fresh lim 0).2.2.2 token time)
    · rw [empty] at turn; contradiction
  | @step m entries i n out _ ok ih =>
    obtain ⟨idle,u,errors,got,rfl,events⟩ := stepMachine_budget ok
    obtain ⟨serial,roster,same,_⟩ := admit_history got
    obtain ⟨born,ledgers⟩ := budget_ledgers (cfg := cfg) (p := p) (mode := mode)
      (ih.born.transfer roster fun o miss => (same o).trans miss)
    refine ⟨born,fun o s found => (ledgers o s found).1 fun old at_ =>
      ih.replayed o old ((same o).symm.trans at_),fun o s found token time seen => ?_⟩
    rcases (ledgers o s found).2 token time seen with ⟨old,at_,seen⟩ | ⟨raw,w,left,event,right,turn,report,order,real,hit⟩
    · exact (ih.minted o old ((same o).symm.trans at_) token time seen).append _
    · obtain ⟨⟨owner,input⟩,head,at_⟩ := Option.bind_eq_some_iff.mp turn
      obtain ⟨_,stored,eq⟩ := Option.map_eq_some_iff.mp at_
      cases eq
      rcases native_origin got (List.mem_of_mem_head? head) with old | rfl
      · have none : m.todo = [] := by simpa [Machine.busy] using idle
        simp [none] at old
      · have windows := (accept_addressed got rfl).2.1
        rw [windows] at stored
        have order' : drainActions m w (.native raw : HostInput μ ρ) = left ++ .input event :: right := by
          rw [← order]
          simp only [drainActions,inputActions,Machine.single,serial]
        exact ⟨_,List.mem_append_right _ (List.mem_singleton.mpr rfl),m,raw,w,out,left,event,right,
          rfl,rfl,stored,.inl ⟨rfl,(accept_target got rfl).1⟩,events.symm.trans report,
          drained event raw w (by rw [order']; simp),real,order',hit⟩
  | @resume m entries n out _ ok ih =>
    obtain ⟨born,ledgers⟩ := budget_ledgers (cfg := cfg) (p := p) (mode := mode) ih.born
    rw [ok] at born ledgers
    refine ⟨born,fun o s found => (ledgers o s found).1 (ih.replayed o),fun o s found token time seen => ?_⟩
    rcases (ledgers o s found).2 token time seen with ⟨old,at_,seen⟩ | ⟨raw,w,left,event,right,turn,report,order,real,hit⟩
    · exact (ih.minted o old at_ token time seen).append _
    · obtain ⟨⟨owner,input⟩,head,at_⟩ := Option.bind_eq_some_iff.mp turn
      obtain ⟨_,stored,eq⟩ := Option.map_eq_some_iff.mp at_
      cases eq
      exact ⟨_,List.mem_append_right _ (List.mem_singleton.mpr rfl),m,raw,w,out,left,event,right,
        rfl,rfl,stored,.inr ⟨rfl,turn⟩,report,
        drained event raw w (by rw [order]; simp),real,order,hit⟩
  | host _ same _ ih => exact ih.keeps same
  | interrupt _ change ih =>
    obtain ⟨_,_,roster,ledgers⟩ := change.keeps
    have h := ih.same roster ledgers
    exact ⟨h.born,h.replayed,fun o s found token time seen => (h.minted o s found token time seen).append _⟩

/-- Every window of a history was declared by a budget of it. -/
theorem Trail.born (run : Trail cfg p rc config mode m entries) : Born m.state := (known run).born

/-- A token that the ledger of a window accepts at a sample was issued for a gesture in that window,
not after the clock of the ledger, and the sample is within its deadline. No sample after the
deadline is accepted. -/
theorem Trail.minted (run : Trail cfg p rc config mode m entries) {s : Activation.State}
    (stored : ledger? m o = some s) {now : Instant}
    (accepted : (s.tick lim now).accepts lim token = true) :
    ∃ issued, Minted entries o token issued ∧ issued ≤ s.now ∧
      max s.now now ≤ issued + lim.activationWindow ∧
      ∀ later, issued + lim.activationWindow < later → (s.tick lim later).accepts lim token = false := by
  have all := known run
  obtain ⟨issued,record,_,bound⟩ := (Activation.State.accepts_iff ..).mp accepted
  have seen := s.tick_recorded lim now record
  obtain ⟨xs,rfl⟩ := all.replayed o s stored
  have mint := recorded seen
  refine ⟨issued,all.minted o _ stored token issued seen,mint.bounds.2,bound,fun later past => ?_⟩
  refine Bool.eq_false_iff.mpr fun again => ?_
  obtain ⟨other,record,_,bound⟩ := (Activation.State.accepts_iff ..).mp again
  rw [← mint.same_time (recorded (Activation.State.tick_recorded _ lim later record))] at bound
  exact absurd (Nat.le_trans (Nat.le_max_right _ _) bound) (Nat.not_le.mpr past)

/-! ## The command in the slot -/

/-- The budget that took this write from the commands that waited. The slot was empty before. The
same input came first (`stageMachine`). Then the write was in the queue with this token and this
text, its class was granted, its window was open, and the ledger of the window accepted the token.
Since then every budget began and ended with this command in the slot. -/
def Issued (cfg : Profile) (p : Program σ μ ε ρ) (rc : Runtime.Config μ lim) (mode : Runtime.Mode μ)
    (entries : List (Entry σ μ ε ρ lim)) (o : Owner) (r : Commands.Receipt μ ε)
    (token : UserActivation) (text : String) : Prop :=
  r.request = .privileged token (.clipboardWrite text) ∧ r.command = .clipboardWrite token text ∧
  ∃ pre entry post input, entries = pre ++ entry :: post ∧ (o,r) ∈ entry.slots ∧
    (∀ e ∈ post, e.prior.bind (·.clipboard) = some (o,r) ∧ e.result.clipboard = some (o,r)) ∧
    entry.budget? p rc true = some input ∧
    let source := (stageMachine cfg p input mode).1
    (o,r.command) ∈ source.waiting ∧ Capability.clipboardWrite ∈ cfg.policy.grants ∧
    source.state.roster.live o = true ∧
    ∃ w, source.state.windows[o]? = some w ∧ w.host.route.activation.accepts lim token = true

/-- A privileged command in the slot after a budget was there before, or this budget took it from the
queue after every check. -/
private theorem budget_slot {x : Owner × Commands.Receipt μ ε} {op : Privileged}
    (full : (resumeMachine cfg p m mode).1.clipboard = some x)
    (ask : x.2.request = .privileged token op) :
    m.clipboard = some x ∨
      m.clipboard = none ∧ Checked (some (commands cfg)) (stageMachine cfg p m mode).1 x := by
  have staged := (stageMachine_staged cfg p m mode).slot
  have held := (resumeMachine_budget cfg p m mode).2.2 _ x.2 _ _ full ask
  rw [← staged]
  let part := stageMachine cfg p m mode
  have active := (isPrivileged_iff x).mpr ⟨token,op,ask⟩
  have pick {c : Option (Owner × Commands.Receipt μ ε)}
      (eq : c.filter isPrivileged = some x) : c = some x := by
    obtain ⟨rfl,_⟩ := Option.filter_eq_some_iff.mp eq
    rfl
  have done := (output_history (some (commands cfg)) mode p part).privileged_slot
  rw [show (afterStage _ mode p part).1.clipboard = some x from held] at done
  simp only [beforeOutput] at done
  split at done
  · exact .inl (pick (by rw [← done]; simp [Option.filter,active]))
  · let b := flushCommands (some (commands cfg)) part.1 part.2
    have pub := (publication_map (some (commands cfg)) mode p b.1 b.2).1.privileged.2
    have took : b.1.clipboard = some x :=
      pick (by rw [← pub]; exact done.symm.trans (by simp [Option.filter,active]))
    have ran := issue_history (some (commands cfg)) part.1 part.2
    obtain ⟨_,_,_,_,delivered,_⟩ := ran.decisions
    rcases delivered with ⟨_,same⟩ | ⟨free,_⟩
    · exact .inl (same.symm.trans took)
    · exact .inr ⟨free,ran.authority.2 free x (by rw [took]; simp)⟩

private theorem Issued.kept {r : Commands.Receipt μ ε} {text : String}
    (h : Issued cfg p rc mode entries o r token text) {e : Entry σ μ ε ρ lim}
    (before : e.prior.bind (·.clipboard) = some (o,r)) (after : e.result.clipboard = some (o,r)) :
    Issued cfg p rc mode (entries ++ [e]) o r token text := by
  obtain ⟨ask,command,pre,entry,post,input,split,took,kept,rest⟩ := h
  refine ⟨ask,command,pre,entry,post ++ [e],input,by rw [split]; simp,took,fun x mem => ?_,rest⟩
  rcases List.mem_append.mp mem with mem | mem
  · exact kept x mem
  · cases List.mem_singleton.mp mem; exact ⟨before,after⟩

private theorem Issued.first {r : Commands.Receipt μ ε} {text : String} {e : Entry σ μ ε ρ lim}
    {input : Machine σ μ ε ρ lim} (ask : r.request = .privileged token (.clipboardWrite text))
    (free : e.prior.bind (·.clipboard) = none) (after : e.result.clipboard = some (o,r))
    (budget : e.budget? p rc true = some input)
    (checked : Checked (some (commands cfg)) (stageMachine cfg p input mode).1 (o,r)) :
    Issued cfg p rc mode (entries ++ [e]) o r token text := by
  obtain ⟨command,queued,granted,live,stored⟩ := checked _ _ ask
  have command : r.command = .clipboardWrite token text := command
  refine ⟨ask,command,entries,e,[],input,rfl,by simp [Entry.slots,free,after],
    (fun _ mem => nomatch mem),budget,queued,?_,live,stored⟩
  have grant := granted _ rfl
  rw [show Capability.command (o,r).2.command = .clipboardWrite by rw [command]; rfl] at grant
  exact (List.mem_filter.mp grant).1

/-- A write in the slot of a scoped application came from one checked budget of its history. -/
theorem Trail.issued (run : Trail cfg p rc config mode m entries) {r : Commands.Receipt μ ε}
    {text : String} (full : m.clipboard = some (o,r))
    (ask : r.request = .privileged token (.clipboardWrite text)) :
    Issued cfg p rc mode entries o r token text := by
  induction run with
  | start ok =>
    obtain ⟨first,seeded,_,slot,_⟩ := startMachine_budget ok
    rcases budget_slot (slot.symm.trans full) ask with held | ⟨_,checked⟩
    · rw [(seed_commands seeded).2.2.1] at held; contradiction
    · exact .first (entries := []) ask rfl full (by simp [Entry.budget?,seeded,Except.toOption]) checked
  | step _ ok ih =>
    obtain ⟨_,u,errors,got,rfl,_⟩ := stepMachine_budget ok
    have same := (accept_admitted got).clipboard
    rcases budget_slot full ask with held | ⟨free,checked⟩
    · exact (ih (same.symm.trans held)).kept (same.symm.trans held) full
    · exact .first ask (same.symm.trans free) full (by simp [Entry.budget?,got,Except.toOption]) checked
  | resume _ ok ih =>
    have eq := congrArg Prod.fst ok
    rcases budget_slot (by rw [eq]; exact full) ask with held | ⟨free,checked⟩
    · exact (ih held).kept held full
    · exact .first ask free full rfl checked
  | host _ _ slot ih =>
    rcases slot with same | none
    · exact ih (same.symm.trans full)
    · rw [none] at full; contradiction
  | interrupt _ change ih =>
    cases change
    exact (ih full).kept full full

theorem Trail.trans (run : Trail cfg p rc config mode m entries) (same : n.state = m.state)
    (slot : n.clipboard = m.clipboard ∨ n.clipboard = none) : Trail cfg p rc config mode n entries :=
  run.host (.of_state same) slot

/-- The events that the budgets of a history reported, in order. -/
def budgetEvents (entries : List (Entry σ μ ε ρ lim)) : List (Owner × Event) :=
  (entries.filterMap Entry.report?).flatMap (·.events)

theorem budgetEvents_append (xs ys : List (Entry σ μ ε ρ lim)) :
    budgetEvents (xs ++ ys) = budgetEvents xs ++ budgetEvents ys := by
  simp [budgetEvents]

end LeanGtk.Windows.Restricted.Scoped
