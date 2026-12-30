import LeanGtk.App.Deliveries
import LeanGtk.App.ScopedHistory

/-! # What a scoped application shows and gives to the pointer (Plan.md §4.6 H-1, H-4, §4.7 V-5; review/PLAN.md §2, §6)

`Windows.History.Run` belongs to the ordinary and the class-only launch. A scoped launch runs other
budgets, and its history is `Trail`. This module replays a `Trail` as `Publication`, `Samples` and
`Deliveries` replay a run: which view was published last, what the monitor of protected actions was
told, and what the targets of the pointer were given.

The bridge between the two is `stageMachine_keeps`. The input of a scoped budget leaves every window
with the route that the class-only budget leaves, up to the ticket of a pending paste. After the
input both run the same commands and the same publisher (`resumeMachine_budget`). So only the claim
about one budget is new here, and it reuses the proofs for each half. -/

namespace LeanGtk.Windows.Restricted.Scoped
open WindowRoster History Presented

variable {σ μ ε ρ : Type} {lim : Limits}

/-! ## The replay of a scoped history -/

/-- The machine that a scoped budget hands to the publisher. A budget with input left over has none,
and neither has one after which nothing has to be opened, closed or drawn. -/
def Trail.offered? (cfg : Profile) (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (m : Machine σ μ ε ρ lim) : Option (Machine σ μ ε ρ lim) :=
  let part := stageMachine cfg p m mode
  if part.1.busy then none else
    let t := (flushCommands (some (commands cfg)) part.1 part.2).1
    if publicationIdle t then none else some t

/-- What one entry of a scoped history did to one address. It is computed from the call and the
machine before it. The machine after it is not read. -/
def Trail.Did (cfg : Profile) (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (rc : Runtime.Config μ lim) (o : Owner) (e : Entry σ μ ε ρ lim) : Outcome μ lim → Prop :=
  Offered mode p o ((e.source? p rc true).bind (Trail.offered? cfg mode p))

/-- What one window lifetime presents after these entries. It starts blank. -/
abbrev Trail.Last (cfg : Profile) (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (rc : Runtime.Config μ lim) (o : Owner) : List (Entry σ μ ε ρ lim) → Screen μ lim → Prop :=
  Replay (Trail.Did cfg mode p rc o) Outcome.next .blank

/-- The notices of one entry for one window lifetime, from the call and the machine before it. -/
def Trail.Noted (cfg : Profile) (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (rc : Runtime.Config μ lim) (o : Owner) (e : Entry σ μ ε ρ lim) (ns : List (Notice μ lim)) : Prop :=
  ∃ c, Trail.Did cfg mode p rc o e c ∧
    let source := e.source? p rc true
    ns = (changeNotices o e ++ source.elim [] (stageNotices · o)) ++
      (source.bind (Trail.offered? cfg mode p)).elim [] (turnNotices p · o c)

/-- What the monitor of one window lifetime must have been told after these entries. -/
abbrev Trail.Watched (cfg : Profile) (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (rc : Runtime.Config μ lim) (o : Owner) : List (Entry σ μ ε ρ lim) → Watch μ lim → Prop :=
  Replay (Trail.Noted cfg mode p rc o) (Watch.next rc.host.routing.accept) {}

/-- What one entry gave to the targets of the pointer in one window lifetime. -/
def Trail.Dealt (cfg : Profile) (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (rc : Runtime.Config μ lim) (o : Owner) (e : Entry σ μ ε ρ lim)
    (ds : List (Grab.Delivery μ lim)) : Prop :=
  ∃ c, Trail.Did cfg mode p rc o e c ∧
    let source := e.source? p rc true
    ds = source.elim [] (stageSent · o) ++
      (source.bind (Trail.offered? cfg mode p)).elim [] (turnSent p · o c)

/-- Everything that these entries gave in one window lifetime, in order. -/
abbrev Trail.Trace (cfg : Profile) (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (rc : Runtime.Config μ lim) (o : Owner) :
    List (Entry σ μ ε ρ lim) → List (Grab.Delivery μ lim) → Prop :=
  Replay (Trail.Dealt cfg mode p rc o) (fun ds all => all ++ ds) []

variable {cfg : Profile} {p : Program σ μ ε ρ} {rc : Runtime.Config μ lim} {config : Config μ}
  {mode : Runtime.Mode μ} {m n : Machine σ μ ε ρ lim} {entries : List (Entry σ μ ε ρ lim)} {o : Owner}

/-- The replay of the screen has one result. -/
theorem Trail.Last.unique {a b : Screen μ lim} (x : Trail.Last cfg mode p rc o entries a)
    (y : Trail.Last cfg mode p rc o entries b) : a = b :=
  Replay.unique (Did := Trail.Did cfg mode p rc o) (fun _ _ _ => Offered.unique) x y

/-- So has the replay of the monitor. -/
theorem Trail.Watched.unique {a b : Watch μ lim} (x : Trail.Watched cfg mode p rc o entries a)
    (y : Trail.Watched cfg mode p rc o entries b) : a = b := by
  refine Replay.unique (Did := Trail.Noted cfg mode p rc o) (fun _ _ _ h k => ?_) x y
  obtain ⟨c,did,rfl⟩ := h
  obtain ⟨d,did',rfl⟩ := k
  rw [Offered.unique did did']

/-- And the entries have one trace. -/
theorem Trail.Trace.unique {xs ys : List (Grab.Delivery μ lim)} (x : Trail.Trace cfg mode p rc o entries xs)
    (y : Trail.Trace cfg mode p rc o entries ys) : xs = ys := by
  refine Replay.unique (Did := Trail.Dealt cfg mode p rc o) (fun _ _ _ h k => ?_) x y
  obtain ⟨c,did,rfl⟩ := h
  obtain ⟨d,did',rfl⟩ := k
  rw [Offered.unique did did']

private theorem handed_kept {t : Machine σ μ ε ρ lim} {c : Outcome μ lim}
    (h : Turned mode p t o c) (none : handed? p t o = none) : c = .kept := by
  unfold handed? at none
  cases h with
  | drawn slot | undrawn slot => simp [slot] at none
  | removed slot there =>
    rw [slot] at none
    rw [show t.state.windows[o]? = Option.none from none] at there
    contradiction
  | absent => rfl

private theorem turn_notices (source : Option (Machine σ μ ε ρ lim)) {c : Outcome μ lim}
    (did : Offered mode p o source c) :
    ∃ time ratio, source.elim [] (turnNotices p · o c) = c.notices time ratio := by
  cases did with
  | idle => exact ⟨0,none,rfl⟩
  | @turned t c did =>
    simp only [Option.elim_some,turnNotices]
    cases h : handed? p t o with
    | none => rw [handed_kept did h]; exact ⟨0,none,rfl⟩
    | some w => exact ⟨_,_,rfl⟩

private theorem before_moved (o : Owner) (e : Entry σ μ ε ρ lim)
    (source : Option (Machine σ μ ε ρ lim)) :
    ∀ n ∈ changeNotices o e ++ source.elim [] (stageNotices · o),
      n = .restart ∨ ∃ t at' b, n = .moved t at' b := by
  intro n mem
  rcases List.mem_append.mp mem with change | stage
  · unfold changeNotices at change
    repeat' split at change
    all_goals simp at change
    exact .inl change
  · cases source with
    | none => simp at stage
    | some m =>
      simp only [Option.elim_some,stageNotices] at stage
      repeat' split at stage
      · exact inputNotices_moved _ _ n stage
      all_goals simp at stage

/-- The screen of the monitor is the last published view, and each of its samples shows a view that was
the last one once. -/
theorem Trail.Watched.last {a : Watch μ lim} (h : Trail.Watched cfg mode p rc o entries a) :
    Trail.Last cfg mode p rc o entries a.screen ∧
      a.Traced (Trail.Last cfg mode p rc o) rc.host.routing.accept entries := by
  induction h with
  | nil => exact ⟨.nil,fun _ mem => (List.not_mem_nil mem).elim⟩
  | @snoc es e a ns _ noted ih =>
    obtain ⟨c,did,eq⟩ := noted
    have next : Trail.Last cfg mode p rc o (es ++ [e]) (c.next a.screen) := ih.1.snoc did
    obtain ⟨time,ratio,turn⟩ := turn_notices _ did
    dsimp only at eq
    rw [turn] at eq
    subst eq
    refine ⟨?_,ih.2.snoc ih.1 _ (before_moved o e _) c next time ratio⟩
    rw [Watch.next_append,Watch.next_outcome,Watch.next_moved _ _ _ (before_moved o e _)]
    exact next

/-! ## One budget -/

-- The claims about a machine read the roster, the host settings and what its windows route with.
private theorem monitored_same {host : Host.Config μ lim} {a : Watch μ lim} (h : Monitored host m o a)
    (roster : n.state.roster = m.state.roster) (hosting : n.state.cfg.host = m.state.cfg.host)
    (routes : (n.state.windows[o]?).map routed = (m.state.windows[o]?).map routed) :
    Monitored host n o a := by
  refine ⟨hosting.trans h.1,?_⟩
  have h := h.2
  rw [roster]
  cases old : m.state.windows[o]? <;> cases new : n.state.windows[o]? <;> rw [old] at h routes <;>
    rw [new] at routes
  · exact h
  · contradiction
  · contradiction
  · simp only [Option.map_some,Option.some.injEq,routed,Prod.mk.injEq] at routes
    obtain ⟨route,clock,cfg⟩ := routes
    have root := congrArg Route.State.root route
    have session := congrArg Route.State.session route
    have gate := congrArg Route.State.gate route
    have pointer := congrArg Route.State.pointer route
    have ledger := congrArg Route.State.activation route
    have grab := congrArg Route.State.grab route
    have approved := congrArg Route.State.approved route
    have since := congrArg Route.State.approvedAt route
    dsimp only at root session gate pointer ledger grab approved since h ⊢
    exact h.same ⟨root,session⟩ (Prod.ext gate pointer) (by rw [ledger,clock]; exact h.2.2.1) cfg
      (Prod.ext (congrArg Grab.token grab) (Prod.ext approved since)) (congrArg (·.now) clock)

private theorem handled_same {all : List (Grab.Delivery μ lim)} (h : Handled m o all)
    (routes : (n.state.windows[o]?).map routed = (m.state.windows[o]?).map routed) :
    Handled n o all := by
  unfold Handled at *
  cases old : m.state.windows[o]? <;> cases new : n.state.windows[o]? <;> rw [old] at h routes <;>
    rw [new] at routes
  · exact h
  · contradiction
  · contradiction
  · simp only [Option.map_some,Option.some.injEq,routed,Prod.mk.injEq] at routes
    have root := congrArg Route.State.root routes.1
    have grab := congrArg Route.State.grab routes.1
    dsimp only at root grab h ⊢
    refine ⟨fun x held => ?_,by rw [grab]; exact h.2⟩
    rw [root]
    exact h.1 x (grab ▸ held)

private theorem holds_of {host : Host.Config μ lim} {a : Watch μ lim} (h : Monitored host m o a) :
    Holds m o a.screen := by
  have h := h.2
  unfold Holds
  split <;> rename_i eq <;> rw [eq] at h
  · exact h.1
  · exact h.imp And.left id

/-- What `Trail.offered?` gives, for any first part of a budget. -/
private def handing (part : Machine σ μ ε ρ lim × Output μ ε) (cfg : Profile) :
    Option (Machine σ μ ε ρ lim) :=
  if part.1.busy then none else
    let t := (flushCommands (some (commands cfg)) part.1 part.2).1
    if publicationIdle t then none else some t

/-- The commands and the publication, after any input. -/
private theorem published (part : Machine σ μ ε ρ lim × Output μ ε) (born : Born part.1.state)
    {host : Host.Config μ lim} {a : Watch μ lim} (prior : Monitored host part.1 o a)
    {all : List (Grab.Delivery μ lim)} (held : Handled part.1 o all) :
    let done := (afterStage (some (commands cfg)) mode p part).1
    ∃ c, Offered mode p o (handing part cfg) c ∧
      Monitored host done o (a.next host.routing.accept
        ((handing part cfg).elim [] (turnNotices p · o c))) ∧
      Handled done o (all ++ (handing part cfg).elim [] (turnSent p · o c)) := by
  intro done
  have state : done.state = (beforeOutput (some (commands cfg)) mode p part).1.state :=
    (output_history (some (commands cfg)) mode p part).state
  simp only [beforeOutput] at state
  let b := flushCommands (some (commands cfg)) part.1 part.2
  have ran := issue_history (some (commands cfg)) part.1 part.2
  have still {n : Machine σ μ ε ρ lim} (off : handing part cfg = none) (eq : done.state = n.state)
      (h : Monitored host n o a) (k : Handled n o all) :
      ∃ c, Offered mode p o (handing part cfg) c ∧
        Monitored host done o (a.next host.routing.accept
          ((handing part cfg).elim [] (turnNotices p · o c))) ∧
        Handled done o (all ++ (handing part cfg).elim [] (turnSent p · o c)) := by
    rw [off]
    refine ⟨_,.idle,?_,?_⟩
    · exact monitored_same h (by rw [eq]) (by rw [eq]) (by rw [eq])
    · rw [Option.elim_none,List.append_nil]
      exact handled_same k (by rw [eq])
  have off : handing part cfg = if part.1.busy then none else
    if publicationIdle b.1 then none else some b.1 := rfl
  by_cases busy : part.1.busy = true
  · rw [ite_eq_left busy] at state off
    exact still off state prior held
  rw [ite_eq_right busy] at state off
  have routes : (b.1.state.windows[o]?).map routed = (part.1.state.windows[o]?).map routed := by
    have route := ran.routes o
    have clock := ran.clocks o
    have hosts := ran.hosts o
    cases old : part.1.state.windows[o]? <;> cases new : b.1.state.windows[o]? <;>
      rw [old] at route clock hosts <;> rw [new] at route clock hosts
    · contradiction
    · contradiction
    · simp only [Option.map_some,Option.some.injEq] at route clock hosts
      simp only [Option.map_some,routed,route,clock,hosts]
  have watched : Monitored host b.1 o a :=
    monitored_same prior ran.roster (congrArg Runtime.Config.host ran.cfg) routes
  have grabbed : Handled b.1 o all := handled_same held routes
  by_cases quiet : publicationIdle b.1 = true
  · rw [ite_eq_left quiet] at off
    have same := (publication_map (some (commands cfg)) mode p b.1 b.2).2
    rw [ite_eq_left quiet] at same
    exact still off (state.trans (by rw [same])) watched grabbed
  · rw [ite_eq_right quiet] at off
    have fresh : Born b.1.state := born.transfer ran.roster fun q miss => (ran.ledgers q).trans miss
    have work : publicationIdle b.1 = false := by simpa using quiet
    obtain ⟨c,did,holds⟩ :=
      publication_monitored (some (commands cfg)) mode p b.1 b.2 fresh o watched work
    obtain ⟨d,did',holds'⟩ :=
      publication_handled (some (commands cfg)) mode p b.1 b.2 fresh o (holds_of watched) grabbed work
    cases did.unique did'
    rw [off]
    refine ⟨c,.turned did,?_,?_⟩
    · exact monitored_same holds (by rw [state]) (by rw [state]) (by rw [state])
    · exact handled_same holds' (by rw [state])

/-- The input of a scoped budget, for one address: the class-only input, up to the pending paste. -/
theorem stageMachine_monitored (cfg : Profile) (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim)
    (mode : Runtime.Mode μ) {host : Host.Config μ lim} {a : Watch μ lim} (prior : Monitored host m o a)
    {all : List (Grab.Delivery μ lim)} (held : Handled m o all) :
    Monitored host (stageMachine cfg p m mode).1 o (a.next host.routing.accept (stageNotices m o)) ∧
      Handled (stageMachine cfg p m mode).1 o (all ++ stageSent m o) := by
  have same := stageMachine_keeps cfg p m mode
  exact ⟨monitored_same (stage_monitored (some (commands cfg)) mode p m o prior) same.roster same.host
      (same.routes o),
    handled_same (stage_handled (some (commands cfg)) mode p m o held) (same.routes o)⟩

/-- One real scoped budget, from any machine that the notices and the trace describe. -/
theorem resumeMachine_seen (cfg : Profile) (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim)
    (mode : Runtime.Mode μ) (born : Born m.state) {host : Host.Config μ lim} {a : Watch μ lim}
    (prior : Monitored host m o a) {all : List (Grab.Delivery μ lim)} (held : Handled m o all) :
    let done := (resumeMachine cfg p m mode).1
    ∃ c, Offered mode p o (Trail.offered? cfg mode p m) c ∧
      Monitored host done o (a.next host.routing.accept (stageNotices m o ++
        (Trail.offered? cfg mode p m).elim [] (turnNotices p · o c))) ∧
      Handled done o (all ++ (stageSent m o ++
        (Trail.offered? cfg mode p m).elim [] (turnSent p · o c))) := by
  intro done
  obtain ⟨watched,grabbed⟩ := stageMachine_monitored cfg p m mode prior held
  have stage := stageMachine_keeps cfg p m mode
  have mid : Born (stageMachine cfg p m mode).1.state := by
    refine born.transfer (stageMachine_staged cfg p m mode).roster fun q miss => ?_
    rw [show ledger? (stageMachine cfg p m mode).1 q = _ from stage.ledgers q]
    have h := (stage_ledgers (some (commands cfg)) mode p m).2 q
    rw [show ledger? m q = none from miss] at h
    exact h.trans rfl
  obtain ⟨c,did,screen,grab⟩ := published (cfg := cfg) (mode := mode) (p := p) _ mid watched grabbed
  have last := (resumeMachine_budget cfg p m mode).1
  refine ⟨c,did,?_,?_⟩
  · rw [Watch.next_append]
    exact monitored_same screen last.roster last.host (last.routes o)
  · rw [← List.append_assoc]
    exact handled_same grab (last.routes o)

/-! ## Every history -/

private theorem fresh_seen {first : Machine σ μ ε ρ lim} (ok : seed p rc true = .ok first) (o : Owner) :
    Monitored rc.host first o {} ∧ Handled first o [] := by
  obtain ⟨same,blank⟩ := seed_blank ok
  constructor
  · refine ⟨congrArg Runtime.Config.host same,?_⟩
    split
    · rename_i w stored
      obtain ⟨⟨root,session,gate,pointer,grab,time⟩,host⟩ := blank o w stored
      exact .blank rfl rfl rfl root session gate pointer grab time host
    · exact .inl ⟨rfl,rfl,rfl⟩
  · unfold Handled
    split
    · rename_i w stored
      have free := seed_free ok o w stored
      refine ⟨fun h held => ?_,?_⟩
      · rw [free] at held; cases held
      · rw [free]; exact .nil _
    · exact .nil _

/-- In every machine of a scoped history the screen, the gate and the pointer of each address are the
replayed ones, and the trace of its deliveries ends with what the window holds. -/
theorem Trail.seen (run : Trail cfg p rc config mode m entries) (o : Owner) :
    ∃ a all, Trail.Watched cfg mode p rc o entries a ∧ Trail.Trace cfg mode p rc o entries all ∧
      Monitored rc.host m o a ∧ Handled m o all := by
  induction run with
  | @start m out ok =>
    obtain ⟨first,seeded,same,_,_⟩ := startMachine_budget ok
    obtain ⟨blank,free⟩ := fresh_seen seeded o
    obtain ⟨c,did,screen,grab⟩ :=
      resumeMachine_seen cfg p first mode (seed_opened seeded).born blank free
    refine ⟨_,_,.snoc (entries := []) .nil ⟨c,?_,rfl⟩,.snoc (entries := []) .nil ⟨c,?_,rfl⟩,?_,?_⟩
    · simp only [Trail.Did,Entry.source?,seeded]
      exact did
    · simp only [Trail.Did,Entry.source?,seeded]
      exact did
    · simp only [Entry.source?,seeded]
      exact monitored_same screen same.roster same.host (same.routes o)
    · simp only [Entry.source?,seeded]
      exact handled_same grab (same.routes o)
  | @step m entries i n out before ok ih =>
    obtain ⟨a,all,watched,trace,prior,held⟩ := ih
    obtain ⟨_,u,errors,got,rfl,_⟩ := stepMachine_budget ok
    have mid : Born u.state := before.born.transfer (accept_steady got o).1 fun q miss =>
      ((admit_history got).2.2.1 q).trans miss
    obtain ⟨c,did,screen,grab⟩ := resumeMachine_seen cfg p u mode mid (accept_monitored got prior)
      (accept_handled got held)
    refine ⟨_,_,watched.snoc ⟨c,?_,rfl⟩,trace.snoc ⟨c,?_,rfl⟩,?_,?_⟩
    · simp only [Trail.Did,Entry.source?,got]
      exact did
    · simp only [Trail.Did,Entry.source?,got]
      exact did
    · simp only [Entry.source?,got]
      exact screen
    · simp only [Entry.source?,got]
      exact grab
  | @resume m entries n out before ok ih =>
    obtain ⟨a,all,watched,trace,prior,held⟩ := ih
    obtain ⟨c,did,screen,grab⟩ := resumeMachine_seen cfg p _ mode before.born prior held
    rw [ok] at screen grab
    exact ⟨_,_,watched.snoc ⟨c,did,rfl⟩,trace.snoc ⟨c,did,rfl⟩,screen,grab⟩
  | host _ same _ _ ih =>
    obtain ⟨a,all,watched,trace,prior,held⟩ := ih
    exact ⟨a,all,watched,trace,monitored_same prior same.roster same.host (same.routes o),
      handled_same held (same.routes o)⟩
  | interrupt _ change ih =>
    obtain ⟨a,all,watched,trace,prior,held⟩ := ih
    refine ⟨_,_,watched.snoc ⟨.kept,Offered.idle,rfl⟩,trace.snoc ⟨.kept,Offered.idle,rfl⟩,?_,?_⟩
    · have h := change.monitored prior
      simpa only [Entry.source?,Option.elim_none,Option.bind_none,List.append_nil] using h
    · simpa only [Entry.source?,Option.elim_none,Option.bind_none,List.append_nil] using
        change.handled held

/-- What is known of the machine that an entry really ran. -/
theorem Trail.before (run : Trail cfg p rc config mode m entries) (o : Owner)
    {pre post : List (Entry σ μ ε ρ lim)} {e : Entry σ μ ε ρ lim} (cut : entries = pre ++ e :: post)
    {t : Machine σ μ ε ρ lim} (source : e.source? p rc true = some t) :
    ∃ a, Trail.Watched cfg mode p rc o pre a ∧ Monitored rc.host t o a := by
  have last {pre' post : List (Entry σ μ ε ρ lim)} {x : Entry σ μ ε ρ lim}
      (cut : pre' ++ [x] = pre ++ e :: post)
      (here : x.source? p rc true = some t →
        ∃ a, Trail.Watched cfg mode p rc o pre' a ∧ Monitored rc.host t o a)
      (ih : ∀ {post}, pre' = pre ++ e :: post →
        ∃ a, Trail.Watched cfg mode p rc o pre a ∧ Monitored rc.host t o a) :
      ∃ a, Trail.Watched cfg mode p rc o pre a ∧ Monitored rc.host t o a := by
    rcases List.eq_nil_or_concat post with rfl | ⟨post,y,rfl⟩
    · obtain ⟨rfl,same⟩ := List.append_inj' cut rfl
      cases same
      exact here source
    · rw [List.concat_eq_append,← List.cons_append,← List.append_assoc] at cut
      exact ih (List.append_inj' cut rfl).1
  induction run generalizing post with
  | start ok =>
    refine last (pre' := []) cut ?_ (fun eq => by simp at eq)
    intro source
    obtain ⟨first,seeded,_⟩ := startMachine_budget ok
    simp only [Entry.source?,seeded] at source
    cases source
    exact ⟨{},.nil,(fresh_seen seeded o).1⟩
  | step before ok ih =>
    refine last cut (fun source => ?_) (fun eq => ih eq)
    obtain ⟨a,_,watched,_,prior,_⟩ := before.seen o
    obtain ⟨_,u,errors,got,_⟩ := stepMachine_budget ok
    simp only [Entry.source?,got] at source
    cases source
    exact ⟨a,watched,accept_monitored got prior⟩
  | resume before _ ih =>
    refine last cut (fun source => ?_) (fun eq => ih eq)
    cases source
    obtain ⟨a,_,watched,_,prior,_⟩ := before.seen o
    exact ⟨a,watched,prior⟩
  | host _ _ _ _ ih => exact ih cut
  | interrupt _ _ ih => exact last cut (fun source => by cases source) (fun eq => ih eq)

/-- What the trace of a run gave to somebody and what is no cancellation came from the input of one budget,
with a known monitor before it. -/
theorem Trail.entryOf (run : Trail cfg p rc config mode m entries)
    {all left right : List (Grab.Delivery μ lim)} {d : Grab.Delivery μ lim}
    (trace : Trail.Trace cfg mode p rc o entries all) (cut : all = left ++ d :: right)
    (real : ∀ b, d.signal ≠ .cancel b) :
    ∃ pre e post a t i w, entries = pre ++ e :: post ∧ Trail.Watched cfg mode p rc o pre a ∧
      (∃ before rest, Trail.Trace cfg mode p rc o pre before ∧ left = before ++ rest) ∧
      e.source? p rc true = some t ∧ t.turn? = some (o,i,w) ∧ a.Holds rc.host (t.single w) ∧
      d ∈ Runtime.inputSent (t.single w) i := by
  obtain ⟨pre,e,post,before,xs,ys,split,first,⟨c,_,given⟩,eq⟩ := Replay.place trace cut
  cases source : e.source? p rc true with
  | none => simp [source] at given
  | some t =>
    obtain ⟨a,watched,_,holds⟩ := run.before o split source
    simp only [source,Option.elim_some,Option.bind_some] at given
    have mem : d ∈ stageSent t o ++ (Trail.offered? cfg mode p t).elim [] (turnSent p · o c) := by
      rw [← given]; simp
    rcases List.mem_append.mp mem with here | later
    · unfold stageSent at here
      split at here
      · rename_i q' i w turn
        split at here
        · rename_i same
          subst same
          have stored : t.state.windows[q']? = some w := by
            obtain ⟨⟨_,_⟩,_,eq⟩ := Option.bind_eq_some_iff.mp turn
            obtain ⟨_,stored,eq⟩ := Option.map_eq_some_iff.mp eq
            cases eq
            exact stored
          rw [stored] at holds
          exact ⟨pre,e,post,a,t,i,w,split,watched,⟨before,xs,first,eq⟩,source,turn,
            holds.same (.refl _) rfl holds.2.2.1 rfl rfl rfl,here⟩
        · cases here
      · cases here
    · cases off : Trail.offered? cfg mode p t with
      | none => simp [off] at later
      | some n =>
        simp only [off,Option.elim_some,turnSent] at later
        cases to : handed? p n o with
        | none => simp [to] at later
        | some v =>
          rw [to] at later
          obtain ⟨_,_,rfl⟩ := Outcome.sent_cancel _ c d later
          exact absurd rfl (real _)

/-- A press in the trace of an address came from the input of one entry to its window, with a known
monitor before it. -/
theorem Trail.press (run : Trail cfg p rc config mode m entries)
    {all left right : List (Grab.Delivery μ lim)} {d : Grab.Delivery μ lim} {b : UInt8} {q : PointerEvent}
    (trace : Trail.Trace cfg mode p rc o entries all) (cut : all = left ++ d :: right)
    (down : d.signal = .down b q) :
    ∃ pre e post a t i w, entries = pre ++ e :: post ∧ Trail.Watched cfg mode p rc o pre a ∧
      (∃ before rest, Trail.Trace cfg mode p rc o pre before ∧ left = before ++ rest) ∧
      e.source? p rc true = some t ∧ t.turn? = some (o,i,w) ∧ a.Holds rc.host (t.single w) ∧
      d ∈ Runtime.inputSent (t.single w) i :=
  run.entryOf trace cut (by rw [down]; nofun)

/-- A scoped budget routes a pointer event of its window through the router of the runtime. -/
theorem stageMachine_pointer (cfg : Profile) (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim)
    (mode : Runtime.Mode μ) {q : PointerEvent} {w v : WindowState μ lim}
    (turn : m.turn? = some (o,.native (.pointer q),w))
    (after : (stageMachine cfg p m mode).1.state.windows[o]? = some v) :
    ∃ (τ : Type) (p' : Program τ μ ε ρ) (s' : Runtime.State τ μ lim),
      v.host.route.grab = (Runtime.receiveInput p' s' (.native (.pointer q))).state.route.grab ∧
      s'.host.route.grab = w.host.route.grab ∧ s'.host.clock = w.host.clock ∧
      ∀ (host : Host.Config μ lim) (a : Watch μ lim), a.Holds host w → a.Holds host s' := by
  have same := (stageMachine_keeps cfg p m mode).routes o
  rw [after] at same
  obtain ⟨u,stored,eq⟩ := Option.map_eq_some_iff.mp same.symm
  have grab := congrArg (fun x => x.1.grab) eq
  obtain ⟨τ,p',s',route,rest⟩ := stage_pointer (some (commands cfg)) mode p m turn stored
  have holder := congrArg Route.State.grab route
  exact ⟨τ,p',s',grab.symm.trans holder,rest⟩

end LeanGtk.Windows.Restricted.Scoped
