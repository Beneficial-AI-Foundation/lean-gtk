import LeanGtk.App.History

/-! # Window generation and ledger initialization (Plan.md §4.11 C-1, review/PLAN.md §3b)

The window map can retain a retired owner for departure work. Its key
can later be reused. The full key and generation determine a lookup.
The application serial and the roster generation are separate counters.
-/

namespace LeanGtk.Windows.History
open WindowRoster Activation.Trace

variable {σ μ ε ρ : Type} {lim : Limits}

/-- Every successful launch starts with an initialized machine and the
first actual budget, including the init commands of the selected profile. -/
theorem launch_opened {profile : Option Restricted.Profile} {p : Program σ μ ε ρ}
    {cfg : Runtime.Config μ lim} {mode : Runtime.Mode μ} {serialize : Bool}
    {result : Machine σ μ ε ρ lim × Output μ ε}
    (ok : launch profile p cfg mode serialize = .ok result) :
    ∃ m, Opened m ∧ result = proceed profile p m mode := by
  cases profile with
  | none => exact start_opened ok
  | some policy =>
    simp only [launch,bind,Except.bind,pure,Except.pure] at ok
    split at ok <;> try contradiction
    rename_i h
    obtain ⟨m,started,rfl⟩ := restricted_opened h
    exact ⟨m,started,(Except.ok.inj ok).symm⟩

/-- Every stored owner, including a retained departure, was born no later
than the current generation. This is the induction hypothesis needed to
exclude a fabricated future lookup in an arbitrary window map. -/
def Born (s : State σ μ lim) : Prop :=
  ∀ (o : Owner) w, s.windows[o]? = some w → o.birth ≤ s.roster.generation

/-- The initial window map satisfies the generation bound. -/
theorem Opened.born {m : Machine σ μ ε ρ lim} (h : Opened m) : Born m.state :=
  fun o w hit => m.state.roster.live_birth o (h.fresh o w hit).1

/-- Replay starts at the exact initial sample of every stored window. -/
theorem Opened.replay {m : Machine σ μ ε ρ lim} (h : Opened m) (o : Owner) (w : WindowState μ lim)
    (hit : m.state.windows[o]? = some w) :
    ledger? m o = some (Activation.Trace.replay lim [.clock 0]) ∧
    w.host.route.activation.issued = m.state.serial := by
  have eq := (h.fresh o w hit).2.2
  simp only [ledger?,hit,Option.map_some,eq,h.serial]
  exact ⟨rfl,rfl⟩

variable {s : State σ μ lim} {d : Delta μ} {slots : Array (Slot μ × WindowState μ lim)}
  {failure : Option Error}

/-- The selected roster ticks exactly once. This also holds on fallback. -/
theorem Selected.generation (h : Selected s d slots failure) :
    d.state.generation = s.roster.generation + 1 := by
  obtain ⟨ws,c,rfl⟩ := h.source
  rfl

/-- No owner already retired at an issued generation can become live
again. Storage for a departure callback does not affect this test. -/
theorem Selected.retired (h : Selected s d slots failure) (o : Owner)
    (dead : s.roster.live o = false) (old : o.birth ≤ s.roster.generation) :
    d.state.live o = false ∧ o.birth ≤ d.state.generation := by
  obtain ⟨ws,c,rfl⟩ := h.source
  exact advance_retired _ _ _ _ dead old

/-- An owner handed to the shutdown fold is absent from the new live roster. -/
theorem Selected.removed (h : Selected s d slots failure) (o : Owner) (gone : o ∈ d.removed) :
    d.state.live o = false := by
  obtain ⟨ws,c,rfl⟩ := h.source
  simpa [WindowRoster.reconcile] using (List.mem_filter.mp gone).2

/-- Reordering retains the whole owner. A newly active key receives
exactly the new generation, even when another key opened with it. -/
theorem Selected.owner (h : Selected s d slots failure) (o : Owner) (live : d.state.live o) :
    s.roster.live o = true ∨
      (s.roster.owner? o.key = none ∧ o.birth = s.roster.generation + 1) := by
  obtain ⟨ws,c,rfl⟩ := h.source
  change (WindowRoster.advance s.roster ws c).live o = true at live
  simp only [WindowRoster.State.live,beq_iff_eq,advance_owner] at live
  split at live <;> try contradiction
  cases hit : s.roster.owner? o.key with
  | none =>
    rw [hit] at live
    exact .inr ⟨rfl,congrArg Owner.birth (Option.some.inj live).symm⟩
  | some prior =>
    have key : prior.key = o.key := by
      unfold WindowRoster.State.owner? at hit
      obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp hit
      exact (congrArg Owner.key eq).symm
    rw [hit] at live
    refine .inl ?_
    simp only [WindowRoster.State.live,beq_iff_eq,hit]
    simpa [← key] using live

/-- A new live owner cannot reuse storage for an earlier generation.
The fallback never constructs such a slot. A new ledger is empty at
the global time, regardless of the allocator's current value. -/
theorem Selected.new_owner (h : Selected s d slots failure) (born : Born s)
    (x : Slot μ × WindowState μ lim) (mem : x ∈ slots.toList)
    (new : s.roster.live x.1.owner = false) :
    failure = none ∧ s.roster.owner? x.1.owner.key = none ∧
    x.1.owner.birth = s.roster.generation + 1 ∧ s.windows[x.1.owner]? = none ∧
    x.2.host.clock.now = s.global.clock.now ∧
    x.2.host.route.activation = replay lim [.clock s.global.clock.now] ∧
    ∀ token t, ¬ x.2.host.route.activation.Recorded token t := by
  rcases h.owner _ (h.live x mem) with live | ⟨absent,birth⟩
  · rw [new] at live; contradiction
  rcases h.lookup x mem with hit | ⟨ok,miss,clock,eq⟩
  · have bound := born _ _ hit
    rw [birth] at bound
    exact (Nat.not_succ_le_self _ bound).elim
  rw [← (Activation.Trace.fresh lim s.global.clock.now).1] at eq
  exact ⟨ok,absent,birth,miss,clock,eq,by rw [eq]; exact (Activation.Trace.fresh lim _).2.2.2⟩

/-- Reusing an existing full address retains the exact window, including
all ledger entries. This remains true on validation or opening failure. -/
theorem Selected.survivor (h : Selected s d slots failure)
    (x : Slot μ × WindowState μ lim) (mem : x ∈ slots.toList)
    (w : WindowState μ lim) (hit : s.windows[x.1.owner]? = some w) : x.2 = w := by
  rcases h.lookup x mem with kept | ⟨_,miss,_⟩
  · exact Option.some.inj (kept.symm.trans hit)
  · rw [hit] at miss; contradiction

/-- At first use, reserving a nonzero serial on a fresh ledger imports no
old token. Use the machine's serial at service time, after any intervening
work in other windows. -/
theorem reserve_fresh (m : Machine σ μ ε ρ lim) (w : WindowState μ lim) (now : Instant)
    (start : w.host.route.activation = replay lim [.clock now]) :
    let next := (m.single w).host.route.activation
    next = replay lim [.clock now,.reserve m.state.serial] ∧
    next.issued = m.state.serial ∧ ∀ token t, ¬ next.Recorded token t := by
  have auth := single_reserves m w
  have empty := Activation.Trace.fresh lim now
  have next : (m.single w).host.route.activation = replay lim [.clock now,.reserve m.state.serial] := by
    rw [auth.1,start]; rfl
  refine ⟨next,auth.2.2.2.1 (by rw [start,empty.2.2.1]; omega),?_⟩
  rw [next]
  exact fun token t hit => empty.2.2.2 token t
    (((Activation.Trace.reserve lim [.clock now] m.state.serial).2.2.1 token t).mp hit)

/-- For both runtime paths, retirement persists across publication,
including the quiet case, validation failure, and the last close.
The application serial is preserved independently of roster changes. -/
theorem publication_retired (profile : Option Restricted.Profile) (mode : Runtime.Mode μ)
    (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) (a : Output μ ε)
    (o : Owner) (dead : m.state.roster.live o = false) (old : o.birth ≤ m.state.roster.generation) :
    let n := (publication profile mode p m a).1
    n.state.serial = m.state.serial ∧ n.state.roster.live o = false ∧
    o.birth ≤ n.state.roster.generation := by
  obtain ⟨serial,_,same | changed⟩ := publication_owners profile mode p m a
  · exact ⟨serial,by rw [same]; exact ⟨dead,old⟩⟩
  · exact ⟨serial,by rw [changed]; exact (decide_owners p m).retired o dead old⟩

/-- Transfer the birth bound through an admission, budget, issue or host
step by showing that it never creates a previously absent ledger. -/
theorem Born.transfer {m n : Machine σ μ ε ρ lim} (h : Born m.state)
    (same : n.state.roster = m.state.roster)
    (absent : ∀ o, ledger? m o = none → ledger? n o = none) : Born n.state := by
  intro o w hit
  rw [same]
  cases old : m.state.windows[o]? with
  | some prior => exact h o prior old
  | none =>
    have := absent o (by simp [ledger?,old])
    simp [ledger?,hit] at this

/-- The two sources of storage during publication are a slot selected
for display or an earlier window retained for departure callbacks.
Both satisfy the next bound, even when the previous roster was empty. -/
theorem Selected.stored (h : Selected s d slots failure) (born : Born s) (o : Owner)
    (source : (∃ x ∈ slots.toList, x.1.owner = o) ∨ ∃ w, s.windows[o]? = some w) :
    o.birth ≤ d.state.generation := by
  rcases source with ⟨x,mem,rfl⟩ | ⟨w,hit⟩
  · exact d.state.live_birth _ (h.live x mem)
  · rw [h.generation]
    exact Nat.le_succ_of_le (born o w hit)

/-- A stored departure is dead for routing, remains within the generation
bound and carries the ledger of the exact prior owner. -/
theorem Selected.departure (h : Selected s d slots failure) (born : Born s)
    (o : Owner) (gone : o ∈ d.removed) (next : WindowState μ lim)
    (kept : departure? s.windows o = some next) :
    d.state.live o = false ∧ o.birth ≤ d.state.generation ∧
    ∃ old, s.windows[o]? = some old ∧ next.host.clock.now = old.host.clock.now ∧
      next.host.route.activation = old.host.route.activation := by
  obtain ⟨old,hit,_,_,preserved⟩ := departure_ledger _ _ _ kept
  exact ⟨h.removed _ gone,h.stored born _ (.inr ⟨old,hit⟩),old,hit,preserved⟩

/-- The selected slot consumes an opening sample exactly on a lookup miss.
Only a successful paint adds the window's own current clock reading. The
two samples can coincide, including for a newly opened window. -/
def paintActions (s : State σ μ lim) (x : Slot μ × WindowState μ lim) (published : Bool) :
    List Action :=
  (if s.windows[x.1.owner]?.isNone then [.clock s.global.clock.now] else []) ++
    (if published then [.clock x.2.host.clock.now] else [])

/-- Pointwise replay at the exact destination of a live insertion. This
includes an old window with no redraw, either kind of paint failure and
a new window whose first presentation has yet to succeed. No branch
can change the number issued, including a backwards clock sample. -/
theorem Selected.painted (h : Selected s d slots failure)
    (mode : Runtime.Mode μ) (changed : Bool) (native : WindowKey → List (Sub μ))
    (x : Slot μ × WindowState μ lim) (mem : x ∈ slots.toList) :
    let post := paint mode failure.isSome changed native x
    let prior := ((s.windows[x.1.owner]?).map (·.host.route.activation)).getD Activation.State.initial
    let actions := paintActions s x post.published
    d.state.live x.1.owner = true ∧ x.1.owner.birth ≤ d.state.generation ∧
    post.state.host.clock.now = x.2.host.clock.now ∧
    post.state.host.route.activation = actions.foldl (Activation.Trace.advance lim) prior ∧
    post.state.host.route.activation.issued = prior.issued ∧
    prior.now ≤ post.state.host.route.activation.now := by
  intro post prior actions
  obtain ⟨_,clock,auth⟩ := paint_ledger mode failure.isSome changed native x
  have live := h.live x mem
  refine ⟨live,d.state.live_birth _ live,clock,?_⟩
  have replayed : post.state.host.route.activation = actions.foldl (Activation.Trace.advance lim) prior := by
    unfold actions paintActions prior
    rw [show post.state.host.route.activation = _ from auth]
    rcases h.lookup _ mem with old | ⟨_,miss,_,fresh⟩
    · rw [old]
      cases pub : post.published <;> rfl
    · rw [miss,fresh]
      cases pub : post.published <;> rfl
  refine ⟨replayed,?_,by rw [replayed]; exact (fold_mono lim prior actions).1⟩
  rw [replayed]
  unfold actions paintActions
  split <;> split <;> rfl

/-- Declaration failure can only present the previous full owner, and
cannot even expire a record. No implicit clock action is needed. -/
theorem Selected.failed_paint (h : Selected s d slots failure) (bad : failure.isSome = true)
    (mode : Runtime.Mode μ) (changed : Bool) (native : WindowKey → List (Sub μ))
    (x : Slot μ × WindowState μ lim) (mem : x ∈ slots.toList) :
    let post := paint mode failure.isSome changed native x
    s.windows[x.1.owner]? = some x.2 ∧ post.published = false ∧
    paintActions s x post.published = [] ∧
    post.state.host.route.activation = x.2.host.route.activation := by
  intro post
  have no : post.published = false := (paint_ledger mode _ changed native x).1 bad
  rcases h.lookup _ mem with old | ⟨ok,_⟩
  · refine ⟨old,no,by simp [paintActions,old,no],?_⟩
    rw [show post.state.host.route.activation = _ from (paint_ledger mode _ changed native x).2.2,
      no]
    rfl
  · rw [ok] at bad; contradiction

/-- The exact replay suffix for a queried address in both posting folds.
A removed owner and an absent one both contribute no clock samples.
Storage of the former is determined by its remaining departure work. -/
def postActions (s : State σ μ lim) (slots : Array (Slot μ × WindowState μ lim))
    (mode : Runtime.Mode μ) (failed changed : Bool) (native : WindowKey → List (Sub μ))
    (o : Owner) : List Action :=
  match paintedSlot? slots o with
  | none => []
  | some x => paintActions s x (paint mode failed changed native x).published

/-- Pointwise facts about a stored result. Preserve the exact prior ledger
at shutdown and on declaration failure. Only a live address can refer to
a newly constructed state, and a replacement has no old record. -/
structure Posted (s : State σ μ lim) (d : Delta μ) (failure : Option Error)
    (o : Owner) (next : WindowState μ lim) (actions : List Action) : Prop where
  birth : o.birth ≤ d.state.generation
  clock : next.host.clock.now =
    ((s.windows[o]?).map (·.host.clock.now)).getD s.global.clock.now
  ledger : next.host.route.activation = actions.foldl (Activation.Trace.advance lim)
    (((s.windows[o]?).map (·.host.route.activation)).getD Activation.State.initial)
  issued : next.host.route.activation.issued =
    ((s.windows[o]?).map (·.host.route.activation.issued)).getD 0
  mono : ((s.windows[o]?).map (·.host.route.activation.now)).getD 0 ≤ next.host.route.activation.now
  departure : d.state.live o = false → o ∈ d.removed ∧
    departure? s.windows o = some next ∧ actions = []
  replacement : s.roster.live o = false → d.state.live o = true →
    s.roster.owner? o.key = none ∧ o.birth = s.roster.generation + 1 ∧
    s.windows[o]? = none ∧ ∀ token t, ¬ next.host.route.activation.Recorded token t
  failed : failure.isSome = true → actions = [] ∧
    ∃ old, s.windows[o]? = some old ∧ next.host.route.activation = old.host.route.activation

/-- Every entry in the actual window map at the end of both folds
comes from the final paint of its full address or the shutdown of that
same address. This holds even for a slot that was never drawn. -/
theorem Selected.posted_history (h : Selected s d slots failure) (born : Born s)
    (ρ : Type) (mode : Runtime.Mode μ) (changed : Bool) (native : WindowKey → List (Sub μ))
    (out : Output μ ε) (o : Owner) (next : WindowState μ lim)
    (hit : (posted ρ s d slots mode failure.isSome changed native out).1[o]? = some next) :
    Posted s d failure o next (postActions s slots mode failure.isSome changed native o) := by
  rw [posted_lookup] at hit
  unfold postActions
  cases found : paintedSlot? slots o with
  | none =>
    rw [found] at hit
    dsimp only at hit
    split at hit <;> try contradiction
    rename_i gone
    obtain ⟨dead,bound,old,prev,clock,auth⟩ := h.departure born o gone next hit
    refine ⟨bound,by rw [prev]; exact clock,by rw [prev]; exact auth,
      by rw [auth,prev]; rfl,by rw [auth,prev]; exact Nat.le_refl _,
      fun _ => ⟨gone,hit,rfl⟩,?_,fun _ => ⟨rfl,old,prev,auth⟩⟩
    intro _ live
    rw [dead] at live; contradiction
  | some x =>
    rw [found] at hit
    cases hit
    obtain ⟨mem,rfl⟩ := paintedSlot_mem found
    obtain ⟨live,bound,clock,auth,issued,mono⟩ := h.painted mode changed native x mem
    refine ⟨bound,?_,auth,?_,?_,?_,?_,?_⟩
    · rw [clock]
      rcases h.lookup x mem with prev | ⟨_,miss,time,_⟩
      · rw [prev]; rfl
      · rw [miss]; exact time
    · rw [issued]
      cases s.windows[x.1.owner]? <;> rfl
    · refine Nat.le_trans ?_ mono
      cases s.windows[x.1.owner]? <;> exact Nat.le_refl _
    · intro dead
      rw [live] at dead; contradiction
    · intro new _
      obtain ⟨_,absent,birth,miss,_,_,empty⟩ := h.new_owner born x mem new
      refine ⟨absent,birth,miss,?_⟩
      rw [(paint_ledger mode _ changed native x).2.2]
      split
      · exact fun tok t seen => empty tok t (Activation.State.tick_recorded _ lim _ seen)
      · exact empty
    · intro bad
      obtain ⟨prev,_,actions,old⟩ := h.failed_paint bad mode changed native x mem
      exact ⟨actions,x.2,prev,old⟩

/-- A missing result contributes no ledger action. In particular, the
disappearance of a departure cannot invent a sample for its old key. -/
theorem unposted_actions (ρ : Type) (s : State σ μ lim) (d : Delta μ)
    (slots : Array (Slot μ × WindowState μ lim)) (mode : Runtime.Mode μ) (failed changed : Bool)
    (native : WindowKey → List (Sub μ)) (out : Output μ ε) (o : Owner)
    (miss : (posted ρ s d slots mode failed changed native out).1[o]? = none) :
    postActions s slots mode failed changed native o = [] := by
  rw [posted_lookup] at miss
  unfold postActions
  split at miss <;> simp_all

/-- The induction bound survives installing the resulting map and roster
on any base state, including one updated by subscription registration. -/
theorem Selected.posted_born (h : Selected s d slots failure) (born : Born s)
    (ρ : Type) (mode : Runtime.Mode μ) (changed : Bool) (native : WindowKey → List (Sub μ))
    (out : Output μ ε) (base : State σ μ lim) :
    Born {base with
      roster := d.state
      windows := (posted ρ s d slots mode failure.isSome changed native out).1} :=
  fun o w hit => (h.posted_history born ρ mode changed native out o w hit).birth

/-- Replay suffix for the actual publication choice. A quiet return
never attempts validation or adds a clock sample. -/
def publicationActions (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (m : Machine σ μ ε ρ lim) (o : Owner) : List Action :=
  if publicationIdle m then [] else
    let r := selection p m
    postActions m.state r.2.2.1 mode r.2.2.2.isSome (m.changed && r.2.2.2.isNone)
      (windowSubs · (publicationSubs p m r.2.1 r.2.2.2)) o

/-- Storage after publication, computed from the input machine alone.
A removed address remains stored only for its remaining shutdown work.
This predicate is different from live input eligibility. -/
def publicationStores (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) (o : Owner) : Bool :=
  if publicationIdle m then (m.state.windows[o]?).isSome else
    let r := selection p m
    (paintedSlot? r.2.2.1 o).isSome ||
      (decide (o ∈ r.2.1.removed) && (departure? m.state.windows o).isSome)

/-- Installing the selected roster and windows preserves the generation
bound. A possible last-close command drain preserves the entire map. -/
theorem publication_born (profile : Option Restricted.Profile) (mode : Runtime.Mode μ)
    (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) (a : Output μ ε) (born : Born m.state) :
    Born (publication profile mode p m a).1.state := by
  have result := (publication_map profile mode p m a).2
  split at result
  · rw [result]; exact born
  obtain ⟨roster,out,windows⟩ := result
  have prior := (decide_owners p m).posted_born born ρ mode
    (m.changed && (selection p m).2.2.2.isNone)
    (windowSubs · (publicationSubs p m (selection p m).2.1 (selection p m).2.2.2)) out m.state
  intro o w hit
  rw [roster]
  rw [windows] at hit
  exact prior o w hit

/-- A pointwise observation of a real publication. The quiet branch is
the identity. Every other stored window comes with all the facts of
the two folds, even if command processing resumes after the last close. -/
theorem publication_history (profile : Option Restricted.Profile) (mode : Runtime.Mode μ)
    (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) (a : Output μ ε) (born : Born m.state)
    (o : Owner) :
    let next := (publication profile mode p m a).1
    let r := selection p m
    let actions := publicationActions mode p m o
    (next.state.windows[o]?).isSome = publicationStores p m o ∧
    (next.state.windows[o]? = none → actions = []) ∧
    (∀ w, next.state.windows[o]? = some w →
      (next = m ∧ actions = []) ∨
      (next.state.roster = r.2.1.state ∧ Posted m.state r.2.1 r.2.2.2 o w actions)) := by
  intro next r actions
  have result := (publication_map profile mode p m a).2
  unfold actions publicationActions publicationStores
  split at result
  · rename_i idle
    have same : next = m := congrArg Prod.fst result
    simp [idle,same]
  rename_i busy
  obtain ⟨roster,out,windows⟩ := result
  simp only [busy]
  unfold next
  rw [windows]
  refine ⟨?_,unposted_actions _ _ _ _ _ _ _ _ _ _,fun w hit =>
    .inr ⟨roster,(decide_owners p m).posted_history born _ _ _ _ _ _ w hit⟩⟩
  rw [posted_lookup]
  cases paintedSlot? (selection p m).2.2.1 o with
  | some x => rfl
  | none =>
    by_cases gone : o ∈ (selection p m).2.1.removed <;> simp [gone]

/-- Complete pointwise ledger delta. The storage test and actions use only
the machine before publication. No sample, ledger or presence equality is
assumed about its successor. An absent address starts from the empty ledger. -/
theorem publication_ledgers (profile : Option Restricted.Profile) (mode : Runtime.Mode μ)
    (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) (a : Output μ ε) (born : Born m.state) :
    let next := (publication profile mode p m a).1
    next.state.serial = m.state.serial ∧ next.state.global.clock.now = m.state.global.clock.now ∧
    Born next.state ∧ ∀ o, ledger? next o =
      if publicationStores p m o then
        some ((publicationActions mode p m o).foldl (Activation.Trace.advance lim)
          ((ledger? m o).getD Activation.State.initial))
      else none := by
  intro next
  have same := publication_owners profile mode p m a
  refine ⟨same.1,same.2.1,publication_born _ _ _ _ _ born,?_⟩
  intro o
  obtain ⟨stored,_,history⟩ := publication_history profile mode p m a born o
  rw [← stored]
  unfold ledger? next
  cases hit : (publication profile mode p m a).1.state.windows[o]? with
  | none => rfl
  | some w =>
    rcases history w hit with ⟨eq,empty⟩ | ⟨_,posted⟩
    · rw [eq] at hit
      rw [empty,hit]
      rfl
    · exact congrArg some posted.ledger

/-- The whole suffix consists solely of the possible opening and paint
samples. No validated input or serial reservation can be introduced here. -/
theorem publication_clocks (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (m : Machine σ μ ε ρ lim) (o : Owner) :
    ∃ samples : List Instant, samples.length ≤ 2 ∧
      publicationActions mode p m o = samples.map Action.clock := by
  unfold publicationActions
  split
  · exact ⟨[],by decide,rfl⟩
  simp only [postActions]
  split
  · exact ⟨[],by decide,rfl⟩
  rename_i x _
  unfold paintActions
  split <;> split
  · exact ⟨[m.state.global.clock.now,x.2.host.clock.now],Nat.le_refl _,rfl⟩
  · exact ⟨[m.state.global.clock.now],Nat.le_succ _,rfl⟩
  · exact ⟨[x.2.host.clock.now],Nat.le_succ _,rfl⟩
  · exact ⟨[],by decide,rfl⟩

end LeanGtk.Windows.History
