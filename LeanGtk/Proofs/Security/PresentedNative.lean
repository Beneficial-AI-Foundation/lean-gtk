import LeanGtk.Proofs.Security.HitTesting
import LeanGtk.Proofs.Security.SecureActions
import LeanGtk.Spec.Security.PresentedNative

/-! # The native drivers against the last published view (Plan.md §4.6 H-1, H-4, H-8, H-9, §4.7 V-5, V-10, review/PLAN.md §6) -/

namespace LeanGtk.Proofs
open Presented Runtime.Native

/-- By `Run.watched`, `Run.scaled` and `Replay.last`. -/
theorem native_publication : Spec.native_publication := by
  intro σ μ ε ρ lim p cfg mode s saved entries run
  obtain ⟨watch,replay,holds,accept,secure⟩ := run.watched
  refine ⟨accept,secure,watch.screen,replay.last.1,fun _ other => other.unique replay.last.1,
    holds.1.1,holds.1.2,fun v shown => ⟨run.scaled ?_,replay.last.1.last shown⟩⟩
  have last := replay.last.1
  cases look : watch.screen with
  | blank | withdrawn _ | ended _ => rw [look] at shown; cases shown
  | shown w => rw [look] at shown last; cases shown; exact last

/-- `hit_geometry` and `hit_topmost` on the replayed tree. -/
theorem native_fresh_hit : Spec.native_fresh_hit := by
  intro σ μ ε ρ lim p cfg mode s saved entries run
  obtain ⟨watch,replay,holds,_⟩ := run.watched
  have arm := holds.1.keep (Route.State.arm_shows s.host.route s.stagedDrag).1
  refine ⟨watch.screen,replay.last.1,fun routing at' => ⟨fun r hit => ?_,fun none => ?_⟩⟩
  · obtain ⟨v,shown,found,owner⟩ := Screen.Holds.fresh arm routing at' hit
    obtain ⟨path,accepted,frame,visible,nonempty,all⟩ := hit_geometry _ _ _ _ _ _ found
    exact ⟨v,shown,path,accepted,frame,visible,nonempty,all,
      ((hit_topmost _ _ _ _ _).1 _).mp found,owner⟩
  · simp [freshHit,Route.context,show s.dispatchHost.route.root = _ from arm.1,none]

/-- By `Run.watched`, `replay_run` and `Run.rescaled`. -/
theorem native_gate : Spec.native_gate := by
  intro σ μ ε ρ lim p cfg mode s saved entries run
  obtain ⟨watch,replay,holds,_⟩ := run.watched
  have gate : s.host.route.gate = _ := congrArg Prod.fst holds.2.1
  exact ⟨⟨watch,replay,fun _ other => other.unique replay,gate,gate.trans (SecureAction.replay_run _),
    congrArg Prod.snd holds.2.1,replay.last⟩,fun _ _ _ _ _ cut last did => run.rescaled cut last did⟩

private theorem owner_id {μ : Type} {s : Lifecycle.Session μ} {id : NodeId} {o : Lifecycle.Owner}
    (h : Lifecycle.owner? s id = some o) : o.id = id := by
  unfold Lifecycle.owner? at h
  split at h
  · cases h; rfl
  · contradiction

/-- The press is one more expected sample, and `secure_press_start` reads the rest from the replay, with the start
that the monitor keeps. The gate is that of the router at the press, after the earlier events of the same feed. -/
private theorem rested_start {σ μ : Type} {lim : Limits} {s : Runtime.State σ μ lim} {watch : Watch μ lim}
    (screen : watch.screen.Holds s.host.route)
    (clock : s.host.route.activation.now = s.host.clock.now) {gate : SecureAction.State}
    (known : gate = SecureAction.replay watch.seen) {place : PointerEvent} {root : LaidOut μ lim}
    {r : Grab.Recipient μ lim} (shown : s.dispatchHost.route.root = some root)
    (secure : (r.owner.id.secureDefault || s.cfg.host.routing.secure r.owner.id) = true) :
    let routing := Host.routing s.cfg.host s.subscriptions
    let ctx : Grab.Context μ lim := {root,session := s.dispatchHost.route.session,accept := routing.accept}
    let activation := s.dispatchHost.route.activation.tick lim s.host.clock.now
    Grab.pick ctx place.position = some r →
    Route.allowed routing ctx {s.dispatchHost.route with
      activation, gate := routing.observe gate ctx activation.now (some place.position)}
      r.target place.position = true →
    ∃ view, watch.screen = .shown view ∧ ∃ before first rest,
      watch.seen ++ [.sample ⟨view.context s.cfg.host.routing.accept,s.host.clock.now,some place.position⟩] =
        before ++ (first :: rest).map SecureAction.Observation.sample ∧
      first.time + lim.secureDelay ≤ s.host.clock.now ∧
      (∀ x ∈ first :: rest, Spec.SecureAt x r.owner ∧ first.time ≤ x.time ∧ x.time ≤ s.host.clock.now) ∧
      (0 < lim.secureDelay → gate.dwell = some (r.owner,first.time)) := by
  intro routing ctx activation hit ok
  have now : (s.dispatchHost.route.activation.tick lim s.host.clock.now).now = s.host.clock.now :=
    tick_now _ _ clock
  have arm : watch.screen.Holds s.dispatchHost.route := screen.keep (Route.State.arm_shows _ _).1
  obtain ⟨view,look,_,owner⟩ := arm.fresh routing place.position (t := r)
    (by simp only [freshHit,Route.context,shown,Option.map_some,Option.bind_some]; exact hit)
  have tree : root = view.root := by
    have h := arm.1
    rw [shown,look] at h
    exact Option.some.inj h
  have lifetimes : s.dispatchHost.route.session = view.session := by rw [arm.2,look]; rfl
  subst tree
  have same : r.owner.id = r.target.id := owner_id owner
  have permitted := (Route.allowed_press _ _ _ _ _ ok).2 (by
    show (r.target.id.secureDefault || s.cfg.host.routing.secure r.target.id) = true
    rw [← same]
    exact secure)
  dsimp only [ctx] at permitted
  rw [now,known,lifetimes] at permitted
  let press : SecureAction.Sample μ lim :=
    ⟨view.context s.cfg.host.routing.accept,s.host.clock.now,some place.position⟩
  have step : SecureAction.observe (SecureAction.replay watch.seen) press.ctx press.time press.point =
      SecureAction.run (SecureAction.sinceReset (watch.seen ++ [.sample press])) := by
    rw [← SecureAction.replay_run]
    simp [SecureAction.replay,SecureAction.Observation.next]
  change SecureAction.permit (SecureAction.observe (SecureAction.replay watch.seen) press.ctx press.time
    press.point) press.ctx s.host.clock.now r.target place.position = true at permitted
  rw [step] at permitted
  obtain ⟨o,pre,first,rest,dwell,id,⟨_,t,_,_,_,_,_,_,found,live,_⟩,split',delay,all⟩ :=
    secure_press_start _ _ _ _ _ permitted
  have it : o = r.owner := by
    rw [found,← id] at live
    exact Option.some.inj (live.symm.trans owner)
  subst it
  obtain ⟨before,whole,_⟩ := SecureAction.sinceReset_suffix (watch.seen ++ [.sample press])
  refine ⟨view,look,before ++ pre.map .sample,first,rest,?_,delay,all,fun positive => ?_⟩
  · rw [split',List.map_append,← List.append_assoc] at whole
    exact whole
  · rw [← step] at dwell
    rcases SecureAction.observe_start dwell with old | new
    · rw [known]; exact old
    · have : first.time = s.host.clock.now := new
      omega

/-- Events that are read at one time cannot begin a rest that is over at that time. -/
private theorem heard_start {μ : Type} {lim : Limits} {host : Host.Config μ lim} {subs : List (Sub μ)}
    {ctx : Option (Grab.Context μ lim)} {now start : Instant} {o : Lifecycle.Owner} (es : List Event)
    {a : SecureAction.State × Option Point}
    (h : (es.foldl (Route.heard (Host.routing host subs) ctx now) a).1.dwell = some (o,start))
    (early : start < now) : a.1.dwell = some (o,start) := by
  induction es generalizing a with
  | nil => exact h
  | cons e es ih =>
    have h := ih h
    unfold Route.heard at h
    cases place : Route.placed e with
    | none => rw [place] at h; exact h
    | some at' =>
      rw [place] at h
      cases ctx with
      | none => exact h
      | some c =>
        rcases SecureAction.observe_start (show (SecureAction.observe a.1 c now at').dwell = _ from h) with old | new
        · exact old
        · exact absurd new (Nat.ne_of_lt early)

/-- An accepted press comes from an event of the display with the same button, place and stamp. -/
private theorem origin {lim : Limits} {b : UInt8} {place : PointerEvent} (down : place.action = .down b)
    (raw : List RawEvent) (v : Validator.State)
    (mem : (⟨.pointer place,false⟩ : Event) ∈ (Validator.run lim v raw).events) :
    ∃ earlier press later, raw = earlier ++ .pointer press :: later ∧ press.action = .down b ∧
      RawEvent.clamp lim (.pointer press) = .pointer place := by
  induction raw generalizing v with
  | nil => rw [Validator.run_nil] at mem; cases mem
  | cons e es ih =>
    rw [Validator.run_cons] at mem
    rcases List.mem_append.mp mem with here | rest
    · obtain ⟨q,rfl⟩ : ∃ q, e = .pointer q := by
        cases e with
        | pointer q => exact ⟨q,rfl⟩
        | _ => exact absurd here (Validator.step_pointer _ _ _ _ (by intro _ eq; cases eq))
      rw [Validator.step_plain _ _ _ rfl (by intro _ eq; cases eq)] at here
      split at here
      · have eq := congrArg Event.raw (List.mem_singleton.mp here)
        refine ⟨[],q,es,rfl,?_,eq.symm⟩
        simp only [RawEvent.clamp,RawEvent.pointer.injEq] at eq
        rw [eq] at down
        exact down
      · cases here
    · obtain ⟨earlier,press,later,rfl,all⟩ := ih _ rest
      exact ⟨e :: earlier,press,later,rfl,all⟩

/-- `Run.press` finds the budget of the press, `Feed.down` the event and the gate at it, and `rested_at` reads
the rest from the expected samples before that event. -/
private theorem pressed {σ μ ε ρ : Type} {lim : Limits} {p : Program σ μ ε ρ} {cfg : Runtime.Config μ lim}
    {mode : Runtime.Mode μ} {s : Runtime.State σ μ lim} {saved} {entries : List (Entry σ μ ε ρ lim)}
    (run : Run mode p cfg s saved entries) {all left right : List (Grab.Delivery μ lim)}
    {r : Grab.Recipient μ lim} {b : UInt8} {place : PointerEvent} (trace : Trace mode p entries all)
    (cut : all = left ++ ⟨r,.down b place⟩ :: right)
    (secure : (r.owner.id.secureDefault || cfg.host.routing.secure r.owner.id) = true) :
    ∃ pre e post watch before after, entries = pre ++ e :: post ∧
      (∃ first rest, Trace mode p pre first ∧ left = first ++ rest) ∧
      e.feed.events e.prior = before ++ ⟨.pointer place,false⟩ :: after ∧ place.action = .down b ∧
      Watched mode p cfg.host.routing.accept pre watch ∧
      let now := e.prior.host.clock.now
      let told := (if e.restarted then [.restart] else []) ++
        before.filterMap (Notice.ofEvent now)
      (∃ rest, e.notices = told ++ .moved now (some place.position) (some (b,place.gestureTimeMs)) :: rest) ∧
      (∃ view, (watch.next cfg.host.routing.accept told).screen = .shown view ∧ ∃ old first rest,
        (watch.next cfg.host.routing.accept told).seen ++
            [.sample ⟨view.context cfg.host.routing.accept,now,some place.position⟩] =
          old ++ (first :: rest).map SecureAction.Observation.sample ∧
        first.time + lim.secureDelay ≤ now ∧
        (∀ x ∈ first :: rest, Spec.SecureAt x r.owner ∧ first.time ≤ x.time ∧ x.time ≤ now) ∧
        (0 < lim.secureDelay → e.prior.host.route.gate.dwell = some (r.owner,first.time))) ∧
      ∀ x, SecureAction.Observation.sample x ∈ (watch.next cfg.host.routing.accept told).seen →
        ∃ before v, before <+: pre ∧ Last mode p before (.shown v) ∧
          x.ctx = v.context cfg.host.routing.accept := by
  obtain ⟨pre,e,post,watch,split,replay,holds,accept,safe,part,mem⟩ := run.press trace cut rfl
  obtain ⟨before,after,root,events,action,shown,hit,ok⟩ := e.feed.down e.prior mem rfl
  refine ⟨pre,e,post,watch,before,after,split,part,events,action,replay,?_⟩
  intro now told
  have only : ∀ n ∈ told, n = .restart ∨ ∃ t at' b, n = .moved t at' b := by
    intro n mem
    rcases List.mem_append.mp mem with start | moved
    · split at start
      · exact .inl (List.mem_singleton.mp start)
      · cases start
    · obtain ⟨x,_,eq⟩ := List.mem_filterMap.mp moved
      obtain ⟨at',_,rfl⟩ := Option.map_eq_some_iff.mp eq
      exact .inr ⟨_,at',_,rfl⟩
  have here : watch.next cfg.host.routing.accept told =
      (watch.next cfg.host.routing.accept (if e.restarted then [.restart] else [])).next
        cfg.host.routing.accept (before.filterMap (Notice.ofEvent now)) :=
    Watch.next_append ..
  refine ⟨⟨after.filterMap (Notice.ofEvent now),?_⟩,?_,?_⟩
  · unfold Entry.notices Feed.notices
    rw [events,List.filterMap_append,List.filterMap_cons]
    have placed : Notice.ofEvent (μ := μ) (lim := lim) now ⟨.pointer place,false⟩ =
        some (.moved now (some place.position) (some (b,place.gestureTimeMs))) := by
      simp [Notice.ofEvent,pressOf,Route.placed,RawEvent.resets,action]
    simp only [now] at placed
    simp only [placed]
    simp [told,now]
  · have heard := holds.heard before
    dsimp only at heard
    rw [accept,← here] at heard
    have screen : (watch.next cfg.host.routing.accept told).screen.Holds e.prior.host.route := by
      rw [Watch.next_moved _ _ _ only]
      have := holds.1
      rwa [Watch.next_moved _ _ _ (by
        intro n mem; exact only n (List.mem_append_left _ mem))] at this
    obtain ⟨view,look,old,first,rest,cut,delay,all,start⟩ := rested_start (r := r) screen holds.2.2.1
      (congrArg Prod.fst heard) shown (by rw [safe]; exact secure) hit ok
    rw [accept] at cut
    refine ⟨view,look,old,first,rest,cut,delay,all,fun positive => ?_⟩
    have now_ : (e.prior.dispatchHost.route.activation.tick lim e.prior.host.clock.now).now =
        e.prior.host.clock.now := tick_now _ _ holds.2.2.1
    exact heard_start before (start positive)
      (by rw [now_]; exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right positive) delay)
  · exact Watch.Traced.moves told only replay.last.2 (List.prefix_refl _) replay.last.1

/-- The rest is that of `pressed`. -/
theorem native_secure_press : Spec.native_secure_press := by
  intro σ μ ε ρ lim p cfg mode s saved entries run all trace left r b place right cut secure
  obtain ⟨pre,e,post,watch,before,after,split,part,events,action,replay,notices,
    ⟨view,look,old,first,rest,seen,delay,every,_⟩,shown⟩ := pressed run trace cut secure
  exact ⟨pre,e,post,watch,before,after,split,part,events,action,replay,notices,
    ⟨view,look,old,first,rest,seen,delay,every⟩,shown⟩

/-- By `pressed`, whose rest is that of the gate before the budget, and `Punctual.made`. -/
theorem native_press_made : Spec.native_press_made := by
  intro σ μ ε ρ lim p cfg mode s saved entries positive run punctual all trace left r b place right cut secure
  obtain ⟨pre,e,post,watch,before,after,rfl,part,events,action,replay,_,
    ⟨view,look,old,first,rest,seen,delay,every,start⟩,_⟩ := pressed run trace cut secure
  have mem : (⟨.pointer place,false⟩ : Event) ∈ e.feed.events e.prior := by rw [events]; simp
  obtain ⟨earlier,press,later,raw,down,clamped⟩ : ∃ earlier press later,
      e.feed.raw = earlier ++ .pointer press :: later ∧ press.action = .down b ∧
        RawEvent.clamp lim (.pointer press) = .pointer place := by
    cases feed : e.feed with
    | group raw => rw [feed] at mem; exact origin action raw _ mem
    | lost => rw [feed] at mem; exact Bool.noConfusion (Validator.repairs_synthetic _ _ _ mem)
    | input i =>
      rw [feed] at mem
      cases i with
      | native raw => exact origin action [raw] e.prior.host.route.stream mem
      | _ => cases mem
  refine ⟨pre,e,post,watch,before,after,rfl,part,events,replay,earlier,press,later,raw,down,clamped,
    view,look,old,first,rest,seen,delay,every,fun stamp has => ?_⟩
  have all : arrivals (pre ++ e :: post) = arrivals pre ++
      ⟨e.prior.host.route.gate,e.prior.host.clock.now,SecureAction.dated e.stamp earlier ++
        .pointer {press with gestureTimeMs := e.stamp.or press.gestureTimeMs} :: SecureAction.dated e.stamp later⟩ ::
          arrivals post := by
    simp [arrivals,Entry.arrived,raw,SecureAction.dated_split]
  rw [all] at punctual
  exact punctual.made (by simp [SecureAction.isPress,down]) (by simp [SecureAction.reading,has]) (start positive)
    delay

/-- `Run.entryOf` finds the budget of the release, and `Feed.up` the event and what the notices before it say. -/
theorem native_secure_hold : Spec.native_secure_hold := by
  intro σ μ ε ρ lim p cfg mode s saved entries run all trace left d right b q tap cut up owner secure
  obtain ⟨pre,e,post,watch,split,replay,holds,accept,safe,part,mem⟩ := run.entryOf trace cut (by rw [up]; nofun)
  obtain ⟨before,after,events,action,g,kept,near,⟨v,shown,over⟩,_,⟨old,press,rest,seen,made,rfl,first,⟨t,at',own,eq⟩,_,every⟩,soon⟩ :=
    e.feed.up holds mem up (by rw [safe]; exact secure)
  rw [accept,← Watch.next_append] at shown seen made
  exact ⟨pre,e,post,watch,before,after,split,part,events,action,replay,g,kept,near,⟨v,shown,over⟩,
    old,press,rest,seen,made,soon,first,⟨t,at',own,by rw [eq]; rfl,by rw [eq]; rfl⟩,every⟩

/-- `Run.entryOf` finds the budget of the release, and `Measured.release` says that nobody had marked its hold. -/
theorem native_stamps_short : Spec.native_stamps_short := by
  intro σ μ ε ρ lim p cfg mode s saved entries run measured all trace left d right b q tap cut up owner secure
  obtain ⟨pre,e,post,watch,split,replay,holds,accept,safe,part,mem⟩ := run.entryOf trace cut (by rw [up]; nofun)
  obtain ⟨before,after,events,action,g,kept,_⟩ := e.feed.up holds mem up (by rw [safe]; exact secure)
  exact ⟨pre,e,post,before,after,split,part,events,action,measured.release split mem up (by rw [kept]; rfl)⟩

/-- By `Run.traced`, and the lemmas about the grammar of a trace. -/
theorem native_grab : Spec.native_grab := by
  intro σ μ ε ρ lim p cfg mode s saved entries run held
  obtain ⟨all,trace,holds⟩ := run.traced
  have paired : Grab.Paired none all held := holds.2
  refine ⟨all,trace,fun _ other => other.unique trace,paired,?_,?_⟩
  · rintro pre d rest b rfl last
    obtain ⟨before,r,p,mid,eq,own,_,all⟩ := paired.pressed last
    exact ⟨before,r,p,mid,eq,own,all⟩
  · intro k eq
    rw [eq] at paired
    rcases paired.opened with ⟨no,_⟩ | ⟨pre,r,p,mid,eq,own,_,all⟩
    · cases no
    · exact ⟨pre,r,p,mid,eq,own,all⟩

/-- By `Run.lost`. The button of the holder is always one that the validator counts as held. -/
theorem native_device_loss : Spec.native_device_loss :=
  fun _ _ _ _ _ _ run _ _ _ cut lost => run.lost cut lost

/-- The first budget with no change of the driver after it. -/
theorem native_first_view : Spec.native_first_view := by
  intro σ μ ε ρ lim p cfg mode r
  let e : Entry σ μ ε ρ lim :=
    {prior := Runtime.History.seed cfg p.init.1,feed := .input .pump,commands := p.init.2
     result := r.1,output := r.2}
  have actual : e.Actual mode p := rfl
  have run : Run mode p cfg r.1 none [e] :=
    .start rfl rfl rfl rfl actual (.refl _) (.plain ⟨rfl,rfl⟩)
  refine ⟨[e],run,fun published => ?_⟩
  obtain ⟨c,did,holds⟩ := feed_presented (ρ := ρ) mode p e.prior e.feed e.commands false none
    (a := .blank) ⟨rfl,rfl⟩
  have last := Replay.snoc (next := Outcome.next) (start := Screen.blank) .nil did
  cases did with
  | ended no _ | withdrawn no _ _ | kept no _ _ => exact Bool.noConfusion (published.symm.trans no)
  | drawn _ _ => exact ⟨_,last,holds.1⟩

/-- By `History.native`, and `Recorded.clocked` for a reading. -/
theorem wayland_native : Spec.wayland_native := by
  intro σ μ ε ρ τ δ lim p cfg mode s d run rt active
  obtain ⟨calls,epoch,last,entries,rc,timely,recorded,host,native⟩ := run.native active
  exact ⟨calls,epoch,last,entries,rc,timely,recorded,host,native,fun _ _ ok => recorded.clocked ok⟩

/-- By `plan_timing` and `plan_arrival`. -/
theorem wayland_clock : Spec.wayland_clock := by
  intro σ μ ε ρ τ δ lim p cfg mode s t d e sample action run ok
  refine ⟨fun answer => (Wayland.Loop.plan_timing ok answer run.prompt).2,?_⟩
  rintro endpoint cap resume bytes depth now rfl some_ made
  obtain ⟨arrived,later,_⟩ := Wayland.Loop.plan_arrival ok some_ made
  exact ⟨arrived,later⟩

/-- By `Steps.native`, and `Recorded.clocked` for a reading. -/
theorem win_native : Spec.win_native := by
  intro σ μ ε ρ τ ω lim p cfg mode driver initial past s w run session active
  obtain ⟨look,epoch,bytes,ops,entries,last,rc,late,timely,recorded,host,marked,native⟩ := run.native active
  exact ⟨look,epoch,bytes,ops,entries,last,rc,late,timely,recorded,host,native,marked.length,marked.each,
    marked.only,fun _ _ ok => recorded.clocked ok⟩

/-- By `Clocked.turn` and `Clocked.arrival`. -/
theorem win_clock : Spec.win_clock :=
  fun _ _ _ _ _ _ _ _ _ run => ⟨fun _ turn => (Win.Loop.Clocked.turn turn run.prompt).2,
    fun _ _ _ _ _ ok made free kept => Win.Loop.Clocked.arrival ok made run.prompt free kept⟩

/-- By `Reachable.native`, and `Recorded.clocked` for a reading. -/
theorem mac_native : Spec.mac_native := by
  intro σ μ ε ρ τ ω lim p cfg mode services driver initial past s w run session active
  obtain ⟨epoch,calls,records,entries,rc,timely,recorded,host,native⟩ := run.current.native active
  exact ⟨epoch,calls,records,entries,rc,timely,recorded,host,native,recorded.marks,
    fun _ _ ok => recorded.clocked ok⟩

/-- By `Clocked.turn` and `Clocked.arrival`. -/
theorem mac_clock : Spec.mac_clock :=
  fun _ _ _ _ _ _ _ _ _ _ run => ⟨fun _ turn => (Mac.Loop.Clocked.turn turn run.current.prompt).2,
    fun _ _ _ _ _ ok made free kept => Mac.Loop.Clocked.arrival ok made free kept⟩

/-- By `Reachable.skipped`, `Reachable.waits` and `Recorded.fresh`. -/
theorem mac_merge_restarts : Spec.mac_merge_restarts := by
  intro σ μ ε ρ τ ω lim p cfg mode services driver initial past s w run
  constructor
  · intro t u ms resume n v now plan ok
    exact run.current.skipped driver.ops driver.service driver.transfer driver.accessibility driver.surfaces now
      plan ok
  · intro record has several full n act turn
    rcases run.current.waits turn has with ⟨kept,note⟩ | ⟨gone,b,o,r,found,next,did⟩
    · exact .inl ⟨kept,note several⟩
    refine .inr ⟨gone,b,o,r,found,next,did.imp_right fun ok => ?_⟩
    rw [several,full,Option.isNone_none,Bool.and_self,Bool.true_or] at ok
    refine ⟨ok,fun epoch calls records entries recorded => ?_⟩
    obtain ⟨item,x,more,_⟩ := recorded.extend (restarted := true) (call := .step (.display record))
      ⟨fun _ no => (by cases no),fun _ _ _ => rfl⟩ ok
    exact ⟨item,x,more,more.fresh (Mac.Backend.native true (Mac.Event.stamp? record) x)
      (List.mem_append_right _ List.mem_cons_self) rfl,_,rfl⟩

/-- By `History.native` and `Recorded.punctual`. -/
theorem wayland_made : Spec.wayland_made := by
  intro σ μ ε ρ τ δ lim p cfg mode s d run rt active
  obtain ⟨calls,epoch,last,entries,rc,_,recorded,host,native⟩ := run.native active
  exact ⟨calls,epoch,last,entries,rc,recorded,host,native,recorded.punctual.2⟩

/-- By `Steps.native` and `Recorded.unstamped`. -/
theorem win_made : Spec.win_made := by
  intro σ μ ε ρ τ ω lim p cfg mode driver initial past s w run session active
  obtain ⟨look,epoch,bytes,ops,entries,last,rc,late,_,recorded,host,marked,native⟩ := run.native active
  refine ⟨look,epoch,bytes,ops,entries,last,late,rc,recorded,host,native,marked.punctual,marked.measured,
    Win.Backend.History.natives_stamps marked.length marked.each,fun e mem q is => ?_⟩
  obtain ⟨x,mem,feed⟩ := Win.Backend.History.natives_mem mem
  exact recorded.unstamped.2 x mem _ (Runtime.Native.Feed.input.inj (feed.symm.trans is)) q rfl

/-- By `Reachable.native` and `Recorded.punctual`. -/
theorem mac_made : Spec.mac_made := by
  intro σ μ ε ρ τ ω lim p cfg mode services driver initial past s w run session active
  obtain ⟨epoch,calls,records,entries,rc,_,recorded,host,native⟩ := run.current.native active
  refine ⟨epoch,calls,records,entries,rc,recorded,host,native,recorded.punctual.1,recorded.measured,?_,recorded.punctual.2⟩
  rw [recorded.stamps]
  congr 1
  refine List.map_congr_left fun x _ => ?_
  obtain ⟨_,call⟩ := x
  cases call with
  | step input => cases input <;> rfl
  | _ => rfl

/-- By `Reachable.waits` and what an admitted record with a time is. -/
theorem mac_late_marks : Spec.mac_late_marks := by
  intro σ μ ε ρ τ ω lim p cfg mode services driver initial past s w run record has n act turn
  rcases run.current.waits turn has with ⟨kept,_⟩ | ⟨gone,b,o,r,found,next,did⟩
  · exact .inl kept
  · exact .inr ⟨gone,b,o,r,found,next,did.imp_right fun ok => ⟨ok,Mac.Backend.late_press⟩⟩

end LeanGtk.Proofs
