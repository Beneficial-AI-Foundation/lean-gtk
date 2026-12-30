import LeanGtk.Proofs.Security.HitTesting
import LeanGtk.Proofs.Security.SecureActions
import LeanGtk.Proofs.Stability.AppKeptBounds
import LeanGtk.Spec.Security.PresentedInput

/-! # Input against the last published view (Plan.md §4.6 H-1, §4.7 V-5, V-10, review/PLAN.md §6) -/

namespace LeanGtk.Proofs
open Presented

/-- Induction over the run, with one replayed outcome for each entry. -/
theorem route_last_publication : Spec.route_last_publication :=
  fun _ _ _ _ _ _ _ run _ _ stored => run.window_presented stored

/-- Each host carries an initialized run of its runtime. -/
theorem route_last_publication_hosts : Spec.route_last_publication_hosts := by
  intro σ μ ε ρ lim p cfg mode single several
  have lone {mode : Runtime.Mode μ} {cfg : Runtime.Config μ lim} {model initial s out entries}
      (run : Runtime.History.Run p cfg mode model initial s out entries) :
      single mode cfg model initial s := by
    obtain ⟨screen,last,holds⟩ := run.presented
    exact ⟨out,entries,screen,run,last,holds⟩
  have many {profile serialize cfg entries} {m : Windows.Machine σ μ ε ρ lim}
      (run : Windows.History.Run profile p cfg mode serialize m entries) :
      several profile serialize cfg m :=
    ⟨entries,run,fun _ _ stored => run.window_presented stored⟩
  refine ⟨fun _ _ _ _ _ run => run.presented,?_,?_,?_,?_,?_⟩
  · intro model initial s log calls
    obtain ⟨_,_,run,_⟩ := Embed.embed_history calls
    exact lone run
  · intro m calls
    obtain ⟨_,ready,_⟩ := calls.history
    obtain ⟨_,_,_,run,_⟩ := ready
    exact lone run
  · intro script r ok
    obtain ⟨_,run,_⟩ := Headless.Multi.replay_history ok
    exact many run
  · intro config s reports rt calls stored
    rcases X11.Backend.single_x11_history calls with ⟨none,_⟩ | ⟨cfg,_,_,_,given,same,run,_⟩
    · rw [stored] at none
      contradiction
    · cases Option.some.inj (stored.symm.trans same)
      exact ⟨cfg,given,lone run⟩
  · intro profile negotiated m entries recorded
    cases recorded with
    | running run => exact ⟨_,rfl,many run⟩

/-- The replay keeps the place of its last view. -/
theorem last_publication_witness : Spec.last_publication_witness := by
  intro σ μ ε ρ lim profile p cfg mode serialize o entries screen last
  refine ⟨fun _ other => other.unique last,?_⟩
  intro v shown
  obtain ⟨pre,e,post,before,rfl,prior,did,session,later⟩ := last.last shown
  unfold Windows.History.Did at did
  generalize offer : (e.source? p cfg serialize).bind _ = machine at did
  cases did with
  | turned did =>
    obtain ⟨x,slot,_,made⟩ := did.picture
    exact ⟨pre,e,post,before,_,rfl,prior,session,later,offer,x,slot,made,made.scale,made.constraints⟩

/-- Every branch before and after the update keeps the route or ends it. -/
theorem presentation_steps : Spec.presentation_steps :=
  fun p mode => ⟨fun s i _ => Runtime.receiveInput_shows p s i,
    fun incoming w => Runtime.publish_kept mode p incoming w,
    fun s w subs => Runtime.publishWindow_kept mode s w subs,
    fun profile m o => Windows.History.stage_steady profile mode p m o⟩

/-- By `Runtime.publish_withdrawn` and `Runtime.publish_left`, and the same for a slot. -/
theorem presentation_withdrawn : Spec.presentation_withdrawn := by
  refine ⟨fun p mode incoming w => ⟨?_,Runtime.publish_left mode p incoming w⟩,
    fun mode s w subs => ⟨?_,Runtime.publishWindow_left mode s w subs⟩,fun p mode s => s.outlived_iff mode p,
    fun r i => Retained.mem_secrets i r⟩
  · rw [Runtime.publish_withdrawn]
    simp only [Bool.and_eq_true,Bool.not_eq_true',Bool.or_eq_false_iff,List.isEmpty_iff,Array.isEmpty_iff,and_assoc]
  · rw [Runtime.publishWindow_withdrawn]
    simp only [Bool.and_eq_true,Bool.not_eq_true',Bool.or_eq_false_iff,Array.isEmpty_iff,and_assoc]

/-- Both faster steps share the publisher with the ordinary one. -/
theorem presentation_incremental : Spec.presentation_incremental :=
  fun p mode delivery s cs _ prior =>
    ⟨fun raw => Runtime.Input.step_presented delivery mode p s raw cs prior,
      fun queue _ ok => Runtime.Latency.step_presented delivery mode p s queue cs ok prior⟩

private theorem fresh_hit {μ : Type} {lim : Limits} {screen : Screen μ lim}
    {s : Route.State μ lim SecureAction.State} (holds : screen.Holds s)
    (routing : Route.Config μ lim SecureAction.State) (p : Point) :
    (∀ r, freshHit routing s p = some r →
      ∃ v, screen = .shown v ∧ Spec.FreshHit v routing.accept p r) ∧
    (screen.last? = none → freshHit routing s p = none) := by
  constructor
  · intro r hit
    obtain ⟨v,shown,found,owner⟩ := holds.fresh routing p hit
    obtain ⟨path,accepted,frame,visible,nonempty,all⟩ := hit_geometry _ _ _ _ _ _ found
    exact ⟨v,shown,path,accepted,frame,visible,nonempty,all,
      ((hit_topmost _ _ _ _ _).1 _).mp found,owner⟩
  · intro none
    simp [freshHit,Route.context,holds.1,none]

/-- `hit_geometry` and `hit_topmost` on the replayed tree. -/
theorem fresh_hit_presented : Spec.fresh_hit_presented := by
  intro σ μ ε ρ lim profile p cfg mode serialize m entries run o w stored
  obtain ⟨screen,last,holds⟩ := run.window_presented stored
  exact ⟨screen,last,fresh_hit (holds.keep (Route.State.arm_shows _ _).1)⟩

/-- The same for the runtime of one window. -/
theorem fresh_hit_presented_single : Spec.fresh_hit_presented_single := by
  intro σ μ ε ρ lim p cfg mode model initial s out entries run
  obtain ⟨screen,last,holds⟩ := run.presented
  exact ⟨screen,last,fresh_hit (holds.keep (Route.State.arm_shows _ _).1)⟩

/-- By `Route.native_press` on the tree of the replayed view. -/
theorem fresh_press_presented : Spec.fresh_press_presented := by
  intro μ lim screen s routing now p q b r holds free still down up clamped hit
  obtain ⟨v,shown,facts⟩ := (fresh_hit holds routing q.position).1 r hit
  refine ⟨v,shown,facts,?_⟩
  subst shown
  have root : s.root = some v.root := holds.1
  have press := Route.native_press routing s now v.root p q b r root free still down up clamped
    (by simpa only [freshHit,Route.context,root,Option.map_some,Option.bind_some] using hit)
  rw [press]
  split
  · exact .inl rfl
  · exact .inr rfl

/-- A published first budget has a drawn outcome. -/
theorem first_view_presented : Spec.first_view_presented := by
  intro σ μ ε ρ lim p cfg mode r
  have run := Runtime.History.Run.startWith p cfg mode (s := r.1) (out := r.2) rfl
  refine ⟨_,run,?_⟩
  intro published
  obtain ⟨c,did,holds⟩ := Runtime.History.step_presented (ρ := ρ) mode p
    (Runtime.History.seed cfg p.init.1) .pump p.init.2 (a := .blank) ⟨rfl,rfl⟩
  have last := Replay.snoc (next := Outcome.next) (start := Screen.blank) .nil did
  cases did with
  | ended no _ | withdrawn no _ _ | kept no _ _ => exact Bool.noConfusion (published.symm.trans no)
  | drawn _ _ =>
    refine ⟨_,last,holds.1,?_⟩
    intro accept at' n eligible front
    exact (HitTarget.hit_iff _ _ _ _).mpr ⟨eligible,front⟩

/-- By `Runtime.startWith_published`, and `first_view_presented` for the replayed screen. -/
theorem first_view_exists : Spec.first_view_exists := by
  intro σ μ ε ρ lim p cfg mode f quiet wide high built distinct fit r
  obtain ⟨published,c,root⟩ := Runtime.startWith_published mode p cfg quiet wide high f built distinct
    (fun t mem => (fit t mem).1) (fun t mem => (fit t mem).2.2.2)
  obtain ⟨entries,run,shown⟩ := first_view_presented p cfg mode
  obtain ⟨v,last,installed,_⟩ := shown published
  exact ⟨published,entries,v,run,last,c,Option.some.inj (installed.symm.trans root)⟩

/-- By `Runtime.startWith_area`. An area is the only target of its tree. -/
theorem area_view_exists : Spec.area_view_exists := by
  intro σ μ ε ρ lim p cfg mode quiet area wide high depth nodes children readable r
  obtain ⟨published,root,here,shape,leaf⟩ := Runtime.startWith_area mode p cfg quiet area wide high
    depth nodes children readable
  obtain ⟨entries,run,shown⟩ := first_view_presented p cfg mode
  obtain ⟨v,last,installed,hits⟩ := shown published
  cases Option.some.inj (installed.symm.trans here)
  refine ⟨published,entries,v,run,last,installed,shape,fun accept at' eligible => ?_⟩
  refine hits accept at' _ eligible ⟨[],[],?_,by simp⟩
  rw [HitTarget.paintOrder]
  simp [leaf]

/-- By `Run.window_watched`, and `replay_run` for the form without resets. -/
theorem gate_from_presentations : Spec.gate_from_presentations := by
  intro σ μ ε ρ lim profile p cfg mode serialize m entries run o w stored
  obtain ⟨watch,replay,holds⟩ := run.window_watched stored
  have gate : w.host.route.gate = _ := congrArg Prod.fst holds.2.1
  exact ⟨watch,replay,fun _ other => other.unique replay,gate,gate.trans (SecureAction.replay_run _),
    congrArg Prod.snd holds.2.1,replay.last⟩

/-- Each host carries an initialized run of its runtime. -/
theorem gate_from_presentations_hosts : Spec.gate_from_presentations_hosts := by
  intro σ μ ε ρ lim p cfg mode single several
  have lone {mode : Runtime.Mode μ} {cfg : Runtime.Config μ lim} {model initial s out entries}
      (run : Runtime.History.Run p cfg mode model initial s out entries) :
      single mode cfg model initial s := by
    obtain ⟨watch,replay,holds⟩ := run.watched
    exact ⟨out,entries,watch,run,replay,holds⟩
  have many {profile serialize cfg entries} {m : Windows.Machine σ μ ε ρ lim}
      (run : Windows.History.Run profile p cfg mode serialize m entries) :
      several profile serialize cfg m :=
    ⟨entries,run,fun _ _ stored => run.window_watched stored⟩
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro model initial s out entries run
    obtain ⟨watch,replay,holds⟩ := run.watched
    exact ⟨watch,replay,fun _ other => other.unique replay,congrArg Prod.fst holds.2.1,
      congrArg Prod.snd holds.2.1,replay.last⟩
  · intro model initial s log calls
    obtain ⟨_,_,run,_⟩ := Embed.embed_history calls
    exact lone run
  · intro m calls
    obtain ⟨_,ready,_⟩ := calls.history
    obtain ⟨_,_,_,run,_⟩ := ready
    exact lone run
  · intro script r ok
    obtain ⟨_,run,_⟩ := Headless.Multi.replay_history ok
    exact many run
  · intro config s reports rt calls stored
    rcases X11.Backend.single_x11_history calls with ⟨none,_⟩ | ⟨cfg,_,_,_,given,same,run,_⟩
    · rw [stored] at none
      contradiction
    · cases Option.some.inj (stored.symm.trans same)
      exact ⟨cfg,given,lone run⟩
  · intro profile negotiated m entries recorded
    cases recorded with
    | running run => exact ⟨_,rfl,many run⟩

private theorem unprotected {σ μ : Type} {lim : Limits} {delivery : Coalesce.Mode}
    {s : Runtime.State σ μ lim} (ok : Runtime.Input.eligible delivery s = true) :
    ∀ root, s.host.route.root = some root → ∀ t ∈ HitTarget.frontToBack root,
      (Host.routing s.cfg.host s.subscriptions).secure t.id = false := by
  intro root shown t mem
  simp only [Runtime.Input.eligible,shown,Option.any_some,Bool.and_eq_true,Bool.not_eq_true',
    List.any_eq_false] at ok
  have quiet := ok.2 t mem
  simp only [Runtime.Input.sensitive,Bool.or_eq_true,not_or,Bool.not_eq_true] at quiet
  exact quiet.1.1.1

/-- Both faster steps share the notices of the ordinary one. -/
theorem gate_fast_paths : Spec.gate_fast_paths := by
  intro σ μ ε ρ lim p mode delivery host s watch holds next free
  refine ⟨?_,?_,?_,holds.interrupt⟩
  · intro raw out all
    obtain ⟨skipped,ok,after⟩ := holds.dispatch delivery raw
      (t := {s with host := {s.host with route := out.route}}) rfl rfl rfl
    have gate := congrArg Prod.fst after.2.1
    cases skipped with
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte,List.append_nil] at gate
      exact .inl gate
    | true => exact .inr ⟨unprotected (ok rfl),gate⟩
  · intro queue cs r ok
    obtain ⟨ns,noted,after⟩ := Runtime.History.latency_watched delivery mode p host s queue cs ok holds
    refine ⟨ns,after,?_⟩
    split at noted
    · exact .inl noted
    · exact .inr ⟨unprotected noted.1,noted.2⟩
  · intro ok
    simp only [Runtime.Latency.allowed,Bool.and_eq_true] at ok
    exact unprotected ok.2

private theorem owner_id {μ : Type} {s : Lifecycle.Session μ} {id : NodeId} {o : Lifecycle.Owner}
    (h : Lifecycle.owner? s id = some o) : o.id = id := by
  unfold Lifecycle.owner? at h
  split at h
  · cases h; rfl
  · contradiction

/-- The press is one more expected sample, and `secure_press_start` reads the rest from the replay, with the start
that the monitor keeps. -/
private theorem rested_start {σ μ : Type} {lim : Limits}
    {host : Host.Config μ lim} {s : Runtime.State σ μ lim} {watch : Watch μ lim}
    (holds : watch.Holds host s) {place : PointerEvent} {root : LaidOut μ lim} {r : Grab.Recipient μ lim}
    (shown : s.dispatchHost.route.root = some root)
    (secure : (r.owner.id.secureDefault || host.routing.secure r.owner.id) = true) :
    let routing := Host.routing s.cfg.host s.subscriptions
    let ctx : Grab.Context μ lim := {root,session := s.dispatchHost.route.session,accept := routing.accept}
    let activation := s.dispatchHost.route.activation.tick lim s.host.clock.now
    Grab.pick ctx place.position = some r →
    Route.allowed routing ctx {s.dispatchHost.route with
      activation, gate := routing.observe s.dispatchHost.route.gate ctx activation.now (some place.position)}
      r.target place.position = true →
    ∃ view, watch.screen = .shown view ∧ ∃ before first rest,
      watch.seen ++ [.sample ⟨view.context host.routing.accept,s.host.clock.now,some place.position⟩] =
        before ++ (first :: rest).map SecureAction.Observation.sample ∧
      first.time + lim.secureDelay ≤ s.host.clock.now ∧
      (∀ x ∈ first :: rest, Spec.SecureAt x r.owner ∧ first.time ≤ x.time ∧ x.time ≤ s.host.clock.now) ∧
      (0 < lim.secureDelay → s.host.route.gate.dwell = some (r.owner,first.time)) := by
  intro routing ctx activation hit ok
  obtain ⟨screen,known,clock,rfl,_⟩ := holds
  have now : (s.dispatchHost.route.activation.tick lim s.host.clock.now).now = s.host.clock.now :=
    tick_now _ _ clock
  have gate : s.dispatchHost.route.gate = SecureAction.replay watch.seen := congrArg Prod.fst known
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
  rw [now,gate,lifetimes] at permitted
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
    · exact (congrArg SecureAction.State.dwell gate).trans old
    · have : first.time = s.host.clock.now := new
      omega

private theorem rested_at {σ μ : Type} {lim : Limits}
    {host : Host.Config μ lim} {s : Runtime.State σ μ lim} {watch : Watch μ lim}
    (holds : watch.Holds host s) {place : PointerEvent} {root : LaidOut μ lim} {r : Grab.Recipient μ lim}
    (shown : s.dispatchHost.route.root = some root)
    (secure : (r.owner.id.secureDefault || host.routing.secure r.owner.id) = true) :
    let routing := Host.routing s.cfg.host s.subscriptions
    let ctx : Grab.Context μ lim := {root,session := s.dispatchHost.route.session,accept := routing.accept}
    let activation := s.dispatchHost.route.activation.tick lim s.host.clock.now
    Grab.pick ctx place.position = some r →
    Route.allowed routing ctx {s.dispatchHost.route with
      activation, gate := routing.observe s.dispatchHost.route.gate ctx activation.now (some place.position)}
      r.target place.position = true →
    Spec.Rested host.routing.accept watch s.host.clock.now place.position r.owner := by
  intro routing ctx activation hit ok
  obtain ⟨view,look,before,first,rest,split,delay,all,_⟩ := rested_start holds shown secure hit ok
  exact ⟨view,look,before,first,rest,split,delay,all⟩

private theorem rested {σ μ ε ρ : Type} {lim : Limits} (p : Program σ μ ε ρ)
    {host : Host.Config μ lim} {s : Runtime.State σ μ lim} {watch : Watch μ lim}
    (holds : watch.Holds host s) {q : PointerEvent} {b : UInt8} {token : Grab.Token}
    (down : q.action = .down b) (free : s.host.route.grab = none)
    (began : Grab.token (Runtime.receiveInput p s (.native (.pointer q))).state.route.grab = some token)
    (secure : (token.owner.id.secureDefault || host.routing.secure token.owner.id) = true) :
    ∃ place, RawEvent.clamp lim (.pointer q) = .pointer place ∧
      Spec.Rested host.routing.accept watch s.host.clock.now place.position token.owner := by
  obtain ⟨root,place,r,shown,clamped,hit,rfl,_,ok⟩ :=
    Route.native_admits (Host.routing s.cfg.host s.subscriptions) s.dispatchHost.route s.host.clock.now q b
      token free down began
  exact ⟨place,clamped,rested_at holds shown secure hit ok⟩

/-- The same for a press that is only known from the trace, whatever was held before. -/
private theorem rested_down {σ μ ρ : Type} {lim : Limits} {host : Host.Config μ lim}
    {s : Runtime.State σ μ lim} {watch : Watch μ lim} (holds : watch.Holds host s) {i : HostInput μ ρ}
    {r : Grab.Recipient μ lim} {b : UInt8} {place : PointerEvent}
    (mem : (⟨r,.down b place⟩ : Grab.Delivery μ lim) ∈ Runtime.inputSent s i)
    (secure : (r.owner.id.secureDefault || host.routing.secure r.owner.id) = true) :
    ∃ press, i = .native (.pointer press) ∧ press.action = .down b ∧
      RawEvent.clamp lim (.pointer press) = .pointer place ∧
      Spec.Rested host.routing.accept watch s.host.clock.now place.position r.owner := by
  cases i with
  | native raw =>
    obtain ⟨root,press,rfl,down,shown,clamped,hit,ok⟩ := Route.native_down _ _ _ _ _ _ _ mem rfl
    exact ⟨press,rfl,down,clamped,rested_at holds shown secure hit ok⟩
  | clock t => obtain ⟨_,_,eq⟩ := Route.clockSent_cancel _ _ _ _ mem; cases eq
  | _ => cases mem

/-- The budget routes the press in a runtime that the expected samples describe. -/
theorem secure_press_reachable : Spec.secure_press_reachable := by
  intro σ μ ε ρ lim profile p cfg mode serialize m entries run t source o w v q b token turn down free
    after began secure
  obtain ⟨watch,replay,monitored⟩ := run.monitored o
  have monitored : Windows.History.Monitored cfg.host t o watch := by
    rcases source with rfl | ⟨i,errors,ok⟩
    · exact monitored
    · exact Windows.History.accept_monitored ok monitored
  have stored : t.state.windows[o]? = some w := by
    obtain ⟨⟨_,_⟩,_,eq⟩ := Option.bind_eq_some_iff.mp turn
    obtain ⟨_,stored,eq⟩ := Option.map_eq_some_iff.mp eq
    cases eq
    exact stored
  have holds := monitored.2
  rw [stored] at holds
  obtain ⟨τ,p',s',route,grab,clock,keep⟩ := Windows.History.stage_pointer profile mode p t turn after
  rw [route] at began
  obtain ⟨place,clamped,rest⟩ := rested p' (keep _ _ holds) down (grab.trans free) began secure
  rw [clock] at rest
  exact ⟨watch,place,replay,clamped,rest,replay.last.2⟩

/-- The same for the runtime of one window. -/
theorem secure_press_reachable_single : Spec.secure_press_reachable_single := by
  intro σ μ ε ρ lim p cfg mode model initial s out entries run q b token down free began secure
  obtain ⟨watch,replay,holds⟩ := run.watched
  obtain ⟨place,clamped,rest⟩ := rested p holds down free began secure
  exact ⟨watch,place,replay,clamped,rest,replay.last.2⟩

/-- `Grab.Paired.pressed` finds the press in the trace, `Run.press` its entry, and `rested_down` reads the
rest from the expected samples before that entry. -/
theorem secure_release_reachable : Spec.secure_release_reachable := by
  intro σ μ ε ρ lim profile p cfg mode serialize m entries run o all trace left d right b cut last owner
    secure
  obtain ⟨all',trace',holds⟩ := run.handled o
  cases trace'.unique trace
  obtain ⟨c,paired⟩ : ∃ c, Grab.Paired none all c := by
    unfold Windows.History.Handled at holds
    split at holds
    · exact ⟨_,holds.2⟩
    · exact ⟨_,holds⟩
  rw [cut] at paired
  obtain ⟨before,r,place,mid,rfl,own,_,only⟩ := paired.pressed last
  refine ⟨before,r,place,mid,rfl,own,only,?_⟩
  obtain ⟨pre,e,post,watch,t,i,w,split,watched,part,source,turn,known,mem⟩ :=
    run.press trace (d := ⟨r,.down b place⟩) (left := before) (right := mid ++ d :: right)
      (by rw [cut]; simp) rfl
  obtain ⟨press,rfl,down,clamped,rest⟩ := rested_down known mem (own ▸ secure)
  rw [own] at rest
  exact ⟨pre,e,post,watch,t,press,w,split,part,source,turn,down,clamped,watched,rest,
    watched.last.2⟩

/-- The same for the runtime of one window. -/
theorem secure_release_reachable_single : Spec.secure_release_reachable_single := by
  intro σ μ ε ρ lim p cfg mode model initial s out entries run all trace left d right b cut last owner
    secure
  obtain ⟨all',trace',holds⟩ := run.traced
  cases trace'.unique trace
  have paired := holds.2
  rw [cut] at paired
  obtain ⟨before,r,place,mid,rfl,own,_,only⟩ := paired.pressed last
  refine ⟨before,r,place,mid,rfl,own,only,?_⟩
  obtain ⟨pre,e,post,watch,split,watched,known,part,mem⟩ :=
    run.press trace (d := ⟨r,.down b place⟩) (left := before) (right := mid ++ d :: right)
      (by rw [cut]; simp) rfl
  obtain ⟨press,input,down,clamped,rest⟩ := rested_down known mem (own ▸ secure)
  rw [own] at rest
  exact ⟨pre,e,post,watch,press,split,part,input,down,clamped,watched,rest,watched.last.2⟩

/-- `Watch.Pressed` with the claims about the screen and the time, in the words of the statement. -/
private theorem held_short {μ : Type} {lim : Limits} {watch : Watch μ lim} {now : Instant} {b : UInt8} {stamp : Option UInt32}
    {r : Grab.Recipient μ lim}
    (h : ∃ p, r.press = some p ∧ Grab.tooLong lim p.stamp stamp = false ∧ (∃ v, watch.screen = .shown v ∧ SecureAction.Stands v.root r.owner.id p) ∧
      ∃ time, watch.Pressed ⟨r.owner,b⟩ time p ∧ (0 < lim.secureHold → now < time + lim.secureHold)) :
    Spec.HeldShort watch now b r stamp := by
  obtain ⟨p,kept,near,shown,_,⟨before,press,rest,seen,made,rfl,first,⟨t,mem,own,eq⟩,_,all⟩,soon⟩ := h
  exact ⟨p,kept,near,shown,before,press,rest,seen,made,soon,first,⟨t,mem,own,by rw [eq]; rfl,by rw [eq]; rfl⟩,all⟩

private theorem unpainted {σ μ : Type} {lim : Limits} {s post : Runtime.State σ μ lim} {root : LaidOut μ lim} {b d}
    (installed : post.host.route.root = some root) (carries : Runtime.Carries root d) (front : post.front = some b)
    (surface : b.surface = Presentation.fresh s.cfg.target d) (watched : Runtime.Watched true false s post) :
    Spec.Unpainted s.cfg post := by
  obtain ⟨v,has,bare⟩ := carries
  have free (id : NodeId) (over : SecureAction.Uncovered root id) : v.Bare d id :=
    bare id (by simpa only [SecureAction.Pictured,has,Option.all_some] using over.2)
  refine ⟨root,v,b,d,installed,has,front,surface,free,fun k p held kept secure => ?_⟩
  obtain ⟨_,again,same,_,hold⟩ := watched
  cases Option.some.inj (installed.symm.trans same)
  rcases hold with none | ⟨eq,stands⟩
  · rw [none] at held; cases held
  · have token := congrArg (·.1.1) eq
    have press := congrArg (·.1.2) eq
    exact free _ (stands k (token.symm.trans held) secure p (press.symm.trans kept)).1

/-- By `Composition.shows_bare` and `Runtime.guardPaint_bare`, for the trees that the publishers install, and by
`State.compose_moving`. -/
theorem secure_unpainted : Spec.secure_unpainted := by
  refine ⟨?_,?_,fun s src time viewport v ok id new => ?_⟩
  rotate_left 2
  · have moves := Transitions.State.compose_moving ok new
    exact ⟨moves,fun _ bare => nomatch moves.symm.trans bare.1⟩
  · intro σ μ ε ρ lim mode p incoming w done
    obtain ⟨_,_,a,_,_,_,_,root,_,_,_,_,b,front,_,surface,_⟩ := Runtime.publish_snapshot mode p incoming w done
    have watched := Runtime.publish_watch mode p incoming w
    dsimp only at watched
    rw [done] at watched
    exact unpainted root (a.frame_carries w.state) front surface watched
  · intro μ lim mode s w subs done
    obtain ⟨f⟩ := Runtime.publishWindow_frame mode s w subs done
    obtain ⟨b,front,surface,_⟩ := f.front
    have watched := Runtime.publishWindow_watch mode s w subs
    dsimp only at watched
    rw [done] at watched
    exact unpainted f.installed f.carries front surface watched

/-- `Run.entryOf` finds the entry of the release, and `Watch.Holds.released` what the notices say there. -/
theorem secure_hold_reachable : Spec.secure_hold_reachable := by
  intro σ μ ε ρ lim profile p cfg mode serialize m entries run o all trace left d right b q tap cut up owner
    secure
  obtain ⟨pre,e,post,watch,t,i,w,split,watched,part,source,turn,known,mem⟩ :=
    run.entryOf trace cut (by rw [up]; nofun)
  obtain ⟨release,rfl,action,clamped,short⟩ := known.released mem up secure
  exact ⟨pre,e,post,watch,t,release,w,split,part,source,turn,action,clamped,watched,held_short short⟩

/-- The same for the runtime of one window. -/
theorem secure_hold_reachable_single : Spec.secure_hold_reachable_single := by
  intro σ μ ε ρ lim p cfg mode model initial s out entries run all trace left d right b q tap cut up owner
    secure
  obtain ⟨pre,e,post,watch,split,watched,known,part,mem⟩ := run.entryOf trace cut (by rw [up]; nofun)
  obtain ⟨release,input,action,clamped,short⟩ := known.released mem up secure
  exact ⟨pre,e,post,watch,release,split,part,input,action,clamped,watched,held_short short⟩

private theorem press_kept {μ : Type} {lim : Limits} {host : Host.Config μ lim} {a : Watch μ lim}
    {r : Route.State μ lim SecureAction.State} (h : a.Guards host r) (none_ : a.marked = false) : Spec.PressKept host r := by
  intro g held
  obtain ⟨free,guarded⟩ := h ⟨g.recipient.owner,g.button⟩ (by rw [held]; rfl)
  simp only [Route.State.pressed,held,Option.bind_some] at free guarded
  dsimp only
  cases secure : g.recipient.owner.id.secureDefault || host.routing.secure g.recipient.owner.id with
  | false => exact ⟨by rw [(free secure).2]; rfl,fun _ => (free secure).1,fun _ has => by rw [(free secure).2] at has; cases has⟩
  | true =>
    obtain ⟨_,_,p,kept,_,_,_,_,_,_,_,_,_,marks,_⟩ := guarded secure
    exact ⟨by rw [kept]; rfl,fun no => (nomatch no),fun q has => by
      cases kept.symm.trans has; exact Bool.eq_false_iff.mpr fun yes => absurd (marks yes) (by rw [none_]; decide)⟩

/-- By `Run.window_watched`. -/
theorem secure_press_kept : Spec.secure_press_kept := by
  intro σ μ ε ρ lim profile p cfg mode serialize m entries run o w here
  obtain ⟨_,seen,holds⟩ := run.window_watched here
  exact press_kept holds.2.2.2.2 (Watch.replay_marked seen)

/-- By `Route.native_press`, whose gate is the replay. -/
theorem secure_press_exact : Spec.secure_press_exact := by
  intro σ μ ε ρ lim p host s watch holds routing q place b r free still down up clamped hit secure outer
  obtain ⟨screen,known,clock,rfl,_⟩ := holds
  have arm : watch.screen.Holds s.dispatchHost.route := screen.keep (Route.State.arm_shows _ _).1
  obtain ⟨view,look,_⟩ := arm.fresh routing place.position hit
  refine ⟨view,look,?_⟩
  have shown : s.dispatchHost.route.root = some view.root := by rw [arm.1,look]; rfl
  have lifetimes : s.dispatchHost.route.session = view.session := by rw [arm.2,look]; rfl
  have now : (s.dispatchHost.route.activation.tick lim s.host.clock.now).now = s.host.clock.now :=
    tick_now _ _ clock
  have gate : s.dispatchHost.route.gate = SecureAction.replay watch.seen := congrArg Prod.fst known
  have press := Route.native_press routing s.dispatchHost.route s.host.clock.now view.root q place b r
    shown free still down up clamped
    (by simpa only [freshHit,Route.context,shown,Option.map_some,Option.bind_some] using hit)
  have none : (r.target.ancestors.any fun a => routing.secure a.id) = false :=
    List.any_eq_false.mpr fun a mem => by simp [outer a mem]
  simp only [Route.allowed,none,secure,Bool.not_false,Bool.not_true,Bool.true_and,Bool.false_or,
    now,gate,lifetimes] at press
  intro ctx after
  have same : after = SecureAction.observe (SecureAction.replay watch.seen) ctx s.host.clock.now
      (some place.position) := by
    simp [after,SecureAction.replay,SecureAction.Observation.next]
  rw [same]
  change Grab.token (Route.native routing s.dispatchHost.route s.host.clock.now
    (.pointer q)).state.grab = _ ↔ _
  rw [press]
  change (if SecureAction.permit _ _ _ _ _ = true then _ else _) = _ ↔ _
  constructor
  · intro h
    split at h
    · assumption
    · contradiction
  · intro h
    exact ite_eq_left h

section Scoped
open Windows.Restricted

/-- By `stageMachine_keeps`. -/
theorem scoped_input_routes : Spec.scoped_input_routes :=
  fun profile p mode m o => (Scoped.stageMachine_keeps profile p m mode).routes o

/-- What the history of a scoped application says about one stored window. -/
private theorem scoped_window {σ μ ε ρ : Type} {lim : Limits} {profile : Profile}
    {config : Scoped.Config μ} {p : Program σ μ ε ρ} {cfg : Runtime.Config μ lim}
    {mode : Runtime.Mode μ} {m : Windows.Machine σ μ ε ρ lim}
    {entries : List (Windows.History.Entry σ μ ε ρ lim)}
    (run : Scoped.Trail profile p cfg config mode m entries) {o : WindowRoster.Owner}
    {w : Windows.WindowState μ lim} (stored : m.state.windows[o]? = some w) :
    ∃ watch all, Scoped.Trail.Watched profile mode p cfg o entries watch ∧
      Scoped.Trail.Trace profile mode p cfg o entries all ∧ watch.Holds cfg.host w ∧ Holding all w := by
  obtain ⟨watch,all,watched,trace,holds,held⟩ := run.seen o
  have holds := holds.2
  unfold Windows.History.Handled at held
  rw [stored] at holds held
  exact ⟨watch,all,watched,trace,holds,held⟩

/-- `hit_geometry` and `hit_topmost` on the replayed tree. -/
theorem scoped_last_publication : Spec.scoped_last_publication := by
  intro σ μ ε ρ lim profile config p cfg mode m entries run o w stored
  obtain ⟨watch,_,watched,_,holds,_⟩ := scoped_window run stored
  exact ⟨watch.screen,watched.last.1,holds.1,fresh_hit (holds.1.keep (Route.State.arm_shows _ _).1)⟩

/-- The replay keeps the place of its last view. -/
theorem scoped_publication_witness : Spec.scoped_publication_witness := by
  intro σ μ ε ρ lim profile p cfg mode o entries screen last
  refine ⟨fun _ other => other.unique last,?_⟩
  intro v shown
  obtain ⟨pre,e,post,before,rfl,prior,did,session,later⟩ := last.last shown
  unfold Scoped.Trail.Did at did
  generalize offer : (e.source? p cfg true).bind _ = machine at did
  cases did with
  | turned did =>
    obtain ⟨x,slot,_,made⟩ := did.picture
    exact ⟨pre,e,post,before,_,rfl,prior,session,later,offer,x,slot,made,made.scale,made.constraints⟩

/-- By `Trail.seen`, and `replay_run` for the form without resets. -/
theorem scoped_gate_from_presentations : Spec.scoped_gate_from_presentations := by
  intro σ μ ε ρ lim profile config p cfg mode m entries run o w stored
  obtain ⟨watch,_,replay,_,holds,_⟩ := scoped_window run stored
  have gate : w.host.route.gate = _ := congrArg Prod.fst holds.2.1
  exact ⟨watch,replay,fun _ other => other.unique replay,gate,gate.trans (SecureAction.replay_run _),
    congrArg Prod.snd holds.2.1,replay.last⟩

/-- The budget routes the press in a runtime that the expected samples describe. -/
theorem scoped_secure_press_reachable : Spec.scoped_secure_press_reachable := by
  intro σ μ ε ρ lim profile config p cfg mode m entries run t source o w v q b token turn down free
    after began secure
  obtain ⟨watch,_,replay,_,monitored,_⟩ := run.seen o
  have monitored : Windows.History.Monitored cfg.host t o watch := by
    rcases source with rfl | ⟨i,errors,ok⟩
    · exact monitored
    · exact Windows.History.accept_monitored ok monitored
  have stored : t.state.windows[o]? = some w := by
    obtain ⟨⟨_,_⟩,_,eq⟩ := Option.bind_eq_some_iff.mp turn
    obtain ⟨_,stored,eq⟩ := Option.map_eq_some_iff.mp eq
    cases eq
    exact stored
  have holds := monitored.2
  rw [stored] at holds
  obtain ⟨τ,p',s',route,grab,clock,keep⟩ := Scoped.stageMachine_pointer profile p t mode turn after
  rw [route] at began
  obtain ⟨place,clamped,rest⟩ := rested p' (keep _ _ holds) down (grab.trans free) began secure
  rw [clock] at rest
  exact ⟨watch,place,replay,clamped,rest,replay.last.2⟩

/-- `Grab.Paired.pressed` finds the press in the trace, `Trail.press` its entry, and `rested_down` reads
the rest from the expected samples before that entry. -/
theorem scoped_secure_release_reachable : Spec.scoped_secure_release_reachable := by
  intro σ μ ε ρ lim profile config p cfg mode m entries run o all trace left d right b cut last owner
    secure
  obtain ⟨_,all',_,trace',_,holds⟩ := run.seen o
  cases trace'.unique trace
  obtain ⟨c,paired⟩ : ∃ c, Grab.Paired none all c := by
    unfold Windows.History.Handled at holds
    split at holds
    · exact ⟨_,holds.2⟩
    · exact ⟨_,holds⟩
  rw [cut] at paired
  obtain ⟨before,r,place,mid,rfl,own,_,only⟩ := paired.pressed last
  refine ⟨before,r,place,mid,rfl,own,only,?_⟩
  obtain ⟨pre,e,post,watch,t,i,w,split,watched,part,source,turn,known,mem⟩ :=
    run.press trace (d := ⟨r,.down b place⟩) (left := before) (right := mid ++ d :: right)
      (by rw [cut]; simp) rfl
  obtain ⟨press,rfl,down,clamped,rest⟩ := rested_down known mem (own ▸ secure)
  rw [own] at rest
  exact ⟨pre,e,post,watch,t,press,w,split,part,source,turn,down,clamped,watched,rest,
    watched.last.2⟩

/-- As `secure_hold_reachable`, with `Trail.entryOf`. -/
theorem scoped_secure_hold_reachable : Spec.scoped_secure_hold_reachable := by
  intro σ μ ε ρ lim profile config p cfg mode m entries run o all trace left d right b q tap cut up owner
    secure
  obtain ⟨pre,e,post,watch,t,i,w,split,watched,part,source,turn,known,mem⟩ :=
    run.entryOf trace cut (by rw [up]; nofun)
  obtain ⟨release,rfl,action,clamped,short⟩ := known.released mem up secure
  exact ⟨pre,e,post,watch,t,release,w,split,part,source,turn,action,clamped,watched,held_short short⟩

/-- By `Trail.seen`. -/
theorem scoped_secure_press_kept : Spec.scoped_secure_press_kept := by
  intro σ μ ε ρ lim profile config p cfg mode m entries run o w here
  obtain ⟨_,_,seen,_,watched,_⟩ := run.seen o
  have holds := watched.2
  rw [here] at holds
  exact press_kept holds.2.2.2.2 (Watch.replay_marked seen)

/-- `ScopedTrail.turns` and `ScopedTrail.before` carry the history through the connection. -/
theorem scoped_presented_x11 : Spec.scoped_presented_x11 := by
  intro σ μ ε ρ lim k cfg name data now first out shared paced latched reports s ok run known
  have told {m : Windows.Machine σ μ ε ρ lim} {t : X11.Multi.State σ μ ε ρ lim} {entries events}
      (kept : X11.Multi.ScopedTrail.Kept k t entries)
      (reported : Scoped.budgetEvents entries = events) (runtime : t.runtime = some m)
      (hosted : X11.Multi.Hosted cfg.host t) :
      known m events := by
    obtain ⟨settings,trail,_⟩ := kept.ran m runtime
    refine ⟨settings,entries,(settings_never_change.1 _ _ _ _ _ _ _ _ _ _ (.inr ⟨_,_,trail⟩)).1.symm.trans (hosted m runtime).1,trail,reported,fun o w stored => ?_⟩
    obtain ⟨watch,all,watched,trace,holds,held⟩ := scoped_window trail stored
    exact ⟨watch,all,watched,holds,watched.last.1,trace,held⟩
  constructor
  · intro m runtime
    obtain ⟨start,_,_,_,empty⟩ := X11.Multi.ScopedSlot.started ok shared paced latched
    obtain ⟨entries,kept,events⟩ := X11.Multi.ScopedTrail.turns start (entries := [])
      (.fresh start.bindings empty (X11.Multi.ScopedSlot.started_deaf ok shared paced latched)) run
    exact told kept events.symm runtime (X11.Multi.Hosted.restricted ok run).1
  · intro i b at_ m runtime
    obtain ⟨_,entries,kept,events⟩ := X11.Multi.ScopedTrail.reached ok run at_
    exact told kept events runtime ((X11.Multi.Hosted.restricted ok run).2 i b at_)

end Scoped

/-! ### A press that waited -/

section Waited
open SecureAction Windows.History

/-- The gate of the entry has the start of the rest, so `Punctual.made` speaks about this very rest. -/
private theorem made_down {σ μ ε ρ : Type} {lim : Limits} {p : Program σ μ ε ρ} {cfg : Runtime.Config μ lim}
    {serialize : Bool} {pre post : List (Windows.History.Entry σ μ ε ρ lim)}
    {e : Windows.History.Entry σ μ ε ρ lim} {watch : Watch μ lim} {t : Windows.Machine σ μ ε ρ lim}
    {i : HostInput μ ρ} {w : Windows.WindowState μ lim} {o : WindowRoster.Owner} {r : Grab.Recipient μ lim}
    {b : UInt8} {place : PointerEvent} (positive : 0 < lim.secureDelay)
    (direct : Direct (pre ++ e :: post)) (punctual : Punctual lim (arrivals (pre ++ e :: post)))
    (source : e.source? p cfg serialize = some t) (turn : t.turn? = some (o,i,w))
    (holds : watch.Holds cfg.host (t.single w))
    (mem : (⟨r,.down b place⟩ : Grab.Delivery μ lim) ∈ Runtime.inputSent (t.single w) i)
    (secure : (r.owner.id.secureDefault || cfg.host.routing.secure r.owner.id) = true) :
    ∃ press, i = .native (.pointer press) ∧ press.action = .down b ∧
      RawEvent.clamp lim (.pointer press) = .pointer place ∧
      Spec.RestedThrough cfg.host.routing.accept watch w.host.clock.now place.position r.owner
        (heard (arrivals pre)) press.gestureTimeMs := by
  cases i with
  | native raw =>
    obtain ⟨root,press,rfl,down,shown,clamped,hit,ok⟩ := Route.native_down _ _ _ _ _ _ _ mem rfl
    obtain ⟨view,look,before,first,rest,split,delay,all,start⟩ := rested_start holds shown secure hit ok
    refine ⟨press,rfl,down,clamped,view,look,before,first,rest,split,delay,all,fun stamp has => ?_⟩
    obtain ⟨n,out,prior,stage,stored⟩ := direct.native (by simp) source turn
    have here : e.arrived = some ⟨w.host.route.gate,w.host.clock.now,[.pointer press]⟩ := by
      simp [Entry.arrived,prior,stage,Windows.Machine.arrived,stored]
    have cut : arrivals (pre ++ e :: post) =
        arrivals pre ++ ⟨w.host.route.gate,w.host.clock.now,[] ++ .pointer press :: []⟩ :: arrivals post := by
      rw [arrivals_append]
      simp [arrivals,here]
    rw [cut] at punctual
    have made := punctual.made (r := ⟨w.host.clock.now,stamp⟩) (by simp [isPress,down])
      (by simp [reading,has]) (start positive) delay
    rwa [readings,List.filterMap_nil,List.append_nil] at made
  | clock t => obtain ⟨_,_,eq⟩ := Route.clockSent_cancel _ _ _ _ mem; cases eq
  | _ => cases mem

/-- By `Run.press`, `Run.calm` and `Punctual.made`. -/
theorem press_made : Spec.press_made := by
  intro σ μ ε ρ lim profile p cfg mode serialize m entries positive run punctual o all trace left r b place right
    cut secure
  obtain ⟨pre,e,post,watch,t,i,w,rfl,watched,part,source,turn,known,mem⟩ := run.press trace cut rfl
  obtain ⟨press,rfl,down,clamped,rest⟩ :=
    made_down positive run.calm.2 punctual source turn known mem secure
  exact ⟨pre,e,post,watch,t,press,w,rfl,part,source,turn,down,clamped,watched,rest⟩

/-- By `Path.attended` and `Kept.attended`. -/
theorem press_made_reachable : Spec.press_made_reachable := by
  constructor
  · intro σ μ ε ρ lim p mode cfg name data now profile ime first out requested available paced latched reports s
      opened run known
    have start := opened.host requested available paced latched
    obtain ⟨xs,after,entries,path⟩ := X11.Multi.Iteration.multi_run_history start run
    have hosted := X11.Multi.Hosted.ordinary start run
    constructor
    · intro m runtime
      have recorded := path.history
      rw [runtime] at recorded
      cases recorded with
      | running ran => exact ⟨_,_,xs,(settings_never_change.1 _ _ _ _ _ _ _ _ _ _ (.inl ⟨_,_,ran⟩)).1.symm.trans (hosted.1 m runtime).1,
        ran,path.aligned,(path.attended start.deaf).punctual⟩
    · intro i b at_ m runtime
      obtain ⟨settings,all,ys,recorded,attended,aligned⟩ := path.attended_before start.deaf at_
      rw [runtime] at recorded
      cases recorded with
      | running ran => exact ⟨_,_,ys,(settings_never_change.1 _ _ _ _ _ _ _ _ _ _ (.inl ⟨_,_,ran⟩)).1.symm.trans
        (hosted.2 i b at_ m runtime).1,ran,aligned,attended.punctual⟩
  · intro σ μ ε ρ lim k cfg name data now first out shared paced latched reports s positive ok run known
    have told {m : Windows.Machine σ μ ε ρ lim} {t : X11.Multi.State σ μ ε ρ lim} {entries events}
        (kept : X11.Multi.ScopedTrail.Kept k t entries)
        (reported : Windows.Restricted.Scoped.budgetEvents entries = events) (runtime : t.runtime = some m)
        (hosted : X11.Multi.Hosted cfg.host t) :
        known m events := by
      obtain ⟨settings,trail,_,direct⟩ := kept.ran m runtime
      have punctual := kept.attended.punctual
      refine ⟨settings,entries,(settings_never_change.1 _ _ _ _ _ _ _ _ _ _ (.inr ⟨_,_,trail⟩)).1.symm.trans (hosted m runtime).1,trail,reported,punctual,fun o all trace left r b place right cut secure => ?_⟩
      obtain ⟨pre,e,post,watch,t,i,w,rfl,watched,part,source,turn,holds,mem⟩ := trail.press trace cut rfl
      obtain ⟨press,rfl,down,clamped,rest⟩ :=
        made_down positive direct punctual source turn holds mem secure
      exact ⟨pre,e,post,watch,t,press,w,rfl,part,source,turn,down,clamped,watched,rest⟩
    constructor
    · intro m runtime
      obtain ⟨start,_,_,_,empty⟩ := X11.Multi.ScopedSlot.started ok shared paced latched
      obtain ⟨entries,kept,events⟩ := X11.Multi.ScopedTrail.turns start (entries := [])
        (.fresh start.bindings empty (X11.Multi.ScopedSlot.started_deaf ok shared paced latched)) run
      exact told kept events.symm runtime (X11.Multi.Hosted.restricted ok run).1
    · intro i b at_ m runtime
      obtain ⟨_,entries,kept,events⟩ := X11.Multi.ScopedTrail.reached ok run at_
      exact told kept events runtime ((X11.Multi.Hosted.restricted ok run).2 i b at_)

/-- By `Arrival.prompt`. -/
theorem press_prompt : Spec.press_prompt := by
  intro lim gate now q seen past early
  constructor
  · intro none_
    simp [early,anyLate,reading,none_]
  intro whole t has cases_
  have quiet {a : Arrival} (quick : a.lag ⟨now,t⟩ = 0) : a.late lim gate ⟨now,t⟩ = false := by
    cases rest : gate.dwell with
    | none => simp [Arrival.late,rest]
    | some x =>
      obtain ⟨o,start⟩ := x
      by_cases long : start + lim.secureDelay ≤ now
      · refine Arrival.prompt quick fun o' start' eq => ?_
        have := whole o' start' eq
        rw [rest] at eq
        cases eq
        have := this long
        simp only [Reading.ms]
        omega
      · simp [Arrival.late,rest,long]
  have one (quick : (Arrival.hear lim ⟨now,t⟩ past).lag ⟨now,t⟩ = 0) : early = false := by
    simp [early,anyLate,reading,has,quiet quick]
  apply one
  rcases cases_ with rfl | ⟨a,some_,same,long⟩ | ⟨xs,made,rfl,fits,quick⟩
  · exact Arrival.lag_first _
  · rw [some_]; exact Arrival.lag_frozen same long
  · have ran : Arrival.replay lim ((xs ++ [((⟨now,t⟩ : Reading),made)]).map Prod.fst) =
        some (Arrival.hear lim ⟨now,t⟩ past) := by
      rw [List.map_append,Arrival.replay_append]
      rfl
    exact Arrival.lag_quick (n := (⟨now,t⟩,made)) fits ran quick

end Waited

end LeanGtk.Proofs
