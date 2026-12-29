import LeanGtk.Proofs.Security.HitTesting
import LeanGtk.Proofs.Security.SecureActions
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
    rcases X11.Backend.single_x11_history calls with ⟨none,_⟩ | ⟨cfg,_,_,_,same,run,_⟩
    · rw [stored] at none
      contradiction
    · cases Option.some.inj (stored.symm.trans same)
      exact ⟨cfg,lone run⟩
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
  | ended no _ | kept no _ => exact Bool.noConfusion (published.symm.trans no)
  | drawn _ _ =>
    refine ⟨_,last,holds.1,?_⟩
    intro accept at' n eligible front
    exact (HitTarget.hit_iff _ _ _ _).mpr ⟨eligible,front⟩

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
    rcases X11.Backend.single_x11_history calls with ⟨none,_⟩ | ⟨cfg,_,_,_,same,run,_⟩
    · rw [stored] at none
      contradiction
    · cases Option.some.inj (stored.symm.trans same)
      exact ⟨cfg,lone run⟩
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

end LeanGtk.Proofs
