import LeanGtk.Spec.Stability.AppKeptBounds

/-! # Proofs of what the application layer keeps (Plan.md §4.1 S-7, review/PLAN.md §7b) -/

namespace LeanGtk.Proofs

private theorem kept {σ μ ε ρ : Type} {lim : Limits} {m : Windows.Machine σ μ ε ρ lim}
    (h : Spec.KeptWindows m) : m.Tidy := by
  cases h with
  | run run => exact run.tidy
  | x11 opened turns window => exact X11.Multi.Neat.run_whole opened turns m window

/-- Each call continues the history of the last one. -/
theorem headless_windows_kept : Spec.headless_windows_kept := by
  intro σ μ ε ρ lim p cfg mode r rounds
  suffices ∃ entries, Windows.History.Run none p cfg mode false r.machine entries ∧ r.machine.busy = false from
    .run this.choose_spec.1
  induction rounds with
  | start ok =>
    obtain ⟨_,run,idle,_⟩ := Headless.Multi.headless_history ok
    exact ⟨_,run,idle⟩
  | replay ok =>
    obtain ⟨_,run,idle,_⟩ := Headless.Multi.replay_history ok
    exact ⟨_,run,idle⟩
  | send _ ok ih =>
    obtain ⟨_,prior,_⟩ := ih
    obtain ⟨_,run,idle,_⟩ := Headless.Multi.send_history prior ok
    exact ⟨_,run,idle⟩
  | answer _ ok ih =>
    obtain ⟨_,prior,before⟩ := ih
    obtain ⟨_,run,idle,_⟩ := Headless.Multi.answer_history prior before ok
    exact ⟨_,run,idle⟩
  | fullScreen _ ok ih =>
    obtain ⟨_,prior,before⟩ := ih
    obtain ⟨_,_,_,_,_,run,idle,_⟩ := Headless.Multi.fullScreen_history prior before ok
    exact ⟨_,run,idle⟩

/-- Each step of each host keeps `Windows.Machine.Tidy`. -/
theorem windows_kept_bounded : Spec.windows_kept_bounded := by
  intro σ μ ε ρ lim m h
  have tidy := kept h
  exact ⟨Nat.le_trans (List.length_filterMap_le _ _) tidy.listed.roster,tidy.listed.windows,tidy.stored,tidy.slot,
    tidy.room.1,tidy.pastes,tidy.present⟩

/-- A loop with a backend has a session with it. -/
theorem win_session {σ μ ε ρ τ : Type} {lim : Limits} {s : Win.Loop.State σ μ ε ρ τ lim}
    {b : Win.Backend.State σ μ ε ρ lim} (h : s.backend? = some b) : ∃ out, s.session? = some (b,out) := by
  unfold Win.Loop.State.backend? at h
  unfold Win.Loop.State.session?
  split at h <;> cases h
  rename_i eq
  exact ⟨_,by rw [eq]⟩

/-- A loop with a program has a session with it. -/
theorem mac_session {σ μ ε ρ τ : Type} {lim : Limits} {s : Mac.Loop.State σ μ ε ρ τ lim}
    {b : Mac.Backend.State σ μ ε ρ lim} (h : s.program = some b) : ∃ out, s.session? = some (b,out) := by
  unfold Mac.Loop.State.program at h
  unfold Mac.Loop.State.session?
  split at h <;> cases h
  rename_i eq
  exact ⟨_,by rw [eq]⟩

/-- Each of the loops records a run of `Runtime.Native`. -/
theorem native_window_kept_bounded : Spec.native_window_kept_bounded := by
  intro σ μ ε ρ lim p running rt waiting left h
  cases h with
  | wayland run started =>
    obtain ⟨_,_,_,_,_,_,_,_,native⟩ := run.native started
    exact native.stored
  | win run opened =>
    obtain ⟨_,active⟩ := win_session opened
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,native⟩ := run.native active
    exact native.stored
  | mac run opened =>
    obtain ⟨_,active⟩ := mac_session opened
    obtain ⟨_,_,_,_,_,_,_,_,native⟩ := run.native active
    exact native.stored

/-- The monitor of protected actions already needs this. -/
theorem settings_never_change : Spec.settings_never_change := by
  refine ⟨?_,?_,?_⟩
  · intro σ μ ε ρ lim p cfg mode m entries run
    have all (o : WindowRoster.Owner) : ∃ a, Windows.History.Monitored cfg.host m o a := by
      rcases run with ⟨_,_,run⟩ | ⟨_,_,run⟩
      · obtain ⟨a,_,h⟩ := run.monitored o
        exact ⟨a,h⟩
      · obtain ⟨a,_,_,_,h,_⟩ := run.seen o
        exact ⟨a,h⟩
    refine ⟨(all ⟨.main,0⟩).choose_spec.1,fun o w stored => ?_⟩
    obtain ⟨_,_,h⟩ := all o
    rw [stored] at h
    exact h.2.2.2.1
  · intro σ μ ε ρ lim p cfg mode s reports rt calls stored
    rcases X11.Backend.single_x11_history calls with ⟨none,_⟩ | ⟨_,_,_,_,given,same,run,_⟩
    · rw [stored] at none
      contradiction
    · cases Option.some.inj (stored.symm.trans same)
      obtain ⟨_,_,holds⟩ := run.watched
      exact holds.2.2.2.1.trans given
  · intro σ μ ε ρ lim cfg name data now out first s shared paced latched reports opened run given
    rcases opened with ⟨p,mode,profile,ime,opened,alone⟩ | ⟨k,ok⟩
    · have start := opened.host shared true paced latched
      have same : (if profile.isSome then false else shared && true) = shared := by
        cases profile <;> simp_all
      rw [same] at start
      exact X11.Multi.Hosted.ordinary start run
    · exact X11.Multi.Hosted.restricted ok run

/-- By `ScrollMotion.State.update_whole`. -/
theorem scroll_tracks_kept : Spec.scroll_tracks_kept := by
  intro μ α lim s before after fits apart
  exact ⟨fun events commands now reduce => s.update_whole apart before after events commands now reduce fits,
    fun now reduce => ScrollMotion.State.repair_distinct apart after now reduce fits⟩

end LeanGtk.Proofs
