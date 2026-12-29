import LeanGtk.App.Publication

/-! # What windows store between frames (Plan.md §4.1 S-4, S-6, review/PLAN.md §7c)

`Runtime.State.Stored` says that the retained tree, the drawing on the screen, the paint kept for departures, the
drawings of departed views and the records of the animations are within the limits. Here it is shown for every
initialized run, so that a walk over any of them between two frames has a bounded depth. -/

namespace LeanGtk

namespace Runtime.History
variable {σ μ ε ρ : Type} {lim : Limits} {mode : Mode μ} {p : Program σ μ ε ρ} {cfg : Config μ lim}
  {model : σ} {initial : List (Cmd μ ε)} {s : State σ μ lim} {out : HostOutput μ ε}
  {entries : List (Entry σ μ ε ρ lim)}

/-- Every reachable state of one window. -/
theorem Run.stored (run : Run p cfg mode model initial s out entries) : s.Stored := by
  induction run with
  | start ok =>
    have h := stepWith_stored (ρ := ρ) mode p (seed cfg model) .pump initial (.blank rfl rfl rfl (.empty lim) rfl)
    rw [show stepWith mode p (seed cfg model) .pump initial = _ from ok] at h
    exact h
  | @step before last _ i _ _ _ _ ok ih =>
    have h := stepWith_stored mode p before i last.retryCommands ih
    rw [ok] at h
    exact h

end Runtime.History

namespace Windows.History
variable {σ μ ε ρ : Type} {lim : Limits} {profile : Option Restricted.Profile} {mode : Runtime.Mode μ}
  {p : Program σ μ ε ρ} {cfg : Runtime.Config μ lim} {serialize : Bool} {m : Machine σ μ ε ρ lim}
  {entries : List (Entry σ μ ε ρ lim)}

/-- One budget of a set of windows. -/
theorem proceed_stored (profile : Option Restricted.Profile) (mode : Runtime.Mode μ) (p : Program σ μ ε ρ)
    (m : Machine σ μ ε ρ lim) (h : m.state.Stored) : (proceed profile p m mode).1.state.Stored := by
  have state := (proceed_state profile p m mode).state
  have input : (staged profile mode p m).1.state.Stored := by
    cases profile with
    | none => exact (stage_stored mode p m h).1
    | some cfg => exact (stage_stored mode p m h).2 cfg
  change (proceed profile p m mode).1.state = (beforeOutput profile mode p (staged profile mode p m)).1.state at state
  rw [state]
  unfold beforeOutput
  split
  · exact input
  · exact publication_stored _ _ _ _ _ (flush_stored _ _ _ input)

/-- What a host changes between two budgets. -/
theorem Between.stored {m n : Machine σ μ ε ρ lim} {change : Change μ lim} (step : Between m change n)
    (h : m.state.Stored) : n.state.Stored := by
  have unchanged (eq : n.state = m.state) : n.state.Stored := eq ▸ h
  cases step with
  | clipboard ok => exact unchanged (completeClipboard_ok ok).2.1
  | paste ok => exact unchanged (completePaste_ok ok).2.1
  | drop ok => exact unchanged (Machine.fileDrop_queued _ _ _ _ ok).1
  | drive | discard => exact unchanged rfl
  | interrupt q =>
    intro o w stored
    dsimp only at stored
    rw [Std.HashMap.getElem?_modify] at stored
    split at stored
    · obtain ⟨v,found,rfl⟩ := Option.map_eq_some_iff.mp stored
      have own := h _ v found
      exact ⟨own.tree,own.front,own.capture,own.transitions,own.animation,own.corrections,own.layers⟩
    · exact h o w stored

/-- Every window of every reachable set of windows. -/
theorem Run.stored (run : Run profile p cfg mode serialize m entries) : m.state.Stored := by
  induction run with
  | @start n out ok =>
    rw [launch_seed] at ok
    cases found : seed p cfg serialize with
    | error err => rw [found] at ok; contradiction
    | ok first =>
      rw [found] at ok
      have turn : proceed profile p first mode = (n,out) := Except.ok.inj ok
      have h := proceed_stored profile mode p first (seed_stored found)
      rwa [turn] at h
  | step _ ok ih =>
    obtain ⟨_,t,_,_,accepted,turn,_⟩ := advance_accepted ok
    have h := proceed_stored profile mode p t (accept_stored accepted ih)
    rwa [turn] at h
  | @resume before _ _ _ _ ok ih =>
    have h := proceed_stored profile mode p before ih
    rwa [ok] at h
  | host _ between ih => exact between.stored ih
  | rejected _ _ ih => exact ih

end Windows.History
end LeanGtk
