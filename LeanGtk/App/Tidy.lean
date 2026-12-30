import LeanGtk.App.Arrivals
import LeanGtk.App.Stored
import LeanGtk.App.ScopedHistory

/-! # What a host keeps for its windows, in every run (Plan.md §4.1 S-7, review/PLAN.md §7b)

`Windows.Machine.Tidy` has every bound that a set of windows keeps from one turn to the next. Here it holds for the
launch, for each input, for each budget and for each change that a host makes between two budgets. The three
functions of an application without grants for its reads are here, and those of a scoped one are beside their
code. So a backend that uses either needs one proof. -/

namespace LeanGtk.Windows
open WindowRoster SecureAction
variable {σ μ ε ρ : Type} {lim : Limits} {m t : Machine σ μ ε ρ lim}

namespace Machine.Tidy

/-- Another source of frames. -/
theorem driven (h : m.Tidy) (drive : Scheduler.Drive) : ({m with drive} : Machine σ μ ε ρ lim).Tidy :=
  h.other h.stored ⟨h.listed.declared,h.listed.roster,h.listed.windows,h.listed.todo,h.listed.added,
    h.listed.reopen,h.listed.pointed⟩ (.inl rfl) rfl rfl rfl

/-- A window whose monitor of protected actions starts again. -/
theorem interrupted (h : m.Tidy) (o : Owner) :
    ({m with state.windows := m.state.windows.modify o Runtime.Latency.interrupt} : Machine σ μ ε ρ lim).Tidy := by
  refine h.other (History.Between.stored (.interrupt o) h.stored) ⟨h.listed.declared,h.listed.roster,
    (by simpa using h.listed.windows),h.listed.todo,h.listed.added,h.listed.reopen,h.listed.pointed⟩ (.inl rfl) rfl rfl
    rfl

/-- A window that gets a press which was made for an older frame. -/
theorem restrained (h : m.Tidy) (a : Option Arrival) (i : Input μ ρ) : (m.restrain a i).Tidy := by
  unfold Machine.restrain
  split
  · exact h.interrupted _
  · exact h

/-- Dropped files. -/
theorem dropped (h : m.Tidy) {o : Owner} {d : FileDrop.Drop lim} (ok : m.fileDrop o d = some t) : t.Tidy := by
  simp only [Machine.fileDrop,bind,Option.bind_eq_some_iff,pure] at ok
  obtain ⟨_,_,_,_,eq⟩ := ok
  cases eq
  exact h.queued _ (fun _ no => nomatch no)

end Machine.Tidy

namespace History
variable {profile : Option Restricted.Profile} {p : Program σ μ ε ρ} {cfg : Runtime.Config μ lim}
  {mode : Runtime.Mode μ} {serialize : Bool} {entries : List (Entry σ μ ε ρ lim)} {out : Output μ ε}

/-- One budget. -/
theorem proceed_tidy (profile : Option Restricted.Profile) (p : Program σ μ ε ρ) (mode : Runtime.Mode μ)
    (h : m.Tidy) : (proceed profile p m mode).1.Tidy := by
  rw [proceed_eq]
  cases profile <;> exact budget_tidy _ mode p m h

/-- The launch with its first budget. -/
theorem launch_tidy (ok : launch profile p cfg mode serialize = .ok (m,out)) : m.Tidy := by
  rw [launch_seed] at ok
  cases first : seed p cfg serialize with
  | error => rw [first] at ok; contradiction
  | ok u =>
    rw [first] at ok
    have h := proceed_tidy profile p mode (seed_tidy first)
    have same : proceed profile p u mode = (m,out) := Except.ok.inj ok
    rwa [same] at h

/-- An accepted input. -/
theorem accept_tidy {input : Input μ ρ} {errors : List Error} (ok : accept m input = .ok (t,errors))
    (idle : m.busy = false) (h : m.Tidy) : t.Tidy := by
  have a := accept_admitted ok
  have none_ : m.todo = [] := by simpa [Machine.busy] using idle
  have few := waiting_few h.listed h.pastes (h.present idle)
  exact ⟨accept_stored ok h.stored,accept_listed ok h.listed,a.clipboard ▸ h.slot,a.pastes ▸ h.pastes,
    fun _ => by rw [a.pastes,a.roster]; exact h.present idle,
    accept_calm ok (by intro x mem; rw [none_] at mem; cases mem),by rw [a.pastes]; exact Nat.le_succ_of_le few,
    fun _ => by rw [a.pastes]; exact few⟩

/-- An input with its first budget. -/
theorem advance_tidy {i : Input μ ρ} (ok : advance profile p m i mode = .ok (t,out)) (h : m.Tidy) : t.Tidy := by
  obtain ⟨idle,u,_,_,accepted,done,_⟩ := advance_accepted ok
  have h := proceed_tidy profile p mode (accept_tidy accepted idle h)
  rwa [done] at h

/-- What a host changes between two budgets. -/
theorem Between.tidy {change : Change μ lim} (step : Between m change t) (h : m.Tidy) : t.Tidy := by
  cases step with
  | clipboard ok => exact h.answered ok
  | paste ok => exact h.pasted ok
  | drop ok => exact h.dropped ok
  | drive => exact h.driven _
  | interrupt o => exact h.interrupted o
  | discard => exact h.freed

/-- Every reachable set of windows. -/
theorem Run.tidy (run : Run profile p cfg mode serialize m entries) : m.Tidy := by
  induction run with
  | start ok => exact launch_tidy ok
  | step _ ok ih => exact advance_tidy ok ih
  | resume _ ok ih => have h := proceed_tidy profile p mode ih; rwa [ok] at h
  | host _ between ih => exact between.tidy ih
  | rejected _ _ ih => exact ih

end History

/-- An input of a scoped application, whose reads of the clipboard need a grant each. -/
theorem Restricted.Scoped.stepMachine_tidy {cfg : Restricted.Profile} {p : Program σ μ ε ρ} {input : Input μ ρ}
    {mode : Runtime.Mode μ} {out : Output μ ε} (ok : stepMachine cfg p m input mode = .ok (t,out))
    (h : m.Tidy) : t.Tidy := by
  obtain ⟨idle,u,_,accepted,rfl,_⟩ := stepMachine_budget ok
  exact resumeMachine_tidy cfg p u mode (History.accept_tidy accepted idle h)

end LeanGtk.Windows
