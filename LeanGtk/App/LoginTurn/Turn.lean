import LeanGtk.App.LoginTurn.Served
import LeanGtk.App.LoginTurn.Accept
import LeanGtk.App.HistoryAdmission

/-! # A whole turn of two related machines (Plan.md §4.9 X-6, §4.11 C-5, review/PLAN.md §4b.turn)

`step` accepts an input and `resume` goes on without one. Both take the oldest input to its window, publish the windows if nothing
waits then, and close the turn. Here these parts are joined: `Login.accept_related`, `Login.staged_related` and
`Login.Related.closing`.

**The publication over all windows is a premise here** (`Login.Publishes`). `Login.publishes` in `App/LoginTurn/Published.lean`
proves it.

No running code uses this module. -/

namespace LeanGtk.Login

open Windows
open WindowRoster (Owner)
open Windows.History

variable {lim : Limits} {account : String} {c d : String → Outcome} {profile : Option Restricted.Profile}
  {cfg : Runtime.Config Msg lim} {serialize : Bool} {m n : Machine lim} {entries entries' : List (Entry Model Msg Empty Unit lim)}

/-- **The premise about the publication**: if nothing waits after the messages, both machines publish their windows, stay related and
report the same. -/
def Publishes (profile : Option Restricted.Profile) (account : String) (c d : String → Outcome) (m n : Machine lim) : Prop :=
  let x := (staged profile .ordinary (program account c) m).1
  let y := (staged profile .ordinary (program account d) n).1
  x.busy = false → Related x y → ∀ a b : Output Msg Empty, a.Alike (Msg.Alike lim) b →
    Related (publication profile .ordinary (program account c) (flushed x) a).1
        (publication profile .ordinary (program account d) (flushed y) b).1 ∧
      (publication profile .ordinary (program account c) (flushed x) a).2.Alike (Msg.Alike lim)
        (publication profile .ordinary (program account d) (flushed y) b).2

/-- What two turns have in common: related machines, alike reports, the same answer of the limits, and nothing that the observer can
tell apart. -/
structure Turned (x y : Machine lim × Output Msg Empty) : Prop where
  machines : Related x.1 y.1
  outputs : x.2.Alike (Msg.Alike lim) y.2
  permit : x.1.permit x.2 = y.1.permit y.2
  look : ∀ call, LoginObserver.look call x.2 x.1 = LoginObserver.look call y.2 y.1

/-- The report of a turn names the messages that the program has taken. -/
theorem proceed_processed (profile : Option Restricted.Profile) (p : Program Model Msg Empty Unit) (m : Machine lim)
    (none_ : (staged profile .ordinary p m).1.waiting = []) :
    (proceed profile p m .ordinary).2.processed = (staged profile .ordinary p m).2.processed := by
  rw [(proceed_state profile p m .ordinary).processed,beforeOutput_whole profile p _ none_]
  split
  · rfl
  · exact (publication_map profile .ordinary p _ _).1.processed

/-- The settings of each window after a turn are those of the launch. -/
theorem Reached.proceed_settings [Unicode.LineEndsAlone] {check : String → Outcome} (quiet : Quiet lim cfg.host) (h : Reached profile account check cfg serialize m) :
    ∀ (o : Owner) w, (proceed profile (program account check) m .ordinary).1.state.windows[o]? = some w → w.cfg.host = cfg.host := by
  have watched : ∀ o, ∃ a, Monitored cfg.host m o a := by
    intro o
    cases h with
    | run run => exact (run.monitored o).elim fun _ h => ⟨_,h.2⟩
    | accepted run _ _ accepted => exact (run.monitored o).elim fun _ h => ⟨_,accept_monitored accepted h.2⟩
  have dated : Dated account m := by
    cases h with
    | run run brings => exact dated_run quiet run brings
    | accepted run brings _ accepted => exact (dated_run quiet run brings).accept accepted
  exact (hosted fun o => (watched o).elim fun _ prior =>
    (proceed_monitored profile .ordinary (program account check) m dated.born o prior).elim fun _ h => ⟨_,h.2⟩).2

/-- **`resume` in two runs**, if the publication does its part. -/
theorem proceed_related [Unicode.LineEndsAlone] (quiet : Quiet lim cfg.host) (same : Related m n)
    (left : Reached profile account c cfg serialize m) (right : Reached profile account d cfg serialize n)
    (publishes : Publishes profile account c d m n)
    (answer : answers c m.state.model ((proceed profile (program account c) m .ordinary).2.processed.map Prod.snd) =
      answers d n.state.model ((proceed profile (program account d) n .ordinary).2.processed.map Prod.snd)) :
    Turned (proceed profile (program account c) m .ordinary) (proceed profile (program account d) n .ordinary) := by
  have calm := ((left.bare quiet).staged (account := account) (check := c) (profile := profile) (left.routed quiet)).waiting
  have calm' := ((right.bare quiet).staged (account := account) (check := d) (profile := profile) (right.routed quiet)).waiting
  rw [proceed_processed _ _ _ calm,proceed_processed _ _ _ calm'] at answer
  obtain ⟨next,out⟩ := staged_related same (left.fit quiet) (right.fit quiet) answer
  have busy := next.machine.busy
  have before : Related (beforeOutput profile .ordinary (program account c) (staged profile .ordinary (program account c) m)).1
        (beforeOutput profile .ordinary (program account d) (staged profile .ordinary (program account d) n)).1 ∧
      (beforeOutput profile .ordinary (program account c) (staged profile .ordinary (program account c) m)).2.Alike (Msg.Alike lim)
        (beforeOutput profile .ordinary (program account d) (staged profile .ordinary (program account d) n)).2 := by
    rw [beforeOutput_whole profile _ _ calm,beforeOutput_whole profile _ _ calm',← busy]
    split
    · exact ⟨next,out⟩
    · rename_i rest
      exact publishes (by simpa using rest) next _ _ out
  -- The settings of a window are those of the launch also after the publication.
  have host : ∀ (o : Owner) v, (beforeOutput profile .ordinary (program account c)
      (staged profile .ordinary (program account c) m)).1.state.windows[o]? = some v → Discreet lim v.cfg.host := by
    intro o v here
    have state := (proceed_state profile (program account c) m .ordinary).state
    rw [← state] at here
    rw [left.proceed_settings quiet o v here]; exact quiet.toDiscreet
  rw [proceed_eq,proceed_eq,afterStage_closing,afterStage_closing,← busy]
  obtain ⟨a,b,e,f⟩ := before.1.closing host profile _ before.2
  exact ⟨a,b,e,f⟩

/-- `step` in one equation: a refusal, or an accepted input and then `resume`, whose report begins with the errors of the input. -/
theorem advance_eq (profile : Option Restricted.Profile) (p : Program Model Msg Empty Unit) (m : Machine lim) (i : Input) :
    advance profile p m i .ordinary =
      if profile.any (Restricted.pasteDenied · i) then .error (Restricted.reason .fieldPaste)
      else if m.busy then .error (.invalidArgument "resume the pending window input first")
      else match Windows.accept m i with
        | .error e => .error e
        | .ok (t,errors) => .ok ((proceed profile p t .ordinary).1,
            {(proceed profile p t .ordinary).2 with errors := errors.toArray ++ (proceed profile p t .ordinary).2.errors}) := by
  cases profile with
  | none =>
    simp only [History.advance,proceed,Windows.step,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw,Option.any_none]
    cases m.busy <;> cases Windows.accept m i <;> rfl
  | some policy =>
    simp only [History.advance,proceed,Restricted.stepMachine,Restricted.resumeMachine,Restricted.step,bind,Except.bind,pure,Except.pure,
      throw,throwThe,MonadExceptOf.throw,Option.any_some]
    by_cases denied : Restricted.pasteDenied policy i = true
    · rw [ite_eq_left denied,ite_eq_left denied]
    rw [ite_eq_right denied,ite_eq_right denied]
    by_cases busy : m.busy = true
    · rw [ite_eq_left busy,ite_eq_left busy]
    rw [ite_eq_right busy,ite_eq_right busy]
    cases Windows.accept m i <;> rfl

/-- **`step` in two runs**, if the publication does its part: both fail with the same error, or both succeed and nobody can tell them
apart. -/
theorem advance_related [Unicode.LineEndsAlone] (quiet : Quiet lim cfg.host) (same : Related m n)
    (left : History.Run profile (program account c) cfg .ordinary serialize m entries) (brings : ∀ e ∈ entries, Brings e)
    (right : History.Run profile (program account d) cfg .ordinary serialize n entries') (brings' : ∀ e ∈ entries', Brings e)
    {i j : Input} (inputs : Input.Related m n i j) (new : i.Gives fun _ => Msg.Plain) (new' : j.Gives fun _ => Msg.Plain)
    (publishes : m.busy = false → ∀ t u e f, Windows.accept m i = .ok (t,e) → Windows.accept n j = .ok (u,f) → Publishes profile account c d t u)
    (answer : ∀ x y, advance profile (program account c) m i .ordinary = .ok x → advance profile (program account d) n j .ordinary = .ok y →
      answers c m.state.model (x.2.processed.map Prod.snd) = answers d n.state.model (y.2.processed.map Prod.snd)) :
    Both Turned (advance profile (program account c) m i .ordinary) (advance profile (program account d) n j .ordinary) := by
  have before : Reached profile account c cfg serialize m := .run left brings
  have denied : profile.any (Restricted.pasteDenied · i) = profile.any (Restricted.pasteDenied · j) := by
    cases inputs <;> rfl
  rw [advance_eq,advance_eq] at answer ⊢
  rw [← denied,← same.machine.busy] at answer ⊢
  split
  · exact .error _
  split
  · exact .error _
  rename_i open_ idle
  rw [ite_eq_right open_,ite_eq_right open_,ite_eq_right idle,ite_eq_right idle] at answer
  have idle : m.busy = false := by simpa using idle
  have idle' : n.busy = false := same.machine.busy ▸ idle
  obtain ⟨k,old,held⟩ := before.held quiet
  have both := accept_related same idle (fun o v here => by rw [before.settings.2 o v here]; exact quiet.toDiscreet)
    (by rw [before.settings.1]; exact quiet) (before.bare quiet) held inputs
  cases first : Windows.accept m i with
  | error e =>
    cases second : Windows.accept n j with
    | error f => rw [first,second] at both; cases both; exact .error _
    | ok y => rw [first,second] at both; cases both
  | ok x =>
    cases second : Windows.accept n j with
    | error f => rw [first,second] at both; cases both
    | ok y =>
      obtain ⟨t,e⟩ := x
      obtain ⟨u,f⟩ := y
      rw [first,second] at both answer
      obtain ⟨errors,next⟩ : e = f ∧ Related t u := by cases both with | ok h => exact h
      subst errors
      have at_ : Reached profile account c cfg serialize t := .accepted left brings idle first new
      have at' : Reached profile account d cfg serialize u := .accepted right brings' idle' second new'
      have answer := answer _ _ rfl rfl
      dsimp only at answer
      rw [← (accept_admitted first).model,← (accept_admitted second).model] at answer
      have turn := proceed_related quiet next at_ at' (publishes idle t u e e first second) answer
      have out := turn.outputs.map (fun o => {o with errors := e.toArray ++ o.errors}) fun _ _ _ => rfl
      exact .ok ⟨turn.machines,out,Windows.Machine.permit_alike turn.machines.machine out,
        fun call => turn.machines.look_alike (fun o v here => by rw [at_.proceed_settings quiet o v here]; exact quiet.toDiscreet) call out⟩

end LeanGtk.Login
