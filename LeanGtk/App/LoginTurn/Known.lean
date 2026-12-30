import LeanGtk.App.LoginRun
import LeanGtk.App.LoginTurn.Shift
import LeanGtk.App.Arrivals

/-! # What `login_step_level` asks of an input, in every run (Plan.md §4.9 X-6, §4.11 C-5, review/PLAN.md §4b.turn)

`App/LoginTurn/Shift.lean` asks two things of the machine that gets an input: no timer and no finished task brings an edit of
the password, and an event that may move the keyboard finds the text of the program on the screen. This file has the first for
every machine of a run (`Reached.tame`). A timer is started by a command or a subscription, and the program has neither.

No running code uses this module. -/

namespace LeanGtk.Login

open Windows WindowRoster Windows.History

variable {lim : Limits} {account : String} {check : String → Outcome} {profile : Option Restricted.Profile}
  {cfg : Runtime.Config Msg lim} {serialize : Bool} {m : Machine lim} {entries : List (Entry Model Msg Empty Unit lim)}

/-- **No timer has an edit of the password, and no answer of a task that waits is one.** -/
structure Tame (m : Machine lim) : Prop where
  timers : ∀ (o : Owner) w, m.state.windows[o]? = some w → w.host.Timed Msg.Plain
  tasks : ∀ y ∈ m.todo, ∀ id msg, y.2 = .taskDone id msg → msg.Plain

/-- An input and its messages keep this. -/
theorem Tame.staged (h : Tame m) (bare : Bare m) : Tame (staged profile .ordinary (program account check) m).1 := by
  cases todo : m.todo with
  | nil => rw [staged_idle profile _ todo]; exact h
  | cons y tail =>
    obtain ⟨o,i⟩ := y
    have rest : ∀ y ∈ tail, ∀ id msg, y.2 = .taskDone id msg → msg.Plain := fun y mem => h.tasks y (todo ▸ .tail _ mem)
    cases there : m.state.windows[o]? with
    | none => rw [staged_gone profile _ todo there]; exact ⟨h.timers,rest⟩
    | some w =>
      have turn := staged_turn profile (program_calm account check) todo there
      refine ⟨fun q v here => ?_,fun y mem id msg eq => ?_⟩
      · rw [turn.state] at here
        dsimp only at here
        rw [Std.HashMap.getElem?_insert] at here
        split at here
        · rw [← Option.some.inj here]
          refine Runtime.update_timed (program_calm account check) (incoming := {received profile _ _ i with clips := []}) ?_ rfl i m.drive
          have base := Runtime.receiveInput_timed (program account check) (s := m.single w) (h.timers o w there) (bare.windows o w there) i
          cases profile with
          | none => exact base
          | some cfg =>
            change (Restricted.cutInput cfg _ _ i).state.Timed Msg.Plain
            unfold Restricted.cutInput
            split
            · exact base
            · exact h.timers o w there
        · exact h.timers q v here
      · rw [turn.todo] at mem
        rcases List.mem_append.mp mem with mem | mem
        · unfold left at mem
          repeat' split at mem
          all_goals first
            | (cases List.mem_singleton.mp mem; cases eq)
            | cases mem
        · exact rest y mem id msg eq

private theorem post_timed {t : Machine lim} (none_ : t.state.subscriptions = []) (x : Slot Msg × WindowState Msg lim)
    (own : x.2.host.Timed Msg.Plain) : (post .ordinary (program account check) t x).state.host.Timed Msg.Plain := by
  have deaf : heard (program account check) t = fun _ => [] := by
    funext key
    unfold heard publicationSubs
    repeat' split
    all_goals first | rfl | (rw [none_]; rfl)
  unfold post
  rw [deaf]
  have eq (failed changed : Bool) : paint .ordinary failed changed (fun _ => []) x =
      if failed then
        let kept := x.2.keepView
        {kept with state.focus := none,state.renewal := .failed,state.host.route.behind := true}
      else if changed || x.2.dirty || x.2.cfg.target.force || x.2.focus.isSome then
        Runtime.publishWindow .ordinary (offeredWindow changed x.2) x.1.window []
      else {state := x.2} := rfl
  rw [eq]
  split
  · exact own
  split
  · exact Runtime.publishWindow_timed .ordinary (s := offeredWindow _ x.2) own x.1.window
  · exact own

/-- **So does a whole budget.** -/
theorem Tame.budget (h : Tame m) (bare : Bare m) (routed : Routed m) (quiet : Quiet lim m.state.cfg.host) :
    Tame (proceed profile (program account check) m .ordinary).1 := by
  have input := h.staged (account := account) (check := check) (profile := profile) bare
  have calm := bare.staged (account := account) (check := check) (profile := profile) routed
  have cfg_ : (Windows.History.staged profile .ordinary (program account check) m).1.state.cfg = m.state.cfg := by
    cases todo : m.todo with
    | nil => rw [staged_idle profile _ todo]
    | cons y tail =>
      cases there : m.state.windows[y.1]? with
      | none => rw [staged_gone profile _ todo there]
      | some w => rw [(staged_turn profile (program_calm account check) todo there).state]
  rcases proceed_split profile (program account check) m calm.waiting with
    ⟨state,todo,_,_⟩ | ⟨_,t,out,same,_,_,_,busy,state,todo,_⟩
  · exact ⟨by rw [state]; exact input.timers,by rw [todo]; exact input.tasks⟩
  · have leaves := publication_leaves profile .ordinary (program account check) t out busy
    refine ⟨fun o v here => ?_,fun y mem id msg eq => ?_⟩
    · rw [state] at here
      rcases (published_window profile (program account check) t out busy).2 o v here with ⟨x,found,rfl⟩ | ⟨w,old,rfl⟩
      · refine post_timed (by rw [same]; exact calm.global) x ?_
        rcases selection_unused _ t x (paintedSlot_mem found).1 with stored | ⟨_,_,_,_,_,all⟩
        · rw [same] at stored; exact input.timers _ _ stored
        · exact (all (fun _ => True) Msg.Plain (by rw [same,cfg_]; exact quiet.gives_plain)).1.2.2
      · exact fun t no => by cases no
    · rw [todo] at mem
      rcases leaves.1 y mem with pump | ⟨_,_,eq'⟩ | ⟨_,_,eq'⟩
      · rw [pump] at eq; cases eq
      · rw [eq'] at eq; cases eq
      · rw [eq'] at eq; cases eq

/-- An accepted input brings what the host brings. -/
theorem Tame.accept {t : Machine lim} (h : Tame m) (rest : m.busy = false) {input : Windows.Input Msg Unit} {errors : List Error}
    (ok : Windows.accept m input = .ok (t,errors)) (new : input.Gives fun _ => Msg.Plain) : Tame t := by
  have same := accept_admitted ok
  have idle : m.todo = [] := by simpa [Machine.busy] using rest
  refine ⟨fun o w here => ?_,fun y mem id msg eq => ?_⟩
  · have hosts := same.host o
    rw [here] at hosts
    obtain ⟨v,there,eq⟩ := Option.map_eq_some_iff.mp hosts.symm
    dsimp only at eq
    rw [← eq]; exact h.timers o v there
  · have aimed {o : Owner} {e : HostInput Msg Unit} (to : input.addressed? = some (o,e)) (free : ∀ id msg, e = .taskDone id msg → msg.Plain) :
        msg.Plain := by
      rw [(accept_addressed ok to).1] at mem
      cases List.mem_singleton.mp mem
      exact free id msg eq
    have events {event : HostInput Msg Unit} {first : Owner} {xs : List (Host.Pending Msg)} (no : ∀ id msg, event ≠ .taskDone id msg)
        (todo : t.todo = broadcast m.state.roster.owners first event xs) : msg.Plain := by
      rw [todo] at mem
      have one : y ∈ m.state.roster.owners.map (·,event) → msg.Plain := fun mem => by
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
        exact absurd eq (no id msg)
      unfold broadcast at mem
      dsimp only at mem
      split at mem
      · exact one mem
      · rcases List.mem_append.mp mem with mem | mem
        · exact one mem
        · cases List.mem_singleton.mp mem; cases eq
    cases input with
    | taskDone o id' msg' => exact aimed rfl fun _ _ eq => by cases eq; exact new
    | native | service | effectDone | acknowledge | pasted | scale => exact aimed rfl fun _ _ eq => by cases eq
    | clock now =>
      obtain ⟨_,_,_,_,_,todo⟩ := clock_history ok
      exact events (event := .clock now) (fun _ _ => nofun) todo
    | appearance a =>
      obtain ⟨_,_,_,_,_,todo⟩ := appearance_history ok
      exact events (event := .appearance a) (fun _ _ => nofun) todo
    | assist o a =>
      rcases (accept_assist ok).2 with rfl | ⟨_,_,w,root,node,reply,anim,there,_,_,_,own,_,_,_,edit⟩
      · rw [idle] at mem; cases mem
      · cases reply with
        | message msg => rw [edit] at mem; cases List.mem_singleton.mp mem; cases eq
        | focus id => rw [edit] at mem; dsimp only at mem; rw [idle] at mem; cases mem
    | reopen | quit =>
      simp only [Windows.accept,bind,Except.bind,pure,Except.pure] at ok
      repeat' split at ok
      all_goals first | contradiction | (cases ok; dsimp only at mem; rw [idle] at mem; cases mem)
    | pump =>
      simp only [Windows.accept,pure,Except.pure] at ok
      split at ok <;> try contradiction
      cases ok
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
      cases eq

private theorem Tame.between {n : Machine lim} (h : Tame m) {change : Change Msg lim} (step : Between m change n) : Tame n := by
  have move (state : n.state = m.state) (todo : ∀ y ∈ n.todo, y ∈ m.todo ∨ ∀ id msg, y.2 ≠ .taskDone id msg) : Tame n :=
    ⟨by rw [state]; exact h.timers,fun y mem id msg eq => (todo y mem).elim (fun old => h.tasks y old id msg eq) fun no => absurd eq (no id msg)⟩
  cases step with
  | @clipboard o msg _ ok =>
    refine move (completeClipboard_ok ok).2.1 fun y mem => ?_
    rw [Machine.completeClipboard_eq] at ok
    split at ok <;> try contradiction
    split at ok <;> cases ok
    · cases msg with
      | none => exact .inl mem
      | some msg => cases List.mem_singleton.mp mem; exact .inr fun _ _ => nofun
    · exact .inl mem
  | paste ok =>
    obtain ⟨_,state,_,_,_,_,_,_,_,new⟩ := completePaste_ok ok
    refine move state fun y mem => .inr ?_
    rcases new with none_ | ⟨_,_,some_⟩
    · rw [none_] at mem; cases mem
    · rw [some_] at mem; cases List.mem_singleton.mp mem; exact fun _ _ => nofun
  | drop ok =>
    obtain ⟨state,_,_,_,_,todo⟩ := Machine.fileDrop_queued _ _ _ _ ok
    refine move state fun y mem => .inr ?_
    rw [todo] at mem
    cases List.mem_singleton.mp mem
    exact fun _ _ => nofun
  | drive | discard => exact move rfl fun _ mem => .inl mem
  | interrupt q =>
    refine ⟨fun o w here => ?_,h.tasks⟩
    dsimp only at here
    rw [Std.HashMap.getElem?_modify] at here
    split at here
    · rename_i eq
      cases eq_of_beq eq
      obtain ⟨v,there,rfl⟩ := Option.map_eq_some_iff.mp here
      exact h.timers _ v there
    · exact h.timers o w here

/-- **In every run no timer has an edit of the password**, if the host brings none. -/
theorem tame_run [Unicode.LineEndsAlone] (quiet : Quiet lim cfg.host)
    (run : History.Run profile (program account check) cfg .ordinary serialize m entries) (brings : ∀ e ∈ entries, Brings e) :
    Tame m := by
  induction run with
  | @start n out ok =>
    rw [launch_seed] at ok
    cases found : seed (program account check) cfg serialize with
    | error err => rw [found] at ok; contradiction
    | ok first =>
      rw [found] at ok
      have turn : proceed profile (program account check) first .ordinary = (n,out) := Except.ok.inj ok
      obtain ⟨subs,queue,unused⟩ := seed_unused found
      obtain ⟨_,_,_,_,_,_,waits⟩ := seed_commands found
      have todo := (seed_waits found ⟨.main,0⟩ 0).2
      have bare : Bare first := ⟨waits,subs,fun o w here => (unused o w here).1,queue⟩
      have routed : Routed first := by
        intro o w here
        obtain ⟨_,_,none_,_,all⟩ := unused o w here
        have every := (all (Held first.state.model.shown.field o) (Sent first.state.model.shown.field o) (quiet.gives _ _)).1.1
        exact ⟨⟨every.1.mono fun _ h => h,every.2,fun r root => by rw [none_] at root; cases root⟩,fun r root => by rw [none_] at root; cases root⟩
      have tame : Tame first := ⟨fun o w here => ((unused o w here).2.2.2.2 (fun _ => True) Msg.Plain quiet.gives_plain).1.2.2,
        fun y mem => by rw [todo] at mem; cases mem⟩
      have := tame.budget (account := account) (check := check) (profile := profile) bare routed (by rw [(seed_blank found).1]; exact quiet)
      rwa [turn] at this
  | @step before _ i next out run ok ih =>
    have old : ∀ e ∈ _,Brings e := fun e mem => brings e (List.mem_append_left _ mem)
    have new := brings _ (List.mem_append_right _ (.head _))
    obtain ⟨rest,t,errors,_,accepted,turn,_⟩ := advance_accepted ok
    have reached : Reached profile account check cfg serialize t := .accepted run old rest accepted new
    have := ((ih old).accept rest accepted new).budget (account := account) (check := check) (profile := profile) (reached.bare quiet)
      (reached.routed quiet) (by rw [reached.settings.1]; exact quiet)
    rwa [turn] at this
  | @resume before _ next out run ok ih =>
    have old : ∀ e ∈ _,Brings e := fun e mem => brings e (List.mem_append_left _ mem)
    have reached : Reached profile account check cfg serialize before := .run run old
    have := (ih old).budget (account := account) (check := check) (profile := profile) (reached.bare quiet)
      (reached.routed quiet) (by rw [reached.settings.1]; exact quiet)
    rwa [ok] at this
  | host run between ih => exact (ih fun e mem => brings e (List.mem_append_left _ mem)).between between
  | rejected _ _ ih => exact ih fun e mem => brings e (List.mem_append_left _ mem)

/-- **The same for each machine at which a budget may begin.** -/
theorem Reached.tame [Unicode.LineEndsAlone] (quiet : Quiet lim cfg.host) (h : Reached profile account check cfg serialize m) : Tame m := by
  cases h with
  | run run brings => exact tame_run quiet run brings
  | accepted run brings rest accepted new => exact (tame_run quiet run brings).accept rest accepted new

/-- **An input leaves the keyboard in its field, or it is an event that has just been accepted**, and then no message waits in the
window. -/
theorem Reached.kept [Unicode.LineEndsAlone] (quiet : Quiet lim cfg.host) (h : Reached profile account check cfg serialize m) {o : Owner}
    {w : WindowState Msg lim} (here : m.state.windows[o]? = some w) {i : HostInput Msg Unit} (waits : (o,i) ∈ m.todo) :
    Kept w.host i ∨ (∃ e, i = .native e) ∧ w.host.queue.items.toList = [] := by
  have tame := h.tame quiet
  cases i with
  | native e =>
    refine .inr ⟨⟨e,rfl⟩,?_⟩
    cases h with
    | run run => exact absurd rfl (run.calm.1 _ waits e)
    | accepted run _ rest accepted =>
      have hosts := (accept_admitted accepted).host o
      rw [here] at hosts
      obtain ⟨v,there,eq⟩ := Option.map_eq_some_iff.mp hosts.symm
      dsimp only at eq
      rw [← eq,run.kept.idle rest o v there]
  | clock now => exact .inl (tame.timers o w here)
  | taskDone id msg => exact .inl (tame.tasks _ waits id msg rfl)
  | _ => exact .inl trivial

/-- **A machine that waits for an input has declared its windows for the model of now**, or this was refused. -/
theorem declared_run [Unicode.LineEndsAlone] (quiet : Quiet lim cfg.host)
    (run : History.Run profile (program account check) cfg .ordinary serialize m entries) (brings : ∀ e ∈ entries, Brings e) :
    m.busy = false → m.changed = false := by
  have budget {t : Machine lim} (bare : Bare t) (routed : Routed t) :=
    proceed_declared profile (program account check) t (bare.staged (account := account) (check := check) (profile := profile) routed).waiting
  induction run with
  | @start n out ok =>
    rw [launch_seed] at ok
    cases found : seed (program account check) cfg serialize with
    | error err => rw [found] at ok; contradiction
    | ok first =>
      rw [found] at ok
      have turn : proceed profile (program account check) first .ordinary = (n,out) := Except.ok.inj ok
      obtain ⟨subs,queue,unused⟩ := seed_unused found
      obtain ⟨_,_,_,_,_,_,waits⟩ := seed_commands found
      have routed : Routed first := by
        intro o w here
        obtain ⟨_,_,none_,_,all⟩ := unused o w here
        have every := (all (Held first.state.model.shown.field o) (Sent first.state.model.shown.field o) (quiet.gives _ _)).1.1
        exact ⟨⟨every.1.mono fun _ h => h,every.2,fun r root => by rw [none_] at root; cases root⟩,fun r root => by rw [none_] at root; cases root⟩
      have := budget ⟨waits,subs,fun o w here => (unused o w here).1,queue⟩ routed
      rwa [turn] at this
  | @step before _ i next out run ok ih =>
    have old : ∀ e ∈ _,Brings e := fun e mem => brings e (List.mem_append_left _ mem)
    obtain ⟨rest,t,errors,_,accepted,turn,_⟩ := advance_accepted ok
    have reached : Reached profile account check cfg serialize t := .accepted run old rest accepted (brings _ (List.mem_append_right _ (.head _)))
    have := budget (reached.bare quiet) (reached.routed quiet)
    rwa [turn] at this
  | @resume before _ next out run ok ih =>
    have reached : Reached profile account check cfg serialize before := .run run fun e mem => brings e (List.mem_append_left _ mem)
    have := budget (reached.bare quiet) (reached.routed quiet)
    rwa [ok] at this
  | @host before _ change next run between ih =>
    have h := ih fun e mem => brings e (List.mem_append_left _ mem)
    intro rest
    cases between with
    | clipboard ok => rw [completeClipboard_changed ok]; exact h (completeClipboard_ok ok).1
    | paste ok => rw [completePaste_changed ok]; exact h (completePaste_ok ok).1
    | drop ok =>
      obtain ⟨_,_,_,_,_,todo⟩ := Machine.fileDrop_queued _ _ _ _ ok
      unfold Machine.busy at rest
      rw [todo] at rest; cases rest
    | drive | discard => exact h rest
    | interrupt q => exact h rest
  | rejected _ _ ih => exact ih fun e mem => brings e (List.mem_append_left _ mem)

end LeanGtk.Login
