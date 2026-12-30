import LeanGtk.App.LoginTurn.Known
import LeanGtk.App.LoginDrawable

/-! # Only one window can hold an edit that waits (Plan.md §4.9 X-6, §4.11 C-5, review/PLAN.md §4b.turn)

A turn serves one window. The editor of another window stays in step with the program only if the window that is served sends
no edit of the password then. `Login.Sole` says which window may hold an edit, and `Reached.sole` that this is so in every
run. `Reached.shown` is the second condition of `login_step_level`: when an event is accepted, the screen shows the text of the
program, or the route knows that it is behind.

No running code uses this module. -/

namespace LeanGtk.Login

open Windows WindowRoster Windows.History

variable {lim : Limits} {account : String} {check : String → Outcome} {profile : Option Restricted.Profile}
  {cfg : Runtime.Config Msg lim} {serialize : Bool} {m : Machine lim} {entries : List (Entry Model Msg Empty Unit lim)}

/-- This input is no event and no paste, and brings no edit of the password. -/
structure Harmless (i : HostInput Msg Unit) : Prop where
  event : ∀ e, i ≠ .native e
  paste : ∀ t x, i ≠ .pasted t x
  plain : ∀ x ∈ i.unread, x.message.Plain

/-- **Only one window can hold an edit of the password that waits**: the one whose input is the oldest, and only while it is open. -/
structure Sole (m : Machine lim) : Prop where
  /-- Behind the oldest input wait no events, no pastes and no edits. -/
  tail : ∀ y ∈ m.todo.tail, Harmless y.2
  /-- The same for each input of a window that has closed. -/
  closed : ∀ y ∈ m.todo, m.state.roster.live y.1 = false → Harmless y.2
  queues : ∀ (o : Owner) w, m.state.windows[o]? = some w → (∀ y, m.todo.head? = some y → y.1 = o → m.state.roster.live o = false) →
    ∀ x ∈ w.host.queue.items.toList, x.message.Plain
  /-- A window with a view is open. -/
  rooted : ∀ (o : Owner) w, m.state.windows[o]? = some w → w.host.route.root.isSome = true → m.state.roster.live o = true
  /-- An open window is there. -/
  full : ∀ o : Owner, m.state.roster.live o = true → (m.state.windows[o]?).isSome = true
  /-- So is a window for which an input waits. -/
  stored : ∀ y ∈ m.todo, (m.state.windows[y.1]?).isSome = true
  /-- If the limits let no message through, the program never gets a secret. -/
  still : lim.msgsPerFrame = 0 → m.state.model.secret = .empty

theorem received_intake (profile : Option Restricted.Profile) (account : String) (check : String → Outcome)
    (s : Runtime.State Model Msg lim) (i : HostInput Msg Unit) :
    received profile (program account check) s i = intake profile account check s i := by cases profile <;> rfl

theorem worked_taken (profile : Option Restricted.Profile) (account : String) (check : String → Outcome)
    (m : Machine lim) (w : WindowState Msg lim) (i : HostInput Msg Unit) :
    worked profile (program account check) m w i = taken profile account check (m.single w) i m.drive := by
  unfold worked taken; rw [received_intake]

/-- What the program takes comes from the queue. -/
theorem taken_plain {s : Runtime.State Model Msg lim} {i : HostInput Msg Unit} {drive : Scheduler.Drive}
    (all : ∀ x ∈ (intake profile account check s i).state.queue.items.toList, x.message.Plain) :
    ∀ x ∈ (taken profile account check s i drive).processed, x.Plain := by
  intro x mem
  change x ∈ (Host.drain (intake profile account check s i).state).messages at mem
  unfold Host.Portion.messages at mem
  obtain ⟨y,own,said⟩ := List.mem_filterMap.mp mem
  unfold Host.Pending.deliver at said
  split at said <;> cases said
  refine all y ?_
  rw [← (Host.drain_order _).1]
  exact List.mem_append_left _ own

/-- What stays in the queue was there. -/
theorem taken_queue {s : Runtime.State Model Msg lim} {i : HostInput Msg Unit} {drive : Scheduler.Drive} :
    ∀ x ∈ (taken profile account check s i drive).state.host.queue.items.toList,
      x ∈ (intake profile account check s i).state.queue.items.toList := by
  intro x mem
  change x ∈ (Host.drain (intake profile account check s i).state).state.queue.items.toList at mem
  rw [← (Host.drain_order _).1]
  exact List.mem_append_right _ mem

/-- A window that has closed sends no edit. -/
theorem Sole.dead [Unicode.LineEndsAlone] (h : Sole m) (bare : Bare m) (routed : Routed m) (tame : Tame m)
    {o : Owner} {w : WindowState Msg lim} {i : HostInput Msg Unit} (quiet : Quiet lim w.cfg.host)
    (here : m.state.windows[o]? = some w) (waits : (o,i) ∈ m.todo) (dead : m.state.roster.live o = false) :
    ∀ x ∈ (intake profile account check (m.single w) i).state.queue.items.toList ++ (intake profile account check (m.single w) i).retry,
      x.message.Plain := by
  obtain ⟨ready,tell⟩ := routed o w here
  have harmless := h.closed _ waits dead
  have kept : Kept w.host i := by
    cases i with
    | native e => exact absurd rfl (harmless.event e)
    | clock now => exact tame.timers o w here
    | taskDone id msg => exact tame.tasks _ waits id msg rfl
    | _ => trivial
  obtain ⟨new,adds,calm⟩ := intake_adds (account := account) (check := check) (s := m.single w) profile quiet
    (bare.windows o w here) (k := m.state.model.shown.field) (o := o) ⟨ready.every,ready.seated,ready.plain⟩ tell kept
    harmless.event harmless.paste
  intro x mem
  rw [adds.order] at mem
  rcases List.mem_append.mp mem with mem | mem
  · exact h.queues o w here (fun _ _ _ => dead) x mem
  · exact (List.mem_append.mp mem).elim (harmless.plain x) (calm x)

/-- What a turn leaves of an input. -/
theorem left_cases {o : Owner} {out : Host.Output Msg lim} {h : Host.State Msg lim} :
    (left (ρ := Unit) o out h = [(o,.retry out.retry)]) ∨ (out.retry = [] ∧ left (ρ := Unit) o out h = [(o,.pump)]) ∨
      (out.retry = [] ∧ h.queue.items.toList = [] ∧ left (ρ := Unit) o out h = []) := by
  unfold left
  split
  · exact .inl rfl
  · rename_i none_
    have none_ : out.retry = [] := by simpa using none_
    split
    · exact .inr (.inl ⟨none_,rfl⟩)
    · rename_i empty
      exact .inr (.inr ⟨none_,by simpa using empty,rfl⟩)

/-- **An input and its messages.** -/
theorem Sole.staged [Unicode.LineEndsAlone] (h : Sole m) (bare : Bare m) (routed : Routed m) (tame : Tame m)
    (quiet : ∀ (o : Owner) w, m.state.windows[o]? = some w → Quiet lim w.cfg.host) :
    Sole (staged profile .ordinary (program account check) m).1 := by
  cases todo : m.todo with
  | nil => rw [staged_idle profile _ todo]; exact h
  | cons y tail =>
    obtain ⟨o,i⟩ := y
    obtain ⟨w,there⟩ := Option.isSome_iff_exists.mp (h.stored (o,i) (by rw [todo]; exact .head _))
    have waits : (o,i) ∈ m.todo := by rw [todo]; exact .head _
    have turn := staged_turn profile (program_calm account check) todo there
    rw [received_intake,worked_taken] at turn
    have dead := h.dead (profile := profile) (account := account) (check := check) bare routed tame (quiet o w there) there waits
    have calm : ∀ y ∈ tail, Harmless y.2 := fun y mem => h.tail y (by rw [todo]; exact mem)
    have shows := (intake_shows profile account check (m.single w) i).1
    have roster : (Windows.History.staged profile .ordinary (program account check) m).1.state.roster = m.state.roster := by rw [turn.state]
    have look (q : Owner) : (Windows.History.staged profile .ordinary (program account check) m).1.state.windows[q]? =
        if o = q then some {(taken profile account check (m.single w) i m.drive).state with model := ()} else m.state.windows[q]? := by
      rw [turn.state]; dsimp only
      rw [Std.HashMap.getElem?_insert]; simp only [beq_iff_eq]
    have there' (q : Owner) (some_ : (m.state.windows[q]?).isSome = true) :
        ((Windows.History.staged profile .ordinary (program account check) m).1.state.windows[q]?).isSome = true := by
      rw [look]; split <;> first | rfl | exact some_
    have rests : ∀ y ∈ left (ρ := Unit) o (intake profile account check (m.single w) i) (taken profile account check (m.single w) i m.drive).state.host,
        y.1 = o ∧ (m.state.roster.live o = false → Harmless y.2) := by
      intro y mem
      rcases left_cases (o := o) (out := intake profile account check (m.single w) i)
        (h := (taken profile account check (m.single w) i m.drive).state.host) with eq | ⟨_,eq⟩ | ⟨_,_,eq⟩ <;> rw [eq] at mem
      · cases List.mem_singleton.mp mem
        exact ⟨rfl,fun no => ⟨fun _ => nofun,fun _ _ => nofun,fun x mem => dead no x (List.mem_append_right _ mem)⟩⟩
      · cases List.mem_singleton.mp mem
        exact ⟨rfl,fun _ => ⟨fun _ => nofun,fun _ _ => nofun,fun x mem => by cases mem⟩⟩
      · cases mem
    refine ⟨fun y mem => ?_,fun y mem no => ?_,fun q v here other x mem => ?_,fun q v here root => ?_,fun q live => ?_,fun y mem => ?_,
      fun none_ => ?_⟩
    · rw [turn.todo] at mem
      refine calm y ?_
      rcases left_cases (o := o) (out := intake profile account check (m.single w) i)
        (h := (taken profile account check (m.single w) i m.drive).state.host) with eq | ⟨_,eq⟩ | ⟨_,_,eq⟩ <;> rw [eq] at mem
      · exact mem
      · exact mem
      · exact List.mem_of_mem_tail mem
    · rw [roster] at no
      rw [turn.todo] at mem
      rcases List.mem_append.mp mem with mem | mem
      · obtain ⟨own,harmless⟩ := rests y mem
        exact harmless (own ▸ no)
      · exact calm y mem
    · rw [look] at here
      split at here
      · rename_i eq
        cases eq
        rw [← Option.some.inj here] at mem
        have mem : x ∈ (taken profile account check (m.single w) i m.drive).state.host.queue.items.toList := mem
        rw [turn.todo,roster] at other
        rcases left_cases (o := o) (out := intake profile account check (m.single w) i)
          (h := (taken profile account check (m.single w) i m.drive).state.host) with eq | ⟨_,eq⟩ | ⟨_,empty,eq⟩
        · rw [eq] at other; exact dead (other _ rfl rfl) x (List.mem_append_left _ (taken_queue x mem))
        · rw [eq] at other; exact dead (other _ rfl rfl) x (List.mem_append_left _ (taken_queue x mem))
        · rw [empty] at mem; cases mem
      · rename_i ne
        exact h.queues q v here (fun y head own => by rw [todo] at head; cases head; exact absurd own ne) x mem
    · rw [roster]
      rw [look] at here
      split at here
      · rename_i eq
        cases eq
        rw [← Option.some.inj here] at root
        have root : (intake profile account check (m.single w) i).state.route.root.isSome = true := root
        rw [shows] at root
        exact h.rooted o w there root
      · exact h.rooted q v here root
    · rw [roster] at live; exact there' q (h.full q live)
    · rw [turn.todo] at mem
      rcases List.mem_append.mp mem with mem | mem
      · rw [(rests y mem).1]; exact there' o (by rw [there]; rfl)
      · exact there' _ (h.stored y (by rw [todo]; exact .tail _ mem))
    · rw [turn.state]
      have short : (taken profile account check (m.single w) i m.drive).processed.length ≤ lim.msgsPerFrame :=
        (Host.drain_order (intake profile account check (m.single w) i).state).2
      have empty : (taken profile account check (m.single w) i m.drive).processed = [] :=
        List.length_eq_zero_iff.mp (Nat.le_zero.mp (none_ ▸ short))
      have made : (taken profile account check (m.single w) i m.drive).state.model =
          (Snapshot.fold (program account check) m.state.model (taken profile account check (m.single w) i m.drive).processed).model := rfl
      change (taken profile account check (m.single w) i m.drive).state.model.secret = .empty
      rw [made,empty]
      exact h.still none_

/-- The end of a window leaves no edit. -/
theorem shutdown_plain [Unicode.LineEndsAlone] {w : WindowState Msg lim} {k : Nat} {o : Owner} (quiet : Quiet lim w.cfg.host)
    (every : w.host.route.Every (Held k o)) (idle : w.host.queue.items.toList = []) :
    ∀ x ∈ (Runtime.shutdown w).state.host.queue.items.toList ++ (Runtime.shutdown w).retry, x.message.Plain := by
  have out := (Route.close_hushed (quiet.hushed k o) every).2
  intro x mem
  have mem : x ∈ (Host.enqueueTransactions {w.host with route := (Route.close (Host.routing w.cfg.host []) w.host.route).state}
      (Route.close (Host.routing w.cfg.host []) w.host.route).emissions).state.queue.items.toList ++
      (Host.enqueueTransactions {w.host with route := (Route.close (Host.routing w.cfg.host []) w.host.route).state}
        (Route.close (Host.routing w.cfg.host []) w.host.route).emissions).retry := mem
  unfold Host.enqueueTransactions at mem
  rw [Host.offer_order] at mem
  rcases List.mem_append.mp mem with mem | mem
  · change x ∈ w.host.queue.items.toList at mem
    rw [idle] at mem; cases mem
  · obtain ⟨y,sent,rfl⟩ := List.mem_map.mp mem
    exact out _ (List.mem_map_of_mem sent)

/-- **What waits after a publication brings nothing back but what a window could not place**, and no edit of the password. Nor is one
in the queue of a window. -/
theorem published_calm [Unicode.LineEndsAlone] {t : Machine lim} (out : Output Msg Empty) (busy : publicationIdle t = false)
    (idle : ∀ (o : Owner) w, t.state.windows[o]? = some w → w.host.queue.items.toList = [])
    (every : ∀ (o : Owner) w, t.state.windows[o]? = some w → ∃ k, w.host.route.Every (Held k o))
    (quiet : ∀ (o : Owner) w, t.state.windows[o]? = some w → Quiet lim w.cfg.host)
    (nobody : ∀ key, heard (program account check) t key = [])
    (slots : ∀ x ∈ (selection (program account check) t).2.2.1.toList,
      Drawable account t.state.model x.1.owner (refused (program account check) t) (remodelled (program account check) t) x.2 x.1.window ∧
        Quiet lim x.2.cfg.host ∧ x.2.subscriptions = [] ∧ x.2.host.queue.items.toList = []) :
    let next := (publication profile .ordinary (program account check) t out).1
    (∀ y ∈ next.todo, y.2 = .pump ∨ ∃ xs, y.2 = .retry xs ∧ ∀ x ∈ xs, x.message.Plain) ∧
      ∀ (o : Owner) w, next.state.windows[o]? = some w → ∀ x ∈ w.host.queue.items.toList, x.message.Plain := by
  have leaves := publication_leaves profile .ordinary (program account check) t out busy
  have windows := (published_open profile (program account check) t out busy).2
  have drawn (x) (mem : x ∈ (selection (program account check) t).2.2.1.toList) :
      ∀ z ∈ (post .ordinary (program account check) t x).state.host.queue.items.toList ++
        (post .ordinary (program account check) t x).retry, z.message.Plain := by
    obtain ⟨draw,quiet,deaf,idle⟩ := slots x mem
    exact (painted_related (.refl _) quiet deaf idle ⟨rfl,rfl⟩ draw draw nobody rfl).2.1
  have ended (o : Owner) (w) (here : t.state.windows[o]? = some w) :=
    (every o w here).elim fun _ all => shutdown_plain (quiet o w here) all (idle o w here)
  refine ⟨fun y mem => ?_,fun o v here x mem => ?_⟩
  · rcases leaves.1 y mem with pump | ⟨x,here,rfl⟩ | ⟨w,here,eq⟩
    · exact .inl pump
    · exact .inr ⟨_,rfl,fun z mem => drawn x here z (List.mem_append_right _ mem)⟩
    · exact .inr ⟨_,eq,fun z mem => ended _ w here z (List.mem_append_right _ mem)⟩
  · rcases windows o v here with ⟨z,found,rfl⟩ | ⟨_,gone⟩
    · exact drawn z (paintedSlot_mem found).1 x (List.mem_append_left _ mem)
    · obtain ⟨w,old,rfl,_⟩ := departure_ledger _ _ _ gone
      exact ended o w old x (List.mem_append_left _ mem)

/-- **What a publication leaves has no edit of the password.** `Login.Reached.drawable` gives the condition on the slots. -/
theorem Sole.published [Unicode.LineEndsAlone] {t : Machine lim} (h : Sole t) (out : Output Msg Empty)
    (accounts : t.state.roster.Accounts t.state.declared) (waits : t.waiting = []) (busy : publicationIdle t = false)
    (idle : ∀ (o : Owner) w, t.state.windows[o]? = some w → w.host.queue.items.toList = [])
    (every : ∀ (o : Owner) w, t.state.windows[o]? = some w → ∃ k, w.host.route.Every (Held k o))
    (quiet : ∀ (o : Owner) w, t.state.windows[o]? = some w → Quiet lim w.cfg.host)
    (nobody : ∀ key, heard (program account check) t key = [])
    (slots : ∀ x ∈ (selection (program account check) t).2.2.1.toList,
      Drawable account t.state.model x.1.owner (refused (program account check) t) (remodelled (program account check) t) x.2 x.1.window ∧
        Quiet lim x.2.cfg.host ∧ x.2.subscriptions = [] ∧ x.2.host.queue.items.toList = []) :
    Sole (publication profile .ordinary (program account check) t out).1 := by
  have leaves := publication_leaves profile .ordinary (program account check) t out busy
  obtain ⟨roster,windows⟩ := published_open profile (program account check) t out busy
  obtain ⟨full,stored⟩ := publication_there profile (program account check) t out accounts h.full waits busy
  have calm := published_calm (profile := profile) (check := check) out busy idle every quiet nobody slots
  have all : ∀ y ∈ (publication profile .ordinary (program account check) t out).1.todo, Harmless y.2 := by
    intro y mem
    rcases calm.1 y mem with pump | ⟨xs,eq,plain⟩
    · rw [pump]; exact ⟨fun _ => nofun,fun _ _ => nofun,fun _ no => by cases no⟩
    · rw [eq]; exact ⟨fun _ => nofun,fun _ _ => nofun,plain⟩
  refine ⟨fun y mem => all y (List.mem_of_mem_tail mem),fun y mem _ => all y mem,fun o v here _ => calm.2 o v here,fun o v here root => ?_,
    full,stored,fun none_ => by rw [leaves.2.2.2.2.2.1]; exact h.still none_⟩
  · rw [roster]
    rcases windows o v here with ⟨z,found,_⟩ | ⟨_,gone⟩
    · obtain ⟨mem,rfl⟩ := paintedSlot_mem found
      exact selection_live _ t z mem
    · obtain ⟨w,_,rfl,_⟩ := departure_ledger _ _ _ gone
      rw [shutdown_blank] at root; cases root

private theorem Sole.move {n : Machine lim} (h : Sole m) (state : n.state = m.state) (todo : n.todo = m.todo) : Sole n :=
  ⟨by rw [todo]; exact h.tail,by rw [todo,state]; exact h.closed,by rw [todo,state]; exact h.queues,by rw [state]; exact h.rooted,
    by rw [state]; exact h.full,by rw [todo,state]; exact h.stored,by rw [state]; exact h.still⟩

/-- **What a turn hands to the publisher**, when nothing waits any more. -/
theorem Reached.handed [Unicode.LineEndsAlone] (quiet : Quiet lim cfg.host) (reached : Reached profile account check cfg serialize m)
    (kept : m.Kept) (rest : (Windows.History.staged profile .ordinary (program account check) m).1.busy = false) :
    let t := flushed (Windows.History.staged profile .ordinary (program account check) m).1
    (∀ (o : Owner) w, t.state.windows[o]? = some w → w.host.queue.items = #[]) ∧
      (∀ (o : Owner) w, t.state.windows[o]? = some w → ∃ k, w.host.route.Every (Held k o)) ∧
      (t.state.cfg.host = cfg.host ∧ ∀ (o : Owner) w, t.state.windows[o]? = some w → w.cfg.host = cfg.host) ∧
      (∀ key, heard (program account check) t key = []) ∧
      ∀ x ∈ (selection (program account check) t).2.2.1.toList,
        Drawable account t.state.model x.1.owner (refused (program account check) t) (remodelled (program account check) t) x.2 x.1.window ∧
          Quiet lim x.2.cfg.host ∧ x.2.subscriptions = [] ∧ x.2.host.queue.items.toList = [] := by
  intro t
  obtain ⟨nobody,slots⟩ := reached.drawable quiet rest
  have kept' : (Windows.History.staged profile .ordinary (program account check) m).1.Kept := by
    cases profile with
    | none => exact (stage_kept .ordinary _ m kept).1
    | some cfg => exact (stage_kept .ordinary _ m kept).2 cfg
  refine ⟨kept'.idle rest,?_,?_,nobody,fun x mem => ⟨(slots x mem).1,(slots x mem).2.quiet,(slots x mem).2.deaf,(slots x mem).2.idle⟩⟩
  · intro o w here
    obtain ⟨k,old,every⟩ := reached.held quiet
    have stage := (stage_every (p := program account check)
      ⟨fun _ _ _ _ _ mem => (by cases mem),fun _ _ _ _ eq => (by cases eq)⟩ (fun _ _ h => h.gives) every profile).1
    change (Windows.History.staged profile .ordinary (program account check) {m with state.declared := old}).1.Every _ _ at stage
    rw [staged_declared] at stage
    exact ⟨k,(stage.windows o w here).1.1.1.mono fun _ h => h⟩
  · have watched : ∀ o, ∃ a, Monitored cfg.host m o a := by
      intro o
      cases reached with
      | run run => exact (run.monitored o).elim fun _ h => ⟨_,h.2⟩
      | accepted run _ _ accepted => exact (run.monitored o).elim fun _ h => ⟨_,accept_monitored accepted h.2⟩
    have own := hosted fun o => (watched o).elim fun _ prior =>
      ⟨_,stage_monitored profile .ordinary (program account check) m o prior⟩
    exact own

/-- **A whole budget** -/
theorem Sole.budget [Unicode.LineEndsAlone] (quiet : Quiet lim cfg.host) (reached : Reached profile account check cfg serialize m)
    (dated : Dated account m) (kept : m.Kept) (h : Sole m) : Sole (proceed profile (program account check) m .ordinary).1 := by
  have bare := reached.bare quiet
  have routed := reached.routed quiet
  have quiet' : ∀ (o : Owner) w, m.state.windows[o]? = some w → Quiet lim w.cfg.host :=
    fun o w here => by rw [reached.settings.2 o w here]; exact quiet
  have input := h.staged (profile := profile) (account := account) (check := check) bare routed (reached.tame quiet) quiet'
  have calm := bare.staged (account := account) (check := check) (profile := profile) routed
  have next := proceed_state profile (program account check) m .ordinary
  rw [beforeOutput_whole profile _ _ calm.waiting] at next
  split at next
  · exact input.move next.state next.todo
  rename_i rest
  have rest : (Windows.History.staged profile .ordinary (program account check) m).1.busy = false := by simpa using rest
  cases idle : publicationIdle (flushed (Windows.History.staged profile .ordinary (program account check) m).1) with
  | true => rw [publication_still _ _ _ _ idle] at next; exact input.move next.state next.todo
  | false =>
    refine Sole.move ?_ next.state next.todo
    obtain ⟨idle',every,own,nobody,slots⟩ := reached.handed quiet kept rest
    have parts : (Windows.History.staged profile .ordinary (program account check) m).1.state.roster = m.state.roster ∧
        (Windows.History.staged profile .ordinary (program account check) m).1.state.declared = m.state.declared :=
      ⟨(stage_actions profile .ordinary (program account check) m).1,
        congrArg (fun r => r.1.state.declared) (staged_declared profile (program account check) m m.state.declared)⟩
    refine Sole.published (t := flushed _) (input.move rfl rfl) _ ?_ rfl idle (fun o w here => by rw [idle' o w here]) every
      (fun o w here => by rw [own.2 o w here]; exact quiet) nobody slots
    change (Windows.History.staged profile .ordinary (program account check) m).1.state.roster.Accounts _
    rw [parts.1]
    change m.state.roster.Accounts (Windows.History.staged profile .ordinary (program account check) m).1.state.declared
    rw [parts.2]; exact dated.accounts

/-- What starts when a machine that waited for an input gets one. -/
private theorem Sole.begins {t : Machine lim} (h : Sole m) (idle : ∀ (o : Owner) w, m.state.windows[o]? = some w → w.host.queue.items = #[])
    (host : ∀ o : Owner, (t.state.windows[o]?).map (·.host) = (m.state.windows[o]?).map (·.host)) (model : t.state.model = m.state.model)
    (roster : t.state.roster = m.state.roster)
    (todo : (∃ y, t.todo = [y] ∧ m.state.roster.live y.1 = true) ∨ ∀ y ∈ t.todo, m.state.roster.live y.1 = true ∧ Harmless y.2) : Sole t := by
  have back (o : Owner) (w) (here : t.state.windows[o]? = some w) : ∃ v, m.state.windows[o]? = some v ∧ w.host = v.host := by
    have same := host o
    rw [here] at same
    obtain ⟨v,there,eq⟩ := Option.map_eq_some_iff.mp same.symm
    exact ⟨v,there,eq.symm⟩
  have there (o : Owner) (live : m.state.roster.live o = true) : (t.state.windows[o]?).isSome = true := by
    have := h.full o live
    rwa [← Option.isSome_map (f := fun w : WindowState Msg lim => w.host),← host o,Option.isSome_map] at this
  have live : ∀ y ∈ t.todo, m.state.roster.live y.1 = true := by
    rcases todo with ⟨y,one,live⟩ | all
    · intro z mem; rw [one] at mem; cases List.mem_singleton.mp mem; exact live
    · exact fun y mem => (all y mem).1
  refine ⟨?_,fun y mem no => ?_,fun o w here _ x mem => ?_,fun o w here root => ?_,fun o open_ => there o (roster ▸ open_),
    fun y mem => there _ (live y mem),by rw [model]; exact h.still⟩
  · rcases todo with ⟨y,one,_⟩ | all
    · rw [one]; exact fun _ no => by cases no
    · exact fun y mem => (all y (List.mem_of_mem_tail mem)).2
  · rw [roster,live y mem] at no; cases no
  · obtain ⟨v,old,eq⟩ := back o w here
    rw [eq,idle o v old] at mem; cases mem
  · obtain ⟨v,old,eq⟩ := back o w here
    rw [roster]; exact h.rooted o v old (eq ▸ root)

private theorem owners_live {s : WindowRoster.State} {o : Owner} (mem : o ∈ s.owners) : s.live o = true := by
  obtain ⟨k,_,owner⟩ := List.mem_filterMap.mp mem
  have eq : o.key = k := by
    unfold WindowRoster.State.owner? at owner
    obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp owner
    exact (congrArg Owner.key eq).symm
  unfold WindowRoster.State.live
  rw [eq,owner]; simp

/-- An accepted input. -/
theorem Sole.accept [Unicode.LineEndsAlone] {t : Machine lim} (h : Sole m) (rest : m.busy = false) (kept : m.Kept) (bare : Bare m)
    (quiet : Quiet lim m.state.cfg.host) (held : ∃ k old, ({m with state.declared := old} : Machine lim).Every (Held k) (Sent k))
    {input : Windows.Input Msg Unit} {errors : List Error} (ok : Windows.accept m input = .ok (t,errors)) : Sole t := by
  have same := accept_admitted ok
  have none_ : m.todo = [] := by simpa [Machine.busy] using rest
  refine h.begins (kept.idle rest) same.host same.model same.roster ?_
  have aimed {o : Owner} {e : HostInput Msg Unit} (to : input.addressed? = some (o,e)) :
      ∃ y, t.todo = [y] ∧ m.state.roster.live y.1 = true := ⟨_,(accept_addressed ok to).1,(accept_target ok to).1⟩
  have events {event : HostInput Msg Unit} {first : Owner} {xs : List (Host.Pending Msg)} (fine : Harmless event)
      (head : m.state.roster.owners.head? = some first) (plain : ∀ x ∈ xs, x.message.Plain)
      (todo : t.todo = broadcast m.state.roster.owners first event xs) :
      ∀ y ∈ t.todo, m.state.roster.live y.1 = true ∧ Harmless y.2 := by
    intro y mem
    rw [todo] at mem
    have one : y ∈ m.state.roster.owners.map (·,event) → m.state.roster.live y.1 = true ∧ Harmless y.2 := fun mem => by
      obtain ⟨_,own,rfl⟩ := List.mem_map.mp mem
      exact ⟨owners_live own,fine⟩
    unfold broadcast at mem
    dsimp only at mem
    split at mem
    · exact one mem
    · rcases List.mem_append.mp mem with mem | mem
      · exact one mem
      · cases List.mem_singleton.mp mem
        exact ⟨owners_live (List.mem_of_mem_head? head),fun _ => nofun,fun _ _ => nofun,plain⟩
  cases input with
  | native | service | taskDone | effectDone | acknowledge | pasted | scale => exact .inl (aimed rfl)
  | clock now =>
    obtain ⟨first,head,_,_,_,todo⟩ := clock_history ok
    refine .inr (events (event := .clock now) ⟨fun _ => nofun,fun _ _ => nofun,fun _ no => by cases no⟩ head ?_ todo)
    obtain ⟨k,old,every⟩ := held
    have other : ∃ o : Owner, o.key ≠ .main := ⟨⟨statusKey,0⟩,by decide⟩
    obtain ⟨o,other⟩ := other
    have says := Host.clock_says (every.policies o) (fun x mem => every.subscriptions x mem o) (fun _ h => h.gives)
      (every.global o) now m.drive
    have plain : ∀ msg, Sent k o msg → msg.Plain := fun msg h field s eq => other (h field s eq).1
    intro z mem
    rcases List.mem_append.mp mem with mem | mem
    · exact plain _ (says.1.2.1 z (Array.mem_toList_iff.mp mem))
    · exact plain _ (says.2 z mem)
  | appearance a =>
    obtain ⟨first,head,_,_,_,todo⟩ := appearance_history ok
    refine .inr (events (event := .appearance a) ⟨fun _ => nofun,fun _ _ => nofun,fun _ no => by cases no⟩ head ?_ todo)
    rw [bare.global]
    intro x mem
    cases mem
  | assist o a =>
    rcases (accept_assist ok).2 with rfl | ⟨_,live,w,root,node,reply,anim,there,_,_,_,own,_,_,_,edit⟩
    · exact .inr (by rw [none_]; exact fun _ no => by cases no)
    · cases reply with
      | message msg => rw [edit]; exact .inl ⟨_,rfl,live⟩
      | focus id => rw [edit]; refine .inr ?_; dsimp only; rw [none_]; exact fun _ no => by cases no
  | reopen | quit =>
    refine .inr ?_
    simp only [Windows.accept,bind,Except.bind,pure,Except.pure] at ok
    repeat' split at ok
    all_goals first | contradiction | (cases ok; dsimp only; rw [none_]; exact fun _ no => by cases no)
  | pump =>
    refine .inr ?_
    simp only [Windows.accept,pure,Except.pure] at ok
    split at ok <;> try contradiction
    cases ok
    intro y mem
    obtain ⟨_,own,rfl⟩ := List.mem_map.mp mem
    exact ⟨owners_live (List.mem_filter.mp own).1,fun _ => nofun,fun _ _ => nofun,fun _ no => by cases no⟩

private theorem Sole.between {n : Machine lim} (h : Sole m) (kept : m.Kept) {change : Change Msg lim} (step : Between m change n) :
    Sole n := by
  cases step with
  | @clipboard o msg _ ok =>
    have rest := (completeClipboard_ok ok).1
    have state := (completeClipboard_ok ok).2.1
    refine h.begins (kept.idle rest) (by rw [state]; exact fun _ => rfl) (by rw [state]) (by rw [state]) ?_
    have none_ : m.todo = [] := by simpa [Machine.busy] using rest
    rw [Machine.completeClipboard_eq] at ok
    split at ok <;> try contradiction
    split at ok <;> cases ok
    · rename_i live
      cases msg with
      | none => exact .inr (by dsimp only; rw [none_]; exact fun _ no => by cases no)
      | some msg => exact .inl ⟨_,rfl,(Bool.and_eq_true_iff.mp live).1⟩
    · exact .inr (by dsimp only; rw [none_]; exact fun _ no => by cases no)
  | @paste o text _ ok =>
    have rest := (completePaste_ok ok).1
    have state := (completePaste_ok ok).2.1
    refine h.begins (kept.idle rest) (by rw [state]; exact fun _ => rfl) (by rw [state]) (by rw [state]) ?_
    have none_ : m.todo = [] := by simpa [Machine.busy] using rest
    rw [Machine.completePaste_eq] at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    split at ok <;> cases ok
    · rename_i live
      cases text with
      | none => exact .inr (by dsimp only; rw [none_]; exact fun _ no => by cases no)
      | some s => exact .inl ⟨_,rfl,(Bool.and_eq_true_iff.mp live).1⟩
    · exact .inr (by dsimp only; rw [none_]; exact fun _ no => by cases no)
  | @drop o files _ ok =>
    simp only [Machine.fileDrop,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨f,targets,msg,said,eq⟩ := ok
    cases eq
    simp only [Machine.fileTargets,bind,Option.bind_eq_some_iff] at targets
    obtain ⟨_,fine,_⟩ := targets
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at fine
    unfold guard at fine
    split at fine
    case isFalse => cases fine
    rename_i free
    replace fine := free
    exact h.begins (kept.idle fine.1.1) (fun _ => rfl) rfl rfl (.inl ⟨_,rfl,fine.2⟩)
  | drive | discard => exact h.move rfl rfl
  | interrupt q =>
    have look (o : Owner) (w) (here : (m.state.windows.modify q Runtime.Latency.interrupt)[o]? = some w) :
        ∃ v, m.state.windows[o]? = some v ∧ w.host.queue = v.host.queue ∧ w.host.route.root = v.host.route.root := by
      rw [Std.HashMap.getElem?_modify] at here
      split at here
      · rename_i eq
        cases eq_of_beq eq
        obtain ⟨v,there,rfl⟩ := Option.map_eq_some_iff.mp here
        exact ⟨v,there,rfl,rfl⟩
      · exact ⟨w,here,rfl,rfl⟩
    have there (o : Owner) (some_ : (m.state.windows[o]?).isSome = true) :
        ((m.state.windows.modify q Runtime.Latency.interrupt)[o]?).isSome = true := by
      rw [Std.HashMap.getElem?_modify]
      split
      · rename_i eq; cases eq_of_beq eq; rw [Option.isSome_map]; exact some_
      · exact some_
    refine ⟨h.tail,h.closed,fun o w here other x mem => ?_,fun o w here root => ?_,fun o live => there o (h.full o live),
      fun y mem => there _ (h.stored y mem),h.still⟩
    · obtain ⟨v,old,queue,_⟩ := look o w here
      exact h.queues o v old other x (queue ▸ mem)
    · obtain ⟨v,old,_,same⟩ := look o w here
      exact h.rooted o v old (same ▸ root)

/-- The first budget of a launch: each window is new, and nothing waits. -/
private theorem sole_seed [Unicode.LineEndsAlone] (quiet : Quiet lim cfg.host) {first : Machine lim}
    (found : seed (program account check) cfg serialize = .ok first) :
    Sole (proceed profile (program account check) first .ordinary).1 := by
  obtain ⟨subs,_,unused⟩ := seed_unused found
  obtain ⟨model,_,_,_,_,_,waits⟩ := seed_commands found
  have opened := seed_opened found
  have settings := (seed_blank found).1
  have dated : Dated account first := dated_seed found
  have h : Sole first := by
    refine ⟨fun y mem => (by rw [opened.todo] at mem; cases mem),fun y mem => (by rw [opened.todo] at mem; cases mem),
      fun o w here _ x mem => (by rw [(unused o w here).2.1] at mem; cases mem),
      fun o w here root => (by rw [(unused o w here).2.2.1] at root; cases root),fun o live => ?_,
      fun y mem => (by rw [opened.todo] at mem; cases mem),fun _ => by rw [model]; rfl⟩
    rw [opened.roster] at live
    obtain ⟨slot,mem,rfl⟩ := advance_live_slot _ _ _ _ live
    obtain ⟨w,here⟩ := (opened.domain slot.owner).mpr (List.mem_map_of_mem mem)
    rw [here]; rfl
  have next := proceed_state profile (program account check) first .ordinary
  rw [staged_idle profile _ opened.todo,beforeOutput_whole profile _ _ waits] at next
  split at next
  · exact h.move next.state next.todo
  cases idle : publicationIdle (flushed first) with
  | true => rw [publication_still _ _ _ _ idle] at next; exact h.move next.state next.todo
  | false =>
    refine Sole.move ?_ next.state next.todo
    have dated' : Dated account (flushed first) := dated.keep rfl rfl rfl id fun o w here => ⟨w,here,rfl,rfl,rfl⟩
    refine Sole.published (t := flushed first) (h.move rfl rfl) _ dated.accounts rfl idle
      (fun o w here => by rw [(unused o w here).2.1]) (fun o w here => ⟨0,((unused o w here).2.2.2.2 _ _ (quiet.gives 0 o)).1.1.1.mono fun _ (h : Held 0 o _) => h⟩)
      (fun o w here => by rw [(unused o w here).2.2.2.1]; exact quiet)
      (fun key => by unfold heard; rw [no_subs (m := flushed first) subs]; rfl) fun x mem => ?_
    have new : Unused cfg.host x.2 := by
      rcases selection_unused _ (flushed first) x mem with stored | ⟨_,new⟩
      · exact unused _ _ stored
      · have new : Unused first.state.cfg.host x.2 := new
        rwa [settings] at new
    refine ⟨⟨?_,fun fine => ?_,fun _ _ _ _ r root => (by rw [new.2.2.1] at root; cases root)⟩,by rw [new.2.2.2.1]; exact quiet,new.1,by rw [new.2.1]⟩
    · have every := (new.2.2.2.2 (Held first.state.model.shown.field x.1.owner) _ (quiet.gives first.state.model.shown.field x.1.owner)).1.1
      exact ⟨every.1.mono fun _ h => h,every.2,fun r root => (by rw [new.2.2.1] at root; cases root)⟩
    · obtain ⟨old,declares,_,le,age,_⟩ := dated'.selected fine
      refine ⟨old,declares x mem,le,fun fresh => ?_⟩
      rcases age with rfl | all
      · rfl
      · have old_ := all x mem
        rcases fresh with new | due | now
        · exact nomatch old_.1.symm.trans new
        · exact nomatch old_.2.1.symm.trans due
        · exact nomatch old_.2.2.symm.trans now

/-- **In every run only one window can hold an edit that waits**, if the host brings none. -/
theorem sole_run [Unicode.LineEndsAlone] (quiet : Quiet lim cfg.host)
    (run : History.Run profile (program account check) cfg .ordinary serialize m entries) (brings : ∀ e ∈ entries, Brings e) :
    Sole m := by
  induction run with
  | @start n out ok =>
    rw [launch_seed] at ok
    cases found : seed (program account check) cfg serialize with
    | error err => rw [found] at ok; contradiction
    | ok first =>
      rw [found] at ok
      have turn : proceed profile (program account check) first .ordinary = (n,out) := Except.ok.inj ok
      have := sole_seed (profile := profile) quiet found
      rwa [turn] at this
  | @step before _ i next out run ok ih =>
    have old : ∀ e ∈ _,Brings e := fun e mem => brings e (List.mem_append_left _ mem)
    have new := brings _ (List.mem_append_right _ (.head _))
    obtain ⟨rest,t,errors,_,accepted,turn,_⟩ := advance_accepted ok
    have reached : Reached profile account check cfg serialize t := .accepted run old rest accepted new
    have prior : Reached profile account check cfg serialize before := .run run old
    have := ((ih old).accept rest run.kept (prior.bare quiet) (by rw [prior.settings.1]; exact quiet) (prior.held quiet) accepted).budget
      quiet reached ((dated_run quiet run old).accept accepted) ((accept_admitted accepted).kept rest run.kept)
    rwa [turn] at this
  | @resume before _ next out run ok ih =>
    have old : ∀ e ∈ _,Brings e := fun e mem => brings e (List.mem_append_left _ mem)
    have := (ih old).budget quiet (.run run old) (dated_run quiet run old) run.kept
    rwa [ok] at this
  | host run between ih => exact (ih fun e mem => brings e (List.mem_append_left _ mem)).between run.kept between
  | rejected _ _ ih => exact ih fun e mem => brings e (List.mem_append_left _ mem)

/-- **The same for each machine at which a budget may begin.** -/
theorem Reached.sole [Unicode.LineEndsAlone] (quiet : Quiet lim cfg.host) (h : Reached profile account check cfg serialize m) : Sole m := by
  cases h with
  | run run brings => exact sole_run quiet run brings
  | accepted run brings rest accepted new =>
    have prior : Reached profile account check cfg serialize _ := .run run brings
    exact (sole_run quiet run brings).accept rest run.kept (prior.bare quiet) (by rw [prior.settings.1]; exact quiet) (prior.held quiet) accepted

/-- **When an event waits, it has just been accepted, and the screen shows the text of the program** or the route knows that it is
behind. This and `Reached.kept` give the conditions of `login_step_level` on the input. -/
theorem Reached.shown [Unicode.LineEndsAlone] (quiet : Quiet lim cfg.host) (h : Reached profile account check cfg serialize m) {o : Owner}
    {w : WindowState Msg lim} (here : m.state.windows[o]? = some w) {i : HostInput Msg Unit} (waits : (o,i) ∈ m.todo) :
    Kept w.host i ∨ (∃ e, i = .native e) ∧ Shown m.state.model w.host := by
  refine (h.kept quiet here waits).imp_right fun ⟨⟨e,eq⟩,idle⟩ => ⟨⟨e,eq⟩,idle,fun now r root => ?_⟩
  subst eq
  have open_ := (h.sole quiet).rooted o w here (by rw [root]; rfl)
  cases h with
  | run run => exact absurd rfl (run.calm.1 _ waits e)
  | accepted run brings rest accepted =>
    have dated := (dated_run quiet run brings).accept accepted
    have settled := declared_run quiet run brings rest
    rw [← (accept_admitted accepted).changed] at settled
    obtain ⟨old,_,_,age,shows⟩ := dated.declared
    rcases age with age | age | age
    · rw [settled] at age; cases age
    · rw [← age]; exact shows o w here now r root
    · rw [dated.told o w here open_ (age o w here open_)] at now; cases now

end LeanGtk.Login
