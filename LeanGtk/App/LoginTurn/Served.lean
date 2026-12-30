import LeanGtk.App.LoginTurn.Sole
import LeanGtk.App.LoginTurn.Ends

/-! # The input and its messages in two whole machines (Plan.md §4.9 X-6, §4.11 C-5, review/PLAN.md §4b.turn, rows 2 to 15)

`Windows.History.staged` gives the oldest input to its window. What the window does is known (`Login.taken_alike`,
`Login.turned_level`). Here the machine around it is added: the other windows, the inputs that still wait, and the report. The hard
part is the editor in a window that is not served. It stays in step, because no other window can send an edit (`Login.Sole`).

No running code uses this module. -/

namespace LeanGtk.Windows

variable {σ μ ε ρ : Type} {lim : Limits}

/-- Two machines are equal if their parts are. The count of the commands follows from the commands. -/
theorem Machine.same {m n : Machine σ μ ε ρ lim} (state : m.state = n.state) (todo : m.todo = n.todo) (pending : m.pending = n.pending)
    (staged : m.staged = n.staged) (changed : m.changed = n.changed) (reopen : m.reopen = n.reopen) (added : m.added = n.added)
    (serialize : m.serializeClipboard = n.serializeClipboard) (clipboard : m.clipboard = n.clipboard) (drive : m.drive = n.drive)
    (pointed : m.pointed = n.pointed) (pastes : m.pastes = n.pastes) (scope : m.scope = n.scope) : m = n := by
  cases m; cases n
  dsimp only at *
  subst state todo pending staged changed reopen added serialize clipboard drive pointed pastes scope
  congr
  exact Subsingleton.elim _ _

end LeanGtk.Windows

namespace LeanGtk.Login

open Windows WindowRoster Windows.History

variable {lim : Limits} {account : String} {check c d : String → Outcome} {profile : Option Restricted.Profile}
  {m n : Machine lim}

/-- **What is asked of one machine before a turn.** `Login.Reached` gives all of it. -/
structure Fit (m : Machine lim) : Prop where
  bare : Bare m
  routed : Routed m
  quiet : ∀ (o : Owner) w, m.state.windows[o]? = some w → Quiet lim w.cfg.host
  held : ∃ k old, ({m with state.declared := old} : Machine lim).Every (Held k) (Sent k)
  arrives : ∀ (o : Owner) w i, m.state.windows[o]? = some w → (o,i) ∈ m.todo → Arrives w.host i.unread
  timely : ∀ (o : Owner) w i, m.state.windows[o]? = some w → (o,i) ∈ m.todo →
    Timely m.state.model.shown.field (waiting w.host i.unread)
  current : ∀ (o : Owner) w i, m.state.windows[o]? = some w → (o,i) ∈ m.todo → Current m.state.model w.host i.unread
  kept : ∀ (o : Owner) w i, m.state.windows[o]? = some w → (o,i) ∈ m.todo →
    Kept w.host i ∨ (∃ e, i = .native e) ∧ Shown m.state.model w.host
  /-- The command of a held protected button is no edit of the password. -/
  vowed : ∀ (o : Owner) w, m.state.windows[o]? = some w → w.host.route.Vowed Msg.Plain
  tame : Tame m
  sole : Sole m

/-- An editor is in an open main window. -/
theorem Fit.editor (fit : Fit m) {o : Owner} {w : WindowState Msg lim} (here : m.state.windows[o]? = some w)
    (some_ : w.host.route.editor.isSome = true) : m.state.roster.live o = true ∧ o.key = .main := by
  obtain ⟨ready,tell⟩ := fit.routed o w here
  obtain ⟨t,field,secret,found,eq⟩ := focused_field ready tell some_
  refine ⟨fit.sole.rooted o w here ?_,?_⟩
  · unfold Route.focused at found
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at found
    obtain ⟨_,_,root,shown,_⟩ := found
    rw [shown]; rfl
  · rcases (Route.focused_every ready.every found t.node (by simp) : Held _ o t.handlers) with ⟨_,none_,_⟩ | ⟨main,_⟩
    · change t.handlers.onChange = none at none_; rw [eq] at none_; cases none_
    · exact main

private theorem live_unique {s : WindowRoster.State} {o q : Owner} (a : s.live o = true) (b : s.live q = true) (key : o.key = q.key) : o = q := by
  have a : s.owner? o.key = some o := beq_iff_eq.mp a
  have b : s.owner? q.key = some q := beq_iff_eq.mp b
  rw [key,b] at a
  exact (Option.some.inj a).symm

/-- What a turn leaves of an input has the messages without a place. -/
theorem left_unread (o : Owner) (out : Host.Output Msg lim) (h : Host.State Msg lim) :
    (left (ρ := Unit) o out h).flatMap (·.2.unread) = out.retry := by
  unfold left
  cases none_ : out.retry with
  | nil => dsimp only [List.isEmpty]; split <;> first | rfl | (split <;> rfl)
  | cons x xs => simp [HostInput.unread]

/-- A window that closed, or that is not the main one, sends no edit. So neither its input nor what the turn takes or leaves has one. -/
theorem Fit.plain [Unicode.LineEndsAlone] (fit : Fit m) {o : Owner} {i : HostInput Msg Unit} {tail : List (Owner × HostInput Msg Unit)}
    (todo : m.todo = (o,i) :: tail) {w : WindowState Msg lim} (here : m.state.windows[o]? = some w)
    (other : m.state.roster.live o = false ∨ o.key ≠ .main) :
    (∀ x ∈ i.unread, x.message.Plain) ∧ (∀ x ∈ (intake profile account check (m.single w) i).retry, x.message.Plain) ∧
      ∀ x ∈ (taken profile account check (m.single w) i m.drive).processed, x.Plain := by
  have waits : (o,i) ∈ m.todo := by rw [todo]; exact .head _
  rcases other with dead | key
  · have all := fit.sole.dead (profile := profile) (account := account) (check := check) fit.bare fit.routed fit.tame (fit.quiet o w here)
      here waits dead
    exact ⟨(fit.sole.closed _ waits dead).plain,fun x mem => all x (List.mem_append_right _ mem),
      taken_plain fun x mem => all x (List.mem_append_left _ mem)⟩
  · obtain ⟨k,old,every⟩ := fit.held
    have free {msg : Msg} (sent : Sent k o msg) : msg.Plain := fun field s eq => key (sent field s eq).1
    have stage : (Windows.History.staged profile .ordinary (program account check) {m with state.declared := old}).1.Every (Held k) (Sent k) ∧
        ∀ x ∈ (Windows.History.staged profile .ordinary (program account check) {m with state.declared := old}).2.processed, Sent k x.1 x.2 := by
      have all := stage_every (p := program account check)
        ⟨fun _ _ _ _ _ mem => (by cases mem),fun _ _ _ _ eq => (by cases eq)⟩ (fun _ _ h => h.gives) every profile
      exact ⟨all.1,all.2.1⟩
    rw [staged_declared] at stage
    have turn := staged_turn profile (program_calm account check) todo here
    rw [received_intake,worked_taken] at turn
    refine ⟨?_,fun x mem => ?_,fun x mem => ?_⟩
    · have given := every.todo _ waits
      cases i with
      | retry xs => exact fun x mem => free (given x mem)
      | _ => exact fun x mem => by cases mem
    · have inside : (o,.retry (intake profile account check (m.single w) i).retry) ∈
          (Windows.History.staged profile .ordinary (program account check) m).1.todo := by
        rw [turn.todo]
        refine List.mem_append_left _ ?_
        rcases left_cases (o := o) (out := intake profile account check (m.single w) i)
          (h := (taken profile account check (m.single w) i m.drive).state.host) with eq | ⟨none_,_⟩ | ⟨none_,_⟩
        · rw [eq]; exact .head _
        · rw [none_] at mem; cases mem
        · rw [none_] at mem; cases mem
      exact free (stage.1.todo _ inside x mem)
    · refine free (stage.2 (o,x) ?_)
      dsimp only
      rw [turn.output]
      exact List.mem_map_of_mem (f := (o,·)) mem

/-- Without a secret in either run the editors are empty in both or in neither. -/
theorem level_none {a b : Model} {g h : Host.State Msg lim} (editors : Option.Rel Route.Editor.Alike g.route.editor h.route.editor)
    {xs ys : List (Host.Pending Msg)} (left : ahead a g xs = .empty) (right : ahead b h ys = .empty) : level a g xs = level b h ys := by
  unfold level
  rw [left,right]
  revert editors
  generalize g.route.editor = x
  generalize h.route.editor = y
  intro editors
  cases editors with
  | none => rfl
  | some twins =>
    rw [Option.filter_some,Option.filter_some,twins.stale]
    split
    · exact congrArg some twins.empty
    · rfl

/-- After a message that is no edit the program has no secret. -/
private theorem model_plain (check : String → Outcome) (m : Model) {xs : List Msg} (some_ : xs ≠ []) (plain : ∀ x ∈ xs, x.Plain) :
    (model check m xs).secret = .empty := by
  rw [← List.dropLast_concat_getLast some_,model_append]
  exact forgets check _ _ (plain _ (List.getLast_mem some_))

private theorem taken_model (profile : Option Restricted.Profile) (account : String) (check : String → Outcome)
    (s : Runtime.State Model Msg lim) (i : HostInput Msg Unit) (drive : Scheduler.Drive) :
    (taken profile account check s i drive).state.model = model check s.model (taken profile account check s i drive).processed := by
  change (Snapshot.fold (program account check) s.model _).model = _
  rw [Snapshot.fold_eq]
  have (ms : List Msg) (b : Snapshot.Batch Model Msg Empty) :
      (ms.foldl (Snapshot.update (program account check)) b).model = model check b.model ms := by
    induction ms generalizing b with
    | nil => rfl
    | cons x xs ih => exact ih _
  exact this _ _

/-- **The editor of a window that is not served stays in step.** The turn takes `ps` and leaves `rs` of the input that brought `is`.
None of them is an edit. -/
private theorem level_other {a b : Model} {g h : Host.State Msg lim} (editors : Option.Rel Route.Editor.Alike g.route.editor h.route.editor)
    (queue : g.queue.items.toList.length = h.queue.items.toList.length) {ps ps' : List Msg} (taken_ : ps.length = ps'.length)
    {is is' rs rs' ts ts' : List (Host.Pending Msg)} (brought : is.length = is'.length) (left : rs.length = rs'.length) (later : ts.length = ts'.length)
    (plain : (∀ x ∈ g.queue.items.toList ++ (rs ++ ts), x.message.Plain) ∧ ∀ x ∈ ps, x.Plain)
    (plain' : (∀ x ∈ h.queue.items.toList ++ (rs' ++ ts'), x.message.Plain) ∧ ∀ x ∈ ps', x.Plain)
    (stuck : ps = [] → rs = [] → is = [] ∨ a.secret = .empty ∧ b.secret = .empty)
    (before : level a g (is ++ ts) = level b h (is' ++ ts')) :
    level (model c a ps) g (rs ++ ts) = level (model d b ps') h (rs' ++ ts') := by
  have none_ {α β : Type} {xs : List α} {ys : List β} (long : xs.length = ys.length) : xs = [] ↔ ys = [] := by
    rw [← List.length_eq_zero_iff,long,List.length_eq_zero_iff]
  have all : g.queue.items.toList ++ (rs ++ ts) = [] ↔ h.queue.items.toList ++ (rs' ++ ts') = [] :=
    none_ (by simp only [List.length_append,queue,left,later])
  by_cases nothing : ps = []
  · have nothing' := (none_ taken_).mp nothing
    subst nothing nothing'
    change level a g (rs ++ ts) = level b h (rs' ++ ts')
    by_cases empty : g.queue.items.toList ++ (rs ++ ts) = []
    · have empty' := all.mp empty
      simp only [List.append_eq_nil_iff] at empty empty'
      obtain ⟨q,rfl,rfl⟩ := empty
      obtain ⟨q',rfl,rfl⟩ := empty'
      rcases stuck rfl rfl with rfl | ⟨x,y⟩
      · cases (none_ brought).mp rfl
        exact before
      · refine level_none editors ?_ ?_
        · unfold ahead; rw [q]; exact x
        · unfold ahead; rw [q']; exact y
    · refine level_none editors ?_ ?_
      · unfold ahead; rw [after_plain _ plain.1,ite_eq_right empty]
      · unfold ahead; rw [after_plain _ plain'.1,ite_eq_right fun e => empty (all.mpr e)]
  · refine level_none editors ?_ ?_
    · unfold ahead
      rw [after_plain _ plain.1,model_plain c a nothing plain.2]
      split <;> rfl
    · unfold ahead
      rw [after_plain _ plain'.1,model_plain d b (fun e => nothing ((none_ taken_).mpr e)) plain'.2]
      split <;> rfl

/-- Of two alike lists of messages, both have no edit or neither has. -/
theorem alike_plain {xs ys : List (Host.Pending Msg)} (same : Pairs (Host.Pending.Alike (Msg.Alike lim)) xs ys)
    (plain : ∀ x ∈ xs, x.message.Plain) : ∀ y ∈ ys, y.message.Plain := by
  intro y mem
  obtain ⟨i,at_⟩ := List.mem_iff_getElem?.mp mem
  cases there : xs[i]? with
  | none => rw [List.getElem?_eq_none_iff,same.1,← List.getElem?_eq_none_iff,at_] at there; cases there
  | some x => exact (same.2 i x y there at_).message.plain (plain x (List.mem_of_getElem? there))

/-- Inputs that may stand for each other bring alike messages. -/
theorem unread_pairs {s t : Owner → Option (WindowState Msg lim)} {xs ys : List (Owner × HostInput Msg Unit)}
    (same : Pairs (fun x y => x.1 = y.1 ∧ TodoAlike (s x.1) (t y.1) x.2 y.2) xs ys) :
    Pairs (Host.Pending.Alike (Msg.Alike lim)) (xs.flatMap (·.2.unread)) (ys.flatMap (·.2.unread)) := by
  induction xs generalizing ys with
  | nil => rcases same.elim with ⟨_,rfl⟩ | ⟨_,_,_,_,no,_⟩
           · exact .nil
           · cases no
  | cons x xs ih =>
    rcases same.elim with ⟨no,_⟩ | ⟨x',y,xs',ys,eq,rfl,⟨_,one⟩,rest⟩
    · cases no
    obtain ⟨rfl,rfl⟩ := List.cons.inj eq
    rw [List.flatMap_cons,List.flatMap_cons]
    refine Pairs.append ?_ (ih rest)
    generalize x.2 = i at one ⊢
    generalize y.2 = j at one ⊢
    cases one with
    | same _ => exact .refl (Host.Pending.Alike.refl .same) _
    | retry messages => exact messages.mono fun _ _ x => ⟨x.message,x.owner,x.animation⟩
    | native | pasted => exact .nil

/-- An input that waits is one that the window takes in both runs. -/
theorem TodoAlike.input {v w : WindowState Msg lim} {i j : HostInput Msg Unit} (h : TodoAlike (some v) (some w) i j) :
    Host.InputAlike (Msg.Alike lim) v.host.route w.host.route i j := by
  cases h with
  | same _ other => exact .same _ (other rfl).1 (other rfl).2
  | retry messages => exact .retry (messages.mono fun _ _ x => ⟨x.message,x.owner,x.animation⟩)
  | native left right event => cases left; cases right; exact .native event
  | pasted ticket left right paste => cases left; cases right; exact .pasted ticket paste

/-- Behind the served input nothing depends on a window. -/
private theorem TodoAlike.other {a b s t : Option (WindowState Msg lim)} {i j : HostInput Msg Unit} (h : TodoAlike a b i j) (fine : Harmless i) :
    TodoAlike s t i j := by
  cases h with
  | same => exact .easy _ fine.event fine.paste
  | retry messages => exact .retry messages
  | native => exact absurd rfl (fine.event _)
  | pasted => exact absurd rfl (fine.paste _ _)

/-- If a turn takes no message and leaves none of its input, the input brought none, or the limits let none through. -/
private theorem Fit.stuck [Unicode.LineEndsAlone] (fit : Fit m) {o : Owner} {i : HostInput Msg Unit} {w : WindowState Msg lim}
    (here : m.state.windows[o]? = some w) (waits : (o,i) ∈ m.todo)
    (nothing : (taken profile account check (m.single w) i m.drive).processed = [])
    (none_ : (intake profile account check (m.single w) i).retry = []) : i.unread = [] ∨ m.state.model.secret = .empty := by
  by_cases limit : lim.msgsPerFrame = 0
  · exact .inr (fit.sole.still limit)
  refine .inl ?_
  cases i with
  | retry xs =>
    obtain ⟨ready,tell⟩ := fit.routed o w here
    obtain ⟨new,adds,_⟩ := intake_adds (account := account) (check := check) (s := m.single w) profile (fit.quiet o w here)
      (fit.bare.windows o w here) (k := m.state.model.shown.field) (o := o) ⟨ready.every,ready.seated,ready.plain⟩ tell (i := .retry xs)
      trivial (fun _ => nofun) (fun _ _ => nofun)
    have order := adds.order
    rw [none_,List.append_nil] at order
    have live := fit.arrives o w _ here waits
    have session := (intake_shows profile account check (m.single w) (.retry xs)).2
    let q := (intake profile account check (m.single w) (.retry xs)).state
    change (Host.drain q).messages = [] at nothing
    have parts := (Host.drain_order q).1
    have size : (Host.drain q).items.size = min lim.msgsPerFrame q.queue.items.size := (q.queue.drain_spec lim.msgsPerFrame).1
    change xs = []
    cases first : (Host.drain q).items.toList with
    | nil =>
      have zero : (Host.drain q).items.size = 0 := by rw [← Array.length_toList,first]; rfl
      have empty : q.queue.items.toList = [] := List.length_eq_zero_iff.mp (by rw [Array.length_toList]; omega)
      have order : q.queue.items.toList = _ := order
      rw [empty] at order
      exact (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp order.symm).2).1
    | cons x rest =>
      have mem : x ∈ q.queue.items.toList := by rw [← parts,first]; exact .head _
      have mem : x ∈ (m.single w).host.queue.items.toList ++ (xs ++ new) := order ▸ mem
      have fine : Commands.live (Host.drain q).state.route.session x.owner = true := by
        change Commands.live q.route.session x.owner = true
        have : q.route.session = w.host.route.session := session
        rw [this]
        rw [← List.append_assoc] at mem
        exact (List.mem_append.mp mem).elim (live x) (adds.free x)
      unfold Host.Portion.messages at nothing
      rw [first,List.filterMap_cons,Host.Pending.deliver,ite_eq_left fine] at nothing
      cases nothing
  | _ => rfl

/-- **Rows 2 to 15 for two whole machines.** Both serve the same window. The machines are related afterwards, and the reports are alike.
The checks may differ, but both have to give the same answers to the messages of this turn. -/
theorem staged_related [Unicode.LineEndsAlone] (same : Related m n) (fit : Fit m) (fit' : Fit n)
    (answer : answers c m.state.model ((staged profile .ordinary (program account c) m).2.processed.map Prod.snd) =
      answers d n.state.model ((staged profile .ordinary (program account d) n).2.processed.map Prod.snd)) :
    Related (staged profile .ordinary (program account c) m).1 (staged profile .ordinary (program account d) n).1 ∧
      (staged profile .ordinary (program account c) m).2.Alike (Msg.Alike lim) (staged profile .ordinary (program account d) n).2 := by
  rcases same.todo.elim with ⟨none_,none'⟩ | ⟨⟨o,i⟩,⟨o',j⟩,tail,tail',todo,todo',⟨owner,input⟩,rest⟩
  · rw [staged_idle profile _ none_,staged_idle profile _ none']
    exact ⟨same,.nil,rfl⟩
  dsimp only at owner input
  subst owner
  have waits : (o,i) ∈ m.todo := by rw [todo]; exact .head _
  have waits' : (o,j) ∈ n.todo := by rw [todo']; exact .head _
  obtain ⟨v,here⟩ := Option.isSome_iff_exists.mp (fit.sole.stored _ waits)
  obtain ⟨w,there⟩ := Option.isSome_iff_exists.mp (fit'.sole.stored _ waits')
  dsimp only at here there
  have turn := staged_turn profile (program_calm account c) todo here
  have turn' := staged_turn profile (program_calm account d) todo' there
  rw [received_intake,worked_taken] at turn turn'
  have single := same.single here there
  have wins : WindowAlike v w := by
    have h := same.windows o
    rw [here,there] at h
    cases h with | some h => exact h
  rw [here,there] at input
  have inputs := input.input.reserve m.state.serial n.state.serial
  have ready := (fit.routed o v here).1
  have ready' := (fit'.routed o w there).1
  rw [← same.shown] at ready'
  have reserved {u : WindowState Msg lim} {k : Machine lim} (r : u.host.route.Ready (Held m.state.model.shown.field o)) :
      (k.single u).host.route.Ready (Held m.state.model.shown.field o) := ⟨r.every,r.seated,r.plain⟩
  have drive : n.drive = m.drive := (same.part (·.drive) fun _ _ => rfl).symm
  have second (d : String → Outcome) (o : Owner) (xs : List Msg) : ((xs.map (o,·)).map Prod.snd) = xs := by
    rw [List.map_map]; exact List.map_id _
  rw [turn.output,turn'.output] at answer
  dsimp only at answer
  rw [second c,second c] at answer
  rw [drive] at turn' answer
  obtain ⟨work,shown,secret⟩ := taken_alike profile single same.shown same.secret (fit.quiet o v here) (fit.bare.windows o v here)
    (reserved ready) (reserved ready') inputs m.drive answer
  obtain ⟨incoming,events⟩ := intake_alike (c := c) (d := d) (account := account) profile single (fit.quiet o v here)
    (fit.bare.windows o v here) (reserved ready) (reserved ready') inputs
  -- What both turns leave of the input.
  have queues : (taken profile account c (m.single v) i m.drive).state.host.queue.items.isEmpty =
      (taken profile account d (n.single w) j m.drive).state.host.queue.items.isEmpty := by
    have long := work.state.host.queue.1
    simp only [Array.length_toList] at long
    simp only [Array.isEmpty,long]
  have empties : (intake profile account c (m.single v) i).retry.isEmpty = (intake profile account d (n.single w) j).retry.isEmpty := by
    rw [Bool.eq_iff_iff,List.isEmpty_iff_length_eq_zero,List.isEmpty_iff_length_eq_zero,incoming.retry.1]
  have remains (s t : Owner → Option (WindowState Msg lim)) :
      Pairs (fun x y : Owner × HostInput Msg Unit => x.1 = y.1 ∧ TodoAlike (s x.1) (t y.1) x.2 y.2)
        (left o (intake profile account c (m.single v) i) (taken profile account c (m.single v) i m.drive).state.host)
        (left o (intake profile account d (n.single w) j) (taken profile account d (n.single w) j m.drive).state.host) := by
    unfold left
    rw [← empties,← queues]
    split
    · exact .cons ⟨rfl,.retry (incoming.retry.mono fun _ _ x => ⟨x.message,x.owner,x.animation⟩)⟩ .nil
    · split
      · exact .cons ⟨rfl,.easy _⟩ .nil
      · exact .nil
  have calm : ∀ y ∈ tail, Harmless y.2 := fun y mem => fit.sole.tail y (by rw [todo]; exact mem)
  have later : Pairs (Host.Pending.Alike (Msg.Alike lim)) (tail.flatMap (·.2.unread)) (tail'.flatMap (·.2.unread)) := unread_pairs rest
  have plain : ∀ x ∈ tail.flatMap (·.2.unread), x.message.Plain := fun x mem => by
    obtain ⟨y,own,mem⟩ := List.mem_flatMap.mp mem
    exact (calm y own).plain x mem
  have plain' := alike_plain later plain
  have brought : i.unread.length = j.unread.length := by
    cases input with
    | same => rfl
    | retry messages => exact messages.1
    | native | pasted => rfl
  have window (k : Machine lim) (q : Owner) (x : WindowState Msg lim) (out : WindowState Msg lim) (now : (k.state.windows.insert o out)[q]? = some x) :
      (o = q ∧ out = x) ∨ (o ≠ q ∧ k.state.windows[q]? = some x) := by
    rw [Std.HashMap.getElem?_insert] at now
    simp only [beq_iff_eq] at now
    split at now
    · rename_i eq; exact .inl ⟨eq,Option.some.inj now⟩
    · rename_i ne; exact .inr ⟨ne,now⟩
  have model_ (check : String → Outcome) (k : Machine lim) (u : WindowState Msg lim) (i : HostInput Msg Unit) (drive : Scheduler.Drive) :
      (taken profile account check (k.single u) i drive).state.model =
        model check k.state.model (taken profile account check (k.single u) i drive).processed := taken_model ..
  refine ⟨?_,?_⟩
  · refine ⟨by rw [turn.state,turn'.state]; exact shown,by rw [turn.state,turn'.state]; exact secret,
      by rw [turn.state,turn'.state]; exact same.declared,by rw [turn.state,turn'.state]; exact same.global,fun q => ?_,?_,?_,
      fun q x y now now' => ?_,fun declared => ?_⟩
    · rw [turn.state,turn'.state]
      dsimp only
      rw [Std.HashMap.getElem?_insert,Std.HashMap.getElem?_insert]
      split
      · exact .some (windowAlike work.state)
      · exact same.windows q
    · rw [turn.state,turn'.state]
      dsimp only
      rw [Std.HashMap.size_insert,Std.HashMap.size_insert,
        ite_eq_left (Std.HashMap.mem_iff_isSome_getElem?.mpr (by rw [here]; rfl)),
        ite_eq_left (Std.HashMap.mem_iff_isSome_getElem?.mpr (by rw [there]; rfl))]
      exact same.size
    · rw [turn.todo,turn'.todo]
      refine (remains (fun q => _) (fun q => _)).append ⟨rest.1,fun k x y a b => ?_⟩
      obtain ⟨owner,one⟩ := rest.2 k x y a b
      exact ⟨owner,one.other (calm x (List.mem_of_getElem? a))⟩
    · rw [settled_level,settled_level,turn.todo,turn'.todo,List.flatMap_append,List.flatMap_append,left_unread,left_unread]
      rw [turn.state] at now ⊢
      rw [turn'.state] at now' ⊢
      dsimp only at now now' ⊢
      rcases window m q x _ now with ⟨rfl,rfl⟩ | ⟨ne,now⟩
      · rcases window n o y _ now' with ⟨_,rfl⟩ | ⟨ne,_⟩
        · have before := same.settled o v w here there
          rw [settled_level,settled_level,todo,todo',List.flatMap_cons,List.flatMap_cons] at before
          refine turned_level profile single same.shown (fit.quiet o v here) (fit.bare.windows o v here) (reserved ready) (reserved ready')
            (fit.vowed o v here) (fit'.vowed o w there)
            (fit.routed o v here).2 (fit'.routed o w there).2 inputs ?_ later plain (fit.arrives o v i here waits)
            (fit.timely o v i here waits) (fit.current o v i here waits) (fit'.current o w j there waits') before m.drive
          rcases fit.kept o v i here waits with stays | ⟨event,shows⟩
          · exact .inl stays
          · rcases fit'.kept o w j there waits' with stays | ⟨_,shows'⟩
            · exact .inl ((kept_alike single inputs).mpr stays)
            · exact .inr ⟨event,⟨shows.idle,shows.told⟩,⟨shows'.idle,shows'.told⟩⟩
        · exact absurd rfl ne
      · rcases window n q y _ now' with ⟨eq,_⟩ | ⟨_,now'⟩
        · exact absurd eq ne
        have twins : WindowAlike x y := by
          have h := same.windows q
          rw [now,now'] at h
          cases h with | some h => exact h
        cases some_ : x.host.route.editor with
        | none =>
          have none' : y.host.route.editor = none := by
            have h := twins.host.route.editor
            rw [some_] at h
            cases other : y.host.route.editor <;> rw [other] at h <;> first | rfl | cases h
          unfold level
          rw [some_,none']; rfl
        | some editor =>
          have some' : y.host.route.editor.isSome = true := by
            have h := twins.host.route.editor
            rw [some_] at h
            cases other : y.host.route.editor <;> rw [other] at h <;> first | rfl | cases h
          obtain ⟨open_,main⟩ := fit.editor now (by rw [some_]; rfl)
          obtain ⟨open',_⟩ := fit'.editor now' some'
          have apart {k : Machine lim} (open_ : k.state.roster.live q = true) : k.state.roster.live o = false ∨ o.key ≠ .main := by
            by_cases key : o.key = .main
            · refine .inl (Bool.eq_false_iff.mpr fun live => ne (live_unique live open_ (key.trans main.symm)))
            · exact .inr key
          obtain ⟨_,retry,took⟩ := fit.plain (profile := profile) (account := account) (check := c) todo here (apart open_)
          obtain ⟨_,retry',took'⟩ := fit'.plain (profile := profile) (account := account) (check := d) todo' there (apart open')
          rw [drive] at took'
          have before := same.settled q x y now now'
          rw [settled_level,settled_level,todo,todo',List.flatMap_cons,List.flatMap_cons] at before
          rw [model_,model_]
          refine level_other twins.host.route.editor twins.host.queue.1 work.processed.1 brought incoming.retry.1 later.1
            ⟨fun z mem => ?_,took⟩ ⟨fun z mem => ?_,took'⟩ (fun nothing none_ => ?_) before
          · rcases List.mem_append.mp mem with mem | mem
            · exact fit.sole.queues q x now (fun y head own => by rw [todo] at head; cases head; exact absurd own ne) z mem
            · exact (List.mem_append.mp mem).elim (retry z) (plain z)
          · rcases List.mem_append.mp mem with mem | mem
            · exact fit'.sole.queues q y now' (fun y head own => by rw [todo'] at head; cases head; exact absurd own ne) z mem
            · exact (List.mem_append.mp mem).elim (retry' z) (plain' z)
          · have nothing' : (taken profile account d (n.single w) j n.drive).processed = [] := by
              rw [drive]; exact List.length_eq_zero_iff.mp (by rw [← work.processed.1,nothing]; rfl)
            have none' : (intake profile account d (n.single w) j).retry = [] :=
              List.length_eq_zero_iff.mp (by rw [← incoming.retry.1,none_]; rfl)
            rcases fit.stuck here waits nothing none_ with none_ | empty
            · exact .inl none_
            · rcases fit'.stuck there waits' nothing' none' with none_ | empty'
              · exact .inl (List.length_eq_zero_iff.mp (by rw [brought,none_]; rfl))
              · exact .inr ⟨empty,empty'⟩
    · have base := same.rest declared
      have serial := congrArg (fun a => a.issued) (work.state.host.route.part (·.activation))
      have nothing : (taken profile account c (m.single v) i m.drive).processed.isEmpty =
          (taken profile account d (n.single w) j m.drive).processed.isEmpty := by
        rw [Bool.eq_iff_iff,List.isEmpty_iff_length_eq_zero,List.isEmpty_iff_length_eq_zero,work.processed.1]
      refine Machine.same ?_ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · change ({(Windows.History.staged profile .ordinary (program account c) m).1.state with
            model := {},declared,windows := ∅,global := {}} : Windows.State Model Msg lim) =
          {(Windows.History.staged profile .ordinary (program account d) n).1.state with model := {},declared,windows := ∅,global := {}}
        rw [turn.state,turn'.state]
        dsimp only
        rw [serial]
        exact congrArg (fun k : Machine lim => {k.state with
          serial := (taken profile account d (n.single w) j m.drive).state.host.route.activation.issued}) base
      · exact turn.pending.trans ((same.part (·.pending) fun _ _ => rfl).trans turn'.pending.symm)
      · refine turn.staged.trans (Eq.trans ?_ turn'.staged.symm)
        rw [show m.staged = n.staged from same.part (·.staged) fun _ _ => rfl]
        unfold Host.Output.writes
        rw [incoming.clips]
      · refine turn.changed.trans (Eq.trans ?_ turn'.changed.symm)
        rw [show m.changed = n.changed from same.part (·.changed) fun _ _ => rfl,nothing]
      · exact turn.reopen.trans ((same.part (·.reopen) fun _ _ => rfl).trans turn'.reopen.symm)
      · exact turn.added.trans ((same.part (·.added) fun _ _ => rfl).trans turn'.added.symm)
      · exact turn.serialize.trans ((same.part (·.serializeClipboard) fun _ _ => rfl).trans turn'.serialize.symm)
      · exact turn.clipboard.trans ((same.part (·.clipboard) fun _ _ => rfl).trans turn'.clipboard.symm)
      · exact turn.drive.trans ((same.part (·.drive) fun _ _ => rfl).trans turn'.drive.symm)
      · exact turn.pointed.trans ((same.part (·.pointed) fun _ _ => rfl).trans turn'.pointed.symm)
      · refine turn.pastes.trans (Eq.trans ?_ turn'.pastes.symm)
        rw [show m.pastes = n.pastes from same.part (·.pastes) fun _ _ => rfl]
        unfold Host.Output.reads
        rw [incoming.clips]
      · exact turn.scope.trans ((same.part (·.scope) fun _ _ => rfl).trans turn'.scope.symm)
  · rw [turn.output,turn'.output]
    refine ⟨work.processed.map fun _ _ h => ⟨rfl,h⟩,?_⟩
    dsimp only
    rw [incoming.errors,incoming.refused,work.errors,work.refused]

private theorem chosen_run [Unicode.LineEndsAlone] {cfg : Runtime.Config Msg lim} {serialize : Bool} (quiet : Quiet lim cfg.host)
    {entries : List (Entry Model Msg Empty Unit lim)}
    (run : History.Run profile (program account check) cfg .ordinary serialize m entries) (brings : ∀ e ∈ entries, Brings e) : Chose m := by
  induction run with
  | @start n out ok =>
    rw [launch_seed] at ok
    cases found : seed (program account check) cfg serialize with
    | error err => rw [found] at ok; contradiction
    | ok first =>
      rw [found] at ok
      have turn : proceed profile (program account check) first .ordinary = (n,out) := Except.ok.inj ok
      have := (Chose.seed found).proceed (fun no => absurd (seed_waits found ⟨.main,0⟩ 0).2 no) profile .ordinary (program account check)
      rwa [turn] at this
  | step before ok ih =>
    have old := fun e mem => brings e (List.mem_append_left _ mem)
    obtain ⟨rest,t,errors,_,accepted,turn,_⟩ := advance_accepted ok
    have bare := (Reached.accepted before old rest accepted (brings _ (List.mem_append_right _ (.head _)))).bare quiet
    have := ((ih old).accept accepted).proceed (fun _ => bare.windows) profile .ordinary (program account check)
    rwa [turn] at this
  | resume before ok ih =>
    have old := fun e mem => brings e (List.mem_append_left _ mem)
    have := (ih old).proceed (fun _ => ((Reached.run before old).bare quiet).windows) profile .ordinary (program account check)
    rwa [ok] at this
  | host _ between ih => exact (ih fun e mem => brings e (List.mem_append_left _ mem)).between between
  | rejected _ _ ih => exact ih fun e mem => brings e (List.mem_append_left _ mem)

/-- **The command that a held protected button keeps is no edit of the password**, in every run. -/
theorem Reached.vowed [Unicode.LineEndsAlone] {cfg : Runtime.Config Msg lim} {serialize : Bool} (quiet : Quiet lim cfg.host)
    (h : Reached profile account check cfg serialize m) {o : Owner} {w : WindowState Msg lim} (here : m.state.windows[o]? = some w) :
    w.host.route.Vowed Msg.Plain := by
  have chosen : Chose m := by
    cases h with
    | run run brings => exact chosen_run quiet run brings
    | accepted run brings _ accepted _ => exact (chosen_run quiet run brings).accept accepted
  intro held f token kept
  obtain ⟨x,ref,found⟩ := chosen o w here held f kept
  rw [h.settings.2 o w here] at found
  exact quiet.table x ref f token found

/-- **Every run gives what a turn asks for.** -/
theorem Reached.fit [Unicode.LineEndsAlone] {cfg : Runtime.Config Msg lim} {serialize : Bool} (quiet : Quiet lim cfg.host)
    (h : Reached profile account check cfg serialize m) : Fit m where
  bare := h.bare quiet
  routed := h.routed quiet
  quiet o w here := by rw [h.settings.2 o w here]; exact quiet
  held := h.held quiet
  arrives _ _ _ here waits := h.arrives quiet here waits
  timely _ _ _ here waits := h.timely quiet here waits
  current _ _ _ here waits := h.current quiet here waits
  kept _ _ _ here waits := h.shown quiet here waits
  vowed _ _ here := h.vowed quiet here
  tame := h.tame quiet
  sole := h.sole quiet

end LeanGtk.Login
