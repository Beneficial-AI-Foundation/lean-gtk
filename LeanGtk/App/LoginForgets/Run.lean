import LeanGtk.App.LoginForgets
import LeanGtk.App.LoginTrace
import LeanGtk.App.LoginLogout

/-! # After a logout no window has a text of the password, in every run (Plan.md §4.9 X-6, §4.11 C-5, review/PLAN.md §4c)

`App/LoginForgets.lean` says what one publication does to one window. Here is the way from the call that took the logout to the next
time that the machine waits for an input (`Leaving`).

No running code uses this module. -/

namespace LeanGtk.Login
open WindowRoster Windows Windows.History

variable {lim : Limits} {account : String} {check : String → Outcome} {profile : Option Restricted.Profile}
  {cfg : Runtime.Config Msg lim} {serialize : Bool} {m : Machine lim} {entries : List (Entry Model Msg Empty Unit lim)}

/-! ## An input -/

/-- **An input changes no view.** An editor goes on, or a new one is for a field that is alive. An input without an event changes
nothing of the router. -/
theorem staged_view {o : Owner} {w : WindowState Msg lim}
    (here : (staged profile .ordinary (program account check) m).1.state.windows[o]? = some w) :
    ∃ v, m.state.windows[o]? = some v ∧ (∀ k, Upto k v → Upto k w) ∧
      ((∀ y ∈ m.todo, y.2 = .pump ∨ ∃ xs, y.2 = .retry xs) → Clean v → Clean w) := by
  obtain ⟨v,there,served,_⟩ := staged_back (profile := profile) (mode := .ordinary) (p := program account check) m o w here
  suffices same : w.host.route.root = v.host.route.root ∧ Redrawn v.tree w.tree ∧ w.host.route.session = v.host.route.session ∧
      ((∀ y ∈ m.todo, y.2 = .pump ∨ ∃ xs, y.2 = .retry xs) → w.host.route.editor = v.host.route.editor) by
    refine ⟨v,there,fun k before => before.keep same.1 same.2.1 same.2.2.1 fun ed new => ?_,fun quiet clean => ?_⟩
    · exact (served.marks.2 ed new).imp (fun ⟨old,at_,owner,_⟩ => ⟨old,at_,owner⟩) (·.2)
    · exact ⟨by rw [same.1]; exact clean.root,same.2.1.each clean.tree,by rw [same.2.2.2 quiet]; exact clean.editor⟩
  cases todo : m.todo with
  | nil => rw [staged_idle profile _ todo] at here; cases there.symm.trans here; exact ⟨rfl,.refl _,rfl,fun _ => rfl⟩
  | cons y tail =>
    obtain ⟨q,i⟩ := y
    cases stored : m.state.windows[q]? with
    | none => rw [staged_gone profile _ todo stored] at here; cases there.symm.trans here; exact ⟨rfl,.refl _,rfl,fun _ => rfl⟩
    | some u =>
      have turn := staged_turn profile (program_calm account check) todo stored
      rw [turn.state] at here
      dsimp only at here
      rw [Std.HashMap.getElem?_insert] at here
      split at here
      · rename_i eq
        cases eq_of_beq eq
        cases stored.symm.trans there
        cases here
        have shows := received_shows profile (program account check) (m.single v) i
        refine ⟨shows.1,.scroll ..,shows.2,fun quiet => ?_⟩
        change (received profile (program account check) (m.single v) i).state.route.editor = _
        rcases quiet _ (.head _) with eq | ⟨xs,eq⟩ <;> dsimp only at eq <;> subst eq <;> cases profile
        any_goals rfl
        all_goals
          unfold received Restricted.cutInput
          dsimp only
          split
          · rfl
          · rename_i no
            unfold Restricted.deniedCut? at no
            split at no <;> cases no
      · cases there.symm.trans here; exact ⟨rfl,.refl _,rfl,fun _ => rfl⟩

/-- What an input leaves of the rest of the machine. -/
theorem staged_rest [Unicode.LineEndsAlone] {k : Nat} (every : m.Every (Held k) (Sent k)) :
    let r := staged profile .ordinary (program account check) m
    r.1.state.cfg = m.state.cfg ∧ r.1.state.declared = m.state.declared ∧ r.1.state.stopping = m.state.stopping ∧ r.1.reopen = m.reopen ∧ r.1.clipboard = m.clipboard ∧
      r.1.state.model = (program account check).after m.state.model (r.2.processed.map Prod.snd) ∧
      (r.1.changed = true ∨ r.1.changed = m.changed ∧ r.2.processed = []) := by
  intro r
  have model : r.1.state.model = _ := (stage_every (p := program account check)
    ⟨fun _ _ _ _ _ mem => (by cases mem),fun _ _ _ _ eq => (by cases eq)⟩ (fun _ _ h => h.gives) every profile).2.2
  suffices all : r.1.state.cfg = m.state.cfg ∧ r.1.state.declared = m.state.declared ∧ r.1.state.stopping = m.state.stopping ∧ r.1.reopen = m.reopen ∧
      r.1.clipboard = m.clipboard ∧ (r.1.changed = true ∨ r.1.changed = m.changed ∧ r.2.processed = []) from
    ⟨all.1,all.2.1,all.2.2.1,all.2.2.2.1,all.2.2.2.2.1,model,all.2.2.2.2.2⟩
  unfold r
  cases todo : m.todo with
  | nil => rw [staged_idle profile _ todo]; exact ⟨rfl,rfl,rfl,rfl,rfl,.inr ⟨rfl,rfl⟩⟩
  | cons y tail =>
    obtain ⟨q,i⟩ := y
    cases stored : m.state.windows[q]? with
    | none => rw [staged_gone profile _ todo stored]; exact ⟨rfl,rfl,rfl,rfl,rfl,.inr ⟨rfl,rfl⟩⟩
    | some u =>
      have turn := staged_turn profile (program_calm account check) todo stored
      refine ⟨by rw [turn.state],by rw [turn.state],by rw [turn.state],turn.reopen,turn.clipboard,?_⟩
      rw [turn.changed,turn.output]
      cases (worked profile (program account check) m u i).processed with
      | nil => exact .inr ⟨by simp,rfl⟩
      | cons => exact .inl (by simp)

/-- **What waits is left from a publication**, and brings no edit of the password. -/
structure Settling (m : Machine lim) : Prop where
  todo : ∀ y ∈ m.todo, y.2 = .pump ∨ ∃ xs, y.2 = .retry xs ∧ ∀ x ∈ xs, x.message.Plain
  queues : ∀ (o : Owner) w, m.state.windows[o]? = some w → ∀ x ∈ w.host.queue.items.toList, x.message.Plain

/-- So it is until the next event. -/
theorem Settling.staged [Unicode.LineEndsAlone] (h : Settling m) (bare : Bare m) (routed : Routed m)
    (quiet : ∀ (o : Owner) w, m.state.windows[o]? = some w → Quiet lim w.cfg.host) :
    let r := staged profile .ordinary (program account check) m
    Settling r.1 ∧ ∀ msg ∈ r.2.processed.map Prod.snd, msg.Plain := by
  intro r
  unfold r
  cases todo : m.todo with
  | nil => rw [staged_idle profile _ todo]; exact ⟨h,fun _ no => by cases no⟩
  | cons y tail =>
    obtain ⟨o,i⟩ := y
    have rest : ∀ y ∈ tail, y.2 = .pump ∨ ∃ xs, y.2 = .retry xs ∧ ∀ x ∈ xs, x.message.Plain :=
      fun y mem => h.todo y (by rw [todo]; exact .tail _ mem)
    cases stored : m.state.windows[o]? with
    | none => rw [staged_gone profile _ todo stored]; exact ⟨⟨rest,h.queues⟩,fun _ no => by cases no⟩
    | some w =>
      have turn := staged_turn profile (program_calm account check) todo stored
      rw [received_intake,worked_taken] at turn
      obtain ⟨ready,tell⟩ := routed o w stored
      have harmless : Harmless i ∧ Kept w.host i := by
        rcases h.todo (o,i) (by rw [todo]; exact .head _) with eq | ⟨xs,eq,plain⟩ <;> dsimp only at eq <;> subst eq
        · exact ⟨⟨fun _ => nofun,fun _ _ => nofun,fun _ no => by cases no⟩,trivial⟩
        · exact ⟨⟨fun _ => nofun,fun _ _ => nofun,plain⟩,trivial⟩
      obtain ⟨new,adds,calm⟩ := intake_adds (account := account) (check := check) (s := m.single w) profile (quiet o w stored)
        (bare.windows o w stored) (k := m.state.model.shown.field) (o := o) ⟨ready.every,ready.seated,ready.plain⟩ tell harmless.2
        harmless.1.event harmless.1.paste
      have all : ∀ x ∈ (intake profile account check (m.single w) i).state.queue.items.toList ++
          (intake profile account check (m.single w) i).retry, x.message.Plain := by
        intro x mem
        rw [adds.order] at mem
        rcases List.mem_append.mp mem with mem | mem
        · exact h.queues o w stored x mem
        · exact (List.mem_append.mp mem).elim (harmless.1.plain x) (calm x)
      refine ⟨⟨fun y mem => ?_,fun q v here x mem => ?_⟩,fun msg mem => ?_⟩
      · rw [turn.todo] at mem
        rcases List.mem_append.mp mem with mem | mem
        · rcases left_cases (o := o) (out := intake profile account check (m.single w) i)
            (h := (taken profile account check (m.single w) i m.drive).state.host) with eq | ⟨_,eq⟩ | ⟨_,_,eq⟩ <;> rw [eq] at mem
          · cases List.mem_singleton.mp mem
            exact .inr ⟨_,rfl,fun x mem => all x (List.mem_append_right _ mem)⟩
          · cases List.mem_singleton.mp mem; exact .inl rfl
          · cases mem
        · exact rest y mem
      · rw [turn.state] at here
        dsimp only at here
        rw [Std.HashMap.getElem?_insert] at here
        split at here
        · cases here; exact all x (List.mem_append_left _ (taken_queue (drive := m.drive) x mem))
        · exact h.queues q v here x mem
      · rw [turn.output] at mem
        simp only [List.map_map,Function.comp_def,List.map_id'] at mem
        exact taken_plain (fun x mem => all x (List.mem_append_left _ mem)) msg mem

/-- Messages of old fields bring no text to a later one. -/
private theorem after_old {k : Nat} (msgs : List Msg) (old : ∀ msg ∈ msgs, ∀ field s, msg = .typed field s → field ≤ k) {m : Model}
    (h : m.shown.field ≤ k ∨ m.secret = .empty) :
    ((program account check).after m msgs).shown.field ≤ k ∨ ((program account check).after m msgs).secret = .empty := by
  induction msgs generalizing m with
  | nil => exact h
  | cons x xs ih =>
    refine ih (fun msg mem => old msg (.tail _ mem)) (m := step check x m) ?_
    cases x with
    | typed field s =>
      have small := old _ (.head _) field s rfl
      simp only [step]
      split
      · rename_i here; exact .inl (here.2 ▸ small)
      · exact h
    | submit => simp only [step]; split <;> exact .inr rfl
    | act => exact .inr rfl

/-! ## From the logout to the next input -/

/-- **What the machine is on the way**, if the field of the program had the number `k` when the call began. Before the first
publication everything is from fields up to `k`, and if the program has a later one, the declaration waits for it (`changed`).
Afterwards nothing that waits brings a text. And as soon as the program is back at the start with a later field, and has declared
this, no window has a text. -/
structure Leaving (account : String) (k : Nat) (m : Machine lim) : Prop where
  secret : m.state.model.shown.field ≤ k ∨ m.state.model.secret = .empty
  declared : ∃ old : Model, (∀ x ∈ m.state.declared.windows, ∀ o : Owner, o.key = x.key → Declares account old o x) ∧
    (old.shown.field ≤ k ∨ old.secret = .empty)
  views : ∀ (o : Owner) w, m.state.windows[o]? = some w → Upto k w ∨ Clean w
  time :
    ((∃ a old, a ≤ k ∧ ({m with state.declared := old} : Machine lim).Every (Held a) (Sent a)) ∧
      (∀ (o : Owner) w, m.state.windows[o]? = some w → Upto k w) ∧ (m.reopen = [] ∨ m.todo = [] ∧ m.state.model.shown.field ≤ k) ∧
      (m.state.model.shown.field ≤ k ∨ m.changed = true)) ∨
    (Settling m ∧ m.reopen = [] ∧ (k < m.state.model.shown.field → m.state.model.shown = {field := m.state.model.shown.field} →
      m.changed = false → m.state.stopping = false → (∀ (o : Owner) w, m.state.windows[o]? = some w → Clean w) ∧
        ∀ x ∈ m.state.declared.windows, ∀ n ∈ x.content.nodes, n.Each (Nature.Tells "")))

/-- An input and its messages. -/
theorem Leaving.staged [Unicode.LineEndsAlone] {k : Nat} (h : Leaving account k m) (bare : Bare m) (routed : Routed m)
    (quiet : ∀ (o : Owner) w, m.state.windows[o]? = some w → Quiet lim w.cfg.host)
    (held : ∃ a old, ({m with state.declared := old} : Machine lim).Every (Held a) (Sent a)) :
    Leaving account k (staged profile .ordinary (program account check) m).1 := by
  have facts {a : Nat} {old : WindowSet Msg} (every : ({m with state.declared := old} : Machine lim).Every (Held a) (Sent a)) :=
    staged_rest (profile := profile) (account := account) (check := check) every
  have back := fun o w here => staged_view (profile := profile) (account := account) (check := check) (m := m) (o := o) (w := w) here
  have swap := fun old => staged_declared profile (program account check) m old
  obtain ⟨a₀,old₀,every₀⟩ := held
  have rest := facts every₀
  rw [swap] at rest
  dsimp only at rest
  have kept : (Windows.History.staged profile .ordinary (program account check) m).1.state.declared = m.state.declared :=
    congrArg (fun r => r.1.state.declared) (swap m.state.declared)
  obtain ⟨_,_,stop,reopen,_,model,changed⟩ := rest
  rcases h.time with ⟨⟨a,old,few,every⟩,upto,open_,late⟩ | ⟨settling,open_,done⟩
  · have stage : (Windows.History.staged profile .ordinary (program account check) {m with state.declared := old}).1.Every (Held a) (Sent a) ∧
        (∀ x ∈ (Windows.History.staged profile .ordinary (program account check) {m with state.declared := old}).2.processed, Sent a x.1 x.2) ∧ _ :=
      stage_every (p := program account check)
        ⟨fun _ _ _ _ _ mem => (by cases mem),fun _ _ _ _ eq => (by cases eq)⟩ (fun _ _ h => h.gives) every profile
    rw [swap] at stage
    have upto' := fun o w here => (back o w here).elim fun v x => x.2.1 k (upto o v x.1)
    refine ⟨?_,by rw [kept]; exact h.declared,fun o w here => .inl (upto' o w here),.inl ⟨⟨a,old,few,stage.1⟩,upto',?_,?_⟩⟩
    · rw [model]
      refine after_old _ (fun msg mem field s eq => ?_) h.secret
      obtain ⟨y,there,rfl⟩ := List.mem_map.mp mem
      exact Nat.le_trans (stage.2.1 y there field s eq).2 few
    · rcases open_ with none_ | ⟨none_,small⟩
      · exact .inl (reopen.trans none_)
      · rw [staged_idle profile _ none_]; exact .inr ⟨none_,small⟩
    · rcases changed with yes | ⟨same,none_⟩
      · exact .inr yes
      · rw [model,none_,same]; exact late
  · obtain ⟨next,plain⟩ := settling.staged (profile := profile) (account := account) (check := check) bare routed quiet
    have pumps : ∀ y ∈ m.todo, y.2 = .pump ∨ ∃ xs, y.2 = .retry xs := fun y mem => (settling.todo y mem).imp_right fun ⟨xs,eq,_⟩ => ⟨xs,eq⟩
    refine ⟨?_,by rw [kept]; exact h.declared,fun o w here => ?_,.inr ⟨next,reopen.trans open_,?_⟩⟩
    · rw [model]
      exact after_old _ (fun msg mem field s eq => absurd eq (plain msg mem field s)) h.secret
    · obtain ⟨v,there,upto,clean⟩ := back o w here
      exact (h.views o v there).imp (upto k) (clean pumps)
    · rcases changed with yes | ⟨same,none_⟩
      · intro _ _ no; rw [yes] at no; cases no
      · rw [model,none_,same,kept,stop]
        intro later shown quiet run
        obtain ⟨clean,tells⟩ := done later shown quiet run
        exact ⟨fun o w here => (back o w here).elim fun v x => x.2.2 pumps (clean o v x.1),tells⟩

/-- The windows that the program declares, whatever its model is. -/
def Both (m : Machine lim) : Prop := m.state.declared.windows.map WindowSpec.key = [.main,statusKey]

private theorem windows_keys {n : Model} {scale : Scale} {ws : WindowSet Msg} (ok : (program account check).windows n lim scale = .ok ws) :
    ws.windows.map WindowSpec.key = [.main,statusKey] := by
  rw [Scene.checked_windows ok]; rfl

/-- **If the model can be declared, the declaration is accepted**: no window has to be opened for it. -/
theorem accepted_declaration {t : Machine lim} (changed : t.changed = true) (run : t.state.stopping = false) (reopen : t.reopen = [])
    (accounts : t.state.roster.Accounts t.state.declared) (both : Both t)
    (full : ∀ o : Owner, t.state.roster.live o = true → (t.state.windows[o]?).isSome = true)
    (ok : ∃ ws, (program account check).windows t.state.model lim t.state.cfg.context.scale = .ok ws) :
    refused (program account check) t = false := by
  obtain ⟨ws,ok⟩ := ok
  have accounts : t.state.roster.Accounts ws := by
    intro w mem
    have key : w.key ∈ t.state.declared.windows.map WindowSpec.key := by
      rw [both,← windows_keys ok]; exact List.mem_map_of_mem mem
    obtain ⟨v,there,eq⟩ := List.mem_map.mp key
    rw [← eq]; exact accounts v there
  have all {α β : Type} {f : α → Result β} : ∀ {xs : List α}, (∀ x ∈ xs, ∃ y, f x = .ok y) → ∃ ys, xs.mapM f = .ok ys := by
    intro xs
    induction xs with
    | nil => exact fun _ => ⟨[],rfl⟩
    | cons x xs ih =>
      intro each
      obtain ⟨y,one⟩ := each x (.head _)
      obtain ⟨ys,rest⟩ := ih fun z mem => each z (.tail _ mem)
      exact ⟨y :: ys,by rw [List.mapM_cons,one,rest]; rfl⟩
  obtain ⟨live,opened⟩ := all (f := fun slot : Slot Msg =>
      (t.state.windows[slot.owner]?.elim (newborn t.state slot.window.options) .ok).map (slot,·)) (xs := (change t.state ws t.reopen).slots) (by
    intro slot mem
    unfold change at mem
    rw [run,reopen] at mem
    have before := accounts.before rfl (slot_live _ _ _ slot mem)
    obtain ⟨w,there⟩ := Option.isSome_iff_exists.mp (full _ before)
    exact ⟨(slot,w),by rw [there]; rfl⟩)
  unfold refused
  rw [selection_eq,changed,run,ok]
  simp only [Bool.not_false,Bool.and_self,↓reduceIte,bind,Except.bind]
  rw [opened]
  simp only [pure,Except.pure,Option.isSome_none]

/-- **A publication.** After it nothing that waits brings a text, and if it declares the state after a logout, no window has one. -/
theorem Leaving.published {k : Nat} {t : Machine lim} (h : Leaving account k t) (out : Output Msg Empty) (busy : publicationIdle t = false)
    (waits : t.waiting = []) (accounts : t.state.roster.Accounts t.state.declared) (both : Both t) (quiet : Quiet lim t.state.cfg.host)
    (full : ∀ o : Owner, t.state.roster.live o = true → (t.state.windows[o]?).isSome = true)
    (idle : ∀ (o : Owner) w, t.state.windows[o]? = some w → w.host.queue.items = #[])
    (seats : ∀ x ∈ (selection (program account check) t).2.2.1.toList, x.2.host.route.Seated)
    (settles : Settling (publication profile .ordinary (program account check) t out).1)
    (fine : ∀ old, ∃ ws, (program account check).windows (step check (.act .signOut) old) lim t.state.cfg.context.scale = .ok ws) :
    Leaving account k (publication profile .ordinary (program account check) t out).1 := by
  have leaves := publication_leaves profile .ordinary (program account check) t out busy
  have windows := (published_open profile (program account check) t out busy).2
  have declared' := leaves.2.2.2.2.1
  have model := leaves.2.2.2.2.2.1
  have source := (selection_declared (program account check) t).1
  have key := (selection_apart (program account check) t).2
  have exact_ := (selection_exact (program account check) t).2
  -- The declaration after it.
  obtain ⟨old,declares,small⟩ : ∃ old : Model, (∀ x ∈ (selection (program account check) t).1.windows, ∀ o : Owner, o.key = x.key →
      Declares account old o x) ∧ (old.shown.field ≤ k ∨ old.secret = .empty) := by
    split at exact_
    · exact ⟨_,declares_checked exact_,h.secret⟩
    · rw [exact_]; exact h.declared
  have gone (o : Owner) (v) (gone : departure? t.state.windows o = some v) : Clean v := by
    obtain ⟨w,_,rfl,_⟩ := departure_ledger _ _ _ gone
    refine ⟨fun r h => (nomatch (shutdown_blank w).symm.trans h),fun _ h => (nomatch (show none = some _ from h)),fun ed h => ?_⟩
    exact nomatch (show (Runtime.shutdown w).state.host.route.editor = none from Host.close_editor ..).symm.trans h
  have before (x) (mem : x ∈ (selection (program account check) t).2.2.1.toList) : Upto k x.2 ∨ Clean x.2 := by
    rcases selection_unused _ t x mem with stored | ⟨_,_,_,root,_,every⟩
    · exact h.views _ _ stored
    · refine .inl (.inl ⟨root,?_⟩)
      cases tree : x.2.tree with
      | none => rfl
      | some r => exact ((every (fun _ => False) (Sent 0 ⟨.main,0⟩) (quiet.gives 0 _)).2.1 r tree).own.elim
  have calm (x) (mem : x ∈ (selection (program account check) t).2.2.1.toList) : x.2.host.queue.items = #[] := by
    rcases selection_unused _ t x mem with stored | ⟨_,none_⟩
    · exact idle _ _ stored
    · exact none_.2.1
  have made (x) (mem : x ∈ (selection (program account check) t).2.2.1.toList) := declares _ (source x mem) _ (key x mem).symm
  refine ⟨by rw [model]; exact h.secret,⟨old,by rw [declared']; exact declares,small⟩,fun o v here => ?_,.inr ⟨settles,?_,?_⟩⟩
  · rcases windows o v here with ⟨x,found,rfl⟩ | ⟨_,closed⟩
    · have mem := (paintedSlot_mem found).1
      cases pub : (post .ordinary (program account check) t x).published with
      | false => exact (before x mem).imp ((slot_same pub).1 k) (slot_same pub).2
      | true =>
        by_cases few : old.shown.field ≤ k
        · exact .inl (slot_upto pub (made x mem) few)
        · refine .inr (slot_new pub (made x mem) ((before x mem).imp_left fun upto => ⟨upto,seats x mem,by omega⟩) ?_)
          have given := (made x mem).tells
          rwa [small.resolve_left few,show Secret.fieldText .empty = "" from rfl] at given
    · exact .inr (gone o v closed)
  · rw [publication_whole profile .ordinary _ t out waits busy]
  · intro later shown _ run
    rw [model] at later shown
    have on : t.state.stopping = false := by
      rw [publication_whole profile .ordinary _ t out waits busy] at run
      exact (Bool.or_eq_false_iff.mp run).1
    rw [declared']
    suffices all : (∀ x ∈ (selection (program account check) t).2.2.1.toList, Clean (post .ordinary (program account check) t x).state) ∧
        ∀ x ∈ (selection (program account check) t).1.windows, ∀ n ∈ x.content.nodes, n.Each (Nature.Tells "") by
      refine ⟨fun o v here => ?_,all.2⟩
      rcases windows o v here with ⟨x,found,rfl⟩ | ⟨_,closed⟩
      · exact all.1 x (paintedSlot_mem found).1
      · exact gone o v closed
    cases changed : t.changed with
    | true =>
      have empty := h.secret.resolve_left (by omega)
      have state : t.state.model = step check (.act .signOut) {shown := {field := t.state.model.shown.field-1}} := by
        rw [signOut_forgets]
        have : t.state.model = ⟨t.state.model.shown,t.state.model.secret⟩ := rfl
        rw [this,empty,shown]
        have : t.state.model.shown.field - 1 + 1 = t.state.model.shown.field := by omega
        dsimp only
        rw [this]
      have reopen : t.reopen = [] := by
        rcases h.time with ⟨_,_,none_ | ⟨_,few⟩,_⟩ | ⟨_,none_,_⟩
        · exact none_
        · omega
        · exact none_
      have yes := accepted_declaration (account := account) (check := check) changed on reopen accounts both full
        (by rw [state]; exact fine _)
      have none_ : (selection (program account check) t).2.2.2.isNone = true := by
        unfold refused at yes; revert yes; cases (selection (program account check) t).2.2.2 <;> simp
      rw [changed,on,none_] at exact_
      simp only [Bool.not_false,Bool.and_self,↓reduceIte] at exact_
      have now := declares_checked exact_
      have tells {o : Owner} {x : WindowSpec Msg} (d : Declares account t.state.model o x) :
          ∀ n ∈ x.content.nodes, n.Each (Nature.Tells "") := by
        have given := d.tells
        rwa [empty,show Secret.fieldText .empty = "" from rfl] at given
      refine ⟨fun x mem => ?_,fun x mem => tells (now x mem ⟨x.key,0⟩ rfl)⟩
      have own := now _ (source x mem) _ (key x mem).symm
      exact slot_forgets (before x mem) (seats x mem) (calm x mem) yes (by unfold remodelled; rw [changed,none_]; rfl) own
        (checked_valid exact_ _ (source x mem)) later (tells own)
    | false =>
      rcases h.time with ⟨_,_,_,few | yes⟩ | ⟨_,_,done⟩
      · omega
      · rw [changed] at yes; cases yes
      · obtain ⟨clean,tells⟩ := done later shown changed on
        rw [changed] at exact_
        simp only [Bool.false_and,Bool.false_eq_true,↓reduceIte] at exact_
        refine ⟨fun x mem => ?_,by rw [exact_]; exact tells⟩
        have own : Clean x.2 := by
          rcases selection_unused _ t x mem with stored | ⟨_,unused⟩
          · exact clean _ _ stored
          · rcases before x mem with (⟨root,tree⟩ | ⟨_,_,⟨root,tree⟩ | ⟨f,_,tree,_⟩⟩) | clean
            · exact .fieldless (seats x mem) (fun _ h => (nomatch root.symm.trans h)) fun _ h => (nomatch tree.symm.trans h)
            · exact .fieldless (seats x mem) root tree
            · exact ((unused.2.2.2.2 (fun _ => False) (Sent 0 ⟨.main,0⟩) (quiet.gives 0 _)).2.1 f tree).own.elim
            · exact clean
        cases pub : (post .ordinary (program account check) t x).published with
        | false => exact (slot_same pub).2 own
        | true => exact slot_new (k := k) pub (made x mem) (.inr own) (tells _ (exact_ ▸ source x mem))

/-! ## A whole budget -/

/-- What counts here is the same in both. The next one may have a paste into a field in the slot. -/
structure Moved (a b : Machine lim) : Prop where
  state : b.state = a.state
  todo : b.todo = a.todo
  waiting : b.waiting = a.waiting
  changed : b.changed = a.changed
  reopen : b.reopen = a.reopen
  clipboard : b.clipboard = a.clipboard ∨ ∃ o ticket, b.clipboard = some (o,.paste ticket)

/-- A budget is an input, and a publication after it if there is something to publish. -/
theorem budget_cases (waits : (staged profile .ordinary (program account check) m).1.waiting = []) :
    let part := (staged profile .ordinary (program account check) m).1
    let next := (proceed profile (program account check) m .ordinary).1
    Moved part next ∧ (part.busy = false → part.reopen = []) ∨ part.busy = false ∧ publicationIdle (flushed part) = false ∧
      ∃ out, Moved (publication profile .ordinary (program account check) (flushed part) out).1 next := by
  intro part next
  have last := proceed_state profile (program account check) m .ordinary
  rw [beforeOutput_whole profile _ _ waits] at last
  have clip {a : Machine lim × Output Msg Empty} (h : Scheduled a (proceed profile (program account check) m .ordinary)) : Moved a.1 next :=
    ⟨h.state,h.todo,h.waiting,h.changed,h.reopen,h.clipboard.imp_right fun ⟨_,o,ticket,_,eq⟩ => ⟨o,ticket,eq⟩⟩
  split at last
  · rename_i more
    exact .inl ⟨clip last,fun no => by rw [show part.busy = true from more] at no; cases no⟩
  · rename_i rest
    have rest : part.busy = false := by simpa using rest
    cases idle : publicationIdle (flushed part) with
    | true =>
      rw [publication_still _ _ _ _ idle] at last
      have moved := clip last
      exact .inl ⟨⟨moved.state,moved.todo,moved.waiting.trans waits.symm,moved.changed,moved.reopen,moved.clipboard⟩,
        fun _ => publicationIdle_reopen idle⟩
    | false => exact .inr ⟨rest,rfl,_,clip last⟩

theorem Leaving.move {k : Nat} {a b : Machine lim} (h : Leaving account k a) (same : Moved a b) : Leaving account k b := by
  refine ⟨by rw [same.state]; exact h.secret,by rw [same.state]; exact h.declared,by rw [same.state]; exact h.views,?_⟩
  rw [same.state,same.todo,same.changed,same.reopen]
  refine h.time.imp (fun h => ⟨?_,h.2⟩) fun h => ⟨⟨by rw [same.todo]; exact h.1.todo,by rw [same.state]; exact h.1.queues⟩,h.2⟩
  obtain ⟨n,old,few,every⟩ := h.1
  refine ⟨n,old,few,every.windows,?_,?_,every.declared,every.global,every.subscriptions,every.policies⟩
  · exact every.todo
  · change ∀ x ∈ b.waiting, _
    rw [same.waiting]; exact every.waiting

/-- What an ordinary run knows of its machine besides. -/
structure Tidy (m : Machine lim) : Prop where
  both : Both m
  views : ∀ (o : Owner) w, m.state.windows[o]? = some w → Upto m.state.model.shown.field w
  slot : ∀ x, m.clipboard = some x → ∃ ticket, x.2 = .paste ticket

/-- What a selected window is before the publication. -/
private theorem unused_upto {t : Machine lim} {k : Nat} (quiet : Quiet lim t.state.cfg.host)
    (views : ∀ (o : Owner) w, t.state.windows[o]? = some w → Upto k w) :
    ∀ x ∈ (selection (program account check) t).2.2.1.toList, Upto k x.2 := by
  intro x mem
  rcases selection_unused _ t x mem with stored | ⟨_,_,_,root,_,every⟩
  · exact views _ _ stored
  · refine .inl ⟨root,?_⟩
    cases tree : x.2.tree with
    | none => rfl
    | some r => exact ((every (fun _ => False) (Sent 0 ⟨.main,0⟩) (quiet.gives 0 _)).2.1 r tree).own.elim

/-- **A budget keeps this**, and leaves no request to open a window again. -/
theorem Tidy.budget [Unicode.LineEndsAlone] (h : Tidy m) (dated : Dated account m) (quiet : Quiet lim m.state.cfg.host)
    (waits : (Windows.History.staged profile .ordinary (program account check) m).1.waiting = [])
    (held : ∃ a old, ({m with state.declared := old} : Machine lim).Every (Held a) (Sent a)) (open_ : m.reopen = [] ∨ m.todo = []) :
    Tidy (proceed profile (program account check) m .ordinary).1 ∧ (proceed profile (program account check) m .ordinary).1.reopen = [] := by
  have swap := fun old => staged_declared profile (program account check) m old
  obtain ⟨a₀,old₀,every₀⟩ := held
  have rest := staged_rest (profile := profile) (account := account) (check := check) every₀
  rw [swap] at rest
  dsimp only at rest
  obtain ⟨settings,_,_,reopen,clip,model,_⟩ := rest
  have kept : (Windows.History.staged profile .ordinary (program account check) m).1.state.declared = m.state.declared :=
    congrArg (fun r => r.1.state.declared) (swap m.state.declared)
  have back := fun o w here => staged_view (profile := profile) (account := account) (check := check) (m := m) (o := o) (w := w) here
  have grown : m.state.model.shown.field ≤ (Windows.History.staged profile .ordinary (program account check) m).1.state.model.shown.field := by
    rw [model]; exact after_grows ..
  have input : Tidy (Windows.History.staged profile .ordinary (program account check) m).1 :=
    ⟨by unfold Both; rw [kept]; exact h.both,fun o w here => (back o w here).elim fun v x => (x.2.1 _ (h.views o v x.1)).mono grown,
      by rw [clip]; exact h.slot⟩
  have idle : m.todo = [] → (Windows.History.staged profile .ordinary (program account check) m).1.busy = false := by
    intro none_; rw [staged_idle profile _ none_]; unfold Machine.busy; rw [none_]; rfl
  obtain ⟨old,declares,le,_⟩ := dated.declared
  have le := Nat.le_trans le grown
  rw [← kept] at declares
  have move {a b : Machine lim} (h : Tidy a) (same : Moved a b) : Tidy b := by
    refine ⟨by unfold Both; rw [same.state]; exact h.both,by rw [same.state]; exact h.views,?_⟩
    rcases same.clipboard with eq | ⟨o,ticket,eq⟩ <;> rw [eq]
    · exact h.slot
    · intro x here; cases here; exact ⟨ticket,rfl⟩
  rcases budget_cases waits with ⟨same,none_⟩ | ⟨_,busy,out,same⟩
  · refine ⟨move input same,same.reopen.trans ?_⟩
    rcases open_ with yes | yes
    · exact reopen.trans yes
    · exact none_ (idle yes)
  · generalize (Windows.History.staged profile .ordinary (program account check) m).1 = part at *
    have source := (selection_declared (program account check) (flushed part)).1
    have key := (selection_apart (program account check) (flushed part)).2
    have exact_ := (selection_exact (program account check) (flushed part)).2
    have leaves := publication_leaves profile .ordinary (program account check) (flushed part) out busy
    have windows := (published_open profile (program account check) (flushed part) out busy).2
    obtain ⟨old,declares,le,both⟩ : ∃ old : Model, (∀ x ∈ (selection (program account check) (flushed part)).1.windows, ∀ o : Owner,
        o.key = x.key → Declares account old o x) ∧ old.shown.field ≤ part.state.model.shown.field ∧
        (selection (program account check) (flushed part)).1.windows.map WindowSpec.key = [.main,statusKey] := by
      split at exact_
      · exact ⟨_,declares_checked exact_,Nat.le_refl _,windows_keys exact_⟩
      · rw [exact_]; exact ⟨old,declares,le,input.both⟩
    have before := unused_upto (account := account) (check := check) (t := flushed part)
      (by change Quiet lim part.state.cfg.host; rw [settings]; exact quiet) input.views
    refine ⟨move ⟨?_,fun o v here => ?_,?_⟩ same,same.reopen.trans (by rw [publication_whole profile .ordinary _ _ out rfl busy])⟩
    · unfold Both; rw [leaves.2.2.2.2.1]; exact both
    · rw [leaves.2.2.2.2.2.1]
      rcases windows o v here with ⟨x,found,rfl⟩ | ⟨_,closed⟩
      · have mem := (paintedSlot_mem found).1
        cases pub : (post .ordinary (program account check) (flushed part) x).published with
        | false => exact (slot_same pub).1 _ (before x mem)
        | true => exact slot_upto pub (declares _ (source x mem) _ (key x mem).symm) le
      · obtain ⟨w,_,rfl,_⟩ := departure_ledger _ _ _ closed
        exact .inl ⟨shutdown_blank w,rfl⟩
    · rw [publication_whole profile .ordinary _ _ out rfl busy]; exact input.slot

/-- An accepted input. -/
theorem Tidy.accept {t : Machine lim} (h : Tidy m) {input : Windows.Input Msg Unit} {errors : List Error}
    (ok : Windows.accept m input = .ok (t,errors)) : Tidy t := by
  have same := accept_admitted ok
  refine ⟨by unfold Both; rw [same.declared]; exact h.both,fun o w here => ?_,by rw [same.clipboard]; exact h.slot⟩
  have hosts := same.host o
  have trees := same.trees o
  rw [here] at hosts trees
  obtain ⟨v,there,eq⟩ := Option.map_eq_some_iff.mp hosts.symm
  rw [there] at trees
  rw [same.model]
  have := h.views o v there
  unfold Upto at this ⊢
  dsimp only at eq
  rw [← eq,show w.tree = v.tree from Option.some.inj trees]; exact this

/-- What the host does between two budgets. -/
private theorem Tidy.between {n : Machine lim} (h : Tidy m) (none_ : m.reopen = []) {change : Change Msg lim} (step : Between m change n) :
    Tidy n ∧ n.reopen = [] := by
  have plain (state : n.state = m.state) (slot : n.clipboard = none ∨ n.clipboard = m.clipboard) : Tidy n := by
    refine ⟨by unfold Both; rw [state]; exact h.both,by rw [state]; exact h.views,fun x here => ?_⟩
    rcases slot with eq | eq
    · rw [eq] at here; cases here
    · exact h.slot x (eq ▸ here)
  cases step with
  | clipboard ok =>
    refine ⟨plain (completeClipboard_ok ok).2.1 (.inl (completeClipboard_ok ok).2.2.2),?_⟩
    rw [Machine.completeClipboard_eq] at ok
    repeat' split at ok
    all_goals first | contradiction | (cases ok; exact none_)
  | paste ok =>
    refine ⟨plain (completePaste_ok ok).2.1 (.inl (completePaste_ok ok).2.2.2.2.1),?_⟩
    rw [Machine.completePaste_eq] at ok
    repeat' split at ok
    all_goals first | contradiction | (cases ok; exact none_)
  | drop ok =>
    simp only [Machine.fileDrop,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,_,_,eq⟩ := ok
    cases eq
    exact ⟨plain rfl (.inr rfl),none_⟩
  | drive => exact ⟨plain rfl (.inr rfl),none_⟩
  | discard => exact ⟨plain rfl (.inl rfl),none_⟩
  | interrupt q =>
    refine ⟨⟨h.both,fun o w here => ?_,h.slot⟩,none_⟩
    dsimp only at here
    rw [Std.HashMap.getElem?_modify] at here
    split at here
    · rename_i eq
      cases eq_of_beq eq
      obtain ⟨v,there,rfl⟩ := Option.map_eq_some_iff.mp here
      exact h.views _ v there
    · exact h.views o w here

/-- **So it is in every run.** -/
theorem tidy_run [Unicode.LineEndsAlone] (quiet : Quiet lim cfg.host)
    (run : History.Run profile (program account check) cfg .ordinary serialize m entries) (brings : ∀ e ∈ entries, Brings e) :
    Tidy m ∧ m.reopen = [] := by
  have go {t : Machine lim} (reached : Reached profile account check cfg serialize t) (h : Tidy t) (dated : Dated account t)
      (open_ : t.reopen = [] ∨ t.todo = []) :=
    h.budget (profile := profile) (check := check) dated (by rw [reached.settings.1]; exact quiet)
      ((reached.bare quiet).staged (reached.routed quiet)).waiting (reached.held quiet) open_
  induction run with
  | @start n out ok =>
    rw [launch_seed] at ok
    cases found : seed (program account check) cfg serialize with
    | error err => rw [found] at ok; contradiction
    | ok first =>
      rw [found] at ok
      have turn : proceed profile (program account check) first .ordinary = (n,out) := Except.ok.inj ok
      obtain ⟨subs,queue,unused⟩ := seed_unused found
      obtain ⟨_,_,clip,_,_,_,waits⟩ := seed_commands found
      have todo := (seed_opened found).todo
      have settings := (seed_blank found).1
      have tidy : Tidy first := by
        refine ⟨windows_keys (seed_declared found),fun o w here => .inl ⟨(unused o w here).2.2.1,?_⟩,fun x here => by rw [clip] at here; cases here⟩
        cases tree : w.tree with
        | none => rfl
        | some r => exact (((unused o w here).2.2.2.2 (fun _ => False) (Sent 0 ⟨.main,0⟩) (quiet.gives 0 _)).2.1 r tree).own.elim
      have := tidy.budget (profile := profile) (check := check) (dated_seed found) (by rw [settings]; exact quiet)
        (by rw [staged_idle profile _ todo]; exact waits)
        ⟨0,first.state.declared,(History.seed_every (P := Held 0) (Q := Sent 0) (fun o => quiet.gives 0 o) (fun _ mem => by cases mem)
          ((tells account check).shows_ (program account check).init.1) found).1⟩ (.inr todo)
      rwa [turn] at this
  | @step before _ i next out run ok ih =>
    have old : ∀ e ∈ _,Brings e := fun e mem => brings e (List.mem_append_left _ mem)
    obtain ⟨rest,t,errors,_,accepted,turn,_⟩ := advance_accepted ok
    have none_ : before.todo = [] := by simpa [Machine.busy] using rest
    have := go (.accepted run old rest accepted (brings _ (List.mem_append_right _ (.head _)))) ((ih old).1.accept accepted)
      ((dated_run quiet run old).accept accepted) ((accept_reopen accepted).imp (·.trans (ih old).2) (·.trans none_))
    rwa [turn] at this
  | @resume before _ next out run ok ih =>
    have old : ∀ e ∈ _,Brings e := fun e mem => brings e (List.mem_append_left _ mem)
    have := go (.run run old) (ih old).1 (dated_run quiet run old) (.inl (ih old).2)
    rwa [ok] at this
  | host run between ih =>
    have h := ih fun e mem => brings e (List.mem_append_left _ mem)
    exact h.1.between h.2 between
  | rejected _ _ ih => exact ih fun e mem => brings e (List.mem_append_left _ mem)

/-! ## The way from a logout to the next input -/

/-- What a run, or an input that it has just accepted, brings besides `Reached`. -/
private theorem Reached.more [Unicode.LineEndsAlone] (quiet : Quiet lim cfg.host) (h : Reached profile account check cfg serialize m) :
    Dated account m ∧ Tidy m ∧ (m.reopen = [] ∨ m.todo = []) ∧ m.Kept ∧
      ∀ old scale, ∃ ws, (program account check).windows (step check (.act .signOut) old) lim scale = .ok ws := by
  cases h with
  | run run brings =>
    exact ⟨dated_run quiet run brings,(tidy_run quiet run brings).1,.inl (tidy_run quiet run brings).2,run.kept,logout_declared run⟩
  | accepted run brings rest accepted =>
    have none_ : _ = [] := List.isEmpty_iff.mp (by simpa [Machine.busy] using rest)
    exact ⟨(dated_run quiet run brings).accept accepted,(tidy_run quiet run brings).1.accept accepted,
      (accept_reopen accepted).imp (·.trans (tidy_run quiet run brings).2) (·.trans none_),(accept_admitted accepted).kept rest run.kept,
      logout_declared run⟩

/-- So the way begins at every call. -/
theorem Reached.leaving [Unicode.LineEndsAlone] (quiet : Quiet lim cfg.host) (h : Reached profile account check cfg serialize m) :
    Leaving account m.state.model.shown.field m := by
  obtain ⟨dated,tidy,open_,_⟩ := h.more quiet
  obtain ⟨old,declares,few,_⟩ := dated.declared
  obtain ⟨a,held,small,every⟩ := h.held_upto quiet
  exact ⟨.inl (Nat.le_refl _),⟨old,declares,.inl few⟩,fun o w here => .inl (tidy.views o w here),
    .inl ⟨⟨a,held,small,every⟩,tidy.views,open_.imp_right fun none_ => ⟨none_,Nat.le_refl _⟩,.inl (Nat.le_refl _)⟩⟩

/-- **A budget on the way.** -/
theorem Leaving.budget [Unicode.LineEndsAlone] {k : Nat} (quiet : Quiet lim cfg.host) (reached : Reached profile account check cfg serialize m)
    (h : Leaving account k m) : Leaving account k (proceed profile (program account check) m .ordinary).1 := by
  obtain ⟨dated,tidy,_,kept,fine⟩ := reached.more quiet
  have bare := reached.bare quiet
  have routed := reached.routed quiet
  have quiet' : ∀ (o : Owner) w, m.state.windows[o]? = some w → Quiet lim w.cfg.host :=
    fun o w here => by rw [reached.settings.2 o w here]; exact quiet
  have input := h.staged (profile := profile) (check := check) bare routed quiet' (reached.held quiet)
  have calm := bare.staged (account := account) (check := check) (profile := profile) routed
  rcases budget_cases calm.waiting with ⟨same,_⟩ | ⟨rest,busy,out,same⟩
  · exact input.move same
  · obtain ⟨idle,every,own,nobody,slots⟩ := reached.handed quiet kept rest
    have full := ((reached.sole quiet).staged (profile := profile) (account := account) (check := check) bare routed (reached.tame quiet) quiet').full
    have parts : (Windows.History.staged profile .ordinary (program account check) m).1.state.roster = m.state.roster ∧
        (Windows.History.staged profile .ordinary (program account check) m).1.state.declared = m.state.declared :=
      ⟨(stage_actions profile .ordinary (program account check) m).1,
        congrArg (fun r => r.1.state.declared) (staged_declared profile (program account check) m m.state.declared)⟩
    have settles := published_calm (profile := profile) (t := flushed _) out busy (fun o w here => by rw [idle o w here]) every
      (fun o w here => by rw [own.2 o w here]; exact quiet) nobody slots
    have start : Leaving account k (flushed (Windows.History.staged profile .ordinary (program account check) m).1) :=
      input.move ⟨rfl,rfl,calm.waiting.symm,rfl,rfl,.inl rfl⟩
    refine (start.published (check := check) (profile := profile) out busy rfl ?_ ?_ (by rw [own.1]; exact quiet) full idle
      (fun x mem => (slots x mem).1.ready.seated) ⟨settles.1,settles.2⟩ fun old => fine old _).move same
    · change (Windows.History.staged profile .ordinary (program account check) m).1.state.roster.Accounts
        (Windows.History.staged profile .ordinary (program account check) m).1.state.declared
      rw [parts.1,parts.2]; exact dated.accounts
    · change (Windows.History.staged profile .ordinary (program account check) m).1.state.declared.windows.map WindowSpec.key = _
      rw [parts.2]; exact tidy.both

/-- The messages that the program took in these calls, in this order. -/
def took (entries : List (Entry Model Msg Empty Unit lim)) : List Msg :=
  entries.flatMap fun e => e.report?.elim [] fun out => out.processed.map Prod.snd

/-- **From a call to the next input**: the program goes on from the machine of the call by the messages that it takes, and the way
out of its old field goes on. -/
theorem leaving_run [Unicode.LineEndsAlone] (quiet : Quiet lim cfg.host)
    (run : History.Run profile (program account check) cfg .ordinary serialize m entries) (brings : ∀ e ∈ entries, Brings e)
    {pre rest : List (Entry Model Msg Empty Unit lim)} {e : Entry Model Msg Empty Unit lim} {s : Machine lim} (eq : entries = pre ++ e :: rest)
    (only : ∀ x ∈ rest, attempt x = .resume) (source : e.source? (program account check) cfg serialize = some s) :
    Leaving account s.state.model.shown.field m ∧ m.state.model = (program account check).after s.state.model (took (e :: rest)) := by
  have model {t : Machine lim} (reached : Reached profile account check cfg serialize t) {n : Machine lim} {out : Output Msg Empty}
      (turn : proceed profile (program account check) t .ordinary = (n,out)) :
      n.state.model = (program account check).after t.state.model (out.processed.map Prod.snd) := by
    have calm := ((reached.bare quiet).staged (profile := profile) (account := account) (check := check) (reached.routed quiet)).waiting
    obtain ⟨a,old,every⟩ := reached.held quiet
    have rest := staged_rest (profile := profile) (account := account) (check := check) every
    rw [staged_declared] at rest
    have out' : out.processed = _ := (congrArg (fun r => r.2.processed) turn).symm.trans (proceed_processed profile _ _ calm)
    have next : n.state.model = (Windows.History.staged profile .ordinary (program account check) t).1.state.model := by
      rw [← show (proceed profile (program account check) t .ordinary).1 = n from congrArg Prod.fst turn]
      rcases budget_cases calm with ⟨same,_⟩ | ⟨_,busy,_,same⟩
      · rw [same.state]
      · rw [same.state]; exact (publication_leaves profile .ordinary (program account check) _ _ busy).2.2.2.2.2.1
    rw [next,out']; exact rest.2.2.2.2.2.1
  -- The last call is the first of these or a later one.
  have last {before pre rest : List (Entry Model Msg Empty Unit lim)} {e x : Entry Model Msg Empty Unit lim} (eq : before ++ [x] = pre ++ e :: rest) :
      rest = [] ∧ x = e ∨ ∃ r, rest = r ++ [x] ∧ before = pre ++ e :: r := by
    rcases List.eq_nil_or_concat rest with none_ | ⟨r,y,more⟩
    · subst none_; exact .inl ⟨rfl,(List.append_inj' eq rfl).2 |> List.singleton_inj.mp⟩
    · rw [List.concat_eq_append] at more
      subst more
      rw [← List.cons_append,← List.append_assoc] at eq
      obtain ⟨a,b⟩ := List.append_inj' eq rfl
      cases b
      exact .inr ⟨r,rfl,a⟩
  induction run generalizing rest with
  | @start n out ok =>
    obtain ⟨none_,rfl⟩ | ⟨r,_,no⟩ := last (before := []) eq
    · subst none_
      rw [launch_seed] at ok
      cases found : seed (program account check) cfg serialize with
      | error err => rw [found] at ok; contradiction
      | ok first =>
        have first_ : first = s := by
          simp only [Entry.source?,found,Except.toOption] at source; exact Option.some.inj source
        have todo := (seed_waits found ⟨.main,0⟩ 0).2
        have run' : History.Run profile (program account check) cfg .ordinary serialize n _ := .start (by rw [launch_seed]; exact ok)
        rw [found] at ok
        have turn : proceed profile (program account check) first .ordinary = (n,out) := Except.ok.inj ok
        have waits : (Windows.History.staged profile .ordinary (program account check) first).1.waiting = [] := by
          obtain ⟨_,_,_,_,_,_,waits⟩ := seed_commands found
          rw [staged_idle profile _ todo]; exact waits
        have same : n.state.model = first.state.model := by
          rw [← show (proceed profile (program account check) first .ordinary).1 = n from congrArg Prod.fst turn]
          rcases budget_cases waits with ⟨same,_⟩ | ⟨_,busy,_,same⟩
          · rw [same.state,staged_idle profile _ todo]
          · rw [same.state,(publication_leaves profile .ordinary (program account check) _ _ busy).2.2.2.2.2.1]
            exact congrArg (fun r => r.1.state.model) (staged_idle profile (program account check) todo)
        have none_ : out.processed = [] := by
          rw [(congrArg (fun r => r.2.processed) turn).symm.trans (proceed_processed profile _ _ waits),staged_idle profile _ todo]
        rw [← first_,← same]
        refine ⟨(Reached.run run' brings).leaving quiet,?_⟩
        simp [took,Entry.report?,none_,Program.after]
    · simp at no
  | @step before _ i next out run ok ih =>
    obtain ⟨none_,rfl⟩ | ⟨r,more,_⟩ := last eq
    · subst none_
      have old : ∀ e ∈ _,Brings e := fun e mem => brings e (List.mem_append_left _ mem)
      obtain ⟨rest,t,errors,_,accepted,turn,report⟩ := advance_accepted ok
      have reached : Reached profile account check cfg serialize t :=
        .accepted run old rest accepted (brings _ (List.mem_append_right _ (.head _)))
      have t_ : t = s := by
        simp only [Entry.source?,accepted,Except.toOption] at source; exact Option.some.inj source
      subst t_
      have := (reached.leaving quiet).budget quiet reached
      rw [turn] at this
      exact ⟨this,by simpa [took,Entry.report?,report] using model reached turn⟩
    · subst more; exact nomatch only _ (List.mem_append_right _ (.head _))
  | @resume before _ next out run ok ih =>
    have old : ∀ e ∈ _,Brings e := fun e mem => brings e (List.mem_append_left _ mem)
    have reached : Reached profile account check cfg serialize before := .run run old
    obtain ⟨none_,rfl⟩ | ⟨r,more,first⟩ := last eq
    · subst none_
      cases Option.some.inj source
      have := (reached.leaving quiet).budget quiet reached
      rw [ok] at this
      exact ⟨this,by simpa [took,Entry.report?] using model reached ok⟩
    · subst more
      obtain ⟨way,same⟩ := ih old first (fun x mem => only x (List.mem_append_left _ mem))
      have := way.budget quiet reached
      rw [ok] at this
      refine ⟨this,?_⟩
      rw [model reached ok,same]
      simp [took,Entry.report?,Program.after]
  | host run between ih =>
    obtain ⟨_,rfl⟩ | ⟨r,more,_⟩ := last eq
    · cases source
    · subst more; exact nomatch only _ (List.mem_append_right _ (.head _))
  | rejected _ bad ih =>
    obtain ⟨_,rfl⟩ | ⟨r,more,_⟩ := last eq
    · cases source
    · subst more
      have := only _ (List.mem_append_right _ (.head _))
      cases bad <;> cases this

/-! ## The end -/

/-- **None of these places has a text of the password.** `Nature.Tells ""` says that each text field and each view for a secret has
the empty text. It says nothing of labels and of other handlers. -/
structure Forgotten (m : Machine lim) : Prop where
  /-- The program has no secret. -/
  model : m.state.model.secret = .empty
  /-- Each password field that the program declares is empty. -/
  declared : ∀ x ∈ m.state.declared.windows, ∀ n ∈ x.content.nodes, n.Each (Nature.Tells "")
  /-- So is each password field in the views of a window: in the tree for the input, and in the one that the next is made from. -/
  views : ∀ (o : Owner) w, m.state.windows[o]? = some w → (∀ r, w.host.route.root = some r → r.Each (Nature.Tells "")) ∧
    ∀ r, w.tree = some r → r.Each (Nature.Tells "")
  /-- The editor of the field with the keyboard is empty: its text, what can be undone and redone, and the composition. -/
  editors : ∀ (o : Owner) w ed, m.state.windows[o]? = some w → w.host.route.editor = some ed →
    ed.compose = .idle ∧ ed.input.composition = none ∧
      ∀ b ∈ ed.input.history.current :: ed.input.history.past ++ ed.input.history.future, b.text = ""
  /-- No input, command or message waits. -/
  waiting : m.todo = [] ∧ m.waiting = [] ∧ ∀ (o : Owner) w, m.state.windows[o]? = some w → w.host.queue.items = #[]
  /-- The clipboard slot holds at most the request for a paste, which has no text. -/
  slot : ∀ x, m.clipboard = some x → ∃ ticket, x.2 = .paste ticket

/-- **After a logout, when the machine waits for an input again, it has forgotten the password** (`Spec.login_logout_forgets`). -/
theorem run_forgets [Unicode.LineEndsAlone] (quiet : Quiet lim cfg.host)
    {pre rest : List (Entry Model Msg Empty Unit lim)} {e : Entry Model Msg Empty Unit lim} {s : Machine lim}
    (run : History.Run profile (program account check) cfg .ordinary serialize m (pre ++ e :: rest))
    (brings : ∀ x ∈ pre ++ e :: rest, Brings x) (only : ∀ x ∈ rest, attempt x = .resume)
    (source : e.source? (program account check) cfg serialize = some s) (idle : m.busy = false) (on : m.state.stopping = false)
    (later : s.state.model.shown.field < m.state.model.shown.field)
    (shown : m.state.model.shown = {field := m.state.model.shown.field}) : Forgotten m := by
  have way := (leaving_run quiet run brings rfl only source).1
  have settled := declared_run quiet run brings idle
  have bare := (Reached.run run brings).bare quiet
  rcases way.time with ⟨_,_,_,few | yes⟩ | ⟨_,_,done⟩
  · omega
  · rw [settled] at yes; cases yes
  · obtain ⟨clean,tells⟩ := done later shown settled on
    refine ⟨way.secret.resolve_left (by omega),tells,fun o w here => ⟨(clean o w here).root,(clean o w here).tree⟩,fun o w ed here some_ => ?_,
      ⟨by simpa [Machine.busy] using idle,bare.waiting,run.kept.idle idle⟩,(tidy_run quiet run brings).1.slot⟩
    exact (clean o w here).editor ed some_

/-- What the program is when the last message was a logout. -/
theorem after_signOut (msgs : List Msg) (m : Model) :
    let last := (program account check).after m (msgs ++ [.act .signOut])
    m.shown.field < last.shown.field ∧ last.shown = {field := last.shown.field} := by
  have grows := after_grows (account := account) (check := check) msgs m
  have last : (program account check).after m (msgs ++ [.act .signOut]) = step check (.act .signOut) ((program account check).after m msgs) := by
    simp only [Program.after,List.foldl_append,List.foldl_cons,List.foldl_nil]; rfl
  dsimp only
  rw [last,signOut_forgets]
  exact ⟨Nat.lt_succ_of_le grows,rfl⟩

/-- The same for a run whose last message was the logout (`Spec.login_signOut_forgets`). -/
theorem run_signedOut [Unicode.LineEndsAlone] (quiet : Quiet lim cfg.host)
    {pre rest : List (Entry Model Msg Empty Unit lim)} {e : Entry Model Msg Empty Unit lim} {msgs : List Msg}
    (run : History.Run profile (program account check) cfg .ordinary serialize m (pre ++ e :: rest))
    (brings : ∀ x ∈ pre ++ e :: rest, Brings x) (only : ∀ x ∈ rest, attempt x = .resume)
    (call : (e.source? (program account check) cfg serialize).isSome = true) (last : took (e :: rest) = msgs ++ [.act .signOut]) (idle : m.busy = false) (on : m.state.stopping = false) : Forgotten m := by
  cases source : e.source? (program account check) cfg serialize with
  | none => rw [source] at call; cases call
  | some s =>
    have model := (leaving_run quiet run brings rfl only source).2
    have := after_signOut (account := account) (check := check) msgs s.state.model
    rw [last] at model
    dsimp only at this
    rw [← model] at this
    exact run_forgets quiet run brings only source idle on this.1 this.2

end LeanGtk.Login
