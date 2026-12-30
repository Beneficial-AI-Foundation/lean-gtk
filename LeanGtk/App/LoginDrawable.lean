import LeanGtk.App.LoginPublish
import LeanGtk.App.LoginRun
import LeanGtk.App.Natures

/-! # What the publisher knows of a window of the sign-in program (Plan.md §4.6 H-5, §4.9 X-6, §4.11 C-5, review/PLAN.md §4b.host)

`login_step_publish` asks something of a window and of its declaration (`Login.Drawable`). Here it is proved for every run of the
sign-in program (`Reached.drawable`). The reason is what a machine knows about the age of its declaration (`Dated`):

* The declaration is that of the program for its model of now, or a message has come since (`Machine.changed`), or the last one
  was refused. In the last case every open window knows it (`Runtime.Renewal.failed`), also one that was opened later
  (`Windows.aged`).
* A view on the screen that is up to date (`Route.State.behind`) has the private text of that declaration.

No running code uses this module. -/

namespace LeanGtk.Windows.History
open WindowRoster

variable {σ μ ε ρ : Type} {lim : Limits}

/-- **What the publisher selects**: the windows of the program for its model of now, or the declaration from before. If the
application ends, all windows close. -/
theorem selection_exact (p : Program σ μ ε ρ) (m : Machine σ μ ε ρ lim) :
    (∃ c, (selection p m).2.1.state = WindowRoster.advance m.state.roster (selection p m).1 c ∧
      (m.state.stopping = true → (∀ o ∈ m.state.roster.owners, o ∈ c.close) ∧ c.reopen = [])) ∧
    if m.changed && !m.state.stopping && (selection p m).2.2.2.isNone then
      p.windows m.state.model lim m.state.cfg.context.scale = .ok (selection p m).1
    else (selection p m).1 = m.state.declared := by
  have closes (ws : WindowSet μ) (r : List WindowKey) (same : m.state.stopping = true → ws = m.state.declared) :
      ∃ c, (change m.state ws r).state = WindowRoster.advance m.state.roster ws c ∧
        (m.state.stopping = true → (∀ o ∈ m.state.roster.owners, o ∈ c.close) ∧ c.reopen = []) := by
    refine ⟨{close := m.state.roster.owners.filter fun o => m.state.stopping || (m.state.windows[o]?.any (·.closing))
             reopen := if m.state.stopping then [] else r},?_,
      fun stop => ⟨fun o mem => List.mem_filter.mpr ⟨mem,by rw [stop]; rfl⟩,ite_eq_left stop⟩⟩
    unfold change
    split
    · rename_i stop; rw [same stop]; rfl
    · rfl
  have stopped (no : (m.changed && !m.state.stopping) = true) (ws : WindowSet μ) : m.state.stopping = true → ws = m.state.declared := by
    intro stop; rw [stop] at no; simp at no
  have eq := selection_eq p m
  generalize selection p m = r at eq ⊢
  cases may : m.changed && !m.state.stopping with
  | false =>
    simp only [may,Bool.false_eq_true,↓reduceIte,bind,Except.bind,pure,Except.pure] at eq
    revert eq
    cases (change m.state m.state.declared m.reopen).slots.mapM fun slot =>
        (m.state.windows[slot.owner]?.elim (newborn m.state slot.window.options) .ok).map (slot,·) <;>
      (rintro rfl; exact ⟨closes _ _ fun _ => rfl,rfl⟩)
  | true =>
    simp only [may,↓reduceIte,bind,Except.bind,pure,Except.pure] at eq
    revert eq
    cases made : p.windows m.state.model lim m.state.cfg.context.scale with
    | error e => rintro rfl; exact ⟨closes _ _ fun _ => rfl,rfl⟩
    | ok ws =>
      dsimp only
      cases (change m.state ws m.reopen).slots.mapM fun slot =>
        (m.state.windows[slot.owner]?.elim (newborn m.state slot.window.options) .ok).map (slot,·) with
      | error => rintro rfl; exact ⟨closes _ _ fun _ => rfl,rfl⟩
      | ok => rintro rfl; exact ⟨closes _ _ (stopped may _),rfl⟩

/-- **Each window after a publication** is one that the publisher selected, or one that has closed and has messages left. -/
theorem published_open (profile : Option Restricted.Profile) (p : Program σ μ ε ρ) (t : Machine σ μ ε ρ lim) (out : Output μ ε)
    (busy : publicationIdle t = false) :
    let next := (publication profile .ordinary p t out).1
    next.state.roster = (selection p t).2.1.state ∧ ∀ (o : Owner) v, next.state.windows[o]? = some v →
      (∃ x, slot? p t o = some x ∧ v = (post .ordinary p t x).state) ∨
      (next.state.roster.live o = false ∧ departure? t.state.windows o = some v) := by
  intro next
  have result := (publication_map profile .ordinary p t out).2
  rw [busy] at result
  simp only [Bool.false_eq_true,↓reduceIte] at result
  obtain ⟨roster,b,windows⟩ := result
  refine ⟨roster,fun o v here => ?_⟩
  rw [windows,posted_lookup] at here
  change (match slot? p t o with | some x => some (post .ordinary p t x).state | none => _) = _ at here
  cases found : slot? p t o with
  | some x => rw [found] at here; cases here; exact .inl ⟨x,rfl,rfl⟩
  | none =>
    rw [found] at here
    dsimp only at here
    split at here
    · rename_i gone
      exact .inr ⟨by rw [roster]; exact (decide_owners p t).removed o gone,here⟩
    · cases here

/-- A window that knew that its declaration is an old one tells its router. -/
theorem post_told {mode : Runtime.Mode μ} {p : Program σ μ ε ρ} {t : Machine σ μ ε ρ lim} {x : Slot μ × WindowState μ lim}
    (told : x.2.renewal = .failed → x.2.host.route.behind = true) (bad : (post mode p t x).state.renewal = .failed) :
    (post mode p t x).state.host.route.behind = true := by
  cases pub : (post mode p t x).published with
  | true =>
    have eq : post mode p t x = _ := paint_published _ _ _ _ x pub
    rw [eq] at pub bad ⊢
    refine ((Runtime.publishWindow_routed _ _ _ _ pub).knows fun bad => ?_).2 bad
    unfold offeredWindow at bad ⊢
    cases new : remodelled p t with
    | true => rw [new] at bad; exact nomatch (show Runtime.Renewal.due = .failed from bad)
    | false => rw [new] at bad; exact told bad
  | false =>
    have tags := paint_tags _ _ _ _ x pub
    exact (tags.2.2 bad).elim (fun old => tags.1.1 (told old)) id

/-- It does not forget it without a new declaration. -/
theorem post_failed {mode : Runtime.Mode μ} {p : Program σ μ ε ρ} {t : Machine σ μ ε ρ lim} {x : Slot μ × WindowState μ lim}
    (same : remodelled p t = false) (old : x.2.renewal = .failed) : (post mode p t x).state.renewal = .failed := by
  cases pub : (post mode p t x).published with
  | true =>
    have eq : post mode p t x = _ := paint_published _ _ _ _ x pub
    rw [eq] at pub ⊢
    rw [(Runtime.publishWindow_routed _ _ _ _ pub).1]
    unfold offeredWindow
    rw [same]
    exact congrArg Runtime.Renewal.shown old
  | false =>
    cases bad : refused p t with
    | true => unfold post; rw [bad]; rfl
    | false => exact (paint_waits _ _ _ _ x pub bad same).trans old

/-- **What a window shows after the publication, if its view is up to date.** It has the natures of its declaration, or those from
before if the declaration did not change. -/
theorem post_shows {p : Program σ μ ε ρ} {t : Machine σ μ ε ρ lim} {x : Slot μ × WindowState μ lim} {R : Nature μ → Prop}
    (group : R {kind := .group}) (fine : refused p t = false) (idle : x.2.host.queue.items = #[])
    (given : ∀ n ∈ x.1.window.content.nodes, n.Each R)
    (before : remodelled p t = false → x.2.host.route.behind = false → ∀ r, x.2.host.route.root = some r → r.Each R)
    (now : (post .ordinary p t x).state.host.route.behind = false) (r : LaidOut μ lim)
    (root : (post .ordinary p t x).state.host.route.root = some r) : r.Each R := by
  cases pub : (post .ordinary p t x).published with
  | true =>
    have eq : post .ordinary p t x = _ := paint_published _ _ _ _ x pub
    rw [eq] at pub root
    obtain ⟨_,f,a,built,made,shown,_⟩ := Runtime.publishWindow_installed _ _ _ _ pub
    rw [root] at shown
    cases shown
    have same := (offeredWindow (remodelled p t) x.2).framed_tree x.1.window
    rw [← same.1,← same.2] at built
    exact Runtime.DrawsWindow.natures (x := ⟨_,_,_⟩) ⟨_,⟨f,a,built,made,rfl⟩,rfl⟩ group given
  | false =>
    have tags := paint_tags _ _ _ _ x pub
    have shown := paint_kept _ _ _ _ x pub
    have old : x.2.host.route.behind = false := by
      cases b : x.2.host.route.behind with
      | false => rfl
      | true => exact (tags.1.1 b).symm.trans now
    have kept : x.2.host.route.root = some r := by
      unfold Runtime.Unpublished at shown
      split at shown
      · exact nomatch shown.1.symm.trans root
      · exact shown.1.1.symm.trans root
    cases new : remodelled p t with
    | false => exact before new old r kept
    | true =>
      exfalso
      rcases tags.2.1 idle (.inr (.inl new)) with none_ | done | behind
      · exact nomatch none_.symm.trans root
      · have eq : post .ordinary p t x = if (true || x.2.dirty || x.2.cfg.target.force || x.2.focus.isSome) = true then
            Runtime.publishWindow .ordinary (offeredWindow true x.2) x.1.window (heard p t x.1.window.key) else {state := x.2} := by
          unfold post; rw [fine,new]; rfl
        rw [ite_eq_left (by simp)] at eq
        change (post .ordinary p t x).state.renewal = .done at done
        rw [eq] at pub done
        rw [Runtime.publishWindow_waits _ _ _ _ pub] at done
        cases done
      · exact nomatch behind.symm.trans now

end LeanGtk.Windows.History

namespace LeanGtk.Login
open Windows WindowRoster Windows.History

variable {lim : Limits} {account : String} {check : String → Outcome} {profile : Option Restricted.Profile}

/-! ## The age of a declaration -/

/-- **What a machine knows about the age of its declaration and of its views.** -/
structure Dated (account : String) (m : Machine lim) : Prop where
  born : Born m.state
  accounts : m.state.roster.Accounts m.state.declared
  told : ∀ (o : Owner) w, m.state.windows[o]? = some w → m.state.roster.live o = true → w.renewal = .failed →
    w.host.route.behind = true
  declared : ∃ old : Model, (∀ x ∈ m.state.declared.windows, ∀ o : Owner, o.key = x.key → Declares account old o x) ∧
    old.shown.field ≤ m.state.model.shown.field ∧
    (m.changed = true ∨ old = m.state.model ∨
      ∀ (o : Owner) w, m.state.windows[o]? = some w → m.state.roster.live o = true → w.renewal = .failed) ∧
    ∀ (o : Owner) w, m.state.windows[o]? = some w → w.host.route.behind = false →
      ∀ r, w.host.route.root = some r → r.Each (Nature.Tells old.secret.fieldText)

/-- The declaration of the program, for each of its windows. -/
theorem declares_checked {m : Model} {scale : Scale} {ws : WindowSet Msg}
    (ok : (program account check).windows m lim scale = .ok ws) :
    ∀ x ∈ ws.windows, ∀ o : Owner, o.key = x.key → Declares account m o x := by
  intro x mem o key
  rw [Scene.checked_windows ok] at mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact .inl ⟨key,rfl⟩
  · cases List.mem_singleton.mp mem
    exact .inr rfl

/-- What such a window says is the private text of that model. -/
theorem Declares.tells {m : Model} {o : Owner} {x : WindowSpec Msg} (h : Declares account m o x) :
    ∀ n ∈ x.content.nodes, n.Each (Nature.Tells m.secret.fieldText) := by
  intro n mem
  rcases h with ⟨_,eq⟩ | eq
  · exact (tells_text account m).1 n (Array.mem_toList_iff.mpr (eq ▸ mem))
  · exact (tells_text account m).2 n (Array.mem_toList_iff.mpr (eq ▸ mem))

/-- A step that keeps what counts here. -/
theorem Dated.keep {m n : Machine lim} (h : Dated account m) (model : n.state.model = m.state.model)
    (declared : n.state.declared = m.state.declared) (roster : n.state.roster = m.state.roster)
    (changed : m.changed = true → n.changed = true)
    (back : ∀ (o : Owner) w, n.state.windows[o]? = some w → ∃ v, m.state.windows[o]? = some v ∧
      w.host.route.root = v.host.route.root ∧ w.host.route.behind = v.host.route.behind ∧ w.renewal = v.renewal) :
    Dated account n := by
  obtain ⟨old,declares,le,age,shows⟩ := h.declared
  refine ⟨fun o w here => ?_,by rw [roster,declared]; exact h.accounts,fun o w here live bad => ?_,
    old,by rw [declared]; exact declares,by rw [model]; exact le,?_,fun o w here now r root => ?_⟩
  · obtain ⟨v,there,_⟩ := back o w here
    rw [roster]; exact h.born o v there
  · obtain ⟨v,there,_,behind,renewal⟩ := back o w here
    exact behind.trans (h.told o v there (roster ▸ live) (renewal.symm.trans bad))
  · rcases age with age | age | age
    · exact .inl (changed age)
    · exact .inr (.inl (age.trans model.symm))
    · refine .inr (.inr fun o w here live => ?_)
      obtain ⟨v,there,_,_,renewal⟩ := back o w here
      exact renewal.trans (age o v there (roster ▸ live))
  · obtain ⟨v,there,same,behind,_⟩ := back o w here
    exact shows o v there (behind.symm.trans now) r (same.symm.trans root)

theorem after_grows (msgs : List Msg) (m : Model) :
    m.shown.field ≤ ((program account check).after m msgs).shown.field := by
  induction msgs generalizing m with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.le_trans (field_grows check x m) (ih _)

/-- **An input and its messages.** If the program gets one, the machine knows that the declaration is an old one. -/
theorem Dated.staged [Unicode.LineEndsAlone] {m : Machine lim} (h : Dated account m) {k : Nat}
    (every : m.Every (Held k) (Sent k)) :
    Dated account (staged profile .ordinary (program account check) m).1 := by
  have stage : (Windows.History.staged profile .ordinary (program account check) m).1.Every (Held k) (Sent k) ∧
      (∀ x ∈ (Windows.History.staged profile .ordinary (program account check) m).2.processed, Sent k x.1 x.2) ∧
      (Windows.History.staged profile .ordinary (program account check) m).1.state.model =
        (program account check).after m.state.model
          ((Windows.History.staged profile .ordinary (program account check) m).2.processed.map Prod.snd) :=
    stage_every (p := program account check)
      ⟨fun _ _ _ _ _ mem => (by cases mem),fun _ _ _ _ eq => (by cases eq)⟩ (fun _ _ h => h.gives) every profile
  have model := stage.2.2
  have roster := (stage_actions profile .ordinary (program account check) m).1
  have back := fun o n => staged_back (profile := profile) (mode := .ordinary) (p := program account check) m o n
  cases todo : m.todo with
  | nil => rw [staged_idle profile _ todo]; exact h
  | cons y tail =>
    obtain ⟨q,i⟩ := y
    cases there : m.state.windows[q]? with
    | none =>
      rw [staged_gone profile _ todo there]
      exact h.keep rfl rfl rfl id fun o w here => ⟨w,here,rfl,rfl,rfl⟩
    | some v =>
      have turn := staged_turn profile (program_calm account check) todo there
      have declared : (Windows.History.staged profile .ordinary (program account check) m).1.state.declared = m.state.declared := by
        rw [turn.state]
      have changed := turn.changed
      have processed := congrArg Output.processed turn.output
      generalize Windows.History.staged profile .ordinary (program account check) m = part at *
      obtain ⟨old,declares,le,age,shows⟩ := h.declared
      refine ⟨fun o w here => ?_,by rw [roster,declared]; exact h.accounts,fun o w here live bad => ?_,
        old,by rw [declared]; exact declares,by rw [model]; exact Nat.le_trans le (after_grows _ _),?_,fun o w here now r root => ?_⟩
      · obtain ⟨v,there,_⟩ := back o w here
        rw [roster]; exact h.born o v there
      · obtain ⟨v,there,served,_⟩ := back o w here
        rcases served.renewal with same | ⟨due,_⟩
        · exact served.marks.1.trans (h.told o v there (roster ▸ live) (same.symm.trans bad))
        · exact nomatch due.symm.trans bad
      · rcases age with age | age | age
        · left; rw [changed,age]; rfl
        · generalize (worked profile (program account check) m v i).processed = msgs at changed processed
          cases msgs with
          | nil =>
            right; left
            rw [model,processed]
            exact age
          | cons x xs => left; rw [changed]; simp
        · refine .inr (.inr fun o w here live => ?_)
          obtain ⟨v,there,served,_⟩ := back o w here
          exact served.failed (age o v there (roster ▸ live))
      · obtain ⟨v,there,served,same⟩ := back o w here
        exact shows o v there (served.marks.1.symm.trans now) r (same.symm.trans root)

/-! ## The publication -/

/-- An open window that the publisher selects. If it is not a new one, it was open before. -/
private theorem open_before {t : Machine lim} (born : Born t.state) {x : Slot Msg × WindowState Msg lim}
    (mem : x ∈ (selection (program account check) t).2.2.1.toList) (stored : t.state.windows[x.1.owner]? = some x.2) :
    t.state.roster.live x.1.owner = true := by
  cases live : t.state.roster.live x.1.owner with
  | true => rfl
  | false =>
    have := ((decide_owners (program account check) t).new_owner born x mem live).2.2.2.1
    rw [stored] at this; cases this

/-- If the application ends, no window is selected. -/
theorem no_slot {t : Machine lim} (h : Dated account t) (stop : t.state.stopping = true)
    {x : Slot Msg × WindowState Msg lim} (mem : x ∈ (selection (program account check) t).2.2.1.toList) : False := by
  have live := selection_live (program account check) t x mem
  have exact_ := selection_exact (program account check) t
  obtain ⟨⟨c,roster,all⟩,declared⟩ := exact_
  rw [stop] at declared
  simp only [Bool.not_true,Bool.and_false,Bool.false_and,Bool.false_eq_true,↓reduceIte] at declared
  rw [roster,declared] at live
  rw [h.accounts.closes (all stop).1 (all stop).2] at live
  cases live

/-- **What the publisher knows of each window that it selects.** -/
theorem Dated.selected {t : Machine lim} (h : Dated account t) (fine : refused (program account check) t = false) :
    ∃ old : Model, (∀ x ∈ (selection (program account check) t).2.2.1.toList, Declares account old x.1.owner x.1.window) ∧
      (∀ x ∈ (selection (program account check) t).1.windows, ∀ o : Owner, o.key = x.key → Declares account old o x) ∧
      old.shown.field ≤ t.state.model.shown.field ∧
      (old = t.state.model ∨ ∀ x ∈ (selection (program account check) t).2.2.1.toList,
        remodelled (program account check) t = false ∧ x.2.renewal = .failed ∧ x.2.host.route.behind = true) ∧
      ∀ x ∈ (selection (program account check) t).2.2.1.toList, remodelled (program account check) t = false →
        x.2.host.route.behind = false → ∀ r, x.2.host.route.root = some r → r.Each (Nature.Tells old.secret.fieldText) := by
  have key := (selection_apart (program account check) t).2
  have source := (selection_declared (program account check) t).1
  have fine' : (selection (program account check) t).2.2.2.isNone = true := by
    unfold refused at fine; revert fine; cases (selection (program account check) t).2.2.2 <;> simp
  have declared := (selection_exact (program account check) t).2
  have new := selection_new (program account check) t
  have before := fun x mem => open_before (account := account) (check := check) (t := t) h.born (x := x) mem
  have none_ := fun stop x mem => no_slot (account := account) (check := check) (t := t) h stop (x := x) mem
  rw [fine',Bool.and_true] at declared
  obtain ⟨old,declares,le,age,shows⟩ := h.declared
  cases changed : t.changed && !t.state.stopping with
  | true =>
    rw [changed,ite_eq_left rfl] at declared
    have all := declares_checked declared
    refine ⟨_,fun x mem => all _ (source x mem) _ (key x mem).symm,all,Nat.le_refl _,.inl rfl,fun x mem same => ?_⟩
    unfold remodelled at same
    rw [fine',(Bool.and_eq_true_iff.mp changed).1] at same
    cases same
  | false =>
    rw [changed,ite_eq_right Bool.false_ne_true] at declared
    rw [declared] at source ⊢
    refine ⟨old,fun x mem => declares _ (source x mem) _ (key x mem).symm,declares,le,?_,fun x mem _ now r root => ?_⟩
    · cases stop : t.state.stopping with
      | true =>
        exact .inr fun x mem => (none_ stop x mem).elim
      | false =>
        have quiet : t.changed = false := by rw [stop] at changed; simpa using changed
        rcases age with age | age | age
        · rw [quiet] at age; cases age
        · exact .inl age
        · have outdated : t.state.outdated = true := by
            unfold State.outdated
            refine List.all_eq_true.mpr fun o mem => ?_
            cases there : t.state.windows[o]? with
            | none => rfl
            | some w =>
              have live : t.state.roster.live o = true := by
                obtain ⟨k,_,owner⟩ := List.mem_filterMap.mp mem
                have eq : o.key = k := by
                  unfold WindowRoster.State.owner? at owner
                  obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp owner
                  exact (congrArg Owner.key eq).symm
                unfold WindowRoster.State.live
                rw [eq,owner]; simp
              simp [age o w there live]
          refine .inr fun x mem => ⟨by unfold remodelled; rw [quiet]; rfl,?_⟩
          rcases new x mem with stored | ⟨_,_,renewal,behind⟩
          · have bad := age _ _ stored (before x mem stored)
            exact ⟨bad,h.told _ _ stored (before x mem stored) bad⟩
          · rw [outdated] at renewal behind
            exact ⟨renewal,behind⟩
    · rcases new x mem with stored | ⟨_,root',_⟩
      · exact shows _ _ stored now r root
      · rw [root'] at root; cases root

/-- **A publication keeps this.** -/
theorem Dated.published {t : Machine lim} (h : Dated account t) (out : Output Msg Empty)
    (idle : ∀ (o : Owner) w, t.state.windows[o]? = some w → w.host.queue.items = #[]) (busy : publicationIdle t = false) :
    ∀ next : Machine lim, next.state = (publication profile .ordinary (program account check) t out).1.state →
      Dated account next := by
  intro next same_
  have leaves := publication_leaves profile .ordinary (program account check) t out busy
  obtain ⟨roster,windows⟩ := published_open profile (program account check) t out busy
  have declared := leaves.2.2.2.2.1
  have model := leaves.2.2.2.2.2.1
  have born := publication_born profile .ordinary (program account check) t out h.born
  have exact_ := selection_exact (program account check) t
  have new := selection_new (program account check) t
  have unused := selection_unused (program account check) t
  have before := fun x mem => open_before (account := account) (check := check) (t := t) h.born (x := x) mem
  rw [← same_] at roster declared model born
  rw [← same_] at windows
  clear leaves
  have told (x) (mem : x ∈ (selection (program account check) t).2.2.1.toList) :
      x.2.renewal = .failed → x.2.host.route.behind = true := by
    intro bad
    rcases new x mem with stored | ⟨_,_,renewal,behind⟩
    · exact h.told _ _ stored (before x mem stored) bad
    · rw [behind]
      rw [renewal] at bad
      cases old : t.state.outdated with
      | true => rfl
      | false => rw [old] at bad; cases bad
  have quiet (x) (mem : x ∈ (selection (program account check) t).2.2.1.toList) : x.2.host.queue.items = #[] := by
    rcases unused x mem with stored | ⟨_,none_⟩
    · exact idle _ _ stored
    · exact none_.2.1
  have blank (o : Owner) (v) (gone : departure? t.state.windows o = some v) : v.host.route.root = none := by
    obtain ⟨w,_,rfl,_⟩ := departure_ledger _ _ _ gone
    exact shutdown_blank w
  refine ⟨born,?_,fun o v here live bad => ?_,?_⟩
  · obtain ⟨⟨c,eq,_⟩,_⟩ := exact_
    rw [roster,declared,eq]
    exact advance_accounts _ _ _
  · rcases windows o v here with ⟨x,found,rfl⟩ | ⟨dead,_⟩
    · exact post_told (told x (paintedSlot_mem found).1) bad
    · rw [dead] at live; cases live
  · cases failed : refused (program account check) t with
    | true =>
      have same : (selection (program account check) t).1 = t.state.declared := by
        have none_ : (selection (program account check) t).2.2.2.isNone = false := by
          unfold refused at failed; revert failed; cases (selection (program account check) t).2.2.2 <;> simp
        have eq := exact_.2
        rw [none_,Bool.and_false,ite_eq_right Bool.false_ne_true] at eq
        exact eq
      obtain ⟨old,declares,le,_⟩ := h.declared
      have marked (x : Slot Msg × WindowState Msg lim) : (post .ordinary (program account check) t x).state.renewal = .failed ∧
          (post .ordinary (program account check) t x).state.host.route.behind = true := by
        unfold post; rw [failed]; exact ⟨rfl,rfl⟩
      refine ⟨old,by rw [declared,same]; exact declares,by rw [model]; exact le,.inr (.inr fun o v here live => ?_),
        fun o v here now r root => ?_⟩
      · rcases windows o v here with ⟨x,_,rfl⟩ | ⟨dead,_⟩
        · exact (marked x).1
        · rw [dead] at live; cases live
      · rcases windows o v here with ⟨x,_,rfl⟩ | ⟨_,gone⟩
        · rw [(marked x).2] at now; cases now
        · rw [blank o v gone] at root; cases root
    | false =>
      obtain ⟨old,_,declares,le,age,shows⟩ := h.selected (check := check) failed
      refine ⟨old,by rw [declared]; exact declares,by rw [model]; exact le,.inr ?_,fun o v here now r root => ?_⟩
      · refine age.imp (·.trans model.symm) fun all o v here live => ?_
        rcases windows o v here with ⟨x,found,rfl⟩ | ⟨dead,_⟩
        · have := all x (paintedSlot_mem found).1
          exact post_failed this.1 this.2.1
        · rw [dead] at live; cases live
      · rcases windows o v here with ⟨x,found,rfl⟩ | ⟨_,gone⟩
        · have mem := (paintedSlot_mem found).1
          have own := declares _ ((selection_declared (program account check) t).1 x mem) x.1.owner
            ((selection_apart (program account check) t).2 x mem).symm
          exact post_shows (R := Nature.Tells old.secret.fieldText) (fun yes => by simp at yes) failed (quiet x mem) own.tells
            (shows x mem) now r root
        · rw [blank o v gone] at root; cases root

/-- The input part forgets no message. -/
private theorem staged_kept {m : Machine lim} (kept : m.Kept) : (Windows.History.staged profile .ordinary (program account check) m).1.Kept := by
  cases profile with
  | none => exact (stage_kept .ordinary _ m kept).1
  | some cfg => exact (stage_kept .ordinary _ m kept).2 cfg

/-- **So does a whole budget.** -/
theorem Dated.budget {m : Machine lim} (h : Dated account (Windows.History.staged profile .ordinary (program account check) m).1)
    (kept : m.Kept) (waits : (Windows.History.staged profile .ordinary (program account check) m).1.waiting = []) :
    Dated account (proceed profile (program account check) m .ordinary).1 := by
  have input := staged_kept (profile := profile) (account := account) (check := check) kept
  have move {x y : Machine lim} (h : Dated account x) (state : y.state = x.state) (changed : x.changed = true → y.changed = true) :
      Dated account y :=
    h.keep (by rw [state]) (by rw [state]) (by rw [state]) changed fun o w here => ⟨w,by rw [← state]; exact here,rfl,rfl,rfl⟩
  rcases proceed_split profile (program account check) m waits with
    ⟨state,_,_,changed⟩ | ⟨rest,t,out,same,_,_,changed,busy,state,_,_⟩
  · exact move h state (by rw [changed]; exact id)
  · have mid : Dated account t := move h same (by rw [changed]; exact id)
    exact mid.published out (fun o w here => input.idle rest o w (by rw [← same]; exact here)) busy _ state

/-! ## Every run -/

/-- A message that is no edit is one that every field may send. -/
private theorem plain_sent {input : Windows.Input Msg Unit} (h : input.Gives fun _ => Msg.Plain) (k : Nat) : input.Gives (Sent k) := by
  cases input with
  | service o msg => exact Msg.Plain.sent h k o
  | taskDone o id msg => exact Msg.Plain.sent h k o
  | _ => trivial

variable {cfg : Runtime.Config Msg lim} {serialize : Bool} {m : Machine lim} {entries : List (Entry Model Msg Empty Unit lim)}

/-- What the host brings is something that the field of the program may send. -/
private theorem sent {e : Entry Model Msg Empty Unit lim} (h : Brings e) : e.Brings fun m => Sent m.shown.field := by
  unfold Brings Entry.Brings at h
  unfold Entry.Brings
  split at h
  · exact plain_sent h _
  · exact Msg.Plain.sent h _ _
  · trivial

/-- So it is before the first turn. -/
theorem dated_seed (ok : seed (program account check) cfg serialize = .ok m) : Dated account m := by
  have opened := seed_opened ok
  have new := seed_new ok
  have model := (seed_commands ok).1
  refine ⟨opened.born,?_,fun o w here _ bad => ?_,(program account check).init.1,declares_checked (seed_declared ok),
    by rw [model]; exact Nat.le_refl _,.inr (.inl model.symm),fun o w here _ r root => ?_⟩
  · rw [opened.roster]; exact advance_accounts _ _ _
  · rw [(new o w here).2] at bad; cases bad
  · rw [(new o w here).1] at root; cases root

/-- An accepted input changes nothing here. -/
theorem Dated.accept {t : Machine lim} (h : Dated account m) {input : Windows.Input Msg Unit} {errors : List Error}
    (accepted : Windows.accept m input = .ok (t,errors)) : Dated account t := by
  have same := accept_admitted accepted
  refine h.keep same.model same.declared same.roster (by rw [same.changed]; exact id) fun o w here => ?_
  have hosts := same.host o
  have renewals := same.renewals o
  rw [here] at hosts renewals
  obtain ⟨v,there,eq⟩ := Option.map_eq_some_iff.mp hosts.symm
  rw [there] at renewals
  dsimp only at eq
  exact ⟨v,there,by rw [eq],by rw [eq],Option.some.inj renewals⟩

/-- Nor does what the host does between two turns. -/
private theorem Dated.between {n : Machine lim} (h : Dated account m) {change : Change Msg lim} (step : Between m change n) :
    Dated account n := by
  have move (state : n.state = m.state) (changed : n.changed = m.changed) : Dated account n :=
    h.keep (by rw [state]) (by rw [state]) (by rw [state]) (by rw [changed]; exact id)
      fun o w here => ⟨w,by rw [← state]; exact here,rfl,rfl,rfl⟩
  cases step with
  | clipboard ok => exact move (completeClipboard_ok ok).2.1 (completeClipboard_changed ok)
  | paste ok => exact move (completePaste_ok ok).2.1 (completePaste_changed ok)
  | drop ok =>
    simp only [Machine.fileDrop,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,_,_,eq⟩ := ok
    cases eq
    exact move rfl rfl
  | drive | discard => exact move rfl rfl
  | interrupt q =>
    refine h.keep rfl rfl rfl id fun o w here => ?_
    dsimp only at here
    rw [Std.HashMap.getElem?_modify] at here
    split at here
    · rename_i eq
      cases eq_of_beq eq
      obtain ⟨v,there,rfl⟩ := Option.map_eq_some_iff.mp here
      exact ⟨v,there,rfl,rfl,rfl⟩
    · exact ⟨w,here,rfl,rfl,rfl⟩

/-- **So it is in every run**, ordinary or with a restricted profile. The default restricted launch on X11 (`Windows.Restricted.Scoped.Trail`) is
not covered. -/
theorem dated_run [Unicode.LineEndsAlone] (quiet : Quiet lim cfg.host)
    (run : History.Run profile (program account check) cfg .ordinary serialize m entries) (brings : ∀ e ∈ entries, Brings e) :
    Dated account m := by
  induction run with
  | @start n out ok =>
    rw [launch_seed] at ok
    cases found : seed (program account check) cfg serialize with
    | error err => rw [found] at ok; contradiction
    | ok first =>
      rw [found] at ok
      have turn : proceed profile (program account check) first .ordinary = _ := Except.ok.inj ok
      have todo := (seed_waits found ⟨.main,0⟩ 0).2
      have idle := staged_idle profile (program account check) todo
      obtain ⟨_,_,_,_,q,_,waiting⟩ := seed_commands found
      have := Dated.budget (profile := profile) (check := check) (account := account) (m := first)
        (by rw [idle]; exact dated_seed found) (seed_kept found) (by rw [idle]; exact waiting)
      rwa [turn] at this
  | @step before _ n input out run ok ih =>
    have old : ∀ e ∈ _,Brings e := fun e mem => brings e (List.mem_append_left _ mem)
    have h := ih old
    have new := brings _ (List.mem_append_right _ (.head _))
    obtain ⟨rest,t,errors,_,accepted,turn,_⟩ := advance_accepted ok
    have reached : Reached profile account check cfg serialize t := .accepted run old rest accepted new
    have every := accept_every (P := Held before.state.model.shown.field) (Q := Sent before.state.model.shown.field)
      (fun _ _ h => h.gives) accepted (plain_sent new _) (keeps quiet run fun e mem => sent (old e mem))
    have := ((h.accept accepted).staged (profile := profile) (check := check) every).budget ((accept_admitted accepted).kept rest run.kept)
      ((reached.bare quiet).staged (reached.routed quiet)).waiting
    rwa [turn] at this
  | @resume before _ next out run ok ih =>
    have old : ∀ e ∈ _,Brings e := fun e mem => brings e (List.mem_append_left _ mem)
    have reached : Reached profile account check cfg serialize before := .run run old
    have := ((ih old).staged (profile := profile) (check := check) (keeps quiet run fun e mem => sent (old e mem))).budget run.kept
      ((reached.bare quiet).staged (reached.routed quiet)).waiting
    rwa [ok] at this
  | host run between ih => exact (ih fun e mem => brings e (List.mem_append_left _ mem)).between between
  | rejected _ _ ih => exact ih fun e mem => brings e (List.mem_append_left _ mem)

/-- What else the publisher finds at a window that it draws: nothing waits there, no subscription is heard, and the settings are
those of the launch. -/
structure Calm (host : Host.Config Msg lim) (w : WindowState Msg lim) : Prop where
  quiet : Quiet lim w.cfg.host
  deaf : w.subscriptions = []
  idle : w.host.queue.items.toList = []
  host : w.cfg.host = host

/-- **What the publisher knows of a window, for every run.** `next` is the machine after the input and the messages of a turn. If
nothing waits in it, the publisher runs, and each window that it selects is as `login_step_publish` asks. -/
theorem Reached.drawable [Unicode.LineEndsAlone] (quiet : Quiet lim cfg.host) (h : Reached profile account check cfg serialize m) :
    let next := (Windows.History.staged profile .ordinary (program account check) m).1
    next.busy = false → (∀ key, heard (program account check) next key = []) ∧
      ∀ x ∈ (selection (program account check) next).2.2.1.toList,
        Drawable account next.state.model x.1.owner (refused (program account check) next) (remodelled (program account check) next)
          x.2 x.1.window ∧ Calm cfg.host x.2 := by
  intro next rest
  have bare := (h.bare quiet).staged (profile := profile) (account := account) (check := check) (h.routed quiet)
  -- What holds before the turn.
  obtain ⟨dated,every,kept,plain,watched⟩ : Dated account m ∧
      m.Every (Held m.state.model.shown.field) (Sent m.state.model.shown.field) ∧ m.Kept ∧
      (∀ (o : Owner) w, m.state.windows[o]? = some w → w.host.route.Plain) ∧ ∀ o, ∃ a, Monitored cfg.host m o a := by
    refine ⟨?_,?_,?_,fun o w here => (h.routed quiet o w here).1.plain,?_⟩
    · cases h with
      | run run brings => exact dated_run quiet run brings
      | accepted run brings _ accepted => exact (dated_run quiet run brings).accept accepted
    · cases h with
      | run run brings => exact keeps quiet run fun e mem => sent (brings e mem)
      | @accepted before _ _ _ _ run brings _ accepted new =>
        rw [(accept_admitted accepted).model]
        exact accept_every (P := Held before.state.model.shown.field) (Q := Sent before.state.model.shown.field)
          (fun _ _ h => h.gives) accepted (plain_sent new _) (keeps quiet run fun e mem => sent (brings e mem))
    · cases h with
      | run run => exact run.kept
      | accepted run _ rest accepted => exact (accept_admitted accepted).kept rest run.kept
    · intro o
      cases h with
      | run run => exact (run.monitored o).elim fun _ h => ⟨_,h.2⟩
      | accepted run _ _ accepted => exact (run.monitored o).elim fun _ h => ⟨_,accept_monitored accepted h.2⟩
  have own : Hosted cfg.host next := hosted fun o => (watched o).elim fun _ prior => ⟨_,stage_monitored profile .ordinary _ m o prior⟩
  have age := dated.staged (profile := profile) (check := check) every
  have queue := (staged_kept (profile := profile) (account := account) (check := check) kept).idle rest
  have stage : next.Every (Held m.state.model.shown.field) (Sent m.state.model.shown.field) ∧
      (∀ x ∈ (Windows.History.staged profile .ordinary (program account check) m).2.processed, Sent m.state.model.shown.field x.1 x.2) ∧
      next.state.model = (program account check).after m.state.model
        ((Windows.History.staged profile .ordinary (program account check) m).2.processed.map Prod.snd) :=
    stage_every (p := program account check)
      ⟨fun _ _ _ _ _ mem => (by cases mem),fun _ _ _ _ eq => (by cases eq)⟩ (fun _ _ h => h.gives) every profile
  have le : m.state.model.shown.field ≤ next.state.model.shown.field := by rw [stage.2.2]; exact after_grows _ _
  have ready (o : Owner) (w) (here : next.state.windows[o]? = some w) : w.host.route.Ready (Held next.state.model.shown.field o) := by
    obtain ⟨v,there,_,same⟩ := staged_back m o w here
    have all := (stage.1.windows o w here).1.1
    exact ⟨all.1.mono fun _ h => h.mono le,all.2,fun r root => plain o v there r (same.symm.trans root)⟩
  refine ⟨fun key => by unfold heard; rw [no_subs bare.global]; rfl,fun x mem => ⟨⟨?_,?_,?_⟩,?_⟩⟩
  · rcases selection_unused _ next x mem with stored | ⟨_,_,_,root,_,all⟩
    · exact ready _ _ stored
    · have all := (all (Held next.state.model.shown.field x.1.owner) (Sent next.state.model.shown.field x.1.owner)
        (own.1 ▸ quiet.gives _ _)).1.1
      exact ⟨all.1.mono fun _ h => h,all.2,fun r shown => by rw [root] at shown; cases shown⟩
  · intro fine
    obtain ⟨old,declares,_,le,age,_⟩ := age.selected fine
    refine ⟨old,declares x mem,le,fun fresh => ?_⟩
    rcases age with rfl | all
    · rfl
    · have old_ := all x mem
      rcases fresh with new | due | now
      · exact nomatch old_.1.symm.trans new
      · exact nomatch old_.2.1.symm.trans due
      · exact nomatch old_.2.2.symm.trans now
  · intro fine same _ now r root
    obtain ⟨old,_,_,_,age,shows⟩ := age.selected fine
    rcases age with rfl | all
    · exact shows x mem same now r root
    · exact nomatch (all x mem).2.2.symm.trans now
  · have settings : x.2.cfg.host = cfg.host ∧ x.2.subscriptions = [] ∧ x.2.host.queue.items = #[] := by
      rcases selection_unused _ next x mem with stored | ⟨_,deaf,idle,_,host,_⟩
      · exact ⟨own.2 _ _ stored,bare.windows _ _ stored,queue _ _ stored⟩
      · exact ⟨host.trans own.1,deaf,idle⟩
    exact ⟨settings.1 ▸ quiet,settings.2.1,by rw [settings.2.2],settings.1⟩

end LeanGtk.Login
