import LeanGtk.App.EditorHistory

/-! # A new view makes an editor of a secret again that began with an old one
(Plan.md §4.6 H-5, H-10, §4.9 X-6, review/PLAN.md §4b.stale.focus)

A view on the screen can be out of date: the program has said something since, but the next view failed or its declaration was
refused. A field that gets the keyboard then begins with the text of the old view. The router marks such an editor
(`Route.Editor.stale`). The next new view makes it again, whatever was typed since, and compares nothing. Otherwise the caret
and the undo history would show whether the old text, the typed text and the new one are the same (docs/login-observer.md, L7).

Here is the proof for one view (`present_renews`), for one published window (`Runtime.Installed.renews`) and for every run
(`Windows.History.Flow.editor_renewed`, for any kind of application). No running code uses this module. -/

namespace LeanGtk

variable {μ α : Type} {lim : Limits}

namespace Route

/-- This editor has just begun: it is for the view with the keyboard and holds the text of that view, with the caret at the
end, no history and no mark. -/
def State.Begun (s : State μ lim α) (ed : Editor lim) : Prop :=
  ∃ t b, focused s = some t ∧ Lifecycle.owner? s.session t.id = some ed.owner ∧
    TextBuffer.ofString lim (fieldText t) = .ok b ∧
    ed = {owner := ed.owner,input := {TextInput.start b with secret := true}}

/-- If there is an editor of a secret, it has just begun. -/
def State.Renewed (s : State μ lim α) : Prop :=
  ∀ ed, s.editor = some ed → ed.input.secret = true → s.Begun ed

/-- The editor of a secret, if there is one, began with an old view. -/
def State.Outdated (s : State μ lim α) : Prop :=
  ∀ ed, s.editor = some ed → ed.input.secret = true → ed.stale = true

/-- What `syncEditor` gives is the old editor or one that begins now. -/
private theorem sync_cases {s : State μ lim α} {m : Bool} {ed : Editor lim} (ok : syncEditor s m none = .ok (some ed))
    (hidden : ed.input.secret = true) :
    ∃ t, focused s = some t ∧ Lifecycle.owner? s.session t.id = some ed.owner ∧
      ((s.editor = some ed ∧ (m = true → ed.stale = false)) ∨
        ∃ b, TextBuffer.ofString lim (fieldText t) = .ok b ∧
          ed = {owner := ed.owner,input := {TextInput.start b with secret := true},stale := s.behind}) := by
  unfold syncEditor at ok
  cases shown : focused s with
  | none => rw [shown] at ok; cases ok
  | some t =>
    rw [shown] at ok
    dsimp only at ok
    split at ok
    · cases ok
    cases life : Lifecycle.owner? s.session t.id with
    | none => rw [life] at ok; cases ok
    | some o =>
      rw [life] at ok
      simp only [Option.bind_none,bind,Except.bind,pure,Except.pure] at ok
      revert ok
      generalize kept : Option.filter _ _ = current
      cases current with
      | some old =>
        obtain ⟨there,same⟩ := Option.filter_eq_some_iff.mp kept
        simp only [Bool.and_eq_true,beq_iff_eq] at same
        intro ok
        cases ok
        have mine := same.1.1
        refine ⟨t,rfl,rfl.trans (by rw [life]),.inl ⟨?_,fun check => ?_⟩⟩
        · rw [there]; subst mine; rfl
        · have model := same.2
          rw [← same.1.2] at model
          dsimp only at hidden ⊢
          simp only [check,hidden,Bool.not_true,Bool.false_or,Bool.true_and,Bool.and_eq_true,Bool.not_eq_true'] at model
          exact model.1
      | none =>
        dsimp only
        intro ok
        split at ok
        · rename_i b made
          cases ok
          dsimp only at hidden
          refine ⟨t,rfl,by rw [life],.inr ⟨b,made,?_⟩⟩
          rw [hidden]
          rfl
        · cases ok

/-- What a request for the focus or a view gives a field of a secret. -/
private theorem focusAt_editor {s : State μ lim α} {f : Focus.State} {m k : Bool} {ed : Editor lim}
    (new : (focusAt s f m none k).state.editor = some ed) (hidden : ed.input.secret = true) :
    let q := (focusAt s f m none k).state
    ∃ t, focused q = some t ∧ Lifecycle.owner? q.session t.id = some ed.owner ∧
      ((s.editor = some ed ∧ (m = true → ed.stale = false)) ∨
        ∃ b, TextBuffer.ofString lim (fieldText t) = .ok b ∧
          ed = {owner := ed.owner,input := {TextInput.start b with secret := true},stale := s.behind}) := by
  dsimp only [focusAt] at new ⊢
  split at new
  · rename_i e ok
    cases new
    exact sync_cases ok hidden
  · cases new

/-- **A new view makes the editor again**, if it began with an old one, and marks nothing. -/
theorem present_renews (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) (root : LaidOut μ lim)
    (old : s.Outdated) :
    let q := (present cfg s now root true).state
    q.behind = false ∧ q.Renewed := by
  have calm : (present cfg s now root true).state.behind = false := by rw [present_behind]; simp
  refine ⟨calm,fun ed new hidden => ?_⟩
  obtain ⟨c,editor,_,tree,session,_,focus,line,_,behind⟩ := present_focus_at cfg s now root true
  rw [line] at new
  obtain ⟨t,shown,life,kept | ⟨b,made,eq⟩⟩ := focusAt_editor new hidden
  · exact absurd (old ed (editor.symm.trans kept.1) hidden) (by simp [kept.2 rfl])
  · refine ⟨t,b,?_,by rw [session]; exact life,made,?_⟩
    · unfold focused at shown ⊢; rwa [focus,tree]
    · rw [eq]
      rw [← (focusAt_marks c s.focus true none true).1.symm.trans (behind.symm.trans calm)]

/-- A request for the focus right after it leaves this so. -/
theorem requestFocus_renewed (cfg : Config μ lim α) (s : State μ lim α) (id : NodeId)
    (now : s.behind = false) (h : s.Renewed) :
    let q := (requestFocus cfg s id).state
    q.behind = false ∧ q.Renewed := by
  refine ⟨(requestFocus_marks cfg s id).1.trans now,fun ed new hidden => ?_⟩
  obtain ⟨t,shown,life,kept | ⟨b,made,eq⟩⟩ := focusAt_editor new hidden
  · obtain ⟨u,b,seen,mine,made,eq⟩ := h ed kept.1 hidden
    have same : u = t := by
      have ids : u.id = t.id := (owner_id mine).symm.trans (owner_id life)
      have tree : (focusAt s (s.scope.request id <|> s.focus) false).state.root = s.root := (requestFocus_shows cfg s id).1.1
      unfold focused at seen shown
      change (Option.bind _ _) = _ at shown
      rw [tree] at shown
      obtain ⟨i,_,seen⟩ := Option.bind_eq_some_iff.mp seen
      obtain ⟨j,_,shown⟩ := Option.bind_eq_some_iff.mp shown
      obtain ⟨r,tree,seen⟩ := Option.bind_eq_some_iff.mp seen
      obtain ⟨r',tree',shown⟩ := Option.bind_eq_some_iff.mp shown
      cases tree.symm.trans tree'
      have one := List.find?_some seen
      have two := List.find?_some shown
      simp only [Bool.and_eq_true,beq_iff_eq] at one two
      rw [← one.1,ids,two.1] at seen
      exact Option.some.inj (seen.symm.trans shown)
    exact ⟨t,b,shown,life,same ▸ made,eq⟩
  · exact ⟨t,b,shown,life,made,by rw [eq,now]⟩

end Route

/-- **A published view of a window that is new** makes the editor of a secret again if it began with an old view. -/
theorem Runtime.Installed.renews {σ : Type} {s next : Runtime.State σ μ lim} (h : Runtime.Installed s next)
    (due : s.renewal = .due) :
    next.host.route.behind = false ∧ (s.host.route.Outdated → next.host.route.Renewed) := by
  obtain ⟨_,cfg,cfg',r,before,now,root,after⟩ := h
  have old : r.Tags s.host.route := by
    rcases before with rfl | ⟨cfg,k,rfl⟩
    · exact (Route.State.Marks.refl _).tags
    · exact (Route.rescale_marks cfg (s.host.route.arm s.stagedDrag) k).tags
  have same : r.editor = s.host.route.editor := by
    rcases before with rfl | ⟨cfg,k,rfl⟩
    · rfl
    · exact (Route.rescale_stands cfg (s.host.route.arm s.stagedDrag) k).1
  rw [show (s.renewal == .due) = true by rw [due]; rfl] at after
  have calm : (Route.present cfg r now root true).state.behind = false := by rw [Route.present_behind]; simp
  constructor
  · rcases after with eq | ⟨id,eq⟩ <;> rw [eq]
    · exact calm
    · exact (Route.requestFocus_marks ..).1.trans calm
  · intro outdated
    have all := Route.present_renews cfg r now root fun ed here => outdated ed (same.symm.trans here)
    rcases after with eq | ⟨id,eq⟩ <;> rw [eq]
    · exact all.2
    · exact (Route.requestFocus_renewed cfg' _ id all.1 all.2).2

/-- A published view leaves the router with the truth: if the view was not new, it is as much out of date as before. -/
theorem Runtime.Installed.knows {σ : Type} {s next : Runtime.State σ μ lim} (h : Runtime.Installed s next)
    (told : s.renewal = .failed → s.host.route.behind = true) :
    (next.renewal = .done ∨ next.host.route.behind = true) ∧ (next.renewal = .failed → next.host.route.behind = true) := by
  have shown := h.1
  obtain ⟨_,cfg,cfg',r,before,now,root,after⟩ := h
  cases state : s.renewal with
  | done | due => rw [state] at shown; exact ⟨.inl shown,fun bad => nomatch shown.symm.trans bad⟩
  | failed =>
    have old : r.behind = true := by
      rcases before with rfl | ⟨cfg,k,rfl⟩
      · exact told state
      · exact (Route.rescale_marks cfg (s.host.route.arm s.stagedDrag) k).1.trans (told state)
    rw [show (s.renewal == .due) = false by rw [state]; rfl] at after
    have still : (Route.present cfg r now root false).state.behind = true := by rw [Route.present_behind,old]; rfl
    have now : next.host.route.behind = true := by
      rcases after with eq | ⟨id,eq⟩ <;> rw [eq]
      · exact still
      · exact (Route.requestFocus_marks ..).1.trans still
    exact ⟨.inr now,fun _ => now⟩

end LeanGtk

namespace LeanGtk.Windows.History
open WindowRoster Presented

variable {σ μ ε ρ : Type} {lim : Limits}

/-- The view of this window on the screen is up to date, or its router knows that it is not. A window that shows nothing has
no such view. -/
def Known (w : WindowState μ lim) : Prop :=
  w.host.route.root = none ∨ w.renewal = .done ∨ w.host.route.behind = true

/-- What holds of a window at any time. While `open_`, the machine may still have to draw it. -/
private structure Aware (open_ : Prop) (m : Machine σ μ ε ρ lim) (o : Owner) : Prop where
  failed : ∀ w, m.state.windows[o]? = some w → w.renewal = .failed → w.host.route.behind = true
  live : ∀ w, m.state.windows[o]? = some w → m.state.roster.live o = true ∨ w.host.route.root = none
  known : ∀ w, m.state.windows[o]? = some w → Known w ∨ open_ ∧ (m.changed = true ∨ w.dirty = true)

private theorem Aware.weaken {a b : Prop} {m : Machine σ μ ε ρ lim} {o : Owner} (h : Aware a m o) (more : a → b) : Aware b m o :=
  ⟨h.failed,h.live,fun w stored => (h.known w stored).imp_right fun x => ⟨more x.1,x.2⟩⟩

/-- A window with an equal router shows the same. -/
private theorem shown_of {a b : Option (WindowState μ lim)} (same : a.map (·.host.route) = b.map (·.host.route)) :
    a.map (fun w => (w.host.route.root,w.host.route.behind)) = b.map (fun w => (w.host.route.root,w.host.route.behind)) := by
  simpa only [Option.map_map,Function.comp_def] using
    congrArg (Option.map fun r : Route.State μ lim SecureAction.State => (r.root,r.behind)) same

/-- A step that keeps what is on the screen and what the window waits for. -/
private theorem Aware.keep {a : Prop} {m n : Machine σ μ ε ρ lim} {o : Owner} (h : Aware a m o)
    (routes : (n.state.windows[o]?).map (fun w => (w.host.route.root,w.host.route.behind)) =
      (m.state.windows[o]?).map (fun w => (w.host.route.root,w.host.route.behind)))
    (renewals : (n.state.windows[o]?).map (·.renewal) = (m.state.windows[o]?).map (·.renewal))
    (roster : n.state.roster = m.state.roster)
    (wants : a → n.changed = m.changed ∧
      ((m.state.windows[o]?).any (·.dirty) = true → (n.state.windows[o]?).any (·.dirty) = true)) : Aware a n o := by
  have back (w) (new : n.state.windows[o]? = some w) : ∃ v, m.state.windows[o]? = some v ∧ v.host.route.root = w.host.route.root ∧
      v.host.route.behind = w.host.route.behind ∧ v.renewal = w.renewal := by
    rw [new] at routes renewals
    obtain ⟨v,old,route⟩ := Option.map_eq_some_iff.mp routes.symm
    rw [old] at renewals
    exact ⟨v,old,congrArg Prod.fst route,congrArg Prod.snd route,(Option.some.inj renewals).symm⟩
  refine ⟨fun w new bad => ?_,fun w new => ?_,fun w new => ?_⟩ <;> obtain ⟨v,old,root,behind,renewal⟩ := back w new
  · rw [← behind]; exact h.failed v old (renewal.trans bad)
  · rw [← root,roster]; exact h.live v old
  · rcases h.known v old with known | ⟨yes,why⟩
    · left; unfold Known at *; rwa [← root,← behind,← renewal]
    · have := wants yes
      rw [old,new] at this
      exact .inr ⟨yes,why.imp (this.1.trans ·) this.2⟩

variable {profile : Option Restricted.Profile} {mode : Runtime.Mode μ} {p : Program σ μ ε ρ}

/-- The input part of a budget in each window. -/
theorem staged_served (m : Machine σ μ ε ρ lim) (o : Owner) (v : WindowState μ lim)
    (old : m.state.windows[o]? = some v) :
    ∃ n, (staged profile mode p m).1.state.windows[o]? = some n ∧ Served v n := by
  cases profile with
  | none => exact (stage_served mode p m o v old).1
  | some cfg => exact (stage_served mode p m o v old).2 cfg

/-- Each window after it was there before, with the same view. -/
theorem staged_back (m : Machine σ μ ε ρ lim) (o : Owner) (n : WindowState μ lim)
    (new : (staged profile mode p m).1.state.windows[o]? = some n) :
    ∃ v, m.state.windows[o]? = some v ∧ Served v n ∧ n.host.route.root = v.host.route.root := by
  have steady := (stage_steady profile mode p m o).1
  rw [new] at steady
  cases old : m.state.windows[o]? with
  | none => rw [old] at steady; exact steady.elim
  | some v =>
    rw [old] at steady
    obtain ⟨n',new',served⟩ := staged_served (profile := profile) (mode := mode) (p := p) m o v old
    cases new.symm.trans new'
    exact ⟨v,rfl,served,steady.1⟩

/-- What the host may change between two budgets changes nothing here. -/
private theorem Aware.quiet {a : Prop} {m n : Machine σ μ ε ρ lim} {o : Owner} (h : Aware a m o)
    (same : Restricted.Scoped.Keeps m n) : Aware a n o := by
  have flag (x : Option (WindowState μ lim)) : x.any (·.dirty) = (x.map (·.dirty)).any id := by cases x <;> rfl
  exact h.keep (same.at _ (fun _ => rfl) o) (same.at _ (fun _ => rfl) o) same.roster fun _ =>
    ⟨same.changed,by rw [flag,flag,same.at (·.dirty) (fun _ => rfl) o]; exact id⟩

private theorem Aware.stage {m : Machine σ μ ε ρ lim} {part : Machine σ μ ε ρ lim × Output μ ε} {o : Owner}
    (h : Aware True m o) (input : Intake mode m part) : Aware True part.1 o := by
  have roster := input.roster
  refine ⟨fun w new bad => ?_,fun w new => ?_,fun w new => ?_⟩ <;> obtain ⟨v,old,served,root⟩ := input.back o w new
  · rcases served.renewal with same | ⟨due,_⟩
    · exact served.marks.1.trans (h.failed v old (same.symm.trans bad))
    · exact nomatch due.symm.trans bad
  · rw [roster,root]; exact h.live v old
  · rcases served.renewal with same | ⟨_,dirty⟩
    · rcases h.known v old with (none_ | done | behind) | ⟨_,changed | dirty⟩
      · exact .inl (.inl (root.trans none_))
      · exact .inl (.inr (.inl (same.trans done)))
      · exact .inl (.inr (.inr (served.marks.1.trans behind)))
      · exact .inr ⟨trivial,.inl (input.changed changed)⟩
      · exact .inr ⟨trivial,.inr (served.dirty dirty)⟩
    · exact .inr ⟨trivial,.inr dirty⟩

/-- The machine that the commands of a finished input leave. -/
private abbrev flushed (profile : Option Restricted.Profile) (part : Machine σ μ ε ρ lim × Output μ ε) :
    Machine σ μ ε ρ lim := (flushCommands profile part.1 part.2).1

private theorem Aware.flush {part : Machine σ μ ε ρ lim × Output μ ε} {o : Owner} (h : Aware True part.1 o)
    (kept : part.1.Kept) (rest : part.1.busy = false) :
    Aware True (flushed profile part) o ∧ ∀ (o : Owner) (w : WindowState μ lim), (flushed profile part).state.windows[o]? = some w →
      w.host.queue.items = #[] := by
  have issued := issue_history profile part.1 part.2
  exact ⟨h.keep (shown_of (issued.routes o)) (issued.renewals (kept.idle rest) o) issued.roster
    fun _ => ⟨issued.changed,issued.wants o⟩,issued.idle (kept.idle rest)⟩

/-- **One slot of the publisher.** Whether it draws or not, afterwards the view on the screen is up to date or the router knows
that it is not. -/
private theorem post_aware {t : Machine σ μ ε ρ lim} {o : Owner} {x : Slot μ × WindowState μ lim} (h : Aware True t o)
    (idle : ∀ w, t.state.windows[o]? = some w → w.host.queue.items = #[]) (slot : slot? p t o = some x) :
    Known (post mode p t x).state ∧
      ((post mode p t x).state.renewal = .failed → (post mode p t x).state.host.route.behind = true) := by
  obtain ⟨mem,rfl⟩ := paintedSlot_mem slot
  have told : x.2.renewal = .failed → x.2.host.route.behind = true := by
    rcases selection_new p t x mem with stored | ⟨_,_,renewal,behind⟩
    · exact h.failed _ stored
    · intro bad
      rw [behind]
      cases old : t.state.outdated with
      | true => rfl
      | false => rw [old] at renewal; exact nomatch renewal.symm.trans bad
  cases pub : (post mode p t x).published with
  | true =>
    have eq : post mode p t x = _ := paint_published _ _ _ _ x pub
    rw [eq] at pub ⊢
    have all := (Runtime.publishWindow_routed _ _ _ _ pub).knows fun bad => by
      unfold offeredWindow at bad ⊢
      cases new : remodelled p t with
      | true => rw [new] at bad; exact nomatch (show Runtime.Renewal.due = .failed from bad)
      | false => rw [new] at bad; exact told bad
    exact ⟨.inr all.1,all.2⟩
  | false =>
    have tags := paint_tags _ _ _ _ x pub
    refine ⟨?_,fun bad => (tags.2.2 bad).elim (fun old => tags.1.1 (told old)) id⟩
    have blank (none_ : x.2.host.route.root = none) : Known (post mode p t x).state := by
      have shown := paint_kept _ _ _ _ x pub
      unfold Runtime.Unpublished at shown
      split at shown
      · exact .inl shown.1
      · exact .inl (shown.1.1.trans none_)
    rcases selection_new p t x mem with stored | ⟨_,none_,_⟩
    · by_cases why : refused p t = true ∨ remodelled p t = true ∨ x.2.dirty = true
      · exact tags.2.1 (idle _ stored) why
      · simp only [not_or,Bool.not_eq_true] at why
        rcases h.known _ stored with (none_ | done | behind) | ⟨_,changed | dirty⟩
        · exact blank none_
        · exact .inr (.inl ((paint_waits _ _ _ _ x pub why.1 why.2.1).trans done))
        · exact .inr (.inr (tags.1.1 behind))
        · have : remodelled p t = true := by
            have fine := why.1
            unfold refused at fine
            unfold remodelled
            rw [changed]
            revert fine
            cases (selection p t).2.2.2 <;> simp
          rw [why.2.1] at this
          contradiction
        · rw [why.2.2] at dirty; contradiction
    · exact blank none_

/-- **One budget.** Afterwards the claim holds, and a machine without unfinished input knows each view. -/
private theorem after_aware {part : Machine σ μ ε ρ lim × Output μ ε} {o : Owner} (h : Aware True part.1 o)
    (kept : part.1.Kept) :
    Aware ((afterStage profile mode p part).1.busy = true) (afterStage profile mode p part).1 o := by
  have rest := output_history profile mode p part
  -- The last step changes neither the windows nor what waits.
  have last {a : Prop} (before : Aware a (beforeOutput profile mode p part).1 o)
      (more : a → (beforeOutput profile mode p part).1.busy = true) :
      Aware ((afterStage profile mode p part).1.busy = true) (afterStage profile mode p part).1 o := by
    refine (before.keep (by rw [rest.state]) (by rw [rest.state]) (by rw [rest.state])
      fun _ => ⟨rest.changed,by rw [rest.state]; exact id⟩).weaken fun x => ?_
    have := more x
    unfold Machine.busy at *
    rwa [rest.todo]
  unfold beforeOutput at last
  cases busy : part.1.busy with
  | true => rw [ite_eq_left busy] at last; exact last h fun _ => busy
  | false =>
    rw [ite_eq_right (by rw [busy]; exact Bool.false_ne_true)] at last
    obtain ⟨flush,idle⟩ := h.flush (profile := profile) kept busy
    refine last (a := False) ?_ False.elim
    have result := (publication_map profile mode p (flushed profile part)
      (flushCommands profile part.1 part.2).2).2
    cases quiet : publicationIdle (flushed profile part) with
    | true =>
      rw [ite_eq_left quiet] at result
      rw [result]
      have calm := publicationIdle_calm quiet
      refine ⟨flush.failed,flush.live,fun w stored => .inl ?_⟩
      rcases flush.known w stored with known | ⟨_,changed | dirty⟩
      · exact known
      · rw [calm.1] at changed; contradiction
      · rcases flush.live w stored with live | none_
        · rw [calm.2 o w live stored] at dirty; contradiction
        · exact .inl none_
    | false =>
      rw [ite_eq_right (by rw [quiet]; exact Bool.false_ne_true)] at result
      obtain ⟨roster,out,windows⟩ := result
      have lookup := congrArg (fun ws : Std.HashMap Owner (WindowState μ lim) => ws[o]?) windows
      rw [posted_lookup] at lookup
      change _ = match slot? p (flushed profile part) o with
        | some x => some (post mode p (flushed profile part) x).state | none => _ at lookup
      cases slot : slot? p (flushed profile part) o with
      | some x =>
        rw [slot] at lookup
        have all := post_aware (mode := mode) flush (idle o) slot
        obtain ⟨mem,own⟩ := paintedSlot_mem slot
        refine ⟨fun w new => ?_,fun w new => .inl ?_,fun w new => .inl ?_⟩
        · cases lookup.symm.trans new; exact all.2
        · rw [roster,← own]; exact (decide_owners p _).live x mem
        · cases lookup.symm.trans new; exact all.1
      | none =>
        rw [slot] at lookup
        dsimp only at lookup
        have gone (w) (new : (publication profile mode p (flushed profile part)
            (flushCommands profile part.1 part.2).2).1.state.windows[o]? = some w) :
            departure? (flushed profile part).state.windows o = some w := by
          have hit := lookup.symm.trans new
          split at hit
          · exact hit
          · contradiction
        refine ⟨fun w new bad => ?_,fun w new => .inr ?_,fun w new => .inl (.inl ?_)⟩
        · obtain ⟨v,old,same,tags⟩ := departure_tags _ _ _ (gone w new)
          exact tags.1 (flush.failed v old (same.symm.trans bad))
        all_goals
          obtain ⟨_,_,shown⟩ := departure_shows _ _ _ (gone w new)
          exact shown.1

/-! ## Every run -/

variable {cfg : Runtime.Config μ lim} {serialize : Bool} {m : Machine σ μ ε ρ lim} {entries : List (Entry σ μ ε ρ lim)}

/-- A change of the host between two budgets changes no router, and no reason to draw is taken back. -/
private theorem Aware.between {n : Machine σ μ ε ρ lim} {change : Change μ lim} {o : Owner}
    (h : Aware (m.busy = true) m o) (b : Between m change n) : Aware (n.busy = true) n o := by
  have rest (free : m.busy = false) (same : n.state = m.state) : Aware (n.busy = true) n o :=
    ((h.weaken (b := False) (by rw [free]; exact nofun)).keep (by rw [same]) (by rw [same]) (by rw [same]) False.elim).weaken
      False.elim
  cases b with
  | clipboard ok => exact rest (completeClipboard_ok ok).1 (completeClipboard_ok ok).2.1
  | paste ok => exact rest (completePaste_ok ok).1 (completePaste_ok ok).2.1
  | drop ok => exact rest (Machine.fileDrop_quiet ok).1 (Machine.fileDrop_queued _ _ _ _ ok).1
  | drive | discard => exact h.keep rfl rfl rfl fun _ => ⟨rfl,id⟩
  | interrupt q =>
    have same : ((m.state.windows.modify q Runtime.Latency.interrupt)[o]?).map (fun w => ((w.host.route.root,w.host.route.behind),w.renewal)) =
          (m.state.windows[o]?).map (fun w => ((w.host.route.root,w.host.route.behind),w.renewal)) ∧
        ((m.state.windows[o]?).any (·.dirty) = true →
          ((m.state.windows.modify q Runtime.Latency.interrupt)[o]?).any (·.dirty) = true) := by
      rw [Std.HashMap.getElem?_modify]
      split
      · rename_i eq
        cases eq_of_beq eq
        cases m.state.windows[o]? with
        | none => exact ⟨rfl,id⟩
        | some w => exact ⟨rfl,fun old => by first | exact old | rfl | simp_all [Runtime.Latency.interrupt]⟩
      · exact ⟨rfl,id⟩
    refine h.keep ?_ ?_ rfl fun _ => ⟨rfl,same.2⟩
    · simpa [Option.map_map,Function.comp_def] using congrArg (Option.map (·.1)) same.1
    · simpa [Option.map_map,Function.comp_def] using congrArg (Option.map (·.2)) same.1

variable {stage : Machine σ μ ε ρ lim → Machine σ μ ε ρ lim × Output μ ε}

private theorem Flow.aware (input : ∀ s, Intake mode s (stage s)) (flow : Flow profile mode p cfg serialize stage m entries)
    (o : Owner) : Aware (m.busy = true) m o := by
  -- One budget and what comes after it.
  have go {s n : Machine σ μ ε ρ lim} (before : Aware True s o) (kept : s.Kept)
      (same : Restricted.Scoped.Keeps (afterStage profile mode p (stage s)).1 n) : Aware (n.busy = true) n o :=
    ((after_aware (before.stage (input s)) ((input s).kept kept)).quiet same).weaken same.busy
  induction flow with
  | @start first m e found source tells same =>
    have new := seed_new found o
    exact go { failed := fun w stored bad => nomatch (new w stored).2.symm.trans bad
               live := fun w stored => .inr (new w stored).1
               known := fun w stored => .inl (.inl (new w stored).1) } (seed_kept found) same
  | @turn prior s n entries e before admits source tells same ih =>
    rcases admits with rfl | ⟨rest,_,_,accepted⟩
    · exact go (ih.weaken fun _ => trivial) (before.kept input) same
    · have admitted := accept_admitted accepted
      have route := congrArg (Option.map (·.route)) (admitted.host o)
      simp only [Option.map_map,Function.comp_def] at route
      exact go (((ih.weaken (b := False) (by rw [rest]; exact nofun)).keep (shown_of route) (admitted.renewals o)
        admitted.roster False.elim).weaken False.elim) (admitted.kept rest (before.kept input)) same
  | change _ _ between ih => exact ih.between between
  | rejected _ _ ih => exact ih
  | quiet _ same ih => exact (ih.quiet same).weaken same.busy

/-- **In every run the router knows whether the view on the screen is out of date**, whenever the machine takes an input. -/
theorem Flow.known (input : ∀ s, Intake mode s (stage s)) (flow : Flow profile mode p cfg serialize stage m entries)
    (rest : m.busy = false) (o : Owner) (w : WindowState μ lim) (stored : m.state.windows[o]? = some w) : Known w :=
  ((flow.aware input o).known w stored).elim id fun x => by rw [rest] at x; exact nomatch x.1

/-- One budget without a view of this window. -/
private theorem after_tags {s : Machine σ μ ε ρ lim} {part : Machine σ μ ε ρ lim × Output μ ε}
    (intake : Intake mode s part) {o : Owner} {v w : WindowState μ lim}
    (did : Offered mode p o (offering profile part) .kept) (old : s.state.windows[o]? = some v)
    (new : (afterStage profile mode p part).1.state.windows[o]? = some w) : w.host.route.Tags v.host.route := by
  obtain ⟨n,input,served⟩ := intake.served o v old
  have issued := (issue_history profile part.1 part.2).routes o
  have state := (output_history profile mode p part).state
  rw [input] at issued
  have same (route : w.host.route = n.host.route) : w.host.route.Tags v.host.route := by rw [route]; exact served.marks.tags
  generalize eq : offering profile part = given at did
  cases did with
  | idle =>
    unfold offering at eq
    dsimp only at eq
    unfold beforeOutput at state
    split at eq
    · rename_i busy
      rw [ite_eq_left busy] at state
      rw [state,input] at new
      cases new
      exact same rfl
    rename_i done
    rw [ite_eq_right done] at state
    split at eq
    · rename_i idle
      have none_ := (publication_map profile mode p (flushed profile part)
        (flushCommands profile part.1 part.2).2).2
      rw [ite_eq_left idle] at none_
      rw [none_] at state
      rw [state] at new
      rw [new] at issued
      exact same (Option.some.inj issued)
    · contradiction
  | @turned t _ turned =>
    obtain ⟨work,_,made,out,state⟩ := after_offered (mode := mode) (p := p) eq
    generalize c : Outcome.kept = did at turned
    cases turned with
    | drawn => contradiction
    | removed => contradiction
    | absent _ none_ =>
      rw [made] at none_
      rw [none_] at issued
      contradiction
    | @undrawn x slot pub =>
      have at_ := published_at profile mode p t out o work slot
      rw [← state] at at_
      cases at_.symm.trans new
      obtain ⟨mem,rfl⟩ := paintedSlot_mem slot
      have stored : t.state.windows[x.1.owner]? = some x.2 := by
        rcases selection_new p t x mem with stored | ⟨none_,_⟩
        · exact stored
        · rw [made] at none_
          rw [none_] at issued
          contradiction
      rw [← made,stored] at issued
      have route : x.2.host.route = n.host.route := Option.some.inj issued
      have tags := (paint_tags _ _ _ _ x pub).1
      rw [route] at tags
      exact tags.after served.marks

/-- **A view of a window in any run.** If the view is new, the router takes the screen for up to date, and the editor of a
secret that began with an old view is made again. -/
private theorem after_renews {s t : Machine σ μ ε ρ lim} {part : Machine σ μ ε ρ lim × Output μ ε}
    (intake : Intake mode s part) {o : Owner} {picture : Picture μ lim}
    (given : offering profile part = some t) (turned : Turned mode p t o (.drawn picture)) :
    ∃ x w, slot? p t o = some x ∧ (afterStage profile mode p part).1.state.windows[o]? = some w ∧
      (∀ v, s.state.windows[o]? = some v → x.2.host.route.Tags v.host.route) ∧
      ((offeredWindow (remodelled p t) x.2).renewal = .due →
        w.host.route.behind = false ∧ (x.2.host.route.Outdated → w.host.route.Renewed)) := by
  obtain ⟨work,_,made,out,state⟩ := after_offered (mode := mode) (p := p) given
  obtain ⟨x,slot,pub,_⟩ := turned.picture
  have at_ := published_at profile mode p t out o work slot
  rw [← state] at at_
  refine ⟨x,_,slot,at_,fun v old => ?_,fun due => ?_⟩
  · obtain ⟨n,input,served⟩ := intake.served o v old
    have issued := (issue_history profile part.1 part.2).routes o
    rw [input,← made] at issued
    obtain ⟨mem,rfl⟩ := paintedSlot_mem slot
    rcases selection_new p t x mem with stored | ⟨none_,_⟩
    · rw [stored] at issued
      rw [show x.2.host.route = n.host.route from Option.some.inj issued]
      exact served.marks.tags
    · rw [none_] at issued; contradiction
  · have eq : post mode p t x = _ := paint_published _ _ _ _ x pub
    rw [eq] at pub ⊢
    exact (Runtime.publishWindow_routed _ _ _ _ pub).renews due

/-- **A view of a window that is withdrawn.** No editor is left, and the router waits for the next view. -/
private theorem after_withdraws {t : Machine σ μ ε ρ lim} {part : Machine σ μ ε ρ lim × Output μ ε} {o : Owner}
    (given : offering profile part = some t) (turned : Turned mode p t o .withdrawn) :
    ∀ w, (afterStage profile mode p part).1.state.windows[o]? = some w →
      w.host.route.root = none ∧ w.host.route.editor = none ∧ w.host.route.behind = true := by
  obtain ⟨work,_,made,out,state⟩ := after_offered (mode := mode) (p := p) given
  generalize same : Outcome.withdrawn = c at turned
  cases turned with
  | drawn | removed | absent => cases same
  | @undrawn x slot no =>
    have gone : (post mode p t x).withdrawn = true := by
      revert same
      unfold Outcome.quiet
      cases (post mode p t x).withdrawn <;> split <;> simp
    have at_ := published_at profile mode p t out o work slot
    rw [← state] at at_
    intro w stored
    cases Option.some.inj (at_.symm.trans stored)
    have left := paint_left _ _ _ _ x gone
    exact ⟨left.views.1,left.fields.1,left.waits.2.1⟩

/-- What the last entry of a run did to the marks of a window. -/
theorem Flow.editor_renewed (input : ∀ s, Intake mode s (stage s)) {pre : List (Entry σ μ ε ρ lim)}
    {last : Entry σ μ ε ρ lim} (flow : Flow profile mode p cfg serialize stage m (pre ++ [last])) {s : Machine σ μ ε ρ lim}
    (source : last.source? p cfg serialize = some s) (o : Owner) :
    (Flow.Did profile mode p cfg serialize stage o last .kept →
      ∀ v w, s.state.windows[o]? = some v → m.state.windows[o]? = some w → w.host.route.Tags v.host.route) ∧
    (Flow.Did profile mode p cfg serialize stage o last .withdrawn → ∀ w, m.state.windows[o]? = some w →
      w.host.route.root = none ∧ w.host.route.editor = none ∧ w.host.route.behind = true) ∧
    ∀ picture, Flow.Did profile mode p cfg serialize stage o last (.drawn picture) →
      ∃ t x w, offering profile (stage s) = some t ∧ slot? p t o = some x ∧ m.state.windows[o]? = some w ∧
        (∀ v, s.state.windows[o]? = some v → x.2.host.route.Tags v.host.route) ∧
        ((offeredWindow (remodelled p t) x.2).renewal = .due →
          w.host.route.behind = false ∧ (x.2.host.route.Outdated → w.host.route.Renewed)) := by
  have same : Restricted.Scoped.Keeps (afterStage profile mode p (stage s)).1 m := by
    rcases flow.last input rfl with ⟨s',source',_,_,same,_⟩ | ⟨none_,_⟩
    · cases source.symm.trans source'
      exact same
    · rw [none_] at source; contradiction
  unfold Flow.Did
  rw [source]
  refine ⟨fun did v w old new => ?_,fun did w new => ?_,fun picture did => ?_⟩
  · obtain ⟨w',there,eq⟩ := same.window new
    have tags := after_tags (input s) did old there
    change (Restricted.Scoped.unticketed w').host.route.Tags v.host.route at tags
    rw [← eq] at tags
    exact tags
  · obtain ⟨w',there,eq⟩ := same.window new
    change Offered mode p o (offering profile (stage s)) _ at did
    generalize given : offering profile (stage s) = found at did
    cases did with
    | turned turned =>
      have gone := after_withdraws given turned w' there
      change (Restricted.Scoped.unticketed w').host.route.root = none ∧ (Restricted.Scoped.unticketed w').host.route.editor = none ∧
        (Restricted.Scoped.unticketed w').host.route.behind = true at gone
      rw [← eq] at gone
      exact gone
  change Offered mode p o (offering profile (stage s)) _ at did
  generalize eq : offering profile (stage s) = given at did
  cases did with
  | @turned t _ turned =>
    obtain ⟨x,w,slot,stored,before,all⟩ := after_renews (input s) eq turned
    have windows := same.windows o
    rw [stored] at windows
    obtain ⟨w',new,eq⟩ := Option.map_eq_some_iff.mp windows
    refine ⟨t,x,w',rfl,slot,new,before,?_⟩
    change _ → (Restricted.Scoped.unticketed w').host.route.behind = false ∧
      (_ → (Restricted.Scoped.unticketed w').host.route.Renewed)
    rw [eq]
    exact all

end LeanGtk.Windows.History
