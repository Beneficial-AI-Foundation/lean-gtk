import LeanGtk.App.LoginTurn.Turn
import LeanGtk.App.LoginTurn.Declare

/-! # The publication over all windows in two runs (Plan.md §4.9 X-6, §4.11 C-5, review/PLAN.md §4b.turn, rows 17 to 21)

`Login.painted_related` is about one window that is drawn, and `Runtime.shutdown_alike` about one that ends. Here they are put together
for all windows of a machine, with the written form of a publication (`Windows.publication_whole`). What the publisher leaves are
messages that are no edits, so every editor stays in step. `publishes` proves the premise of `App/LoginTurn/Turn.lean`.

Of the picture of one window only the statements of `login_step_publish` and `login_step_drawable` are used.

No running code uses this module. -/

namespace LeanGtk

/-! ## Lists -/

/-- Two folds over lists of equal length keep what each step keeps. -/
theorem Pairs.foldl {α β γ δ : Type} {q : α → β → Prop} {P : γ → δ → Prop} {f : γ → α → γ} {g : δ → β → δ}
    (step : ∀ a b x y, P a b → q x y → P (f a x) (g b y)) {xs : List α} {ys : List β} (h : Pairs q xs ys) {a : γ} {b : δ}
    (start : P a b) : P (xs.foldl f a) (ys.foldl g b) := by
  induction xs generalizing ys a b with
  | nil => rcases h.elim with ⟨_,rfl⟩ | ⟨_,_,_,_,no,_⟩
           · exact start
           · cases no
  | cons x xs ih =>
    rcases h.elim with ⟨no,_⟩ | ⟨_,_,_,_,eq,rfl,one,rest⟩
    · cases no
    obtain ⟨rfl,rfl⟩ := List.cons.inj eq
    exact ih rest (step _ _ _ _ start one)

/-- Lists that are made element by element. -/
theorem Pairs.flatMap {α β γ δ : Type} {q : α → β → Prop} {r : γ → δ → Prop} {f : α → List γ} {g : β → List δ}
    (each : ∀ x y, q x y → Pairs r (f x) (g y)) {xs : List α} {ys : List β} (h : Pairs q xs ys) :
    Pairs r (xs.flatMap f) (ys.flatMap g) := by
  induction xs generalizing ys with
  | nil => rcases h.elim with ⟨_,rfl⟩ | ⟨_,_,_,_,no,_⟩
           · exact .nil
           · cases no
  | cons x xs ih =>
    rcases h.elim with ⟨no,_⟩ | ⟨_,_,_,_,eq,rfl,one,rest⟩
    · cases no
    obtain ⟨rfl,rfl⟩ := List.cons.inj eq
    rw [List.flatMap_cons,List.flatMap_cons]
    exact (each _ _ one).append (ih rest)

/-- Pairs of equal elements are equal lists. -/
theorem Pairs.eq {α : Type} {xs ys : List α} (h : Pairs (fun x y => x = y) xs ys) : xs = ys := by
  refine List.ext_getElem? fun i => ?_
  cases x : xs[i]? <;> cases y : ys[i]?
  · rfl
  · rw [List.getElem?_eq_none_iff,h.1,← List.getElem?_eq_none_iff,y] at x; cases x
  · rw [List.getElem?_eq_none_iff,← h.1,← List.getElem?_eq_none_iff,x] at y; cases y
  · exact congrArg some (h.2 i _ _ x y)

/-- What is the same for each pair. -/
theorem Pairs.same {α β γ : Type} {q : α → β → Prop} {f : α → List γ} {g : β → List γ} (each : ∀ x y, q x y → f x = g y)
    {xs : List α} {ys : List β} (h : Pairs q xs ys) : xs.flatMap f = ys.flatMap g :=
  (h.flatMap (r := fun x y => x = y) fun x y one => by rw [each x y one]; exact .refl (fun _ => rfl) _).eq

/-- Each element of the first list has its partner. -/
theorem Pairs.partner {α β : Type} {q : α → β → Prop} {xs : List α} {ys : List β} (h : Pairs q xs ys) {x : α} (mem : x ∈ xs) :
    ∃ y, q x y := by
  obtain ⟨i,at_⟩ := List.mem_iff_getElem?.mp mem
  cases there : ys[i]? with
  | none => rw [List.getElem?_eq_none_iff,← h.1,← List.getElem?_eq_none_iff,at_] at there; cases there
  | some y => exact ⟨y,h.2 i x y at_ there⟩

/-- Each pair with the place that it comes from. -/
theorem Pairs.mem {α β : Type} {q : α → β → Prop} {xs : List α} {ys : List β} (h : Pairs q xs ys) :
    Pairs (fun x y => q x y ∧ x ∈ xs ∧ y ∈ ys) xs ys :=
  ⟨h.1,fun i x y a b => ⟨h.2 i x y a b,List.mem_of_getElem? a,List.mem_of_getElem? b⟩⟩

end LeanGtk

namespace LeanGtk.Login

open Windows
open WindowRoster (Owner Slot)
open Windows.History

variable {lim : Limits} {account : String} {c d : String → Outcome} {profile : Option Restricted.Profile}
  {cfg : Runtime.Config Msg lim} {serialize : Bool} {m n : Machine lim}

/-! ## The windows afterwards -/

/-- Two maps with the same windows, each pair of them with `R`. -/
def Housed (R : WindowState Msg lim → WindowState Msg lim → Prop) (a b : Std.HashMap Owner (WindowState Msg lim)) : Prop :=
  (∀ o : Owner, Option.Rel R a[o]? b[o]?) ∧ a.size = b.size

theorem Housed.insert {R : WindowState Msg lim → WindowState Msg lim → Prop} {a b : Std.HashMap Owner (WindowState Msg lim)}
    (h : Housed R a b) (o : Owner) {v w : WindowState Msg lim} (one : R v w) : Housed R (a.insert o v) (b.insert o w) := by
  refine ⟨fun q => ?_,?_⟩
  · rw [Std.HashMap.getElem?_insert,Std.HashMap.getElem?_insert]
    split
    · exact .some one
    · exact h.1 q
  · have both : o ∈ a ↔ o ∈ b := by
      rw [Std.HashMap.mem_iff_isSome_getElem?,Std.HashMap.mem_iff_isSome_getElem?]
      have := h.1 o
      cases x : a[o]? <;> cases y : b[o]? <;> rw [x,y] at this <;> first | exact Iff.rfl | cases this
    rw [Std.HashMap.size_insert,Std.HashMap.size_insert,h.2]
    by_cases x : o ∈ a
    · rw [ite_eq_left x,ite_eq_left (both.mp x)]
    · rw [ite_eq_right x,ite_eq_right fun y => x (both.mpr y)]

/-- **What the publisher did with one window** in two runs. -/
structure PostAlike (o q : Owner) (p r : Runtime.Publication Unit Msg lim) : Prop where
  owner : o = q
  related : p.Related (Msg.Alike lim) r
  plain : ∀ z ∈ p.state.host.queue.items.toList ++ p.retry, z.message.Plain

theorem PostAlike.retries {o q : Owner} {p r : Runtime.Publication Unit Msg lim} (h : PostAlike o q p r) :
    p.retry.isEmpty = r.retry.isEmpty := by
  rw [Bool.eq_iff_iff,List.isEmpty_iff_length_eq_zero,List.isEmpty_iff_length_eq_zero,h.related.retry.1]

theorem PostAlike.queues {o q : Owner} {p r : Runtime.Publication Unit Msg lim} (h : PostAlike o q p r) :
    p.state.host.queue.items.isEmpty = r.state.host.queue.items.isEmpty := by
  have long := h.related.state.host.queue.1
  simp only [Array.length_toList] at long
  simp only [Array.isEmpty,long]

/-- What waits for the next turn. -/
theorem PostAlike.awaited {o q : Owner} {p r : Runtime.Publication Unit Msg lim} (h : PostAlike o q p r)
    (s t : Owner → Option (WindowState Msg lim)) :
    Pairs (fun x y : Owner × HostInput Msg Unit => x.1 = y.1 ∧ TodoAlike (s x.1) (t y.1) x.2 y.2) (awaited o p) (awaited q r) := by
  unfold History.awaited
  rw [← h.retries,← h.queues,h.owner]
  split
  · exact .cons ⟨rfl,.retry (h.related.retry.mono fun _ _ x => ⟨x.message,x.owner,x.animation⟩)⟩ .nil
  · split
    · exact .cons ⟨rfl,.easy _⟩ .nil
    · exact .nil

theorem PostAlike.window {o q : Owner} {p r : Runtime.Publication Unit Msg lim} (h : PostAlike o q p r) :
    WindowAlike p.state r.state where
  host := hostAlike_iff.mpr h.related.state.host
  tree := h.related.state.tree
  rest := congrArg (fun u : WindowState Msg lim => {u with host := {},tree := none}) h.related.state.rest

/-- A window that leaves something for the next turn. If its messages wait among `later`, there is no secret ahead in either run, so its
editor is in step in both. -/
theorem PostAlike.level {o q : Owner} {p r : Runtime.Publication Unit Msg lim} (h : PostAlike o q p r) (a b : Model)
    (left : (History.awaited (ρ := Unit) o p).isEmpty = false) {later later' : List (Host.Pending Msg)}
    (long : later.length = later'.length) (plain : ∀ z ∈ later, z.message.Plain) (plain' : ∀ z ∈ later', z.message.Plain)
    (among : ∀ z ∈ p.retry, z ∈ later) : level a p.state.host later = level b r.state.host later' := by
  have some_ : p.state.host.queue.items.toList ++ later ≠ [] := by
    intro none_
    obtain ⟨queue,rfl⟩ := List.append_eq_nil_iff.mp none_
    have retry : p.retry = [] := List.eq_nil_iff_forall_not_mem.mpr fun z mem => nomatch among z mem
    unfold History.awaited at left
    simp [retry,Array.toList_eq_nil_iff.mp queue] at left
  have some' : r.state.host.queue.items.toList ++ later' ≠ [] := by
    intro none_
    refine some_ (List.length_eq_zero_iff.mp ?_)
    rw [List.length_append,h.related.state.host.queue.1,long,← List.length_append,none_]; rfl
  have calm := alike_plain h.related.state.host.queue fun z mem => h.plain z (List.mem_append_left _ mem)
  refine level_none h.related.state.host.route.editor ?_ ?_
  · unfold ahead
    rw [after_plain _ fun z mem => (List.mem_append.mp mem).elim (fun mem => h.plain z (List.mem_append_left _ mem)) (plain z),
      ite_eq_right some_]
  · unfold ahead
    rw [after_plain _ fun z mem => (List.mem_append.mp mem).elim (calm z) (plain' z),ite_eq_right some']

/-- An input that waits after a publication has no edit. -/
theorem PostAlike.calm {o q : Owner} {p r : Runtime.Publication Unit Msg lim} (h : PostAlike o q p r) :
    ∀ y ∈ History.awaited (ρ := Unit) o p, ∀ x ∈ y.2.unread, x.message.Plain := by
  intro y mem x own
  unfold History.awaited at mem
  split at mem
  · cases List.mem_singleton.mp mem; exact h.plain x (List.mem_append_right _ own)
  · split at mem
    · cases List.mem_singleton.mp mem; cases own
    · cases mem

/-- The routes after the messages of a turn are ones that the lemmas about a route speak of. -/
theorem Fit.readied [Unicode.LineEndsAlone] (fit : Fit m) {o : Owner} {w : WindowState Msg lim}
    (here : (staged profile .ordinary (program account c) m).1.state.windows[o]? = some w) :
    ∃ k, w.host.route.Ready (Held k o) := by
  obtain ⟨k,old,every⟩ := fit.held
  have stage := (stage_every (p := program account c)
    ⟨fun _ _ _ _ _ mem => (by cases mem),fun _ _ _ _ eq => (by cases eq)⟩ (fun _ _ h => h.gives) every profile).1
  change (staged profile .ordinary (program account c) {m with state.declared := old}).1.Every _ _ at stage
  rw [staged_declared] at stage
  obtain ⟨v,there,_,same⟩ := staged_back m o w here
  have all := (stage.windows o w here).1.1
  exact ⟨k,all.1.mono fun _ h => h,all.2,fun r root => (fit.routed o v there).1.plain r (same.symm.trans root)⟩

/-- Whether there is anything to publish. -/
theorem idle_alike {t u : Machine lim} (same : Related t u) : publicationIdle t = publicationIdle u := by
  have eq (k : Machine lim) : publicationIdle k =
      (!(k.state.roster.owners.any fun o => (k.state.windows[o]?.map fun w =>
          w.dirty || w.cfg.target.force || w.closing || w.focus.isSome).any id) &&
        !k.changed && !k.state.stopping && k.added.isEmpty && k.reopen.isEmpty && k.state.windows.size == k.state.roster.order.length) := by
    simp only [Option.any_map]; rfl
  have windows (o : Owner) := same.machine.window (fun w => w.dirty || w.cfg.target.force || w.closing || w.focus.isSome)
    (fun v w h => h.part fun w => w.dirty || w.cfg.target.force || w.closing || w.focus.isSome) o
  rw [eq,eq,same.size,same.machine.roster,show t.changed = u.changed from same.part (·.changed) fun _ _ => rfl,
    show t.state.stopping = u.state.stopping from same.part (·.state.stopping) fun _ _ => rfl,
    show t.added = u.added from same.part (·.added) fun _ _ => rfl,show t.reopen = u.reopen from same.part (·.reopen) fun _ _ => rfl]
  simp only [windows]

/-- **The windows that end.** -/
theorem departures_alike [Unicode.LineEndsAlone] {t u : Machine lim} (same : Related t u) {a b : WindowRoster.Delta Msg}
    (removed : a.removed = b.removed)
    (quiet : ∀ (o : Owner) w, t.state.windows[o]? = some w → Quiet lim w.cfg.host)
    (idle : ∀ (o : Owner) w, t.state.windows[o]? = some w → w.host.queue.items.toList = [])
    (ready : ∀ (o : Owner) w, t.state.windows[o]? = some w → ∃ k, w.host.route.Ready (Held k o))
    (ready' : ∀ (o : Owner) w, u.state.windows[o]? = some w → ∃ k, w.host.route.Ready (Held k o)) :
    Pairs (fun x y => PostAlike x.1 y.1 x.2 y.2) (departures t.state a) (departures u.state b) := by
  unfold departures
  rw [← removed]
  refine Pairs.filterMap (r := fun x y => x = y) (fun o q eq => ?_) (.refl (fun _ => rfl) _)
  subst eq
  have at_ := same.machine.windows o
  cases x : t.state.windows[o]? <;> cases y : u.state.windows[o]? <;> rw [x,y] at at_ <;> cases at_
  · exact .none
  rename_i v w alike
  obtain ⟨k,left⟩ := ready o v x
  obtain ⟨_,right⟩ := ready' o w y
  have q := quiet o v x
  exact .some ⟨rfl,Runtime.shutdown_alike .same alike ⟨q.blind [],q.unread [],q.focusBlind [],q.deaf⟩
    ⟨left.every.mono fun _ h => h.speaks,left.seated,left.plain⟩ (right.every.mono fun _ h => h.speaks),
    shutdown_plain q left.every (idle o v x)⟩

/-- **The windows that are drawn or keep their picture.** -/
theorem drawings_alike [Unicode.LineEndsAlone] {t u : Machine lim} (same : Related t u) (none_ : t.todo = [])
    (nobody : ∀ key, heard (program account c) t key = []) (nobody' : ∀ key, heard (program account d) u key = [])
    (slots : ∀ x ∈ (selection (program account c) t).2.2.1.toList,
      Drawable account t.state.model x.1.owner (refused (program account c) t) (remodelled (program account c) t) x.2 x.1.window ∧
        Calm cfg.host x.2)
    (slots' : ∀ x ∈ (selection (program account d) u).2.2.1.toList,
      Drawable account u.state.model x.1.owner (refused (program account d) u) (remodelled (program account d) u) x.2 x.1.window ∧
        Calm cfg.host x.2) :
    Pairs (fun x y => PostAlike x.1.owner y.1.owner x.2 y.2 ∧ DeclaredAlike lim x.1.window y.1.window ∧
        ∀ later later', Pairs (Host.Pending.Alike (Msg.Alike lim)) later later' → (∀ z ∈ later, z.message.Plain) →
          level t.state.model x.2.state.host later = level u.state.model y.2.state.host later')
      ((selection (program account c) t).2.2.1.toList.map fun x => (x.1,post .ordinary (program account c) t x))
      ((selection (program account d) u).2.2.1.toList.map fun x => (x.1,post .ordinary (program account d) u x)) := by
  have sel := same.selection account c d
  have fails : refused (program account c) t = refused (program account d) u := congrArg Option.isSome sel.failed
  have fresh : remodelled (program account c) t = remodelled (program account d) u := by
    unfold remodelled
    rw [sel.failed,show t.changed = u.changed from same.part (·.changed) fun _ _ => rfl]
  have none' : u.todo = [] := List.length_eq_zero_iff.mp (by rw [← same.todo.1,none_]; rfl)
  refine ⟨by simpa using sel.slots.1,fun i x y left right => ?_⟩
  rw [List.getElem?_map] at left right
  obtain ⟨v,at_,rfl⟩ := Option.map_eq_some_iff.mp left
  obtain ⟨w,at',rfl⟩ := Option.map_eq_some_iff.mp right
  obtain ⟨owner,views,alike⟩ := sel.slots.2 i v w at_ at'
  have mem := List.mem_of_getElem? at_
  have mem' := List.mem_of_getElem? at'
  obtain ⟨draw,calm⟩ := slots v mem
  obtain ⟨draw',_⟩ := slots' w mem'
  rw [← fails,← fresh,← owner] at draw'
  have wins : WindowAlike v.2 w.2 := ⟨hostAlike_iff.mpr alike.host,alike.tree,
    congrArg (fun u : WindowState Msg lim => {u with host := {},tree := none}) alike.rest⟩
  -- A stored window was in step before. A new one has no editor.
  have before : level t.state.model v.2.host [] = level u.state.model w.2.host [] := by
    rcases selection_unused _ t v mem with stored | ⟨_,new⟩
    · rcases selection_unused _ u w mem' with stored' | ⟨no,_⟩
      · rw [← owner] at stored'
        have := same.settled v.1.owner v.2 w.2 stored stored'
        rw [settled_level,settled_level,none_,none'] at this
        exact this
      · have := same.windows v.1.owner
        rw [stored,owner,no] at this; cases this
    · have quiet : v.2.host.queue.items.toList = [] := calm.idle
      have empty : v.2.host.route.editor = none := by
        cases some_ : v.2.host.route.editor with
        | none => rfl
        | some e =>
          have every := (new.2.2.2.2 (Held 0 v.1.owner) (Sent 0 v.1.owner) (by rw [← new.2.2.2.1]; exact calm.quiet.gives 0 v.1.owner)).1.1
          obtain ⟨_,_,_,found,_⟩ := focused_field ⟨every.1.mono fun _ (h : Held 0 _ _) => h,every.2,fun r root => by rw [new.2.2.1] at root; cases root⟩
            (fun r root => by rw [new.2.2.1] at root; cases root) (by rw [some_]; rfl)
          unfold Route.focused at found
          simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at found
          obtain ⟨_,_,root,shown,_⟩ := found
          rw [new.2.2.1] at shown; cases shown
      have empty' : w.2.host.route.editor = none := by
        have h := wins.host.route.editor
        rw [empty] at h
        cases other : w.2.host.route.editor <;> rw [other] at h <;> first | rfl | cases h
      unfold level
      rw [empty,empty']; rfl
  have all := painted_related wins calm.quiet calm.deaf calm.idle views draw draw' (native := fun _ => []) (fun _ => rfl) before
  have quiet_ : heard (program account c) t = fun _ => [] := funext nobody
  have quiet' : heard (program account d) u = fun _ => [] := funext nobody'
  unfold post
  rw [quiet_,quiet',← fails,← fresh]
  exact ⟨⟨owner,all.1,all.2.1⟩,views,all.2.2⟩

/-- **The publication of two related machines.** Both draw and close the same windows, stay related and report the same. -/
theorem publishes [Unicode.LineEndsAlone] (quiet : Quiet lim cfg.host) (left : Reached profile account c cfg serialize m)
    (right : Reached profile account d cfg serialize n) : Publishes profile account c d m n := by
  unfold Publishes
  intro x y rest same a b out
  have bare := (left.bare quiet).staged (account := account) (check := c) (profile := profile) (left.routed quiet)
  have bare' := (right.bare quiet).staged (account := account) (check := d) (profile := profile) (right.routed quiet)
  have rest' : y.busy = false := same.machine.busy ▸ rest
  have none_ : x.todo = [] := by simpa [Machine.busy] using rest
  have none' : y.todo = [] := by simpa [Machine.busy] using rest'
  have next : Related (flushed x) (flushed y) := {same with
    settled := same.settled
    rest := fun d => congrArg (fun k : Machine lim => {k with pending := [],staged := [],weight := ⟨_,rfl⟩}) (same.rest d)}
  cases idle : publicationIdle (flushed x) with
  | true =>
    rw [publication_still _ _ _ _ idle,publication_still _ _ _ _ (idle_alike next ▸ idle)]
    exact ⟨next,out⟩
  | false =>
  obtain ⟨nobody,slots⟩ := left.drawable quiet rest
  obtain ⟨nobody',slots'⟩ := right.drawable quiet rest'
  have drawn := drawings_alike (account := account) (c := c) (d := d) (cfg := cfg) next none_ nobody nobody' slots slots'
  have sel := next.selection account c d
  have fit := left.fit quiet
  have fit' := right.fit quiet
  have hosting : ∀ (o : Owner) w, x.state.windows[o]? = some w → Quiet lim w.cfg.host := by
    have watched : ∀ o, ∃ a, Monitored cfg.host m o a := by
      intro o
      cases left with
      | run run => exact (run.monitored o).elim fun _ h => ⟨_,h.2⟩
      | accepted run _ _ accepted => exact (run.monitored o).elim fun _ h => ⟨_,accept_monitored accepted h.2⟩
    have own : Hosted cfg.host x := hosted fun o => (watched o).elim fun _ prior =>
      ⟨_,stage_monitored profile .ordinary (program account c) m o prior⟩
    exact fun o w here => by rw [own.2 o w here]; exact quiet
  have waits : ∀ (o : Owner) w, x.state.windows[o]? = some w → w.host.queue.items.toList = [] := by
    have kept : m.Kept := by
      cases left with
      | run run => exact run.kept
      | accepted run _ rest accepted => exact (accept_admitted accepted).kept rest run.kept
    have kept' : x.Kept := by
      cases profile with
      | none => exact (stage_kept .ordinary _ m kept).1
      | some cfg => exact (stage_kept .ordinary _ m kept).2 cfg
    have queue := kept'.idle rest
    exact fun o w here => by rw [queue o w here]
  have gone := departures_alike next sel.removed hosting waits (fun o w here => fit.readied here) fun o w here => fit'.readied here
  have gone := gone.mem
  have drawn := drawn.mem
  have silent := no_subs (account := account) (check := c) (m := flushed x) bare.global
  have silent' := no_subs (account := account) (check := d) (m := flushed y) bare'.global
  rw [publication_whole _ _ _ _ _ rfl idle,publication_whole _ _ _ _ _ rfl (idle_alike next ▸ idle)]
  dsimp only
  rw [silent,silent']
  have shape (c : String → Outcome) (k : Machine lim) (silent : ∀ delta failure, publicationSubs (program account c) k delta failure = []) :
      drawings .ordinary (selection (program account c) k).2.2.2.isSome (k.changed && (selection (program account c) k).2.2.2.isNone)
        (windowSubs · []) (selection (program account c) k).2.2.1 =
      (selection (program account c) k).2.2.1.toList.map fun x => (x.1,post .ordinary (program account c) k x) := by
    unfold drawings post heard
    rw [silent]; rfl
  rw [shape c _ silent,shape d _ silent']
  revert gone drawn
  generalize departures (flushed x).state _ = gs
  generalize departures (flushed y).state _ = gs'
  generalize List.map (fun z => (z.1,post .ordinary (program account c) (flushed x) z)) _ = ds
  generalize List.map (fun z => (z.1,post .ordinary (program account d) (flushed y) z)) _ = ds'
  intro gone drawn
  -- What waits for the next turn.
  have todo (s t : Owner → Option (WindowState Msg lim)) :
      Pairs (fun x y : Owner × HostInput Msg Unit => x.1 = y.1 ∧ TodoAlike (s x.1) (t y.1) x.2 y.2)
        (gs.flatMap (fun x => History.awaited x.1 x.2) ++ ds.flatMap fun x => History.awaited x.1.owner x.2)
        (gs'.flatMap (fun x => History.awaited x.1 x.2) ++ ds'.flatMap fun x => History.awaited x.1.owner x.2) :=
    (gone.flatMap fun x y h => h.1.awaited s t).append (drawn.flatMap fun x y h => h.1.1.awaited s t)
  have unread := unread_pairs (s := fun _ => none) (t := fun _ => none) (todo (fun _ => none) fun _ => none)
  have plain : ∀ z ∈ (gs.flatMap (fun x => History.awaited (ρ := Unit) x.1 x.2) ++
      ds.flatMap fun x => History.awaited (ρ := Unit) x.1.owner x.2).flatMap (·.2.unread), z.message.Plain := by
    intro z mem
    obtain ⟨y,own,mem⟩ := List.mem_flatMap.mp mem
    rcases List.mem_append.mp own with own | own
    · obtain ⟨g,at_,own⟩ := List.mem_flatMap.mp own
      exact (gone.partner at_).elim fun _ h => h.1.calm y own z mem
    · obtain ⟨g,at_,own⟩ := List.mem_flatMap.mp own
      exact (drawn.partner at_).elim fun _ h => h.1.1.calm y own z mem
  have plain' := alike_plain unread plain
  have among {g : Owner × Runtime.Publication Unit Msg lim} (mem : g ∈ gs) (z) (own : z ∈ g.2.retry) :
      z ∈ (gs.flatMap (fun x => History.awaited (ρ := Unit) x.1 x.2) ++
        ds.flatMap fun x => History.awaited (ρ := Unit) x.1.owner x.2).flatMap (·.2.unread) := by
    refine List.mem_flatMap.mpr ⟨(g.1,.retry g.2.retry),List.mem_append_left _ (List.mem_flatMap.mpr ⟨g,mem,?_⟩),own⟩
    unfold History.awaited
    cases retry : g.2.retry with
    | nil => rw [retry] at own; cases own
    | cons => exact .head _
  revert todo unread plain plain' among
  generalize gs.flatMap (fun x => History.awaited (ρ := Unit) x.1 x.2) ++ ds.flatMap (fun x => History.awaited (ρ := Unit) x.1.owner x.2) = ts
  generalize gs'.flatMap (fun x => History.awaited (ρ := Unit) x.1 x.2) ++ ds'.flatMap (fun x => History.awaited (ρ := Unit) x.1.owner x.2) = ts'
  intro todo unread plain plain' among
  have housed : Housed (fun v w => WindowAlike v w ∧ level (flushed x).state.model v.host (ts.flatMap (·.2.unread)) =
      level (flushed y).state.model w.host (ts'.flatMap (·.2.unread))) (History.housed Unit gs ds) (History.housed Unit gs' ds') := by
    unfold History.housed
    refine drawn.foldl (P := Housed _) (fun a b x y h one => ?_) (gone.foldl (P := Housed _) (fun a b x y h one => ?_) ?_)
    · rw [← one.1.1.owner]
      exact h.insert _ ⟨one.1.1.window,one.1.2.2 _ _ unread plain⟩
    · have ends : (History.awaited (ρ := Unit) x.1 x.2).isEmpty = (History.awaited (ρ := Unit) y.1 y.2).isEmpty := by
        rw [Bool.eq_iff_iff,List.isEmpty_iff_length_eq_zero,List.isEmpty_iff_length_eq_zero,
          (one.1.awaited (fun _ => none) fun _ => none).1]
      rw [← ends,← one.1.owner]
      split
      · exact h
      · rename_i some_
        exact h.insert _ ⟨one.1.window,one.1.level _ _ (by simpa using some_) unread.1 plain plain' (among one.2.1)⟩
    · exact ⟨fun o => by simp only [Std.HashMap.getElem?_empty]; exact .none,rfl⟩
  have stop : (flushed x).state.stopping = (flushed y).state.stopping := next.part (·.state.stopping) fun _ _ => rfl
  have added : (flushed x).added = (flushed y).added := next.part (·.added) fun _ _ => rfl
  have changed : (flushed x).changed = (flushed y).changed := next.part (·.changed) fun _ _ => rfl
  have global := registering_alike (m := flushed x) (n := flushed y) next.machine.global []
  rw [stop,added,changed,sel.failed,sel.count]
  have base (b : Bool) :
      let p := if b then registering (flushed x).state [] else ((flushed x).state,[])
      let q := if b then registering (flushed y).state [] else ((flushed y).state,[])
      HostAlike p.1.global q.1.global ∧ p.2 = q.2 ∧ p.1.model = (flushed x).state.model ∧ q.1.model = (flushed y).state.model ∧
        ∀ declared, ({p.1 with model := {},declared,windows := ∅,global := {}} : Windows.State Model Msg lim) =
          {q.1 with model := {},declared,windows := ∅,global := {}} := by
    cases b with
    | false => exact ⟨next.global,rfl,rfl,rfl,fun d => congrArg (·.state) (next.rest d)⟩
    | true => exact ⟨hostAlike_iff.mpr global.1,global.2,rfl,rfl,fun d =>
        congrArg (fun k : Machine lim => {k.state with subscriptions := []}) (next.rest d)⟩
  generalize ((flushed y).changed && (selection (program account d) (flushed y)).2.2.2.isNone ||
    ((flushed y).state.stopping || (selection (program account d) (flushed y)).2.1.slots.isEmpty) || !(flushed y).added.isEmpty) = news
  have base := base news
  dsimp only at base
  revert base
  generalize (if news = true then registering (flushed x).state [] else ((flushed x).state,[])) = p
  generalize (if news = true then registering (flushed y).state [] else ((flushed y).state,[])) = q
  intro ⟨global,errors,model,model',base⟩
  have posts (f : Runtime.Publication Unit Msg lim → List Error) (g : Runtime.Publication Unit Msg lim → List TaskId)
      (blind : ∀ (k : Runtime.Publication Unit Msg lim) state retry, f {k with state,retry} = f k ∧ g {k with state,retry} = g k)
      {o q : Owner} {u v : Runtime.Publication Unit Msg lim} (h : PostAlike o q u v) : f u = f v ∧ g u = g v := by
    have one := h.related.rest
    have a := congrArg (fun k => (f k,g k)) one
    simp only [(blind _ _ _).1,(blind _ _ _).2] at a
    exact ⟨((blind u v.state []).1.symm.trans (congrArg f one)).trans (blind v v.state []).1,
      ((blind u v.state []).2.symm.trans (congrArg g one)).trans (blind v v.state []).2⟩
  have each {o q : Owner} {u v : Runtime.Publication Unit Msg lim} (h : PostAlike o q u v) :
      u.errors = v.errors ∧ u.cancelTasks = v.cancelTasks := posts (·.errors) (·.cancelTasks) (fun _ _ _ => ⟨rfl,rfl⟩) h
  have goneErrors : gs.flatMap (·.2.errors) = gs'.flatMap (·.2.errors) := gone.same fun x y h => (each h.1).1
  have goneTasks : (gs.flatMap fun x => x.2.cancelTasks.map (x.1,·)) = gs'.flatMap fun x => x.2.cancelTasks.map (x.1,·) :=
    gone.same fun x y h => by rw [(each h.1).2,h.1.owner]
  have drawnErrors : ds.flatMap (·.2.errors) = ds'.flatMap (·.2.errors) := drawn.same fun x y h => (each h.1.1).1
  have drawnTasks : (ds.flatMap fun x => x.2.cancelTasks.map (x.1.owner,·)) = ds'.flatMap fun x => x.2.cancelTasks.map (x.1.owner,·) :=
    drawn.same fun x y h => by rw [(each h.1.1).2,h.1.1.owner]
  have frames : ds.filterMap pictured = ds'.filterMap pictured := by
    refine Pairs.eq (drawn.filterMap fun x y h => ?_)
    have rest := h.1.1.related.rest
    have shown : x.2.published = y.2.published := congrArg (·.published) rest
    have ops : x.2.ops = y.2.ops := congrArg (·.ops) rest
    have title : x.2.state.title = y.2.state.title := h.1.1.related.state.part (·.title)
    have focus : x.2.state.host.route.focus = y.2.state.host.route.focus := h.1.1.related.state.host.route.part (·.focus)
    have options : x.1.window.options = y.1.window.options := congrArg (·.options) h.1.2.1.rest
    have same : pictured x = pictured y := by
      unfold pictured
      rw [shown,h.1.1.owner,title,options,ops,focus]
    rw [same]
    cases pictured y with
    | none => exact .none
    | some => exact .some rfl
  refine ⟨?_,?_⟩
  · exact {
      shown := by dsimp only; rw [model,model']; exact next.shown
      secret := by dsimp only; rw [model,model']; exact next.secret
      declared := sel.declared
      global := global
      windows := fun o => by
        have h := housed.1 o
        dsimp only
        cases a : (History.housed Unit gs ds)[o]? <;> cases b : (History.housed Unit gs' ds')[o]? <;> rw [a,b] at h <;> cases h
        · exact .none
        · rename_i h; exact .some h.1
      size := housed.2
      todo := todo (fun o => (History.housed Unit gs ds)[o]?) fun o => (History.housed Unit gs' ds')[o]?
      settled := fun o v w a b => by
        have h := housed.1 o
        dsimp only at a b
        rw [a,b] at h
        rw [settled_level,settled_level]
        dsimp only
        rw [model,model']
        cases h with | some h => exact h.2
      rest := fun declared => by
        have first := next.rest declared
        have second := base declared
        refine Machine.same ?_ rfl rfl rfl rfl rfl rfl ?_ ?_ ?_ ?_ ?_ ?_
        · have := congrArg (fun k : Windows.State Model Msg lim =>
            {k with roster := (selection (program account d) (flushed y)).2.1.state
                    stopping := (flushed y).state.stopping || (selection (program account d) (flushed y)).2.1.slots.isEmpty}) second
          rw [sel.roster]
          exact this
        · exact congrArg (·.serializeClipboard) first
        · exact congrArg (·.clipboard) first
        · exact congrArg (·.drive) first
        · exact congrArg (·.pointed) first
        · exact congrArg (·.pastes) first
        · exact congrArg (·.scope) first}
  · refine ⟨out.processed,?_⟩
    have old := out.rest
    dsimp only
    rw [goneErrors,goneTasks,drawnErrors,drawnTasks,frames,errors,sel.removed,sel.roster,sel.added]
    cases a; cases b
    simp only [Output.mk.injEq] at old ⊢
    simp [old]

end LeanGtk.Login
