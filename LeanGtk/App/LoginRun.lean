import LeanGtk.App.LoginHost
import LeanGtk.App.LoginTurn.Arrive
import LeanGtk.App.LoginTurn.Drawn

/-! # What holds of the windows of every run (Plan.md §4.9 X-6, §4.11 C-5, review/PLAN.md §4b.host)

The statements about one window of a turn ask something of the machine. Here it is proved for every run of the sign-in program
with quiet settings, also with a restricted profile:

* no command waits, no window hears a subscription, and neither does the application (`Bare`);
* every message that waits reaches the program (`Windows.History.Arriving`);
* the view with the keyboard is not behind the program in a way that counts (`Current`).

No running code uses this module. -/

namespace LeanGtk.Login

open WindowRoster Windows Windows.History

variable {lim : Limits} {account : String} {check : String → Outcome} {profile : Option Restricted.Profile}

theorem program_calm (account : String) (check : String → Outcome) (msg : Msg) (m : Model) :
    ((program account check).update msg m).2 = [] := rfl

/-! ## No command and no subscription -/

/-- **No command waits, and nobody hears a subscription.** -/
structure Bare (m : Machine lim) : Prop where
  waiting : m.waiting = []
  global : m.state.subscriptions = []
  windows : ∀ (o : Owner) w, m.state.windows[o]? = some w → w.subscriptions = []
  /-- No message waits for the application as a whole. -/
  queue : m.state.global.queue.items = #[]

/-- The routes of a machine as the lemmas about one route want them. -/
def Routed (m : Machine lim) : Prop := ∀ (o : Owner) w, m.state.windows[o]? = some w →
  w.host.route.Ready (Held m.state.model.shown.field o) ∧ ∀ r, w.host.route.root = some r → r.Each Telling

/-- **The keys for copy and cut do nothing**: a view with a text is the password field. -/
theorem live_secret {s : Route.State Msg lim SecureAction.State} {k : Nat} {o : Owner} (ready : s.Ready (Held k o))
    (tell : ∀ r, s.root = some r → r.Each Telling) (f : Route.LiveField Msg lim) (live : s.liveField = some f) :
    f.secret = true := by
  have view := s.liveField_target f live
  cases line : s.editor.isSome with
  | true =>
    obtain ⟨t,field,secret,found,eq⟩ := focused_field ready tell line
    refine s.concealed_secret t found ?_ f live
    unfold Route.concealed
    rw [eq]
    rfl
  | false =>
    exfalso
    unfold Route.State.liveField at live
    simp only [bind,pure] at live
    obtain ⟨t,_,live⟩ := Option.bind_eq_some_iff.mp live
    obtain ⟨own,_,live⟩ := Option.bind_eq_some_iff.mp live
    split at live
    · rename_i ed found
      obtain ⟨r,root,t,mem,binding⟩ := ready.seated.2 (Route.Editors.lookup_nonempty found)
      unfold Route.editorBinding at binding
      rw [(ready.plain r root t mem).1] at binding
      cases a : t.handlers.onChange.isSome <;> rw [a] at binding <;> cases binding
    · cases none_ : s.editor with
      | none => rw [none_] at live; cases live
      | some _ => rw [none_] at line; cases line

/-- So an input leaves no command. -/
theorem received_writes {p : Program Model Msg Empty Unit} {s : Runtime.State Model Msg lim} {k : Nat} {o : Owner}
    (ready : s.host.route.Ready (Held k o)) (tell : ∀ r, s.host.route.root = some r → r.Each Telling) (i : HostInput Msg Unit) :
    (received profile p s i).writes (ε := Empty) = [] := by
  have clips : (received profile p s i).clips = (Runtime.receiveInput p s i).clips := by
    cases profile with
    | none => rfl
    | some cfg => exact (Restricted.cutInput_spec cfg p s i).2.2
  have reads : ∀ c ∈ (Runtime.receiveInput p s i).clips, ∃ ticket, c = .read ticket := by
    cases i with
    | native raw =>
      refine Route.native_secret _ _ _ _ fun f live => ?_
      refine live_secret ready tell f ?_
      rw [← live]
      exact (Route.State.arm_liveField ..).symm
    | clock now =>
      have none_ : (Runtime.receiveInput p s (.clock now)).clips = [] := Host.clock_clips ..
      rw [none_]
      exact fun c mem => by cases mem
    | pasted ticket text =>
      have none_ : (Runtime.receiveInput p s (.pasted ticket text)).clips = [] := by
        change (Route.pasted _ _ ticket text).clips = []
        unfold Route.pasted
        repeat' first | rfl | split | (dsimp only; split)
      rw [none_]
      exact fun c mem => by cases mem
    | scale value =>
      have none_ : (Runtime.receiveInput p s (.scale value)).clips = [] := by
        unfold Runtime.receiveInput Runtime.State.heed
        repeat' first | rfl | split | (dsimp only; split)
      rw [none_]
      exact fun c mem => by cases mem
    | _ => intro c mem; cases mem
  unfold Host.Output.writes
  rw [clips]
  refine List.filterMap_eq_nil_iff.mpr fun c mem => ?_
  obtain ⟨_,rfl⟩ := reads c mem
  rfl

/-- An input and its messages leave a machine bare. -/
theorem Bare.staged {m : Machine lim} (bare : Bare m) (routed : Routed m) :
    Bare (staged profile .ordinary (program account check) m).1 := by
  cases todo : m.todo with
  | nil => rw [staged_idle profile _ todo]; exact bare
  | cons y tail =>
    obtain ⟨o,i⟩ := y
    cases there : m.state.windows[o]? with
    | none => rw [staged_gone profile _ todo there]; exact ⟨bare.waiting,bare.global,bare.windows,bare.queue⟩
    | some w =>
      have turn := staged_turn profile (program_calm account check) todo there
      obtain ⟨ready,tell⟩ := routed o w there
      have writes := received_writes (profile := profile) (p := program account check) (s := m.single w)
        (k := m.state.model.shown.field) (o := o) ⟨ready.every,ready.seated,ready.plain⟩ tell i
      refine ⟨?_,by rw [turn.state]; exact bare.global,fun q v here => ?_,by rw [turn.state]; exact bare.queue⟩
      · unfold Machine.waiting
        rw [turn.pending,turn.staged,writes]
        exact bare.waiting
      · rw [turn.state] at here
        dsimp only at here
        rw [Std.HashMap.getElem?_insert] at here
        split at here
        · rw [← Option.some.inj here]
          exact (Runtime.update_subs .ordinary (program account check) (m.single w) _ [] i m.drive).trans (bare.windows o w there)
        · exact bare.windows q v here

theorem no_subs {m : Machine lim} (none_ : m.state.subscriptions = []) (delta : Delta Msg) (failure : Option Error) :
    publicationSubs (program account check) m delta failure = [] := by
  unfold publicationSubs
  repeat' split
  · rfl
  · rfl
  · exact none_

private theorem post_bare {m : Machine lim} (none_ : m.state.subscriptions = []) (x : Slot Msg × WindowState Msg lim)
    (own : x.2.subscriptions = []) : (post .ordinary (program account check) m x).state.subscriptions = [] := by
  have deaf : heard (program account check) m = fun _ => [] := by
    funext key
    unfold heard
    rw [no_subs none_]
    rfl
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
  · have after := Runtime.publishWindow_subs .ordinary (offeredWindow (remodelled (program account check) m) x.2) x.1.window []
    dsimp only at after
    split at after
    · exact after
    · rcases after with same | none_
      · rw [same]; unfold offeredWindow; split <;> exact own
      · exact none_
  · exact own

/-- **So does a whole budget.** -/
theorem Bare.budget {m : Machine lim} (bare : Bare m) (routed : Routed m) :
    Bare (proceed profile (program account check) m .ordinary).1 := by
  have input := bare.staged (account := account) (check := check) (profile := profile) routed
  rcases proceed_split profile (program account check) m input.waiting with
    ⟨state,_,waits,_⟩ | ⟨_,t,out,same,_,empty,_,busy,state,_,waits⟩
  · exact ⟨waits,by rw [state]; exact input.global,by rw [state]; exact input.windows,by rw [state]; exact input.queue⟩
  · have none_ : t.state.subscriptions = [] := by rw [same]; exact input.global
    have leaves := publication_leaves profile .ordinary (program account check) t out busy
    refine ⟨waits.trans (leaves.2.1 empty),?_,fun o v here => ?_,by rw [state,leaves.2.2.2.2.2.2,same]; exact input.queue⟩
    · rw [state]
      rcases leaves.2.2.1 with eq | eq
      · exact eq.trans none_
      · exact eq.trans (no_subs none_ _ _)
    · rw [state] at here
      rcases (published_window profile (program account check) t out busy).2 o v here with ⟨x,found,rfl⟩ | ⟨w,old,rfl⟩
      · refine post_bare none_ x ?_
        rcases selection_unused _ t x (paintedSlot_mem found).1 with stored | ⟨_,unused⟩
        · rw [same] at stored; exact input.windows _ _ stored
        · exact unused.1
      · rfl

/-! ## The field on the screen and the field of the program -/

/-- A view of window `o` that takes text is the password field with this number. -/
def Exact (a : Nat) (o : Owner) (u : Nature Msg) : Prop :=
  u.handlers.onChange = none ∨ o.key = .main ∧ ∃ s, u.handlers = fieldHandlers a s

/-- Only the main window has a field, so in the others the number does not matter. -/
theorem Exact.other {a b : Nat} {o : Owner} (other : o.key ≠ .main) {u : Nature Msg} (h : Exact a o u) : Exact b o u :=
  h.elim .inl fun no => absurd no.1 other

theorem Held.other {a b : Nat} {o : Owner} (other : o.key ≠ .main) {h : Handlers Msg} (held : Held a o h) : Held b o h :=
  held.elim .inl fun no => absurd no.1 other

theorem Sent.other {a b : Nat} {o : Owner} (other : o.key ≠ .main) {msg : Msg} (h : Sent a o msg) : Sent b o msg :=
  fun field s eq => absurd (h field s eq).1 other

/-- **How far the screen is behind the program.** The views on the screen have the field `a` or none, the declared ones the field
`b` or none, and all messages that wait are of fields up to `a`. If `a` is not the field of the program now, the program has no
secret. -/
structure Paced (a b : Nat) (m : Machine lim) : Prop where
  order : a ≤ b
  now : b ≤ m.state.model.shown.field
  secret : m.state.model.secret = .empty ∨ m.state.model.shown.phase = .signedOut ∧ a = m.state.model.shown.field
  /-- What waits and what is shown, whatever is declared. -/
  every : ∃ old, ({m with state.declared := old} : Machine lim).Every (Held a) (Sent a)
  roots : ∀ (o : Owner) w, m.state.windows[o]? = some w → ∀ r, w.host.route.root = some r → r.Each (Exact a o)
  declared : Declares (Held b) m.state.declared
  natures : ∀ w ∈ m.state.declared.windows, ∀ o : Owner, o.key = w.key → ∀ n ∈ w.content.nodes, n.Each (Exact b o)

/-- What the program declares has the field of its model. -/
private theorem declares {m : Model} {scale : Scale} {ws : WindowSet Msg} (ok : (program account check).windows m lim scale = .ok ws) :
    Declares (Held m.shown.field) ws ∧
      ∀ w ∈ ws.windows, ∀ o : Owner, o.key = w.key → ∀ n ∈ w.content.nodes, n.Each (Exact m.shown.field o) := by
  refine ⟨((tells account check).shows_ m).1 lim scale ws ok,fun w mem o key n here => ?_⟩
  rw [Scene.checked_windows ok] at mem
  rcases List.mem_cons.mp mem with rfl | mem
  · replace here := Array.mem_toList_iff.mpr here
    revert n
    change ∀ n, n ∈ (main account m).nodes.toList → n.Each (Exact m.shown.field o)
    obtain ⟨⟨phase,failed,number⟩,s⟩ := m
    cases phase
    all_goals
      repeat' first
        | exact List.forall_mem_nil _
        | refine List.forall_mem_cons.mpr ⟨?_,?_⟩
        | refine Nested.Every.node (α := Node Msg) ?_ ?_
    all_goals first
      | exact .inl rfl
      | exact .inr ⟨key,s,rfl⟩
  · cases List.mem_singleton.mp mem
    replace here := Array.mem_toList_iff.mpr here
    revert n
    change ∀ n, n ∈ (status m.shown).nodes.toList → n.Each (Exact m.shown.field o)
    repeat' first
      | exact List.forall_mem_nil _
      | refine List.forall_mem_cons.mpr ⟨?_,?_⟩
      | refine Nested.Every.node (α := Node Msg) ?_ ?_
    all_goals exact .inl rfl

/-- Messages of old fields bring no secret. -/
private theorem secret_after {a : Nat} (msgs : List Msg) (old : ∀ msg ∈ msgs, ∀ field s, msg = .typed field s → field ≤ a) {m : Model}
    (le : a ≤ m.shown.field) (h : m.secret = .empty ∨ m.shown.phase = .signedOut ∧ a = m.shown.field) :
    let next := (program account check).after m msgs
    m.shown.field ≤ next.shown.field ∧ (next.secret = .empty ∨ next.shown.phase = .signedOut ∧ a = next.shown.field) := by
  induction msgs generalizing m with
  | nil => exact ⟨Nat.le_refl _,h⟩
  | cons x xs ih =>
    have grown := field_grows check x m
    have one : (step check x m).secret = .empty ∨ (step check x m).shown.phase = .signedOut ∧ a = (step check x m).shown.field := by
      cases x with
      | typed field s =>
        have small := old _ (.head _) field s rfl
        simp only [step]
        split
        · rename_i here
          exact .inr ⟨here.1,Nat.le_antisymm le (here.2 ▸ small)⟩
        · exact h
      | submit => simp only [step]; split <;> exact .inl rfl
      | act => exact .inl rfl
    have rest := ih (fun msg mem => old msg (.tail _ mem)) (Nat.le_trans le grown) one
    exact ⟨Nat.le_trans grown rest.1,rest.2⟩

/-- An input and its messages keep the pace. -/
private theorem Paced.staged [Unicode.LineEndsAlone] {a b : Nat} {m : Machine lim} (h : Paced a b m) :
    Paced a b (staged profile .ordinary (program account check) m).1 := by
  obtain ⟨old,every⟩ := h.every
  have stage : (Windows.History.staged profile .ordinary (program account check) {m with state.declared := old}).1.Every (Held a) (Sent a) ∧
      (∀ x ∈ (Windows.History.staged profile .ordinary (program account check) {m with state.declared := old}).2.processed, Sent a x.1 x.2) ∧
      (Windows.History.staged profile .ordinary (program account check) {m with state.declared := old}).1.state.model =
        (program account check).after m.state.model
          ((Windows.History.staged profile .ordinary (program account check) {m with state.declared := old}).2.processed.map Prod.snd) :=
    stage_every (p := program account check)
      ⟨fun _ _ _ _ _ mem => (by cases mem),fun _ _ _ _ eq => (by cases eq)⟩ (fun _ _ h => h.gives) every profile
  rw [staged_declared] at stage
  obtain ⟨next,said,model⟩ := stage
  dsimp only at next said model
  have after := secret_after (account := account) (check := check) (a := a)
    ((Windows.History.staged profile .ordinary (program account check) m).2.processed.map Prod.snd)
    (fun msg mem field s eq => by
      obtain ⟨y,there,rfl⟩ := List.mem_map.mp mem
      exact (said y there field s eq).2) (Nat.le_trans h.order h.now) h.secret
  rw [← model] at after
  have kept : (Windows.History.staged profile .ordinary (program account check) m).1.state.declared = m.state.declared := by
    have := congrArg (fun r => r.1.state.declared) (staged_declared profile (program account check) m m.state.declared)
    exact this
  refine ⟨h.order,Nat.le_trans h.now after.1,after.2,⟨old,next⟩,fun o w here r root => ?_,by rw [kept]; exact h.declared,
    by rw [kept]; exact h.natures⟩
  cases todo : m.todo with
  | nil => rw [staged_idle profile _ todo] at here; exact h.roots o w here r root
  | cons y tail =>
    obtain ⟨q,i⟩ := y
    cases there : m.state.windows[q]? with
    | none => rw [staged_gone profile _ todo there] at here; exact h.roots o w here r root
    | some v =>
      have turn := staged_turn profile (program_calm account check) todo there
      rw [turn.state] at here
      dsimp only at here
      rw [Std.HashMap.getElem?_insert] at here
      split at here
      · rename_i eq
        cases eq_of_beq eq
        rw [← Option.some.inj here] at root
        change (received profile (program account check) (m.single v) i).state.route.root = some r at root
        rw [(received_shows profile (program account check) (m.single v) i).1] at root
        exact h.roots _ v there r root
      · exact h.roots o w here r root

/-- The settings of each window are those of the launch. -/
def Hosted (host : Host.Config Msg lim) (m : Machine lim) : Prop :=
  m.state.cfg.host = host ∧ ∀ (o : Owner) w, m.state.windows[o]? = some w → w.cfg.host = host

theorem hosted {host : Host.Config Msg lim} {m : Machine lim} (watched : ∀ o, ∃ a, Monitored host m o a) : Hosted host m := by
  refine ⟨(watched ⟨.main,0⟩).elim fun _ h => h.1,fun o w there => ?_⟩
  obtain ⟨a,_,holds⟩ := watched o
  rw [there] at holds
  exact holds.2.2.2.1

/-- Two elements of a list with the same key are the same, if no key comes twice. -/
private theorem same_of_nodup {α β : Type} {f : α → β} {xs : List α} (apart : (xs.map f).Nodup) {x y : α} (hx : x ∈ xs) (hy : y ∈ xs)
    (eq : f x = f y) : x = y := by
  induction xs with
  | nil => cases hx
  | cons z zs ih =>
    obtain ⟨head,rest⟩ := List.nodup_cons.mp apart
    rcases List.mem_cons.mp hx with one | one <;> rcases List.mem_cons.mp hy with two | two
    · rw [one,two]
    · exact absurd (List.mem_map.mpr ⟨y,two,by rw [← eq,one]⟩) head
    · exact absurd (List.mem_map.mpr ⟨x,one,by rw [eq,two]⟩) head
    · exact ih rest one two

/-- **A publication keeps the pace.** The main window is drawn from the new declaration, or it keeps its old view. -/
private theorem Paced.published [Unicode.LineEndsAlone] {host : Host.Config Msg lim} (quiet : Quiet lim host) {a b : Nat}
    {t : Machine lim} {out : Output Msg Empty} (h : Paced a b t) (none_ : t.state.subscriptions = []) (waits : t.waiting = [])
    (busy : publicationIdle t = false) (own : Hosted host t)
    (own' : Hosted host (publication profile .ordinary (program account check) t out).1) :
    ∃ a b, Paced a b (publication profile .ordinary (program account check) t out).1 := by
  let p := program account check
  have leaves := publication_leaves profile .ordinary p t out busy
  have shape := published_window profile p t out busy
  have source := selection_declared p t
  have apart := selection_apart p t
  have live := selection_live p t
  have deaf : heard p t = fun _ => [] := by
    funext key
    unfold heard
    rw [no_subs none_]
    rfl
  -- The declaration after the publication.
  obtain ⟨b',le,now,declared,natures⟩ : ∃ b', b ≤ b' ∧ b' ≤ t.state.model.shown.field ∧ Declares (Held b') (selection p t).1 ∧
      ∀ w ∈ (selection p t).1.windows, ∀ o : Owner, o.key = w.key → ∀ n ∈ w.content.nodes, n.Each (Exact b' o) := by
    rcases source.2 with ok | same
    · have := declares ok
      exact ⟨_,h.now,Nat.le_refl _,this.1,this.2⟩
    · rw [same]; exact ⟨b,Nat.le_refl _,h.now,h.declared,h.natures⟩
  obtain ⟨old,every⟩ := h.every
  -- The number of the field on the screen afterwards.
  obtain ⟨a',up,low,which,drawn⟩ : ∃ a', a ≤ a' ∧ a' ≤ b' ∧ (a' = a ∨ a' = b') ∧
      (∀ x ∈ (selection p t).2.2.1.toList, x.1.owner.key = .main →
        a' = if (post .ordinary p t x).published then b' else a) := by
    by_cases yes : ∃ x ∈ (selection p t).2.2.1.toList, x.1.owner.key = .main ∧ (post .ordinary p t x).published = true
    · obtain ⟨x,mem,key,yes⟩ := yes
      refine ⟨b',Nat.le_trans h.order le,Nat.le_refl _,.inr rfl,fun y there main => ?_⟩
      have one := live x mem
      have two := live y there
      simp only [WindowRoster.State.live,beq_iff_eq] at one two
      rw [key] at one
      rw [main,one] at two
      cases same_of_nodup (f := (·.1.owner)) apart.1 mem there (Option.some.inj two)
      rw [yes]; rfl
    · refine ⟨a,Nat.le_refl _,Nat.le_trans h.order le,.inl rfl,fun x mem main => ?_⟩
      rw [ite_eq_right fun ok => yes ⟨x,mem,main,ok⟩]
  have stored (o : Owner) (w : WindowState Msg lim) (there : t.state.windows[o]? = some w) (k : Nat) (le : a ≤ k) :
      Runtime.State.Every (Held k o) (Sent k o) w :=
    (every.windows o w there).mono (fun _ h => h.mono le) (fun _ h => h.mono le) (by rw [own.2 o w there]; exact quiet.gives k o)
  -- Each selected window.
  have posted (x : Slot Msg × WindowState Msg lim) (mem : x ∈ (selection p t).2.2.1.toList) :
      ((post .ordinary p t x).state.cfg.host = host →
        Runtime.State.Every (Held a' x.1.owner) (Sent a' x.1.owner) (post .ordinary p t x).state) ∧
      (∀ y ∈ (post .ordinary p t x).retry, Sent a' x.1.owner y.message) ∧
        ∀ r, (post .ordinary p t x).state.host.route.root = some r → r.Each (Exact a' x.1.owner) := by
    have before (k : Nat) (le : a ≤ k) : Runtime.State.Every (Held k x.1.owner) (Sent k x.1.owner) x.2 := by
      rcases selection_unused p t x mem with here | ⟨_,unused⟩
      · exact stored _ _ here k le
      · exact unused.2.2.2.2 _ _ (by rw [own.1]; exact quiet.gives k _)
    have shown : ∀ r, x.2.host.route.root = some r → r.Each (Exact a x.1.owner) := by
      rcases selection_unused p t x mem with here | ⟨_,unused⟩
      · exact h.roots _ _ here
      · intro r root; rw [unused.2.2.1] at root; cases root
    have number := drawn x mem
    have key := apart.2 x mem
    unfold post at number ⊢
    rw [deaf] at number ⊢
    cases yes : (paint .ordinary (refused p t) (remodelled p t) (fun _ => []) x).published with
    | true =>
      rw [yes] at number
      have all := paint_drawn (P := Held b' x.1.owner) (Q := Sent b' x.1.owner) (R := Exact b' x.1.owner)
        ((tells account check).silent {shown := {field := b'}} _) (fun _ h => h.gives) (before b' (Nat.le_trans h.order le))
        (declared _ (source.1 x mem) _ key.symm) (fun _ mem => by cases mem) (.inl rfl) (natures _ (source.1 x mem) _ key.symm) yes
      by_cases main : x.1.owner.key = .main
      · rw [number main]; exact ⟨fun _ => all.1.1,all.1.2,all.2⟩
      · exact ⟨fun same => all.1.1.mono (fun _ h => h.other main) (fun _ h => h.other main) (by rw [same]; exact quiet.gives _ _),
          fun y mem => (all.1.2 y mem).other main,fun r root u part v inner => (all.2 r root u part v inner).other main⟩
    | false =>
      have all := paint_undrawn (P := Held a' x.1.owner) (Q := Sent a' x.1.owner) (fun _ h => h.gives) (before a' up) yes
      refine ⟨fun _ => all.1.1,all.1.2,fun r root => ?_⟩
      have root' : x.2.host.route.root = some r := by
        rcases all.2 with none_ | same
        · rw [none_] at root; cases root
        · exact same ▸ root
      by_cases main : x.1.owner.key = .main
      · have eq := number main
        rw [yes] at eq
        rw [eq]; exact shown r root'
      · exact fun u part v inner => (shown r root' u part v inner).other main
  refine ⟨a',b',low,by rw [leaves.2.2.2.2.2.1]; exact now,?_,⟨old,?_⟩,fun o w here r root => ?_,by rw [leaves.2.2.2.2.1]; exact declared,
    by rw [leaves.2.2.2.2.1]; exact natures⟩
  · rw [leaves.2.2.2.2.2.1]
    exact h.secret.imp_right fun ⟨out,eq⟩ => ⟨out,Nat.le_antisymm (Nat.le_trans low now) (eq ▸ up)⟩
  · refine ⟨fun o w here => ?_,fun x mem => ?_,fun x mem => ?_,fun w mem o key n here => ?_,fun o => ?_,fun x mem => ?_,fun o => ?_⟩
    · rcases shape.2 o w here with ⟨x,found,rfl⟩ | ⟨v,there,rfl⟩
      · obtain ⟨mem,rfl⟩ := paintedSlot_mem found
        exact (posted x mem).1 (own'.2 _ _ here)
      · exact (Runtime.shutdown_says (fun _ h => h.gives) (stored o v there a' up)).1
    · rcases leaves.1 x mem with pump | ⟨y,here,rfl⟩ | ⟨w,here,eq⟩
      · rw [pump]; trivial
      · exact (posted y here).2.1
      · rw [eq]; exact (Runtime.shutdown_says (fun _ h => h.gives) (stored _ w here a' up)).2
    · have := leaves.2.1 waits
      change x ∈ (History.publication profile .ordinary (program account check) t out).1.waiting at mem
      rw [this] at mem; cases mem
    · exact Nested.Every.mono (fun _ h => h.mono up) (every.declared w mem o key n here)
    · exact leaves.2.2.2.1 _ _ ((every.global o).mono (fun _ h => h.mono up) (fun _ h => h.mono up))
        (by rw [no_subs none_]; exact fun _ mem => by cases mem)
    · change x ∈ (History.publication profile .ordinary (program account check) t out).1.state.subscriptions at mem
      rcases leaves.2.2.1 with eq | eq
      · rw [eq,none_] at mem; cases mem
      · rw [eq,no_subs none_] at mem; cases mem
    · change (History.publication profile .ordinary (program account check) t out).1.state.cfg.host.routing.Gives _
      rw [own'.1]; exact quiet.gives a' o
  · rcases shape.2 o w here with ⟨x,found,rfl⟩ | ⟨v,there,rfl⟩
    · obtain ⟨mem,rfl⟩ := paintedSlot_mem found
      exact (posted x mem).2.2 r root
    · rw [shutdown_blank] at root; cases root

/-- **So does a whole budget.** -/
private theorem Paced.budget [Unicode.LineEndsAlone] {host : Host.Config Msg lim} (quiet : Quiet lim host) {a b : Nat} {m : Machine lim}
    (h : Paced a b m) (bare : Bare m) (routed : Routed m) (watched : ∀ o, ∃ a, Monitored host m o a)
    (own' : Hosted host (proceed profile (program account check) m .ordinary).1) :
    ∃ a b, Paced a b (proceed profile (program account check) m .ordinary).1 := by
  have input := h.staged (account := account) (check := check) (profile := profile)
  have calm := bare.staged (account := account) (check := check) (profile := profile) routed
  have own : Hosted host (Windows.History.staged profile .ordinary (program account check) m).1 :=
    hosted fun o => (watched o).elim fun _ prior => ⟨_,stage_monitored profile .ordinary _ m o prior⟩
  -- The pace depends on the state and on what waits.
  have move {a b : Nat} {x y : Machine lim} (h : Paced a b x) (state : y.state = x.state) (todo : ∀ z ∈ y.todo, z ∈ x.todo)
      (waits : y.waiting = []) : Paced a b y := by
    obtain ⟨old,every⟩ := h.every
    refine ⟨h.order,by rw [state]; exact h.now,by rw [state]; exact h.secret,⟨old,?_⟩,by rw [state]; exact h.roots,
      by rw [state]; exact h.declared,by rw [state]; exact h.natures⟩
    refine ⟨?_,fun z mem => every.todo z (todo z mem),fun z mem => ?_,every.declared,?_,?_,?_⟩
    · change ∀ (o : Owner) w, y.state.windows[o]? = some w → _
      rw [state]; exact every.windows
    · change z ∈ y.waiting at mem
      rw [waits] at mem; cases mem
    · change ∀ o, y.state.global.Every _ _
      rw [state]; exact every.global
    · change ∀ x ∈ y.state.subscriptions, _
      rw [state]; exact every.subscriptions
    · change ∀ o, y.state.cfg.host.routing.Gives _
      rw [state]; exact every.policies
  rcases proceed_split profile (program account check) m calm.waiting with
    ⟨state,todo,waits,_⟩ | ⟨_,t,out,same,empty,waits,_,busy,state,todo,waits'⟩
  · exact ⟨a,b,move input state (fun z mem => todo ▸ mem) waits⟩
  · have mid : Paced a b t := move input same (fun z mem => by rw [empty] at mem; cases mem) waits
    have none_ : t.state.subscriptions = [] := by rw [same]; exact calm.global
    obtain ⟨a,b,last⟩ := mid.published (account := account) (check := check) (profile := profile) (out := out) quiet none_ waits busy
      (by unfold Hosted; rw [same]; exact own) (by unfold Hosted; rw [← state]; exact own')
    exact ⟨a,b,move last state (fun z mem => todo ▸ mem) (waits'.trans ((publication_leaves profile .ordinary _ t out busy).2.1 waits))⟩

/-- An accepted input that brings no edit keeps the pace. -/
private theorem Paced.accept [Unicode.LineEndsAlone] {a b : Nat} {m t : Machine lim} (h : Paced a b m) {input : Windows.Input Msg Unit}
    {errors : List Error} (ok : Windows.accept m input = .ok (t,errors)) (plain : input.Gives fun _ => Msg.Plain) : Paced a b t := by
  have same := accept_admitted ok
  obtain ⟨old,every⟩ := h.every
  have new : ({t with state.declared := old} : Machine lim).Every (Held a) (Sent a) := by
    rcases accept_declared ok old with ⟨key,_,rfl⟩ | ok
    · exact ⟨every.windows,every.todo,every.waiting,every.declared,every.global,every.subscriptions,every.policies⟩
    · refine accept_every (fun _ _ h => h.gives) ok ?_ every
      cases input with
      | service o msg => exact Msg.Plain.sent plain a o
      | taskDone o id msg => exact Msg.Plain.sent plain a o
      | _ => trivial
  refine ⟨h.order,by rw [same.model]; exact h.now,by rw [same.model]; exact h.secret,⟨old,new⟩,fun o w here r root => ?_,
    by rw [same.declared]; exact h.declared,by rw [same.declared]; exact h.natures⟩
  have hosts := same.host o
  rw [here] at hosts
  obtain ⟨v,there,eq⟩ := Option.map_eq_some_iff.mp hosts.symm
  exact h.roots o v there r (by rw [eq]; exact root)

/-- So does an action of the host that brings no edit. -/
private theorem Paced.between {a b : Nat} {m n : Machine lim} (h : Paced a b m) {change : Change Msg lim} (step : Between m change n)
    (plain : ∀ o msg, change = .clipboard o (some msg) → msg.Plain) : Paced a b n := by
  obtain ⟨old,every⟩ := h.every
  have parts : n.state.model = m.state.model ∧ n.state.declared = m.state.declared ∧
      ∀ o : Owner, (n.state.windows[o]?).map (·.host.route.root) = (m.state.windows[o]?).map (·.host.route.root) := by
    cases step with
    | clipboard ok => rw [(completeClipboard_ok ok).2.1]; exact ⟨rfl,rfl,fun _ => rfl⟩
    | paste ok => rw [(completePaste_ok ok).2.1]; exact ⟨rfl,rfl,fun _ => rfl⟩
    | drop ok => rw [(Machine.fileDrop_queued _ _ _ _ ok).1]; exact ⟨rfl,rfl,fun _ => rfl⟩
    | drive | discard => exact ⟨rfl,rfl,fun _ => rfl⟩
    | interrupt q =>
      refine ⟨rfl,rfl,fun o => ?_⟩
      dsimp only
      rw [Std.HashMap.getElem?_modify]
      split
      · rename_i eq
        cases eq_of_beq eq
        rw [Option.map_map]; rfl
      · rfl
  have new : ({n with state.declared := old} : Machine lim).Every (Held a) (Sent a) := by
    have := Between.every (P := fun o h => Held a o h) (Q := Sent a) (fun _ _ h => h.gives)
      (m := {m with state.declared := old}) (n := {n with state.declared := old}) (change := change) ?_
      (fun o msg eq => (plain o msg eq).sent a o) every
    · exact this
    · cases step with
      | @clipboard o msg _ ok =>
        refine .clipboard ?_
        rw [Machine.completeClipboard_eq] at ok ⊢
        split at ok <;> try contradiction
        rename_i free
        rw [ite_eq_right (by exact free)]
        split at ok <;> rename_i live <;> cases ok
        · rw [ite_eq_left (by exact live)]
        · rw [ite_eq_right (by exact live)]
      | @paste o text _ ok =>
        refine .paste ?_
        rw [Machine.completePaste_eq] at ok ⊢
        change (match m.clipboard.bind (·.2.request.ticket?) with | none => _ | some ticket => _) = _
        cases ticket : m.clipboard.bind (·.2.request.ticket?) with
        | none => rw [ticket] at ok; cases ok
        | some ticket' =>
          rw [ticket] at ok
          dsimp only at ok ⊢
          split at ok <;> try contradiction
          rename_i free
          rw [ite_eq_right (by exact free)]
          split at ok <;> rename_i live <;> cases ok
          · rw [ite_eq_left (by exact live)]
          · rw [ite_eq_right (by exact live)]
      | drop ok =>
        refine .drop ?_
        simp only [Machine.fileDrop,bind,Option.bind_eq_some_iff] at ok ⊢
        obtain ⟨f,targets,msg,said,eq⟩ := ok
        cases eq
        exact ⟨f,targets,msg,said,rfl⟩
      | drive source => exact .drive source
      | interrupt o => exact .interrupt o
      | discard => exact .discard
  refine ⟨h.order,by rw [parts.1]; exact h.now,by rw [parts.1]; exact h.secret,⟨old,new⟩,fun o w here r root => ?_,
    by rw [parts.2.1]; exact h.declared,by rw [parts.2.1]; exact h.natures⟩
  have hosts := parts.2.2 o
  rw [here] at hosts
  obtain ⟨v,there,eq⟩ := Option.map_eq_some_iff.mp hosts.symm
  exact h.roots o v there r (eq.trans root)

/-! ## Every message still has its view -/

/-- An accepted input adds messages that belong to nobody, or to a view that is there: the one that a screen reader presses. -/
private theorem arriving_accept {m t : Machine lim} (h : Arriving m) (bare : Bare m) {input : Windows.Input Msg Unit}
    {errors : List Error} (rest : m.busy = false) (ok : Windows.accept m input = .ok (t,errors)) : Arriving t := by
  have same := accept_admitted ok
  have idle : m.todo = [] := by simpa [Machine.busy] using rest
  have new : ∀ y ∈ t.todo, ∀ x ∈ y.2.unread, x.owner = none ∨
      ∃ w, m.state.windows[y.1]? = some w ∧ Commands.live w.host.route.session x.owner = true := by
    have easy {event : HostInput Msg Unit} (none_ : event.unread = []) {first : Owner} {xs : List (Host.Pending Msg)}
        (free : ∀ x ∈ xs, x.owner = none) (todo : t.todo = broadcast m.state.roster.owners first event xs) :
        ∀ y ∈ t.todo, ∀ x ∈ y.2.unread, x.owner = none ∨
          ∃ w, m.state.windows[y.1]? = some w ∧ Commands.live w.host.route.session x.owner = true := by
      intro y mem x inside
      rw [todo] at mem
      have events : y ∈ m.state.roster.owners.map (·,event) → x.owner = none := by
        intro mem
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
        rw [none_] at inside; cases inside
      unfold broadcast at mem
      dsimp only at mem
      split at mem
      · exact .inl (events mem)
      · rcases List.mem_append.mp mem with mem | mem
        · exact .inl (events mem)
        · cases List.mem_singleton.mp mem; exact .inl (free x inside)
    have aimed {o : Owner} {e : HostInput Msg Unit} (to : input.addressed? = some (o,e)) (free : ∀ x ∈ e.unread, x.owner = none) :
        ∀ y ∈ t.todo, ∀ x ∈ y.2.unread, x.owner = none ∨
          ∃ w, m.state.windows[y.1]? = some w ∧ Commands.live w.host.route.session x.owner = true := by
      intro y mem x inside
      rw [(accept_addressed ok to).1] at mem
      cases List.mem_singleton.mp mem
      exact .inl (free x inside)
    have quiet (todo : t.todo = m.todo) : ∀ y ∈ t.todo, ∀ x ∈ y.2.unread, x.owner = none ∨
        ∃ w, m.state.windows[y.1]? = some w ∧ Commands.live w.host.route.session x.owner = true := by
      intro y mem; rw [todo,idle] at mem; cases mem
    cases input with
    | service o msg => exact aimed rfl (by simp [HostInput.unread])
    | native | taskDone | effectDone | acknowledge | pasted | scale => exact aimed rfl (by simp [HostInput.unread])
    | assist o a =>
      rcases (accept_assist ok).2 with rfl | ⟨_,_,w,root,node,reply,anim,there,_,_,_,own,_,_,_,edit⟩
      · exact quiet rfl
      · cases reply with
        | message msg =>
          rw [edit]
          intro y mem x inside
          cases List.mem_singleton.mp mem
          cases List.mem_singleton.mp inside
          exact .inr ⟨w,there,own⟩
        | focus id => exact quiet (by rw [edit])
    | clock now =>
      obtain ⟨first,_,_,_,_,todo⟩ := clock_history ok
      refine easy (event := .clock now) rfl (fun x mem => ?_) todo
      obtain ⟨u,xs,none_,queue,retry⟩ := Host.clock_offers m.state.cfg.host m.state.subscriptions m.state.global now m.drive
      have fine : ∀ x ∈ (Host.enqueueTransactions u xs).state.queue.items.toList ++ (Host.enqueueTransactions u xs).retry,
          x.owner = none := by
        intro x mem
        unfold Host.enqueueTransactions at mem
        rw [Host.offer_order] at mem
        rcases List.mem_append.mp mem with mem | mem
        · rw [none_,bare.queue] at mem; cases mem
        · obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem; rfl
      rw [queue,retry] at mem
      exact fine x mem
    | appearance a =>
      obtain ⟨first,_,_,_,_,todo⟩ := appearance_history ok
      refine easy (event := .appearance a) rfl (fun x mem => ?_) todo
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
      rfl
    | reopen | quit =>
      refine quiet ?_
      simp only [Windows.accept,bind,Except.bind,pure,Except.pure] at ok
      repeat' split at ok
      all_goals first | contradiction | (cases ok; rfl)
    | pump =>
      intro y mem x inside
      simp only [Windows.accept,pure,Except.pure] at ok
      split at ok <;> try contradiction
      cases ok
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
      cases inside
  intro o w here
  have hosts := same.host o
  rw [here] at hosts
  obtain ⟨v,there,eq⟩ := Option.map_eq_some_iff.mp hosts.symm
  dsimp only at eq
  rw [← eq]
  refine ⟨(h o v there).1,fun y mem to x inside => ?_⟩
  rcases new y mem x inside with none_ | ⟨u,stored,live⟩
  · rw [none_]; rfl
  · rw [to,there] at stored
    cases stored
    exact live

/-- No input leaves a message for the application as a whole. -/
private theorem accept_queue {m t : Machine lim} {input : Windows.Input Msg Unit} {errors : List Error}
    (ok : Windows.accept m input = .ok (t,errors)) (none_ : m.state.global.queue.items = #[]) : t.state.global.queue.items = #[] := by
  cases input with
  | clock now => obtain ⟨_,_,global,_⟩ := clock_history ok; rw [global]
  | assist o a => rw [(assist_history ok).1]; exact none_
  | appearance a => obtain ⟨_,_,global,_⟩ := appearance_history ok; rw [global]; exact none_
  | native | service | taskDone | effectDone | acknowledge | pasted | scale => rw [(accept_target ok rfl).2]; exact none_
  | _ =>
    simp only [Windows.accept,pure,Except.pure] at ok
    repeat' split at ok
    all_goals first | contradiction | (cases ok; exact none_)

private theorem arriving_between {m n : Machine lim} (h : Arriving m) {change : Change Msg lim} (step : Between m change n) :
    Arriving n := by
  have one {t : Machine lim} (state : t.state = m.state) (todo : ∀ y ∈ t.todo, y ∈ m.todo ∨ ∀ x ∈ y.2.unread, x.owner = none) :
      Arriving t := by
    intro o w here
    rw [state] at here
    refine ⟨(h o w here).1,fun y mem to x inside => ?_⟩
    rcases todo y mem with old | free
    · exact (h o w here).2 y old to x inside
    · rw [free x inside]; rfl
  cases step with
  | @clipboard o msg _ ok =>
    refine one (completeClipboard_ok ok).2.1 fun y mem => ?_
    rw [Machine.completeClipboard_eq] at ok
    split at ok <;> try contradiction
    split at ok <;> cases ok
    · cases msg with
      | none => exact .inl mem
      | some msg =>
        cases List.mem_singleton.mp mem
        exact .inr (by simp [HostInput.unread])
    · exact .inl mem
  | paste ok =>
    obtain ⟨_,state,_,_,_,_,_,_,_,new⟩ := completePaste_ok ok
    refine one state fun y mem => .inr ?_
    rcases new with none_ | ⟨_,_,some_⟩
    · rw [none_] at mem; cases mem
    · rw [some_] at mem; cases List.mem_singleton.mp mem; exact fun _ no => by cases no
  | drop ok =>
    obtain ⟨state,_,_,_,_,todo⟩ := Machine.fileDrop_queued _ _ _ _ ok
    refine one state fun y mem => .inr ?_
    rw [todo] at mem
    cases List.mem_singleton.mp mem
    simp [HostInput.unread]
  | drive | discard => exact one rfl fun _ mem => .inl mem
  | interrupt q =>
    intro o w here
    dsimp only at here
    rw [Std.HashMap.getElem?_modify] at here
    split at here
    · rename_i eq
      cases eq_of_beq eq
      obtain ⟨v,there,rfl⟩ := Option.map_eq_some_iff.mp here
      exact h _ v there
    · exact h o w here

/-! ## Every run -/

/-- What is kept from budget to budget. -/
private structure Good (m : Machine lim) : Prop where
  bare : Bare m
  arriving : Arriving m
  paced : ∃ a b, Paced a b m

private theorem Good.budget [Unicode.LineEndsAlone] {host : Host.Config Msg lim} (quiet : Quiet lim host) {m : Machine lim}
    (h : Good m) (routed : Routed m) (kept : m.Kept) (watched : ∀ o, ∃ a, Monitored host m o a)
    (own' : Hosted host (proceed profile (program account check) m .ordinary).1) :
    Good (proceed profile (program account check) m .ordinary).1 := by
  obtain ⟨a,b,paced⟩ := h.paced
  exact ⟨h.bare.budget routed,h.arriving.budget profile (program_calm account check) kept (h.bare.staged routed).waiting,
    paced.budget quiet h.bare routed watched own'⟩

variable {cfg : Runtime.Config Msg lim} {serialize : Bool} {m : Machine lim} {entries : List (Entry Model Msg Empty Unit lim)}

/-- **What the host brings**: no edit of the password. Its services and the answers of its tasks and of the clipboard are not the
work of the program. -/
abbrev Brings (e : Entry Model Msg Empty Unit lim) : Prop := e.Brings fun _ _ => Msg.Plain

private theorem Brings.sent {e : Entry Model Msg Empty Unit lim} (h : Brings e) : e.Brings fun m => Sent m.shown.field := by
  unfold Brings Entry.Brings at h
  unfold Entry.Brings
  split at h
  · rename_i i _ _ _
    cases i with
    | service o msg => exact Msg.Plain.sent h _ o
    | taskDone o id msg => exact Msg.Plain.sent h _ o
    | _ => trivial
  · exact Msg.Plain.sent h _ _
  · trivial

/-- **In every run each route is one that the lemmas about a route speak of.** -/
theorem routed_run [Unicode.LineEndsAlone] (quiet : Quiet lim cfg.host) (run : History.Run profile (program account check) cfg .ordinary serialize m entries)
    (brings : ∀ e ∈ entries, Brings e) : Routed m := by
  intro o w here
  exact ⟨⟨((keeps quiet run fun e mem => (brings e mem).sent).windows o w here).1.1.1.mono fun _ h => h,run.seated here,Login.plain run here⟩,
    fun _ root => telling_run run here root⟩

private theorem good_run [Unicode.LineEndsAlone] (quiet : Quiet lim cfg.host)
    (run : History.Run profile (program account check) cfg .ordinary serialize m entries) (brings : ∀ e ∈ entries, Brings e) :
    Good m := by
  induction run with
  | @start n out ok =>
    have own' : Hosted cfg.host n := hosted fun o => ((History.Run.start ok).monitored o).elim fun _ h => ⟨_,h.2⟩
    rw [launch_seed] at ok
    cases found : seed (program account check) cfg serialize with
    | error err => rw [found] at ok; contradiction
    | ok first =>
      rw [found] at ok
      have turn : proceed profile (program account check) first .ordinary = (n,out) := Except.ok.inj ok
      obtain ⟨every,model⟩ := History.seed_every (P := Held 0) (Q := Sent 0) (fun o => quiet.gives 0 o) (fun _ mem => by cases mem)
        ((tells account check).shows_ (program account check).init.1) found
      obtain ⟨subs,queue,unused⟩ := seed_unused found
      obtain ⟨_,_,_,_,_,_,waits⟩ := seed_commands found
      have todo := (seed_waits found ⟨.main,0⟩ 0).2
      obtain ⟨same,blank⟩ := seed_blank found
      have fresh (o : Owner) : Monitored cfg.host first o {} := by
        refine ⟨congrArg Runtime.Config.host same,?_⟩
        split
        · rename_i w stored
          obtain ⟨⟨root,session,gate,pointer,grab,time⟩,host⟩ := blank o w stored
          exact .blank rfl rfl rfl root session gate pointer grab time host
        · exact .inl ⟨rfl,rfl,rfl⟩
      have declared := declares (seed_declared found)
      have good : Good first := by
        refine ⟨⟨waits,subs,fun o w here => (unused o w here).1,queue⟩,fun o w here =>
          ⟨fun x mem => (by rw [(unused o w here).2.1] at mem; cases mem),fun y mem => (by rw [todo] at mem; cases mem)⟩,0,0,Nat.le_refl _,by rw [model]; exact Nat.le_refl _,
          .inl (by rw [model]; rfl),⟨first.state.declared,every⟩,fun o w here r root => ?_,declared.1,declared.2⟩
        rw [(unused o w here).2.2.1] at root; cases root
      have routed : Routed first := by
        intro o w here
        have none_ := (unused o w here).2.2.1
        refine ⟨⟨?_,(every.windows o w here).1.1.2,fun r root => by rw [none_] at root; cases root⟩,
          fun r root => by rw [none_] at root; cases root⟩
        rw [model]; exact (every.windows o w here).1.1.1.mono fun _ h => h
      have := good.budget (account := account) (check := check) (profile := profile) quiet routed (seed_kept found) (fun o => ⟨_,fresh o⟩)
        (by rw [turn]; exact own')
      rwa [turn] at this
  | @step before _ i next out run ok ih =>
    have own' : Hosted cfg.host next := hosted fun o => ((History.Run.step run ok).monitored o).elim fun _ h => ⟨_,h.2⟩
    have old : ∀ e ∈ _,Brings e := fun e mem => brings e (List.mem_append_left _ mem)
    have h := ih old
    have routed := routed_run quiet run old
    have new := brings _ (List.mem_append_right _ (.head _))
    obtain ⟨rest,t,errors,_,accepted,turn,_⟩ := advance_accepted ok
    have same := accept_admitted accepted
    obtain ⟨a,b,paced⟩ := h.paced
    have good : Good t := by
      refine ⟨⟨same.waiting.trans h.bare.waiting,same.subs.trans h.bare.global,fun o w here => ?_,accept_queue accepted h.bare.queue⟩,
        arriving_accept h.arriving h.bare rest accepted,a,b,paced.accept accepted new⟩
      have hears := same.hears o
      rw [here] at hears
      obtain ⟨v,there,eq⟩ := Option.map_eq_some_iff.mp hears.symm
      exact eq.symm.trans (h.bare.windows o v there)
    have routed' : Routed t := by
      intro o w here
      have hosts := same.host o
      rw [here] at hosts
      obtain ⟨v,there,eq⟩ := Option.map_eq_some_iff.mp hosts.symm
      dsimp only at eq
      rw [same.model,← eq]
      exact routed o v there
    have := good.budget (account := account) (check := check) (profile := profile) quiet routed' (same.kept rest run.kept)
      (fun o => (run.monitored o).elim fun _ prior => ⟨_,accept_monitored accepted prior.2⟩) (by rw [turn]; exact own')
    rwa [turn] at this
  | @resume before _ next out run ok ih =>
    have own' : Hosted cfg.host next := hosted fun o => ((History.Run.resume run ok).monitored o).elim fun _ h => ⟨_,h.2⟩
    have old : ∀ e ∈ _,Brings e := fun e mem => brings e (List.mem_append_left _ mem)
    have := (ih old).budget (account := account) (check := check) (profile := profile) quiet (routed_run quiet run old) run.kept
      (fun o => (run.monitored o).elim fun _ prior => ⟨_,prior.2⟩) (by rw [ok]; exact own')
    rwa [ok] at this
  | @host before _ change next run between ih =>
    have h := ih fun e mem => brings e (List.mem_append_left _ mem)
    have new := brings _ (List.mem_append_right _ (.head _))
    obtain ⟨a,b,paced⟩ := h.paced
    refine ⟨?_,arriving_between h.arriving between,a,b,paced.between between fun o msg eq => by cases eq; exact new⟩
    cases between with
    | clipboard ok =>
      obtain ⟨_,state,waits,_⟩ := completeClipboard_ok ok
      exact ⟨waits.trans h.bare.waiting,by rw [state]; exact h.bare.global,by rw [state]; exact h.bare.windows,by rw [state]; exact h.bare.queue⟩
    | paste ok =>
      obtain ⟨_,state,waits,_⟩ := completePaste_ok ok
      exact ⟨waits.trans h.bare.waiting,by rw [state]; exact h.bare.global,by rw [state]; exact h.bare.windows,by rw [state]; exact h.bare.queue⟩
    | drop ok =>
      simp only [Machine.fileDrop,bind,Option.bind_eq_some_iff] at ok
      obtain ⟨_,_,_,_,eq⟩ := ok
      cases eq
      exact ⟨h.bare.waiting,h.bare.global,h.bare.windows,h.bare.queue⟩
    | drive | discard => exact ⟨h.bare.waiting,h.bare.global,h.bare.windows,h.bare.queue⟩
    | interrupt q =>
      refine ⟨h.bare.waiting,h.bare.global,fun o w here => ?_,h.bare.queue⟩
      dsimp only at here
      rw [Std.HashMap.getElem?_modify] at here
      split at here
      · rename_i eq
        cases eq_of_beq eq
        obtain ⟨v,there,rfl⟩ := Option.map_eq_some_iff.mp here
        exact h.bare.windows _ v there
      · exact h.bare.windows o w here
  | rejected _ _ ih => exact ih fun e mem => brings e (List.mem_append_left _ mem)

/-- **A machine of a run at which a budget may begin**: after any number of calls, or when the next input has just been accepted.
The host brings no edit of the password. -/
inductive Reached (profile : Option Restricted.Profile) (account : String) (check : String → Outcome) (cfg : Runtime.Config Msg lim)
    (serialize : Bool) : Machine lim → Prop where
  | run {m : Machine lim} {entries : List (Entry Model Msg Empty Unit lim)} : History.Run profile (program account check) cfg .ordinary serialize m entries → (∀ e ∈ entries, Brings e) →
      Reached profile account check cfg serialize m
  | accepted {m t : Machine lim} {entries : List (Entry Model Msg Empty Unit lim)} {input : Windows.Input Msg Unit}
      {errors : List Error} : History.Run profile (program account check) cfg .ordinary serialize m entries →
      (∀ e ∈ entries, Brings e) → m.busy = false → Windows.accept m input = .ok (t,errors) → input.Gives (fun _ => Msg.Plain) →
      Reached profile account check cfg serialize t

private theorem Reached.good [Unicode.LineEndsAlone] (quiet : Quiet lim cfg.host) (h : Reached profile account check cfg serialize m) :
    Good m ∧ Routed m := by
  cases h with
  | run run brings => exact ⟨good_run quiet run brings,routed_run quiet run brings⟩
  | @accepted before _ _ i errors run brings rest accepted new =>
    have good := good_run quiet run brings
    have routed := routed_run quiet run brings
    have same := accept_admitted accepted
    obtain ⟨a,b,paced⟩ := good.paced
    refine ⟨⟨⟨same.waiting.trans good.bare.waiting,same.subs.trans good.bare.global,fun o w here => ?_,
      accept_queue accepted good.bare.queue⟩,arriving_accept good.arriving good.bare rest accepted,a,b,paced.accept accepted new⟩,
      fun o w here => ?_⟩
    · have hears := same.hears o
      rw [here] at hears
      obtain ⟨v,there,eq⟩ := Option.map_eq_some_iff.mp hears.symm
      exact eq.symm.trans (good.bare.windows o v there)
    · have hosts := same.host o
      rw [here] at hosts
      obtain ⟨v,there,eq⟩ := Option.map_eq_some_iff.mp hosts.symm
      dsimp only at eq
      rw [same.model,← eq]
      exact routed o v there

/-- **No command waits, and nobody hears a subscription.** -/
theorem Reached.bare [Unicode.LineEndsAlone] (quiet : Quiet lim cfg.host) (h : Reached profile account check cfg serialize m) : Bare m :=
  (h.good quiet).1.bare

/-- The routes are ones that the lemmas about a route speak of. -/
theorem Reached.routed [Unicode.LineEndsAlone] (quiet : Quiet lim cfg.host) (h : Reached profile account check cfg serialize m) : Routed m :=
  (h.good quiet).2

/-- The handlers of all windows, and all waiting messages, are ones that the sign-in program makes. The declaration may be newer than
the views and is left out. -/
theorem Reached.held [Unicode.LineEndsAlone] (quiet : Quiet lim cfg.host) (h : Reached profile account check cfg serialize m) :
    ∃ k old, ({m with state.declared := old} : Machine lim).Every (Held k) (Sent k) := by
  obtain ⟨a,_,paced⟩ := (h.good quiet).1.paced
  exact ⟨a,paced.every⟩

/-- The same with a bound: a view or a message is of a field that the program has already had. -/
theorem Reached.held_upto [Unicode.LineEndsAlone] (quiet : Quiet lim cfg.host) (h : Reached profile account check cfg serialize m) :
    ∃ k old, k ≤ m.state.model.shown.field ∧ ({m with state.declared := old} : Machine lim).Every (Held k) (Sent k) := by
  obtain ⟨a,_,paced⟩ := (h.good quiet).1.paced
  obtain ⟨old,every⟩ := paced.every
  exact ⟨a,old,Nat.le_trans paced.order paced.now,every⟩

/-- The settings of the application and of each window are those of the launch. -/
theorem Reached.settings (h : Reached profile account check cfg serialize m) :
    m.state.cfg.host = cfg.host ∧ ∀ (o : Owner) w, m.state.windows[o]? = some w → w.cfg.host = cfg.host := by
  have start {m : Machine lim} {entries : List (Entry Model Msg Empty Unit lim)}
      (run : History.Run profile (program account check) cfg .ordinary serialize m entries) : Hosted cfg.host m :=
    hosted fun o => (run.monitored o).elim fun _ h => ⟨_,h.2⟩
  cases h with
  | run run => exact start run
  | accepted run _ _ accepted =>
    have same := accept_admitted accepted
    refine ⟨same.hosting.trans (start run).1,fun o w here => ?_⟩
    have hosts := same.hosts o
    rw [here] at hosts
    obtain ⟨v,there,eq⟩ := Option.map_eq_some_iff.mp hosts.symm
    exact eq.symm.trans ((start run).2 o v there)

/-- **Every message that waits for a window reaches the program.** -/
theorem Reached.arrives [Unicode.LineEndsAlone] (quiet : Quiet lim cfg.host) (h : Reached profile account check cfg serialize m)
    {o : Owner} {w : WindowState Msg lim} (here : m.state.windows[o]? = some w) {i : HostInput Msg Unit} (waits : (o,i) ∈ m.todo) :
    Arrives w.host i.unread := by
  have all := (h.good quiet).1.arriving o w here
  intro x mem
  rcases List.mem_append.mp mem with mem | mem
  · exact all.1 x mem
  · exact all.2 _ waits rfl x mem

/-- **The view with the keyboard is not behind the program in a way that counts.** -/
theorem Reached.current [Unicode.LineEndsAlone] (quiet : Quiet lim cfg.host) (h : Reached profile account check cfg serialize m)
    {o : Owner} {w : WindowState Msg lim} (here : m.state.windows[o]? = some w) {i : HostInput Msg Unit} (waits : (o,i) ∈ m.todo) :
    Current m.state.model w.host i.unread := by
  obtain ⟨good,routed⟩ := h.good quiet
  obtain ⟨a,b,paced⟩ := good.paced
  obtain ⟨old,every⟩ := paced.every
  have small := Nat.le_trans paced.order paced.now
  have sent : ∀ x ∈ w.host.queue.items.toList ++ i.unread, Sent a o x.message := by
    intro x mem
    rcases List.mem_append.mp mem with mem | mem
    · exact (every.windows o w here).1.2.1 x (Array.mem_toList_iff.mp mem)
    · have given := every.todo _ waits
      cases i with
      | retry xs => exact given x mem
      | _ => cases mem
  have field : (w.host.route.editor.isSome = true → number w.host.route = some a) := by
    intro some_
    obtain ⟨ready,tell⟩ := routed o w here
    obtain ⟨t,n,secret,found,eq⟩ := focused_field ready tell some_
    obtain ⟨root,shown,mem⟩ : ∃ root, w.host.route.root = some root ∧ t ∈ HitTarget.frontToBack root := by
      have found := found
      unfold Route.focused at found
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at found
      obtain ⟨_,_,root,shown,found⟩ := found
      exact ⟨root,shown,List.mem_of_find?_eq_some found⟩
    have exact_ : Exact a o _ := t.nature_of_mem (paced.roots o w here root shown) mem
    unfold number
    rw [found]
    rcases exact_ with none_ | ⟨_,s,eq'⟩
    · change t.handlers.onChange = none at none_
      rw [eq] at none_
      cases none_
    · change t.handlers = _ at eq'
      dsimp only [Option.bind]
      rw [eq']
      rfl
  have gone (empty : m.state.model.secret = .empty) (closed : m.state.model.shown.phase = .signedIn ∨ a < m.state.model.shown.field) :
      ahead m.state.model w.host i.unread = .empty := by
    unfold ahead
    rw [after_model]
    refine empty_stays _ empty (fun msg mem field s eq => ?_) (closed.imp_right fun less msg mem field s eq => ?_)
    all_goals obtain ⟨x,there,rfl⟩ := List.mem_map.mp mem
    · exact Nat.le_trans (sent x there field s eq).2 small
    · exact Nat.lt_of_le_of_lt (sent x there field s eq).2 less
  rcases paced.secret with empty | ⟨out,eq⟩
  · rcases Nat.lt_or_eq_of_le small with less | eq
    · exact .inl (gone empty (.inr less))
    · cases phase : m.state.model.shown.phase with
      | signedIn => exact .inl (gone empty (.inl phase))
      | signedOut => exact .inr ⟨phase,fun some_ => by rw [field some_,eq]⟩
  · exact .inr ⟨out,fun some_ => by rw [field some_,eq]⟩

/-- No edit that waits is one of a later field than that of the program. -/
theorem Reached.timely [Unicode.LineEndsAlone] (quiet : Quiet lim cfg.host) (h : Reached profile account check cfg serialize m)
    {o : Owner} {w : WindowState Msg lim} (here : m.state.windows[o]? = some w) {i : HostInput Msg Unit} (waits : (o,i) ∈ m.todo) :
    Timely m.state.model.shown.field (waiting w.host i.unread) := by
  obtain ⟨a,b,paced⟩ := (h.good quiet).1.paced
  obtain ⟨old,every⟩ := paced.every
  intro msg mem field s eq
  obtain ⟨x,there,rfl⟩ := List.mem_map.mp mem
  refine Nat.le_trans ?_ (Nat.le_trans paced.order paced.now)
  rcases List.mem_append.mp there with mem | mem
  · exact ((every.windows o w here).1.2.1 x (Array.mem_toList_iff.mp mem) field s eq).2
  · have given := every.todo _ waits
    cases i with
    | retry xs => exact (given x mem field s eq).2
    | _ => cases mem

end LeanGtk.Login
