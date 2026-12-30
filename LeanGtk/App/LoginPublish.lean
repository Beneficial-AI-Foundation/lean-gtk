import LeanGtk.App.LoginHost
import LeanGtk.App.LoginHost.Publish
import LeanGtk.App.LoginTurn.Drawn

/-! # The last part of a turn in two runs of the sign-in program (Plan.md §4.9 X-6, §4.11 C-5, review/PLAN.md §4b.host)

At the end of a turn the publisher goes through the windows. It draws a window, or gives it only a new focus, or keeps the
old view because the declaration was refused, or ends it (`Windows.History.paint`). `App/LoginHost/Publish.lean` compares
two such steps for any program. Here is the sign-in program:

* Its views fit: they say what they may say, and the password field has the private text of the program (`views_fit`).
* **A publication sends no edit of the password** (`published_plain`). Then the last waiting edit is still the last one, and
  the text of the editor and the secret of the program stay in step in both runs or in neither (`painted_related`).

No running code uses this module. -/

namespace LeanGtk.Login

open Windows WindowRoster

variable {lim : Limits}

/-! ## The private text of the program -/

/-- The private text that the password field gets from the program. -/
def Secret.fieldText (s : Secret) : String := (((fieldHandlers 0 s).secretInput).map (· ())).getD ""

/-- The question of `Login.settled`, with that text. -/
theorem Secret.holds_text (s : Secret) (e : String) : s.holds e = (e == Field.singleLine s.fieldText) := by
  change ((if Field.singleLine s.fieldText = e then Outcome.accepted else .refused) == .accepted) = _
  by_cases h : Field.singleLine s.fieldText = e
  · rw [ite_eq_left h,h]; simp
  · rw [ite_eq_right h]
    exact (beq_eq_false_iff_ne.mpr (Ne.symm h)).symm

/-- The nodes of a declared window are those that the program declares for this model. -/
def Declares (account : String) (m : Model) (o : Owner) (x : WindowSpec Msg) : Prop :=
  o.key = .main ∧ x.content.nodes = (main account m).nodes ∨ x.content.nodes = (status m.shown).nodes

/-- The password field of the program has its private text. -/
theorem tells_text (account : String) (m : Model) :
    (∀ n ∈ (main account m).nodes.toList, n.Each (Nature.Tells m.secret.fieldText)) ∧
      ∀ n ∈ (status m.shown).nodes.toList, n.Each (Nature.Tells m.secret.fieldText) := by
  obtain ⟨⟨phase,failed,number⟩,s⟩ := m
  constructor <;> cases phase
  all_goals
    repeat' first
      | exact List.forall_mem_nil _
      | refine List.forall_mem_cons.mpr ⟨?_,?_⟩
      | refine Nested.Every.node (α := Node Msg) ?_ ?_
  all_goals first
    | exact fun _ => ⟨_,rfl,rfl⟩
    | exact fun no => by rcases no with no | no <;> cases no

/-- **The views of the program fit**: what `Runtime.publishWindow_related` asks of a declaration. It may be an old one, of
a model with another private text, if the next view is not up to date (`now`). -/
theorem views_fit [Unicode.LineEndsAlone] {account : String} {m : Model} {o : Owner} {x : WindowSpec Msg}
    (made : Declares account m o x) {now : Prop} {text : String} (current : now → m.secret.fieldText = text) :
    ∀ n ∈ x.content.nodes, n.Each (Runtime.Fit lim (Msg.Alike lim) now text) := by
  intro n mem
  have all {xs : Array (Node Msg)} (eq : x.content.nodes = xs) (held : ∀ n ∈ xs.toList, n.Every (Held m.shown.field o))
      (simple : ∀ n ∈ xs.toList, n.Each Simple) (tells : ∀ n ∈ xs.toList, n.Each (Nature.Tells m.secret.fieldText)) :
      n.Each (Runtime.Fit lim (Msg.Alike lim) now text) := by
    have mem := Array.mem_toList_iff.mpr (eq ▸ mem)
    exact fun u part => ⟨(held n mem u part).speaks,simple n mem u part,fun up => current up ▸ tells n mem u part⟩
  rcases made with ⟨key,eq⟩ | eq
  · exact all eq (main_held account m key) (simple account m).1 (tells_text account m).1
  · exact all eq (status_held m.shown _ o) (simple account m).2 (tells_text account m).2

private theorem views_held {account : String} {m : Model} {o : Owner} {x : WindowSpec Msg}
    (made : Declares account m o x) : ∀ n ∈ x.content.nodes, n.Every (Held m.shown.field o) := by
  intro n mem
  rcases made with ⟨key,eq⟩ | eq
  · exact main_held account m key n (Array.mem_toList_iff.mpr (eq ▸ mem))
  · exact status_held m.shown _ o n (Array.mem_toList_iff.mpr (eq ▸ mem))

/-! ## A publication sends no edit -/

/-- **When nothing is typed, no view of the program sends an edit of the password.** The password field sends one only for
a new text. -/
theorem Quiet.hushed {cfg : Host.Config Msg lim} (quiet : Quiet lim cfg) (k : Nat) (o : Owner) :
    (Host.routing cfg []).Hushed (Held k o) Msg.Plain where
  calls t sig own still x sent := by
    obtain ⟨c,called,sent⟩ := List.mem_filterMap.mp sent
    obtain ⟨m,said,rfl⟩ := Option.map_eq_some_iff.mp sent
    obtain ⟨here,eq⟩ := EventDispatch.run_from called
    change c.reply = cfg.routing.handler t.id sig c.slot at eq
    rw [quiet.handler] at eq
    rw [eq] at said
    rcases own _ here with ⟨_,_,gives⟩ | ⟨_,_,_,_,field⟩
    · exact EventDispatch.controls_gives gives _ _ said
    · exfalso
      unfold EventDispatch.controls at said
      cases sig <;> first
        | exact still.elim
        | (split at said
           · cases said
           · dsimp only at said
             first
               | cases said
               | (rw [field] at said; split at said <;> cases said))
  onGesture t a m _ said := quiet.gestures t a m said
  drag h own g has := by
    rcases own with ⟨_,_,gives⟩ | ⟨_,_,_,_,rfl⟩
    · exact gives.drag g has
    · cases has
  onMagnify h own f e has := by
    rcases own with ⟨_,_,gives⟩ | ⟨_,_,_,_,rfl⟩
    · exact gives.onMagnify f e has
    · cases has
  onAppear h own m has := by
    rcases own with ⟨_,_,gives⟩ | ⟨_,_,_,_,rfl⟩
    · exact gives.onAppear m has
    · cases has
  onDisappear h own m has := by
    rcases own with ⟨_,_,gives⟩ | ⟨_,_,_,_,rfl⟩
    · exact gives.onDisappear m has
    · cases has

/-- The other run sends no edit either. -/
theorem Msg.Alike.plain {x y : Msg} (h : x.Alike lim y) (plain : x.Plain) : y.Plain := by
  cases h with
  | typed => exact absurd rfl (plain _ _)
  | same => exact plain

/-- Messages that are no edits leave the secret as it is if there are none, and else they take it away. -/
theorem after_plain (m : Model) {xs : List (Host.Pending Msg)} (plain : ∀ x ∈ xs, x.message.Plain) :
    (after m xs).secret = if xs = [] then m.secret else .empty := by
  have one (m : Model) {x : Msg} (h : x.Plain) : (step (fun _ => .refused) x m).secret = .empty := by
    obtain ⟨⟨phase,failed,number⟩,s⟩ := m
    cases x with
    | typed field s => exact absurd rfl (h field s)
    | submit => cases phase <;> simp only [step] <;> first | rfl | (split <;> rfl)
    | act a => cases a <;> cases phase <;> rfl
  have gone (m : Model) (xs : List (Host.Pending Msg)) (plain : ∀ x ∈ xs, x.message.Plain) (h : m.secret = .empty) :
      (after m xs).secret = .empty := by
    induction xs generalizing m with
    | nil => exact h
    | cons x xs ih => exact ih _ (fun y mem => plain y (.tail _ mem)) (one m (plain x (.head _)))
  cases xs with
  | nil => rfl
  | cons x xs => exact gone _ xs (fun y mem => plain y (.tail _ mem)) (one m (plain x (.head _)))

/-- **Editors in step with the program stay in step with the secret**, if only messages wait that are no edits. -/
theorem level_plain {a b : Model} {g h : Host.State Msg lim} {later later' : List (Host.Pending Msg)}
    (step : g.route.InStep a.secret.fieldText b.secret.fieldText h.route)
        (editors : Option.Rel Route.Editor.Alike g.route.editor h.route.editor)
    (size : (g.queue.items.toList ++ later).length = (h.queue.items.toList ++ later').length)
    (plain : ∀ x ∈ g.queue.items.toList ++ later, x.message.Plain)
        (plain' : ∀ x ∈ h.queue.items.toList ++ later', x.message.Plain) :
    level a g later = level b h later' := by
  unfold level ahead
  rw [after_plain a plain,after_plain b plain']
  have both : (g.queue.items.toList ++ later = []) ↔ (h.queue.items.toList ++ later' = []) := by
    rw [← List.length_eq_zero_iff,size,List.length_eq_zero_iff]
  by_cases none_ : g.queue.items.toList ++ later = []
  · rw [ite_eq_left none_,ite_eq_left (both.mp none_)]
    simp only [Secret.holds_text]
    exact step
  · rw [ite_eq_right none_,ite_eq_right fun h => none_ (both.mpr h)]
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

/-! ## What the publisher does with one window -/

/-- What is known in one run about a window `w` and about the declaration `x` that is drawn next, when the program has the
model `m`. The views are those of the program, for this model or an older one. If the window is up to date, or gets a new
view, the declaration has the private text of now, and so has the view on the screen if there is nothing to draw. Nothing is
said about the views if the new declaration was refused (`failed`), because then nothing is drawn. -/
structure Drawable (account : String) (m : Model) (o : Owner) (failed changed : Bool) (w : WindowState Msg lim)
    (x : WindowSpec Msg) : Prop where
  ready : w.host.route.Ready (Held m.shown.field o)
  made : failed = false → ∃ old, Declares account old o x ∧ old.shown.field ≤ m.shown.field ∧
    (changed = true ∨ w.UpToDate → old.secret.fieldText = m.secret.fieldText)
  shows : failed = false → changed = false → w.dirty = false → w.host.route.behind = false →
    ∀ r, w.host.route.root = some r → r.Each (Nature.Tells m.secret.fieldText)

/-- What a publication leaves is said by the views, and is no edit of the password. -/
private theorem published_plain [Unicode.LineEndsAlone] {account : String} {m : Model} {o : Owner} {w : WindowState Msg lim}
    {x : WindowSpec Msg} (quiet : Quiet lim w.cfg.host) (deaf : w.subscriptions = [])
    (idle : w.host.queue.items.toList = []) (ready : w.host.route.Ready (Held m.shown.field o))
    (made : ∃ old, Declares account old o x ∧ old.shown.field ≤ m.shown.field) :
    ∀ y ∈ (Runtime.publishWindow .ordinary w x []).state.host.queue.items.toList ++ (Runtime.publishWindow .ordinary w x
        []).retry,
      y.message.Plain := by
  obtain ⟨old,made,le⟩ := made
  have scene : ∀ n ∈ x.content.nodes, n.Every (Held m.shown.field o) := fun n mem =>
    Nested.Every.mono (fun _ h => h.mono le) (views_held made n mem)
  refine Runtime.publishWindow_hushed x (quiet.hushed m.shown.field o) deaf idle ready fun yes r root => ?_
  obtain ⟨_,f,a,built,made,shown,_⟩ := Runtime.publishWindow_installed _ _ _ _ yes
  rw [root] at shown
  cases shown
  have same := w.framed_tree x
  rw [← same.1,← same.2] at built
  exact Runtime.DrawsWindow.natures (R := fun u => Held m.shown.field o u.handlers) (x := ⟨_,_,_⟩)
    ⟨_,⟨f,a,built,made,rfl⟩,rfl⟩ (.inl ⟨rfl,rfl,.silent _⟩) scene

/-- **What the publisher does with one window in two runs.** Nobody can tell the two apart after it, and the text of the
editor and the secret of the program are in step in both or in neither, whatever other messages wait that are no edits. -/
theorem painted_related [Unicode.LineEndsAlone] {account : String} {a b : Model} {o : Owner}
    {v w : WindowState Msg lim} (same : WindowAlike v w) (quiet : Quiet lim v.cfg.host) (deaf : v.subscriptions = [])
    (idle : v.host.queue.items.toList = []) {x y : Slot Msg} (views : DeclaredAlike lim x.window y.window)
    {failed changed : Bool} (left : Drawable account a o failed changed v x.window)
        (right : Drawable account b o failed changed w y.window)
    {native : WindowKey → List (Sub Msg)} (nobody : ∀ key, native key = [])
    (before : level a v.host [] = level b w.host []) :
    let p := History.paint .ordinary failed changed native (x,v)
    let q := History.paint .ordinary failed changed native (y,w)
    p.Related (Msg.Alike lim) q ∧ (∀ z ∈ p.state.host.queue.items.toList ++ p.retry, z.message.Plain) ∧
      ∀ later later', Pairs (Host.Pending.Alike (Msg.Alike lim)) later later' → (∀ z ∈ later, z.message.Plain) →
        level a p.state.host later = level b q.state.host later' := by
  have alike : v.Alike (Msg.Alike lim) w := ⟨hostAlike_iff.mp same.host,same.tree,
    congrArg (fun u : WindowState Msg lim => {u with host := v.host,tree := v.tree}) same.rest⟩
  have cfg : v.cfg = w.cfg := alike.part (·.cfg)
  have deaf' : w.subscriptions = [] := (alike.part (·.subscriptions)).symm.trans deaf
  have idle' : w.host.queue.items.toList = [] := List.length_eq_zero_iff.mp (same.host.queue.1.symm.trans
    (by rw [idle]; rfl))
  have step : v.host.route.InStep a.secret.fieldText b.secret.fieldText w.host.route := by
    unfold level ahead at before
    rw [idle,idle'] at before
    simp only [List.nil_append,after,List.foldl_nil,Secret.holds_text] at before
    exact before
  have none_ (key : WindowKey) : Sub.resolve (· == .main) (native key) = [] := by rw [nobody]; rfl
  -- it is enough to compare the two publications and to know what they send
  suffices main : ∀ p q : Runtime.Publication Unit Msg lim, p.Related (Msg.Alike lim) q →
      p.state.host.route.InStep a.secret.fieldText b.secret.fieldText q.state.host.route →
      (∀ z ∈ p.state.host.queue.items.toList ++ p.retry, z.message.Plain) →
      (∀ z ∈ q.state.host.queue.items.toList ++ q.retry, z.message.Plain) →
      p.Related (Msg.Alike lim) q ∧ (∀ z ∈ p.state.host.queue.items.toList ++ p.retry, z.message.Plain) ∧
        ∀ later later', Pairs (Host.Pending.Alike (Msg.Alike lim)) later later' → (∀ z ∈ later, z.message.Plain) →
          level a p.state.host later = level b q.state.host later' by
    have eq (x : Slot Msg × WindowState Msg lim) : History.paint .ordinary failed changed native x =
        if failed then
          let kept := x.2.keepView
          {kept with state.focus := none,state.renewal := .failed,state.host.route.behind := true}
        else if changed || x.2.dirty || x.2.cfg.target.force || x.2.focus.isSome then
          Runtime.publishWindow .ordinary (History.offeredWindow changed x.2) x.1.window (native x.1.window.key)
        else {state := x.2} := rfl
    intro p q
    have due : (changed || v.dirty || v.cfg.target.force || v.focus.isSome) =
        (changed || w.dirty || w.cfg.target.force || w.focus.isSome) := by
      rw [alike.part (·.dirty),cfg,alike.part (·.focus)]
    have quiet' : Quiet lim w.cfg.host := cfg ▸ quiet
    simp only [p,q,eq,due,nobody]
    split
    · have kept := Runtime.keepView_alike .same alike
      have silent {u : WindowState Msg lim} (deaf : u.subscriptions = []) (idle : u.host.queue.items.toList = []) :
          u.keepView.state.host.queue.items.toList ++ u.keepView.retry = [] := by
        have none_ : u.restoredNews = [] := by
          unfold Runtime.State.restoredNews; rw [deaf]; repeat' split
          all_goals first | rfl | (unfold Runtime.sizeNews; repeat' split)
          all_goals rfl
        refine (Host.offer_order u.host (u.restoredNews.map ({message := ·}))).trans ?_
        rw [none_,idle]; rfl
      refine main _ _ ⟨⟨kept.state.host.reroute {kept.state.host.route with
          rest := congrArg (fun u : Route.State Msg lim SecureAction.State => {u with behind := true})
            kept.state.host.route.rest},kept.state.tree,?_⟩,kept.retry,rfl⟩ step
        (by rw [silent deaf idle]; simp) (by rw [silent deaf' idle']; simp)
      have rest := kept.state.rest
      dsimp only
      conv => lhs; rw [rest]
    rename_i good
    have good : failed = false := by simpa using good
    split
    · have fits {m : Model} {u : WindowState Msg lim} {z : WindowSpec Msg} (h : Drawable account m o failed changed u z) :
          ∀ n ∈ z.content.nodes, n.Each (Runtime.Fit lim (Msg.Alike lim)
              (History.offeredWindow changed u).UpToDate m.secret.fieldText) := by
        obtain ⟨old,made,_,text⟩ := h.made good
        refine views_fit made fun up => text ?_
        cases changed with
        | true => exact .inl rfl
        | false => exact .inr up
      have host (u : WindowState Msg lim) : (History.offeredWindow changed u).host = u.host := rfl
      have dirty {u : WindowState Msg lim} (h : (History.offeredWindow changed u).dirty = false) : changed = false ∧
          u.dirty = false := by
        cases changed <;> simp_all [History.offeredWindow]
      have speaks {k : Nat} {u : WindowState Msg lim} (h : u.host.route.Ready (Held k o)) :
          u.host.route.Ready (Route.Speaks lim (Msg.Alike lim)) := ⟨h.every.mono fun _ h => h.speaks,h.seated,h.plain⟩
      have discreet : v.cfg.host.Discreet [] := ⟨quiet.blind [],quiet.unread [],quiet.focusBlind [],quiet.deaf⟩
      have offered : (History.offeredWindow changed v).Alike (Msg.Alike lim) (History.offeredWindow changed w) := by
        refine ⟨alike.host,alike.tree,?_⟩
        unfold History.offeredWindow
        rw [alike.part (·.dirty),alike.part (·.renewal)]
        exact congrArg (fun u : WindowState Msg lim => {u with
          dirty := changed || w.dirty,renewal := if changed then .due else w.renewal}) alike.rest
      have both := Runtime.publishWindow_related (s := History.offeredWindow changed v)
          (t := History.offeredWindow changed w) .same offered
        (congrArg (fun x => x.title) views.rest) (congrArg (fun x => x.options) views.rest) views.content (fits left)
            (fits right) []
        (by change v.cfg.host.Discreet v.subscriptions; rw [deaf]; exact discreet) discreet discreet (speaks left.ready)
            (speaks right.ready) step
        (fun clean => left.shows good (dirty clean).1 (dirty clean).2)
        (fun clean => right.shows good (dirty clean).1 (by rw [← alike.part (·.dirty)]; exact (dirty clean).2))
      exact main _ _ both.1 both.2
        (published_plain (w := History.offeredWindow changed v) quiet deaf idle left.ready
            ((left.made good).imp fun _ h => ⟨h.1,h.2.1⟩))
        (published_plain (w := History.offeredWindow changed w) quiet' deaf' idle' right.ready
            ((right.made good).imp fun _ h => ⟨h.1,h.2.1⟩))
    · exact main _ _ ⟨alike,.nil,rfl⟩ step (by simp [idle]) (by simp [idle'])
  intro p q related step plain plain'
  refine ⟨related,plain,fun later later' rest more => ?_⟩
  have waits := related.state.host.queue.append rest
  refine level_plain step related.state.host.route.editor waits.1 ?_ ?_
  · intro z mem
    exact (List.mem_append.mp mem).elim (fun h => plain z (List.mem_append_left _ h)) (more z)
  · intro z mem
    rcases List.mem_append.mp mem with h | h
    · exact plain' z (List.mem_append_left _ h)
    · obtain ⟨i,at_⟩ := List.getElem?_of_mem h
      have small : i < later.length := rest.1 ▸ (List.getElem?_eq_some_iff.mp at_).1
      exact (rest.2 i _ _ (List.getElem?_eq_getElem small) at_).message.plain (more _ (List.getElem_mem small))

end LeanGtk.Login
