import LeanGtk.App.LoginHost.End
import LeanGtk.App.EditorRenewed
import LeanGtk.App.LoginTurn.Publish

/-! # The publication of a window in two runs (Plan.md §4.6 H-5, §4.7 V-2, §4.9 X-6, §4.11 C-5, review/PLAN.md §4b.host)

`Runtime.publishWindow` is the last part of a turn. It draws the view that the program declares now, or it ends the window,
or it keeps the view on the screen. Two windows that nobody can tell apart do the same (`publishWindow_related`):

* The picture is the same (`Runtime.publishWindow_ended`), and so are the errors, the tasks to cancel and the slots without
  a place.
* The new scale, the new view and a request for the focus go to the router. Each of these is one call of the router, so
  `Route.call_alike` says that the routers are alike after it.

The caller has to give one thing: that the new view keeps the editor of a password in both runs or in neither
(`Route.State.keepsText`). `Route.State.keepsText_told` says when that holds.

No running code uses this module. -/

namespace LeanGtk

variable {σ μ ε ρ : Type} {lim : Limits}

/-! ## Whether the editor stays -/

/-- Each text field and each view for a secret has this private text. So there is no ordinary field. -/
def Nature.Tells (text : String) (u : Nature μ) : Prop :=
  (u.kind = .textField ∨ (u.handlers.secretInput.isSome || u.role == some .secureField) = true) →
    ∃ f, u.handlers.secretInput = some f ∧ f () = text

namespace Route

variable {α : Type} {s t : State μ lim α}

theorem fieldText_told {root : LaidOut μ lim} {text : String} (told : root.Each (Nature.Tells text)) {t : HitTarget μ lim}
    (mem : t ∈ HitTarget.frontToBack root) (field : t.node.source.kind = .textField ∨ hides t = true) :
    fieldText t = Field.singleLine text := by
  obtain ⟨f,has,rfl⟩ := t.nature_of_mem told mem field
  change t.node.source.handlers.secretInput = some f at has
  unfold fieldText
  rw [has]; rfl

/-- The answer depends on the editor and on the new view alone. -/
theorem State.keepsText_editor (same : s.editor = t.editor) (x : LaidOut μ lim) : s.keepsText x = t.keepsText x := by
  unfold State.keepsText; rw [same]

/-- What `syncEditor` gives the keyboard. -/
private theorem syncEditor_text {s : State μ lim α} {m : Bool} {ed : Editor lim} (ok : syncEditor s m none = .ok (some ed)) :
    ∃ t, focused s = some t ∧ t.node.source.kind = .textField ∧ ed.input.secret = hides t ∧
      ((s.editor = some ed ∧ (m = true → ed.input.buffer.text = fieldText t)) ∨
        ed.stale = s.behind ∧ ed.input.buffer.text = fieldText t ∧
          ∀ old, s.editor = some old → old.owner = ed.owner → old.input.secret = ed.input.secret → m = true) := by
  rw [syncEditor_eq] at ok
  cases shown : focused s with
  | none => rw [shown] at ok; cases ok
  | some t =>
    rw [shown] at ok
    dsimp only at ok
    split at ok
    · cases ok
    rename_i kind
    have kind : t.node.source.kind = .textField := by simpa using kind
    split at ok
    · cases ok
    rename_i o life
    split at ok
    · rename_i old kept
      obtain ⟨there,same⟩ := Option.filter_eq_some_iff.mp kept
      simp only [Bool.and_eq_true,beq_iff_eq] at same
      cases ok
      refine ⟨t,rfl,kind,same.1.2,.inl ⟨?_,fun check => ?_⟩⟩
      · rw [there,← same.1.1,← same.1.2]; rfl
      · have model := same.2
        simp only [check,Bool.not_true,Bool.false_or,Bool.and_eq_true,beq_iff_eq] at model
        exact model.2
    · rename_i none_
      split at ok
      · rename_i b made
        cases ok
        refine ⟨t,rfl,kind,rfl,.inr ⟨rfl,TextBuffer.ofString_text made,fun old there owner hidden => ?_⟩⟩
        cases m with
        | true => rfl
        | false =>
          have := Option.filter_eq_none_iff.mp none_ old there
          change old.owner = o at owner
          change old.input.secret = hides t at hidden
          simp [owner,hidden] at this
      · cases ok

/-- **What a view or a request for the focus gives the keyboard.** The editor is the old one, and a new view (`m`) keeps the
old one only if it has the text of the view. Or it begins now with the text of the view. Without a new view that happens
only if there was no such editor for this field. -/
theorem focusAt_text {s : State μ lim α} {f : Focus.State} {m k : Bool} {ed : Editor lim}
    (new : (focusAt s f m none k).state.editor = some ed) :
    let q := (focusAt s f m none k).state
    ∃ t, focused q = some t ∧ t.node.source.kind = .textField ∧ ed.input.secret = hides t ∧
      ((s.editor = some ed ∧ (m = true → ed.input.buffer.text = fieldText t)) ∨
        ed.stale = s.behind ∧ ed.input.buffer.text = fieldText t ∧
          ∀ old, s.editor = some old → old.owner = ed.owner → old.input.secret = ed.input.secret → m = true) := by
  dsimp only [focusAt] at new ⊢
  split at new
  · rename_i e ok
    cases new
    exact syncEditor_text ok
  · cases new

/-- **The editors are in step.** `p` is the private text that the program has in this run, `q` that in the other run. The
editor has the text of its program in both runs or in neither. Nothing is said of an editor that was made from an old
view, because the next new view makes it again. -/
def State.InStep (p q : String) (s t : State μ lim α) : Prop :=
  (s.editor.filter (!·.stale)).map (·.input.buffer.text == Field.singleLine p) =
    (t.editor.filter (!·.stale)).map (·.input.buffer.text == Field.singleLine q)

/-- Only the editor counts. -/
theorem State.InStep.of_editor {p q : String} {s t s' t' : State μ lim α} (h : s.InStep p q t)
    (left : s'.editor = s.editor) (right : t'.editor = t.editor) : s'.InStep p q t' := by
  unfold State.InStep; rw [left,right]; exact h

/-- A view, or a request for the focus, leaves the editors in step. A new view makes them so. -/
private theorem focusAt_step {p q : String} {s t : State μ lim α} {f g : Focus.State} {m k : Bool}
    (old : Option.Rel Editor.Alike s.editor t.editor) (behind : s.behind = t.behind)
    (new : Option.Rel Editor.Alike (focusAt s f m none k).state.editor (focusAt t g m none k).state.editor)
    (before : m = false → s.InStep p q t) (fresh : m = true → s.behind = false)
    (left : s.behind = false → ∀ v, focused (focusAt s f m none k).state = some v → v.node.source.kind = .textField →
      fieldText v = Field.singleLine p)
    (right : t.behind = false → ∀ v, focused (focusAt t g m none k).state = some v → v.node.source.kind = .textField →
      fieldText v = Field.singleLine q) :
    (focusAt s f m none k).state.InStep p q (focusAt t g m none k).state := by
  unfold State.InStep
  cases l : (focusAt s f m none k).state.editor <;> cases r : (focusAt t g m none k).state.editor <;>
    rw [l,r] at new <;> cases new
  · rfl
  rename_i c d alike
  have marks := alike.stale
  cases stale : c.stale with
  | true => simp only [Option.filter_some,stale,← marks,Bool.not_true,Bool.false_eq_true,↓reduceIte,Option.map_none]
  | false =>
    simp only [Option.filter_some,stale,← marks,Bool.not_false,↓reduceIte,Option.map_some,Option.some.injEq]
    obtain ⟨u,shown,kind,_,one⟩ := focusAt_text l
    obtain ⟨v,shown',kind',_,two⟩ := focusAt_text r
    cases m with
    | true =>
      have now := fresh rfl
      have x : c.input.buffer.text = fieldText u := one.elim (·.2 rfl) (·.2.1)
      have y : d.input.buffer.text = fieldText v := two.elim (·.2 rfl) (·.2.1)
      rw [x,y,left now u shown kind,right (behind ▸ now) v shown' kind',beq_self_eq_true,beq_self_eq_true]
    | false =>
      have before := before rfl
      unfold State.InStep at before
      rcases one with ⟨was,_⟩ | ⟨mark,text,none_⟩ <;> rcases two with ⟨was',_⟩ | ⟨mark',text',none_'⟩
      · rw [was,was'] at before
        simpa only [Option.filter_some,stale,← marks,Bool.not_false,↓reduceIte,Option.map_some,Option.some.injEq] using before
      · rw [was] at old
        cases was' : t.editor <;> rw [was'] at old <;> cases old
        rename_i d' alike'
        exact nomatch none_' d' was' (alike'.owner.symm.trans alike.owner) (alike'.hidden.symm.trans alike.hidden)
      · rw [was'] at old
        cases was : s.editor <;> rw [was] at old <;> cases old
        rename_i c' alike'
        exact nomatch none_ c' was (alike'.owner.trans alike.owner.symm) (alike'.hidden.trans alike.hidden.symm)
      · have now := mark.symm.trans stale
        rw [text,text',left now u shown kind,right (behind ▸ now) v shown' kind',beq_self_eq_true,beq_self_eq_true]

private theorem focused_mem {s : State μ lim α} {v : HitTarget μ lim} (h : focused s = some v) :
    ∃ r, s.root = some r ∧ v ∈ HitTarget.frontToBack r := by
  unfold focused at h
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,root,shown,found⟩ := h
  exact ⟨root,shown,List.mem_of_find?_eq_some found⟩

/-- **`Route.present`** makes or keeps editors that are in step. If the view is not new, they have to be in step before.
If it is not new and the view on the screen was out of date, nothing is asked of its texts. -/
theorem present_step {p q : String} {cfg : Config μ lim α} {s t : State μ lim α} {now : Instant} {x y : LaidOut μ lim}
    {fresh : Bool} (old : s.Alike t) (new : (present cfg s now x fresh).state.Alike (present cfg t now y fresh).state)
    (before : fresh = false → s.InStep p q t) (left : fresh = true ∨ s.behind = false → x.Each (Nature.Tells p))
    (right : fresh = true ∨ t.behind = false → y.Each (Nature.Tells q)) :
    (present cfg s now x fresh).state.InStep p q (present cfg t now y fresh).state := by
  obtain ⟨c,editor,_,root,_,_,focus,line,_,behind⟩ := present_focus_at cfg s now x fresh
  obtain ⟨d,editor',_,root',_,_,focus',line',_,behind'⟩ := present_focus_at cfg t now y fresh
  have mark := (focusAt_marks c s.focus fresh none true).1
  have mark' := (focusAt_marks d t.focus fresh none true).1
  have old_behind : s.behind = t.behind := old.part (·.behind)
  have now_ : c.behind = (s.behind && !fresh) := by rw [← mark,← behind,present_behind]
  have now' : d.behind = (t.behind && !fresh) := by rw [← mark',← behind',present_behind]
  have when {b : Bool} (h : (b && !fresh) = false) : fresh = true ∨ b = false := by
    cases fresh <;> simp_all
  have tells {c : State μ lim α} {x : LaidOut μ lim} {p : String} (told : x.Each (Nature.Tells p))
      (root : c.root = some x) (v) (shown : focused c = some v)
      (kind : v.node.source.kind = .textField) : fieldText v = Field.singleLine p := by
    obtain ⟨r,root',mem⟩ := focused_mem shown
    cases root.symm.trans root'
    exact fieldText_told told mem (.inl kind)
  refine (focusAt_step (f := s.focus) (g := t.focus) (m := fresh) (k := true) (s := c)
      (t := d) ?_ ?_ ?_ ?_ ?_ ?_ ?_).of_editor line line'
  · rw [editor,editor']; exact old.editor
  · rw [now_,now',old_behind]
  · rw [← line,← line']; exact new.editor
  · exact fun no => (before no).of_editor editor editor'
  · intro yes; rw [now_,yes]; simp
  · exact fun up => tells (left (when (now_ ▸ up))) (root.symm.trans (present_anchored cfg s now x).1)
  · exact fun up => tells (right (when (now' ▸ up))) (root'.symm.trans (present_anchored cfg t now y).1)

/-- **`Route.requestFocus`** leaves the editors in step, if a view on the screen that is up to date has the text of the
program. -/
theorem requestFocus_step {p q : String} {cfg : Config μ lim α} {s t : State μ lim α} {id : NodeId}
    (old : s.Alike t) (new : (requestFocus cfg s id).state.Alike (requestFocus cfg t id).state) (before : s.InStep p q t)
    (left : s.behind = false → ∀ r, s.root = some r → r.Each (Nature.Tells p))
    (right : t.behind = false → ∀ r, t.root = some r → r.Each (Nature.Tells q)) :
    (requestFocus cfg s id).state.InStep p q (requestFocus cfg t id).state := by
  have tells {s : State μ lim α} {p : String}
      (told : s.behind = false → ∀ r, s.root = some r → r.Each (Nature.Tells p)) (now : s.behind = false) (v)
          (shown : focused (requestFocus cfg s id).state = some v)
      (kind : v.node.source.kind = .textField) : fieldText v = Field.singleLine p := by
    obtain ⟨r,root,mem⟩ := focused_mem shown
    rw [(requestFocus_shows cfg s id).1.1] at root
    exact fieldText_told (told now r root) mem (.inl kind)
  exact focusAt_step old.editor (old.part (·.behind)) new.editor (fun _ => before) nofun (tells left) (tells right)

/-- **The editor stays in both runs or in neither**, if all views for a secret in one tree have the text `a`, all in the
other have the text `b`, and the editors are in step with these texts. -/
theorem State.keepsText_told (same : s.Alike t) {x y : LaidOut μ lim} (trees : x.veil = y.veil) {a b : String}
    (left : x.Each (Nature.Tells a)) (right : y.Each (Nature.Tells b))
    (step : s.InStep a b t) :
    s.keepsText x = t.keepsText y := by
  have found (i : NodeId) :
      ((HitTarget.frontToBack x).find? fun t => t.id == i && EventDispatch.soundPath t).map HitTarget.veil =
      ((HitTarget.frontToBack y).find? fun t => t.id == i && EventDispatch.soundPath t).map HitTarget.veil := by
    have one (r : LaidOut μ lim) :
        ((HitTarget.frontToBack r).find? fun t => t.id == i && EventDispatch.soundPath t).map HitTarget.veil =
          (HitTarget.frontToBack r.veil).find? fun t => t.id == i && EventDispatch.soundPath t := by
      rw [HitTarget.frontToBack_veil,List.find?_map]
      congr 2
      funext t
      simp only [Function.comp_def,HitTarget.veil_id,HitTarget.soundPath_veil]
    rw [one,one,trees]
  have text {root : LaidOut μ lim} {c : String} (told : root.Each (Nature.Tells c)) {i : NodeId} {t : HitTarget μ lim}
      (at_ : ((HitTarget.frontToBack root).find? fun t => t.id == i && EventDispatch.soundPath t) = some t)
      (secret : hides t = true) : fieldText t = Field.singleLine c :=
    fieldText_told told (List.mem_of_find?_eq_some at_) (.inr secret)
  have pair := same.editor
  unfold State.keepsText
  cases l : s.editor <;> cases r : t.editor <;> rw [l,r] at pair <;> cases pair
  · rfl
  rename_i c d alike
  simp only [Option.bind_eq_bind,Option.bind_some,← alike.owner]
  have f := found c.owner.id
  cases p : (HitTarget.frontToBack x).find? (fun t => t.id == c.owner.id && EventDispatch.soundPath t) <;>
    cases q : (HitTarget.frontToBack y).find? (fun t => t.id == c.owner.id && EventDispatch.soundPath t) <;>
    rw [p,q] at f <;> simp only [Option.map_none,Option.map_some,Option.some.injEq,reduceCtorEq] at f
  · rfl
  rename_i u v
  simp only [Option.bind_some,← alike.hidden,← hides_alike f,← alike.stale]
  cases secret : c.input.secret with
  | false => rfl
  | true =>
    cases there : hides u with
    | false => rfl
    | true =>
      cases mark : c.stale with
      | true => rfl
      | false =>
        unfold State.InStep at step
        simp only [l,r,Option.filter_some,mark,← alike.stale,Bool.not_false,↓reduceIte,Option.map_some,
          Option.some.injEq] at step
        rw [text left p there,text right q (hides_alike f ▸ there),step]

/-- The same new gate in both. -/
theorem State.Alike.gated (same : s.Alike t) (gate : α) : ({s with gate} : State μ lim α).Alike {t with gate} :=
  {same with rest := congrArg (fun u : State μ lim α => {u with gate}) same.rest}

end Route

/-! ## The router in a publication -/

namespace Host

variable {r : μ → μ → Prop} {s t : State μ lim}

/-- **`Host.rescale`**: the picture has a new scale. -/
theorem rescale_alike [Unicode.LineEndsAlone] (refl : ∀ m, r m m) {cfg : Config μ lim} {subs : List (Sub μ)}
    (quiet : cfg.Discreet subs) (same : s.Alike r t) (ready : s.route.Ready (Route.Speaks lim r))
    (every : t.route.Every (Route.Speaks lim r)) (ratio : Option Rat) :
    (rescale cfg subs s ratio).Alike r (rescale cfg subs t ratio) := by
  cases ratio with
  | none => exact .quiet same
  | some k =>
    have out := Route.call_alike refl quiet.blind quiet.unread quiet.focus quiet.deaf same.route ready every (.rescale k)
    let still (o : Route.Output μ lim SecureAction.State) : Route.Output μ lim SecureAction.State :=
      {o with state := {o.state with gate := ({} : SecureAction.State)}}
    have moved {x y : Route.Output μ lim SecureAction.State} (h : x.Alike r y) : (still x).Alike r (still y) :=
      ⟨h.state.gated _,h.emissions,h.errors,h.clips⟩
    exact routed_alike same (moved out) (·.filter (· == .secretRefused))

/-- The route is ready after it. -/
theorem rescale_ready [Unicode.LineEndsAlone] {P : Handlers μ → Prop} (cfg : Config μ lim) (subs : List (Sub μ))
    (ready : s.route.Ready P) (ratio : Option Rat) : (rescale cfg subs s ratio).state.route.Ready P := by
  cases ratio with
  | none => exact ready
  | some k =>
    have next := Route.call_ready (cfg := routing cfg subs) ready (.rescale k) trivial
    exact ⟨next.every,next.seated,next.plain⟩

/-- The end of a window adds what the router says to the queue. -/
theorem close_order (cfg : Config μ lim) (s : State μ lim) :
    (close cfg s).state.queue.items.toList ++ (close cfg s).retry =
      s.queue.items.toList ++ (Route.close (routing cfg []) s.route).emissions.map fun x => ⟨x.1,none,x.2⟩ :=
  offer_order _ _

/-- It keeps the editor. -/
theorem rescale_editor (cfg : Config μ lim) (subs : List (Sub μ)) (s : State μ lim) (ratio : Option Rat) :
    (rescale cfg subs s ratio).state.route.editor = s.route.editor := by
  cases ratio with
  | none => rfl
  | some k => exact (Route.rescale_stands (routing cfg subs) s.route k).1

end Host

namespace Runtime

variable {r : μ → μ → Prop} {s t : State σ μ lim}

/-- **`applyFocus`**: the program asks for the keyboard. -/
theorem applyFocus_related [Unicode.LineEndsAlone] (refl : ∀ m, r m m) (same : s.Alike r t)
    (quiet : s.cfg.host.Discreet s.subscriptions) (ready : s.host.route.Ready (Route.Speaks lim r))
    (every : t.host.route.Every (Route.Speaks lim r)) {x y : String} (step : s.host.route.InStep x y t.host.route)
    (left : s.host.route.behind = false → ∀ r, s.host.route.root = some r → r.Each (Nature.Tells x))
    (right : t.host.route.behind = false → ∀ r, t.host.route.root = some r → r.Each (Nature.Tells y)) :
    (applyFocus s).1.Alike r (applyFocus t).1 ∧ (applyFocus s).2 = (applyFocus t).2 ∧
      (applyFocus s).1.host.route.InStep x y (applyFocus t).1.host.route := by
  have focus : s.focus = t.focus := same.part (·.focus)
  unfold applyFocus
  rw [← focus]
  cases s.focus with
  | none => exact ⟨same,rfl,step⟩
  | some id =>
    have cfg : s.cfg = t.cfg := same.part (·.cfg)
    have subs : s.subscriptions = t.subscriptions := same.part (·.subscriptions)
    have out := Route.call_alike refl quiet.blind quiet.unread quiet.focus quiet.deaf same.host.route ready every (.focus id)
    dsimp only
    rw [← cfg,← subs]
    refine ⟨⟨same.host.reroute out.state,same.tree,?_⟩,out.errors,
      Route.requestFocus_step same.host.route out.state step left right⟩
    dsimp only
    generalize (Route.requestFocus _ s.host.route id).state = one
    generalize (Route.requestFocus _ t.host.route id).state = two
    conv => lhs; rw [same.rest]
    rw [cfg,subs]

/-- Two windows that nobody can tell apart would show the same next. -/
theorem State.Alike.drawn (same : s.Alike r t) : s.Ready (veiled lim) t := by
  have tree := same.tree
  have root := same.host.route.root
  rw [show Retained.veil (μ := μ) lim = Retained.cover (veiled lim) from funext Retained.veil_cover] at tree
  rw [show (LaidOut.veil : LaidOut μ lim → LaidOut μ lim) = LaidOut.cover
      (veiled lim) from funext LaidOut.veil_cover] at root
  have route := same.host.route
  exact {
    cfg := same.part (·.cfg), animation := same.part (·.animation), transitions := same.part (·.transitions)
    front := same.part (·.front), tree, title := same.part (·.title), scrollFix := same.part (·.scrollFix)
    queue := same.host.idle, closed := same.part (·.closed), closing := same.part (·.closing), dirty := same.part (·.dirty)
    renewal := same.part (·.renewal)
    route := ⟨⟨route.ids,route.frame,route.births⟩,root,route.part (·.scrollTo),route.part (·.barDrag)⟩ }

/-- **`failedFrame`**: the new view cannot be drawn. -/
theorem failedFrame_related (refl : ∀ m, r m m) (same : s.Alike r t) (e : Error) :
    (failedFrame s e).Related r (failedFrame t e) := by
  have kept := keepView_alike refl same
  have behind : (s.host.route.behind || s.renewal != .done) = (t.host.route.behind || t.renewal != .done) := by
    rw [show s.host.route.behind = t.host.route.behind from same.host.route.part (·.behind),
      show s.renewal = t.renewal from same.part (·.renewal)]
  unfold failedFrame
  dsimp only
  rw [behind]
  refine ⟨⟨?_,kept.state.tree,?_⟩,kept.retry,?_⟩
  · exact kept.state.host.reroute {kept.state.host.route with
      rest := congrArg (fun u : Route.State μ lim SecureAction.State => {u with
        scrollTo := none,behind := t.host.route.behind || t.renewal != Renewal.done}) kept.state.host.route.rest}
  · have rest := kept.state.rest
    dsimp only
    conv => lhs; rw [rest]
  · rfl

/-- **`withdrawFrame`**: the new view cannot be drawn, and the old one is taken away. -/
theorem withdrawFrame_related (refl : ∀ m, r m m) (same : s.Alike r t) (quiet : s.cfg.host.Discreet []) (e : Error) :
    (withdrawFrame s e).Related r (withdrawFrame t e) := by
  have cfg : s.cfg = t.cfg := same.part (·.cfg)
  have news : s.restoredNews = t.restoredNews := same.part (·.restoredNews)
  have out := Host.withdraw_alike refl quiet same.host t.restoredNews
  unfold withdrawFrame
  dsimp only
  rw [news,← cfg]
  refine ⟨⟨out.state,rfl,?_⟩,out.retry,?_⟩
  · have back := (rollbackScale_alike same).rest
    dsimp only
    conv => lhs; rw [back]
    rw [same.part (·.front),same.part (·.animation)]
  · dsimp only
    rw [out.errors,out.cancelTasks]

/-- The next view has the texts that the program has now: it is new, or the one on the screen is up to date. After a refused
declaration the machine draws the old declaration again, and then neither holds. -/
def State.UpToDate (s : State σ μ lim) : Prop := s.renewal = .due ∨ s.host.route.behind = false

/-- **`installFrame`**: a new picture and its view. -/
theorem installFrame_related [Unicode.LineEndsAlone] (refl : ∀ m, r m m) (same : s.Alike r t)
    (quiet : s.cfg.host.Discreet s.subscriptions) (ready : s.host.route.Ready (Route.Speaks lim r))
    (ready' : t.host.route.Ready (Route.Speaks lim r)) {p q : Program σ μ ε ρ}
    (heard : p.subscriptions s.model = q.subscriptions t.model)
    (quiet' : s.cfg.host.Discreet (Sub.resolve (· == .main) (p.subscriptions s.model)))
    {f f' : Rendered σ μ ε lim} (alike : f.Alike (veiled lim) f') (left : f.front.surface.Bounded lim)
    (right : f'.front.surface.Bounded lim)
    (views : f.snapshot.layout.root.Every (Route.Speaks lim r) ∧ f.snapshot.layout.root.Plain)
    (views' : f'.snapshot.layout.root.Every (Route.Speaks lim r) ∧ f'.snapshot.layout.root.Plain)
    {x y : String} (told_ : s.UpToDate → f.snapshot.layout.root.Each (Nature.Tells x))
    (told' : t.UpToDate → f'.snapshot.layout.root.Each (Nature.Tells y))
    (step : s.host.route.InStep x y t.host.route) :
    (installFrame p s f left).Related r (installFrame q t f' right) ∧
      (installFrame p s f left).state.host.route.InStep x y (installFrame q t f' right).state.host.route := by
  have trees : f.snapshot.layout.root.veil = f'.snapshot.layout.root.veil := by
    rw [LaidOut.veil_cover,LaidOut.veil_cover]; exact alike.snapshot.root
  have cfg : s.cfg = t.cfg := same.part (·.cfg)
  have subs : s.subscriptions = t.subscriptions := same.part (·.subscriptions)
  have ratio : s.beforeScale = t.beforeScale := same.part (·.beforeScale)
  have fresh : s.renewal = t.renewal := same.part (·.renewal)
  generalize got : Sub.resolve (· == .main) (p.subscriptions s.model) = new at quiet'
  have got' : Sub.resolve (· == .main) (q.subscriptions t.model) = new := heard ▸ got
  have news : s.scaleNews new = t.scaleNews new := same.part (·.scaleNews new)
  -- the messages about the scale
  have told := Host.enqueue_alike (dispatchHost_alike same) (.refl refl (t.scaleNews new))
  have armed : ∀ {u : State σ μ lim}, u.host.route.Ready (Route.Speaks lim r) → ∀ xs,
      (Host.enqueue u.dispatchHost xs).state.route.Ready (Route.Speaks lim r) := fun {u} h xs =>
    Route.call_ready h (.drag u.stagedDrag) trivial (cfg := Host.routing u.cfg.host [])
  -- the new scale
  generalize k : (s.beforeScale.map fun old => old.scale.factor / s.cfg.context.scale.factor) = by_
  have k' : (t.beforeScale.map fun old => old.scale.factor / t.cfg.context.scale.factor) = by_ := by
    rw [← k,ratio,cfg]
  have moved := Host.rescale_alike refl quiet told.state (armed ready _) (armed ready' _).every by_
  have scaled := Host.rescale_ready s.cfg.host s.subscriptions (armed ready (t.scaleNews new)) by_
  have scaled' := Host.rescale_ready s.cfg.host s.subscriptions (armed ready' (t.scaleNews new)) by_
  have behind (u : State σ μ lim) (xs : List μ) : (Host.rescale s.cfg.host s.subscriptions
      (Host.enqueue u.dispatchHost xs).state by_).state.route.behind = u.host.route.behind := by
    cases by_ with
    | none => rfl
    | some b => exact (Route.rescale_marks _ _ b).1
  -- the view
  have view := Host.present_alike s.cfg.host new moved.state (x := f.snapshot.layout.root)
    (y := f'.snapshot.layout.root) (s.renewal == .due) (by
      rw [show (Host.rescale s.cfg.host s.subscriptions (Host.enqueue t.dispatchHost
          (t.scaleNews new)).state by_).state.clock =
        (Host.rescale s.cfg.host s.subscriptions (Host.enqueue s.dispatchHost (t.scaleNews new)).state by_).state.clock from
          moved.state.clock.symm]
      refine Route.present_alike refl quiet'.blind quiet'.unread quiet'.focus moved.state.route _ trees _ fun due => ?_
      exact Route.State.keepsText_told moved.state.route trees (told_ (.inl (eq_of_beq due)))
        (told' (.inl (fresh ▸ eq_of_beq due))) (step.of_editor (Host.rescale_editor ..)
        (Host.rescale_editor ..)))
  have steps := Route.present_step (cfg := Host.routing s.cfg.host new) (fresh := s.renewal == .due)
    (now := (Host.rescale s.cfg.host s.subscriptions (Host.enqueue s.dispatchHost
        (t.scaleNews new)).state by_).state.clock.now)
    moved.state.route (by
      have := view.state.route
      rw [Host.present_route,Host.present_route,← moved.state.clock] at this
      exact this) (fun _ => step.of_editor (Host.rescale_editor ..) (Host.rescale_editor ..))
    (fun h => told_ (h.imp (eq_of_beq ·) fun h => (behind s _).symm.trans h))
    (fun h => told' (h.imp (fun h => fresh ▸ eq_of_beq h) fun h => (behind t _).symm.trans h))
  have steps : (Host.present s.cfg.host new
        (Host.rescale s.cfg.host s.subscriptions (Host.enqueue s.dispatchHost (t.scaleNews new)).state by_).state
        f.snapshot.layout.root (s.renewal == .due)).state.route.InStep x y
      (Host.present s.cfg.host new
        (Host.rescale s.cfg.host s.subscriptions (Host.enqueue t.dispatchHost (t.scaleNews new)).state by_).state
        f'.snapshot.layout.root (s.renewal == .due)).state.route := by
    rw [Host.present_route,Host.present_route,← moved.state.clock]; exact steps
  have root (u : Host.State μ lim) (z : LaidOut μ lim) :
      (Host.present s.cfg.host new u z (s.renewal == .due)).state.route.root = some z := Host.present_root ..
  have root_ := root (Host.rescale s.cfg.host s.subscriptions (Host.enqueue s.dispatchHost
      (t.scaleNews new)).state by_).state
    f.snapshot.layout.root
  have root' := root (Host.rescale s.cfg.host s.subscriptions (Host.enqueue t.dispatchHost
      (t.scaleNews new)).state by_).state
    f'.snapshot.layout.root
  have shown {u : Host.State μ lim} (h : u.route.Ready (Route.Speaks lim r)) {x : LaidOut μ lim}
      (views : x.Every (Route.Speaks lim r) ∧ x.Plain) (fresh : Bool) :
      (Host.present s.cfg.host new u x fresh).state.route.Ready (Route.Speaks lim r) := by
    rw [Host.present_route]
    exact Route.call_ready h (.present u.clock.now x fresh) views (cfg := Host.routing s.cfg.host new)
  have ready := shown scaled views (s.renewal == .due)
  have ready' := shown scaled' views' (s.renewal == .due)
  have after (u : State σ μ lim) (z : LaidOut μ lim) (up : (Host.present s.cfg.host new
      (Host.rescale s.cfg.host s.subscriptions
      (Host.enqueue u.dispatchHost (t.scaleNews new)).state by_).state z (s.renewal == .due)).state.route.behind = false) :
      s.renewal = .due ∨ u.host.route.behind = false := by
    rw [Host.present_route,Route.present_behind,behind] at up
    cases due : s.renewal == .due with
    | true => exact .inl (eq_of_beq due)
    | false => rw [due] at up; exact .inr (by simpa using up)
  have now := after s f.snapshot.layout.root
  have now' := after t f'.snapshot.layout.root
  clear after behind
  unfold installFrame
  dsimp only
  rw [got,got',k,k',← cfg,← subs,news,← fresh]
  generalize Host.enqueue s.dispatchHost (t.scaleNews new) = one at *
  generalize Host.enqueue t.dispatchHost (t.scaleNews new) = one' at *
  generalize Host.rescale s.cfg.host s.subscriptions one.state by_ = two at *
  generalize Host.rescale s.cfg.host s.subscriptions one'.state by_ = two' at *
  generalize Host.present s.cfg.host new two.state f.snapshot.layout.root (s.renewal == .due) = three at *
  generalize Host.present s.cfg.host new two'.state f'.snapshot.layout.root (s.renewal == .due) = three' at *
  have before : State.Alike r
      {s with
        beforeScale := none,host := three.state,stagedDrag := none,animation := f.animation,scrollFix := f.scrollFix
        transitions := f.transitions,front := some ⟨f.front,left,f.layerCache,f.capture⟩,tree := some f.snapshot.tree
        subscriptions := new,reported := if Route.hearsScale new then some s.cfg.context.scale else none
        title := f.snapshot.title,dirty := false,renewal := s.renewal.shown,cfg.target.force := false}
      {t with
        beforeScale := none,host := three'.state,stagedDrag := none,animation := f'.animation,scrollFix := f'.scrollFix
        transitions := f'.transitions,front := some ⟨f'.front,right,f'.layerCache,f'.capture⟩,tree := some f'.snapshot.tree
        subscriptions := new,reported := if Route.hearsScale new then some s.cfg.context.scale else none
        title := f'.snapshot.title,dirty := false,renewal := s.renewal.shown
        cfg := {s.cfg with target.force := false}} := by
    refine ⟨view.state,?_,?_⟩
    · have := alike.snapshot.tree
      simp only [Option.map_some,Retained.veil_cover,this]
    · have rest := same.rest
      obtain ⟨⟨_,front,_,_⟩,_,_,_,_,_,_⟩ := f
      obtain ⟨⟨_,front',_,_⟩,_,_,_,_,_,_⟩ := f'
      obtain ⟨snapshot,rfl,_,_,rfl,rfl,rfl,rfl,rfl,_⟩ := alike
      dsimp only
      rw [snapshot.title]
      conv => lhs; rw [rest]
      rw [cfg,fresh]
  have last := applyFocus_related refl before (by exact quiet') ready ready'.every steps
    (fun up r at_ => by cases root_.symm.trans at_; exact told_ (now up))
    (fun up r at_ => by cases root'.symm.trans at_; exact told' ((now' up).imp (fresh ▸ ·) id))
  revert last
  generalize applyFocus _ = next
  generalize applyFocus _ = next'
  intro last
  obtain ⟨next,errors⟩ := next
  obtain ⟨next',errors'⟩ := next'
  obtain ⟨last,rfl,steps⟩ := last
  dsimp only at last steps ⊢
  have control : ControlInput.ofRoute next.host.route = ControlInput.ofRoute next'.host.route :=
    ControlInput.ofRoute_alike last.host.route
  have stale : (ControlInput.ofRoute next.host.route != next.cfg.context.controls) =
      (ControlInput.ofRoute next'.host.route != next'.cfg.context.controls) := by
    rw [control,show next.cfg = next'.cfg from last.part (·.cfg)]
  rw [stale,alike.scrollFix,alike.ops,alike.errors,view.errors,moved.errors,view.cancelTasks,view.blockedSlots]
  refine ⟨⟨⟨last.host,last.tree,?_⟩,(told.retry.append moved.retry).append view.retry,rfl⟩,steps⟩
  exact congrArg (fun u : State σ μ lim => {u with
    dirty := (ControlInput.ofRoute next'.host.route != next'.cfg.context.controls) || !f'.scrollFix.isEmpty}) last.rest

/-- What the lemma asks of each declared view: what it says about a text depends on the number of characters alone, it
edits no text of several lines, a field has no handler for taps, and if the view is up to date (`now`) each field has the
private text `x`. -/
def Fit (lim : Limits) (r : μ → μ → Prop) (now : Prop) (x : String) (u : Nature μ) : Prop :=
  Route.Speaks lim r u.handlers ∧ (u.editor = none ∧ (u.kind = .textField → u.handlers.onTap = none)) ∧ (now → u.Tells x)

/-- **`Runtime.publishWindow`.** Both windows draw the same picture, or both keep the old one, or both end. After it
nobody can tell them apart, and the editors are in step.

`x` and `y` are the private texts that the programs have. `left` and `right` are used only if nothing is drawn: a view on the
screen that is up to date has that text. -/
theorem publishWindow_related [Unicode.LineEndsAlone] {s t : State Unit μ lim} (refl : ∀ m, r m m) (same : s.Alike r t)
    {v w : WindowSpec μ} (title : v.title = w.title) (options : v.options = w.options)
    (views : v.content.nodes.map (Node.veil lim) = w.content.nodes.map (Node.veil lim)) {x y : String}
    (one : ∀ n ∈ v.content.nodes, n.Each (Fit lim r s.UpToDate x))
    (two : ∀ n ∈ w.content.nodes, n.Each (Fit lim r t.UpToDate y))
    (subs : List (Sub μ)) (quiet : s.cfg.host.Discreet s.subscriptions) (silent : s.cfg.host.Discreet [])
    (quiet' : s.cfg.host.Discreet (Sub.resolve (· == .main) subs))
    (ready : s.host.route.Ready (Route.Speaks lim r)) (ready' : t.host.route.Ready (Route.Speaks lim r))
    (step : s.host.route.InStep x y t.host.route)
    (left : s.dirty = false → s.host.route.behind = false → ∀ r, s.host.route.root = some r → r.Each (Nature.Tells x))
    (right : s.dirty = false → t.host.route.behind = false → ∀ r, t.host.route.root = some r → r.Each (Nature.Tells y)) :
    (publishWindow .ordinary s v subs).Related r (publishWindow .ordinary t w subs) ∧
      (publishWindow .ordinary s v subs).state.host.route.InStep x y (publishWindow .ordinary t w subs).state.host.route := by
  rw [show Node.veil (μ := μ) lim = Node.cover (veiled lim) from funext Node.veil_cover] at views
  have blank (now : Prop) (x : String) : Fit lim r now x {kind := .group} :=
    ⟨fun _ no => (nomatch no),⟨rfl,fun no => (nomatch no)⟩,fun _ no => by rcases no with no | no <;> cases no⟩
  have ended := publishWindow_ended (blank _ x) (blank _ y) same.drawn title options views one two subs subs
  revert ended
  generalize publishWindow .ordinary s v subs = a
  generalize publishWindow .ordinary t w subs = b
  intro ended
  cases ended with
  | drew drew =>
    obtain ⟨⟨_,rfl⟩,⟨_,rfl⟩,alike,each,each'⟩ := drew
    have part {now : Prop} {x : String} {root : LaidOut μ lim} (each : root.Each (Fit lim r now x)) {Q : Nature μ → Prop}
        (sub : ∀ u, Fit lim r now x u → Q u) : root.Each Q := Nested.Every.mono
            (fun _ => Nested.Every.mono fun _ => sub _) each
    exact installFrame_related refl same quiet ready ready' rfl quiet' alike _ _
      ⟨part each fun _ h => h.1,fun t mem => (t.nature_of_mem each mem).2.1⟩
      ⟨part each' fun _ h => h.1,fun t mem => (t.nature_of_mem each' mem).2.1⟩ (fun now => part each fun _ h => h.2.2 now)
      (fun now => part each' fun _ h => h.2.2 now) step
  | failed e => exact ⟨failedFrame_related refl same e,step⟩
  | withdrawn e => exact ⟨withdrawFrame_related refl same silent e,rfl⟩
  | waits => exact ⟨⟨same,.nil,rfl⟩,step⟩
  | ends => exact ⟨shutdown_alike refl same silent ready ready'.every,rfl⟩
  | focus clean =>
    have moved := applyFocus_related refl same quiet ready ready'.every step (left clean) (right clean)
    exact ⟨⟨moved.1,.nil,by simp only [moved.2.1]⟩,moved.2.2⟩

/-! ## What a publication says -/

variable {P : Handlers μ → Prop} {Q : μ → Prop}

private theorem dispatch_every {s : State σ μ lim} (h : s.host.route.Every P) : s.dispatchHost.route.Every P := by
  obtain ⟨a,b,c,d,e,f,g⟩ := h
  refine ⟨a,b,c,d,e,fun x has => ?_,g⟩
  change (if _ then none else s.host.route.contest) = some x at has
  split at has
  · cases has
  · exact f x has

/-- **What a publication adds to the queue is said by the views when nothing is typed**, if no message waited and nobody
listens. So nothing is asked of what a view says about a new text (`Route.Config.Hushed`). -/
theorem publishWindow_hushed [Unicode.LineEndsAlone] {s : State Unit μ lim} (w : WindowSpec μ)
    (hush : (Host.routing s.cfg.host []).Hushed P Q) (deaf : s.subscriptions = []) (empty : s.host.queue.items.toList = [])
    (ready : s.host.route.Ready P)
    (new : (publishWindow .ordinary s w []).published = true →
      ∀ r, (publishWindow .ordinary s w []).state.host.route.root = some r → r.Every P) :
    ∀ x ∈ (publishWindow .ordinary s w []).state.host.queue.items.toList ++ (publishWindow .ordinary s w
        []).retry, Q x.message := by
  cases drawn : (publishWindow .ordinary s w []).published with
  | true =>
    obtain ⟨root,shown,eq⟩ := (publishWindow_told .ordinary s w [] drawn).queue
    rw [eq,empty]
    have own := new drawn root shown
    have every : s.dispatchHost.route.Every P := dispatch_every ready.every
    intro x mem
    have none_ : s.scaleNews (Sub.resolve (· == .main) []) = [] := by
      unfold State.scaleNews; repeat' split
      all_goals first | rfl | simp [Sub.resolve,sizeNews]
    rw [none_] at mem
    simp only [List.map_nil,List.nil_append,State.lifecycleNews,List.map_append,List.mem_append,deaf] at mem
    rcases mem with mem | mem
    · obtain ⟨y,told,rfl⟩ := List.mem_map.mp mem
      cases ratio : s.beforeScale.map fun old => old.scale.factor / s.cfg.context.scale.factor with
      | none => rw [ratio] at told; cases told
      | some k =>
        rw [ratio] at told
        exact (Route.rescale_hushed hush every k).2 _ (List.mem_map_of_mem told)
    · obtain ⟨y,told,rfl⟩ := List.mem_map.mp mem
      have moved := Host.rescale_ready s.cfg.host [] (s := s.dispatchHost) ⟨every,ready.seated,ready.plain⟩
        (s.beforeScale.map fun old => old.scale.factor / s.cfg.context.scale.factor)
      exact (Route.present_hushed hush moved.every _ own).2 _ (List.mem_map_of_mem told)
  | false =>
    have none_ : s.restoredNews = [] := by
      unfold State.restoredNews; rw [deaf]; repeat' split
      all_goals first | rfl | (unfold sizeNews; repeat' split)
      all_goals rfl
    have said : ∀ y ∈ (Route.close (Host.routing s.cfg.host []) s.host.route).emissions, Q y.1 := fun y told =>
      (Route.close_hushed hush ready.every).2 _ (List.mem_map_of_mem told)
    rcases publishWindow_plain .ordinary s w [] drawn with eq | eq | ⟨e,eq⟩ | ⟨e,eq⟩ | eq <;> rw [eq]
    · intro x mem; rw [empty] at mem; cases mem
    · intro x mem
      change x ∈ (Host.close s.cfg.host s.host).state.queue.items.toList ++ (Host.close s.cfg.host s.host).retry at mem
      rw [Host.close_order,empty] at mem
      obtain ⟨y,told,rfl⟩ := List.mem_map.mp mem
      exact said y told
    · intro x mem
      dsimp only [failedFrame,State.keepView] at mem
      rw [none_] at mem
      have := Host.offer_order s.host []
      change _ ∈ (Host.offer s.host []).state.queue.items.toList ++ (Host.offer s.host []).retry at mem
      rw [this,empty] at mem
      cases mem
    · intro x mem
      change x ∈ (Host.withdraw s.cfg.host s.host s.restoredNews).state.queue.items.toList ++
        (Host.withdraw s.cfg.host s.host s.restoredNews).retry at mem
      rw [Host.withdraw_order,empty,none_] at mem
      obtain ⟨y,told,rfl⟩ := List.mem_map.mp mem
      exact said y told
    · intro x mem
      dsimp only at mem
      rw [applyFocus_queue,empty] at mem
      cases mem

end Runtime
end LeanGtk
