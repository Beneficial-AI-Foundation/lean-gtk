import LeanGtk.App.LoginRoute.End
import LeanGtk.App.LoginRoute.Focus

/-! # A new view in two runs (Plan.md §4.6 H-5, §4.7 V-2, §4.9 X-6, review/PLAN.md §4b.route)

A new view of the program reaches the router. The views are looked up again: the holder of the pointer, the view that
follows a pinch, the one whose gesture is open, the one under the pointer and the one with the keyboard. Views that are gone
are told, and those that are new. The private text of a view decides about none of this, with one exception. The editor
stays only if its text is that of the view. Else a new one is made, and the caret goes to the end of the text. So
`State.keepsText` has to be equal in both runs. A view that is not fresh compares nothing.

The general part is in `App/LoginRoute/Dispatch.lean`. No running code uses this module. -/

namespace LeanGtk

variable {μ α : Type} {lim : Limits}

/-! ## The parts of a new view -/

namespace Grab

variable {accept : Retained μ → Bool} {c d : Context μ lim}

private abbrev plain (s : State μ lim) : State μ lim := s.map fun h => {h with recipient := h.recipient.veil}

theorem token_alike {s t : State μ lim} (same : plain s = plain t) : token s = token t := by
  cases s <;> cases t <;> simp only [Option.map_none,Option.map_some,Option.some.injEq,reduceCtorEq] at same
  · rfl
  · have owner := Recipient.owner_alike (congrArg (·.recipient) same)
    have button := congrArg (·.button) same
    dsimp only at button
    simp only [token,Option.map_some,owner,button]

/-- **The holder of the pointer is looked up** with the same result in both runs. -/
theorem repair_alike (blind : ∀ v : Retained μ, accept (v.veil lim) = accept v) (same : ContextAlike accept c d)
    {s t : State μ lim} (held : plain s = plain t) :
    plain (repair c s).state = plain (repair d t).state ∧
      (repair c s).deliveries.map Delivery.veil = (repair d t).deliveries.map Delivery.veil := by
  cases s <;> cases t <;> simp only [Option.map_none,Option.map_some,Option.some.injEq,reduceCtorEq] at held
  · exact ⟨rfl,rfl⟩
  rename_i h k
  have views : h.recipient.veil = k.recipient.veil := congrArg (·.recipient) held
  have button : h.button = k.button := congrArg (·.button) held
  have found := refresh_alike blind same views
  have one (c : Context μ lim) (h : Held μ lim) :
      plain (repair c (some h)).state = (refresh c h.recipient).map (fun r => {h with recipient := r.veil}) ∧
        (repair c (some h)).deliveries = if (refresh c h.recipient).isSome then [] else [⟨h.recipient,.cancel h.button⟩] := by
    unfold repair
    dsimp only
    split <;> rename_i found <;> refine ⟨?_,?_⟩ <;> try dsimp only
    all_goals rw [found]; rfl
  obtain ⟨p,q⟩ := one c h
  obtain ⟨p',q'⟩ := one d k
  rw [p,q,p',q']
  cases x : refresh c h.recipient <;> cases y : refresh d k.recipient <;> rw [x,y] at found <;>
    simp only [Option.map_none,Option.map_some,Option.some.injEq,reduceCtorEq] at found
  · exact ⟨rfl,by simp [Delivery.veil,views,button]⟩
  · rename_i u v
    refine ⟨?_,rfl⟩
    simp only [Option.map_some,found]
    exact congrArg (fun x : Held μ lim => some {x with recipient := v.veil}) held

/-- A new view breaks presses off and does nothing else to them. -/
theorem repair_cancels (c : Context μ lim) (s : State μ lim) :
    ∀ x ∈ (repair c s).deliveries, ∃ b, x.signal = .cancel b := by
  intro x mem
  cases s with
  | none => cases mem
  | some h =>
    unfold repair at mem
    dsimp only at mem
    split at mem
    · cases List.mem_singleton.mp mem; exact ⟨_,rfl⟩
    · cases mem

theorem finish_cancels (s : State μ lim) : ∀ x ∈ (finish s).deliveries, ∃ b, x.signal = .cancel b := by
  intro x mem
  cases s with
  | none => cases mem
  | some h => cases List.mem_singleton.mp mem; exact ⟨_,rfl⟩

end Grab

/-- **The view that follows a pinch is looked up**, and hears the same if it is gone. -/
theorem Magnify.repair_alike {accept : Retained μ → Bool} {c d : Grab.Context μ lim} (same : Grab.ContextAlike accept c d)
    {s t : Magnify.State μ lim} (held : s.map (fun h => {h with recipient := h.recipient.veil}) =
      t.map fun h => {h with recipient := h.recipient.veil}) :
    (repair c s).1.map (fun h => {h with recipient := h.recipient.veil}) =
        (repair d t).1.map (fun h => {h with recipient := h.recipient.veil}) ∧
      messages (repair c s).2 = messages (repair d t).2 := by
  cases s <;> cases t <;> simp only [Option.map_none,Option.map_some,Option.some.injEq,reduceCtorEq] at held
  · exact ⟨rfl,rfl⟩
  rename_i h k
  have views : h.recipient.veil = k.recipient.veil := congrArg (·.recipient) held
  have last : h.last = k.last := congrArg (·.last) held
  have found := Grab.refresh_alike (accept := names) (c := {c with accept := names}) (d := {d with accept := names})
    (fun v => by simp only [names,Retained.veil_handlers,Handlers.veil]) ⟨same.root,same.session,rfl,rfl,same.primary,same.slop,same.tapLimit⟩ views
  unfold repair
  dsimp only
  cases x : Grab.refresh {c with accept := names} h.recipient <;>
    cases y : Grab.refresh {d with accept := names} k.recipient <;> rw [x,y] at found <;>
    simp only [Option.map_none,Option.map_some,Option.some.injEq,reduceCtorEq] at found
  rotate_left
  · refine ⟨?_,rfl⟩
    simp only [Option.map_some,found,last]
  · refine ⟨rfl,?_⟩
    have target : h.recipient.target.veil = k.recipient.target.veil := congrArg (·.target) views
    have handler := HitTarget.veil_part target (·.handlers.onMagnify) fun t => by simp only [HitTarget.veil_handlers,Handlers.veil]
    have origin := HitTarget.veil_part target (·.node.origin) fun t => by simp only [HitTarget.veil,LaidOut.veil_eq]
    simp only [finish,messages,Delivery.message,Option.toList_some,List.map_cons,List.map_nil,List.filterMap_cons,
      List.filterMap_nil,handler,origin,last]

namespace Lifecycle

/-- Two alike trees register the same views, with handlers that differ in the private text alone. -/
theorem roster_alike {x y : Retained μ} (trees : x.veil lim = y.veil lim) :
    (roster (some x)).ids = (roster (some y)).ids ∧ ∀ i : NodeId,
      (roster (some x)).callbacks[i]?.map (Handlers.veil lim) = (roster (some y)).callbacks[i]?.map (Handlers.veil lim) := by
  rw [Retained.veil_cover,Retained.veil_cover] at trees
  have p := roster_cover (veiled lim) (some x)
  have q := roster_cover (veiled lim) (some y)
  simp only [Option.map_some,trees] at p q
  exact ⟨p.1.symm.trans q.1,fun i => (p.2 i).symm.trans (q.2 i)⟩

end Lifecycle

namespace Route

/-- The settings look at no private text when they say which view may have the keyboard. -/
def Config.FocusBlind (cfg : Config μ lim α) : Prop := ∀ v : Retained μ, cfg.focusable (v.veil lim) = cfg.focusable v

/-- **Whether the text of the editor is that of its view in this tree.** If so, the editor stays with its caret and its undo
history when the tree is presented. This is asked for a password alone, and there is no answer if there is no editor for one
or if its view is gone. An editor that was made from an old view never stays. -/
def State.keepsText (s : State μ lim α) (root : LaidOut μ lim) : Option Bool := do
  let ed ← s.editor
  let t ← (HitTarget.frontToBack root).find? fun t => t.id == ed.owner.id && EventDispatch.soundPath t
  guard (ed.input.secret && hides t)
  return !ed.stale && ed.input.buffer.text == fieldText t

/-- **`Route.stays`.** -/
theorem stays_alike {cfg : Config μ lim α} (blind : cfg.Blind) {s t : State μ lim α} (same : s.Alike t)
    {x y : LaidOut μ lim} (trees : x.veil = y.veil) {u v : Grab.Recipient μ lim} (views : u.veil = v.veil) :
    stays cfg s x u = stays cfg t y v := by
  have id : u.target.id = v.target.id := congrArg (·.id) (Grab.Recipient.owner_alike views)
  unfold stays
  rw [authorized_alike cfg (same.part (·.approved)) views,id,← blind.clear x,trees,blind.clear,
    show u.press = v.press from congrArg (·.press) views,
    Grab.words_alike (show u.target.veil = v.target.veil from congrArg (·.target) views)]

private theorem repairDrag_alike {cfg : Config μ lim α} (unread : cfg.Unread) {s t : State μ lim α} (same : s.Alike t)
    {c d : Contest μ lim} (contests : ({c with recipient := c.recipient.veil} : Contest μ lim) =
      {d with recipient := d.recipient.veil}) :
    ({repairDrag cfg s c with recipient := (repairDrag cfg s c).recipient.veil} : Contest μ lim) =
      {repairDrag cfg t d with recipient := (repairDrag cfg t d).recipient.veil} := by
  obtain ⟨u,arena,drag⟩ := c
  obtain ⟨v,arena',drag'⟩ := d
  simp only [Contest.mk.injEq] at contests
  obtain ⟨views,rfl,rfl⟩ := contests
  have declared := declared_alike unread same.session (congrArg (·.target) views : u.target.veil = v.target.veil)
  simp only [repairDrag,Id.run,pure,declared]
  cases drag with
  | none => simp only [views]
  | some drag =>
    dsimp only
    split <;> simp only [views]

/-- **`Route.refreshContest`.** The recognizers go on in both runs, or end in both. -/
theorem refreshContest_alike {r : μ → μ → Prop} (refl : ∀ m, r m m) {cfg : Config μ lim α} (unread : cfg.Unread)
    {s t : State μ lim α} (same : s.Alike t) {c d : Grab.Context μ lim} (contexts : Grab.ContextAlike cfg.accept c d) :
    (refreshContest cfg c s).Alike r (refreshContest cfg d t) := by
  have contests := same.contest
  unfold refreshContest
  cases x : s.contest <;> cases y : t.contest <;> rw [x,y] at contests <;>
    simp only [Option.map_none,Option.map_some,Option.some.injEq,reduceCtorEq] at contests
  · exact .quiet same
  rename_i a b
  have found := Grab.refresh_alike unread.accept contexts (congrArg (·.recipient) contests : a.recipient.veil = b.recipient.veil)
  dsimp only
  cases p : Grab.refresh c a.recipient <;> cases q : Grab.refresh d b.recipient <;> rw [p,q] at found <;>
    simp only [Option.map_none,Option.map_some,Option.some.injEq,reduceCtorEq] at found
  · exact cancelContest_alike refl unread same
  · rename_i u v
    have drags := repairDrag_alike unread same (c := {a with recipient := u}) (d := {b with recipient := v}) (by
      rw [found]
      exact congrArg (fun x : Contest μ lim => {x with recipient := v.veil}) contests)
    have next : ({s with contest := some (repairDrag cfg s {a with recipient := u})} : State μ lim α).Alike
        {t with contest := some (repairDrag cfg t {b with recipient := v})} :=
      {same with contest := congrArg some drags,rest := same.rest}
    have old := Grab.words_alike (congrArg (·.recipient.target) contests : a.recipient.target.veil = b.recipient.target.veil)
    have new := Grab.words_alike (congrArg (·.target) found : u.target.veil = v.target.veil)
    dsimp only
    rw [old,new,show u.target.id = v.target.id from congrArg (·.id) (Grab.Recipient.owner_alike found)]
    split
    · exact cancelContest_alike refl unread same
    · exact .quiet next

/-! ## What stays until the keyboard is given -/

namespace Editors

/-- Changing or forgetting each editor changes or forgets the one that is found. -/
theorem lookup_filterMap (m : Editors lim) (f : Lifecycle.Owner → EditorInput.State lim → Option (EditorInput.State lim))
    (o : Lifecycle.Owner) : (m.filterMap f).lookup o = (m.lookup o).bind (f o) := by
  have one := m.distinct
  unfold lookup filterMap
  dsimp only
  generalize m.entries = xs at one
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨q,e⟩ := x
    simp only [List.map_cons,List.nodup_cons] at one
    have ih := ih one.2
    by_cases same : o = q
    · subst same
      have gone : List.lookup o xs = none := by
        rw [List.lookup_eq_none_iff]
        intro p mem
        exact bne_iff_ne.mpr fun eq => one.1 (List.mem_map.mpr ⟨p,mem,eq.symm⟩)
      rw [gone] at ih
      cases got : f o e with
      | none => simpa [List.filterMap_cons,List.lookup_cons,got] using ih
      | some => simp [got]
    · have other : (o == q) = false := beq_eq_false_iff_ne.mpr same
      cases got : f q e <;> simpa [List.filterMap_cons,List.lookup_cons,got,other] using ih

end Editors

/-- The text, the caret, the selection and all steps of the history of an editor of several lines. -/
def State.written (s : State μ lim α) (o : Lifecycle.Owner) : Option (EditCommands.History lim) :=
  (s.multiline.lookup o).map (·.edits.history)

/-- The same tree and views, the same editor of one line, and the same texts, carets and histories of the others,
and the same choice of the keyboard. -/
def Stands (a b : State μ lim α) : Prop :=
  a.root = b.root ∧ a.session = b.session ∧ a.editor = b.editor ∧ (∀ o, a.written o = b.written o) ∧ a.focus = b.focus

theorem Stands.trans {a b c : State μ lim α} (x : Stands a b) (y : Stands b c) : Stands a c :=
  ⟨x.1.trans y.1,x.2.1.trans y.2.1,x.2.2.1.trans y.2.2.1,fun o => (x.2.2.2.1 o).trans (y.2.2.2.1 o),x.2.2.2.2.trans y.2.2.2.2⟩

theorem Stands.refl (a : State μ lim α) : Stands a a := ⟨rfl,rfl,rfl,fun _ => rfl,rfl⟩

/-- The end of a gesture. -/
theorem cancel_stands (cfg : Config μ lim α) (s : State μ lim α) : Stands (cancelContest cfg s).state s := by
  unfold cancelContest advance
  cases s.contest <;> exact .refl _

private theorem notify_stands (cfg : Config μ lim α) (s : State μ lim α) {d : Grab.Delivery μ lim} {b : UInt8}
    (cancel : d.signal = .cancel b) : Stands (notify cfg s d).state s := by
  unfold notify
  rw [cancel]
  dsimp only
  split
  · exact .refl _
  split
  · refine ⟨rfl,rfl,rfl,fun o => ?_,rfl⟩
    simp only [State.written,Editors.lookup_filterMap]
    cases s.multiline.lookup o with
    | none => rfl
    | some ed =>
      simp only [Option.bind_some,Option.map_some]
      split <;> rfl
  all_goals first
    | contradiction
    | exact .refl _

private theorem delivery_stands (cfg : Config μ lim α) (c : Grab.Context μ lim) (s : State μ lim α)
    {d : Grab.Delivery μ lim} {b : UInt8} (cancel : d.signal = .cancel b) (command : Option (UserActivation → μ)) :
    Stands (delivery cfg c s d command).state s := by
  unfold delivery
  rw [cancel]
  exact (notify_stands _ _ cancel).trans ((cancel_stands ..).trans ⟨rfl,rfl,rfl,fun _ => rfl,rfl⟩)

/-- Deliveries that only tell of a cancelled press. -/
theorem dispatch_stands (cfg : Config μ lim α) (c : Grab.Context μ lim) (s : State μ lim α) {k : Option Grab.Token}
    (b : Grab.Batch μ lim k) (cancels : ∀ x ∈ b.deliveries, ∃ n, x.signal = .cancel n) :
    Stands (dispatch cfg c s b).state s := by
  unfold dispatch
  have start : Stands ({state := {s with grab := b.state}} : Output μ lim α).state s := ⟨rfl,rfl,rfl,fun _ => rfl,rfl⟩
  revert start cancels
  generalize ({state := {s with grab := b.state}} : Output μ lim α) = o
  generalize b.deliveries = ds
  intro cancels start
  induction ds generalizing o with
  | nil => exact start
  | cons d ds ih =>
    obtain ⟨n,cancel⟩ := cancels d (.head _)
    exact ih _ (fun x mem => cancels x (.tail _ mem)) ((delivery_stands cfg c o.state cancel _).trans start)

/-- A gesture that is looked up again. -/
theorem refresh_stands (cfg : Config μ lim α) (c : Grab.Context μ lim) (s : State μ lim α) :
    Stands (refreshContest cfg c s).state s := by
  unfold refreshContest
  repeat' split
  · exact .refl _
  · exact cancel_stands ..
  · exact cancel_stands ..
  · exact ⟨rfl,rfl,rfl,fun _ => rfl,rfl⟩

private theorem hover_stands (cfg : Config μ lim α) (s : State μ lim α) (n : Option (Grab.Recipient μ lim)) (m y : Bool)
    (p : Option Point) : Stands (hover cfg s n m y p).state s := by
  unfold hover
  dsimp only
  repeat' split
  all_goals exact ⟨rfl,rfl,rfl,fun _ => rfl,rfl⟩

/-- The view under the pointer, found again. -/
theorem track_stands (cfg : Config μ lim α) (s : State μ lim α) (p : Option Point) :
    Stands (track cfg s p).state s := by
  unfold track
  split
  · exact (hover_stands ..).trans ⟨rfl,rfl,rfl,fun _ => rfl,rfl⟩
  · exact (hover_stands ..).trans ⟨rfl,rfl,rfl,fun _ => rfl,rfl⟩

/-! ## A new view -/

/-- The route with the new tree, before anybody is told. -/
private def installed (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) (root : LaidOut μ lim) : State μ lim α :=
  { s with
    root := some root,shapeless := !Pointing.anywhere root
    shapeless_ok := by
      intro h r eq
      cases eq
      simpa using h
    session := (Lifecycle.step s.session (some root.source)).1,scope := Focus.Scope.ofTree root cfg.focusable
    activation := s.activation.tick lim now,scrollTo := none }

private theorem installed_alike {cfg : Config μ lim α} (focus : cfg.FocusBlind) {s t : State μ lim α} (same : s.Alike t)
    (now : Instant) {x y : LaidOut μ lim} (trees : x.veil = y.veil) :
    (installed cfg s now x).Alike (installed cfg t now y) := by
  have clock : s.activation = t.activation := same.part (·.activation)
  have covers : x.cover (veiled lim) = y.cover (veiled lim) := by rw [← LaidOut.veil_cover,trees,LaidOut.veil_cover]
  have source : x.source.veil lim = y.source.veil lim := by rw [← LaidOut.veil_source,trees,LaidOut.veil_source]
  have rosters := Lifecycle.roster_alike source
  have session := same.session.advance rosters.1
  have scope : Focus.Scope.ofTree x cfg.focusable = Focus.Scope.ofTree y cfg.focusable := by
    have blind : ∀ r, cfg.focusable (r.cover (veiled lim)) = cfg.focusable r := fun r => by
      rw [← Retained.veil_cover]; exact focus r
    rw [← Focus.Scope.ofTree_cover (veiled lim) x _ blind,covers,Focus.Scope.ofTree_cover _ _ _ blind]
  have shapes : Pointing.anywhere x = Pointing.anywhere y := by
    rw [← Pointing.anywhere_cover (veiled lim),covers,Pointing.anywhere_cover]
  exact {
    root := congrArg some trees
    ids := rosters.1
    callbacks := rosters.2
    frame := session.frame
    births := session.births
    editor := same.editor
    grab := same.grab
    pinch := same.pinch
    hover := same.hover
    contest := same.contest
    shapeless := congrArg (!·) shapes
    rest := by
      have := congrArg (fun u : State μ lim α => {u with
        scope := Focus.Scope.ofTree y cfg.focusable,activation := t.activation.tick lim now,scrollTo := none}) same.rest
      simp only [installed,State.bare,scope,clock] at this ⊢
      exact this }

/-- The grab after the new tree. -/
private def regrabbed (cfg : Config μ lim α) (s : State μ lim α) (root : LaidOut μ lim) : Grab.Batch μ lim (Grab.token s.grab) :=
  let repaired := Grab.repair {root,session := (Lifecycle.step s.session (some root.source)).1,accept := cfg.accept} s.grab
  if repaired.state.any fun h => !stays cfg s root h.recipient then Grab.finish s.grab else repaired

private theorem present_eq (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) (root : LaidOut μ lim) (fresh : Bool) :
    present cfg s now root fresh =
      let next := installed cfg s now root
      let ctx : Grab.Context μ lim := {root,session := next.session,accept := cfg.accept}
      let result := regrabbed cfg s root
      let a := dispatch cfg ctx next result
      let b := refreshContest cfg ctx a.state
      let c := track cfg b.state s.pointer
      let f := focusAt {c.state with scope := next.scope,behind := c.state.behind && !fresh} s.focus fresh none true
      let out := merge a (merge b (merge c f))
      { out with
        state := { out.state with
          session := next.session,activation := next.activation,scope := next.scope,root := next.root
          shapeless := next.shapeless,shapeless_ok := next.shapeless_ok,grab := result.state
          pinch := (Magnify.repair ctx s.pinch).1
          transfer := DragDrop.repair ctx result.state out.state.transfer
          dragClaim := out.state.dragClaim.filter (fun token => Grab.token result.state == some token) }
        emissions := plain (Magnify.messages (Magnify.repair ctx s.pinch).2) ++ out.emissions ++
          plain ((Lifecycle.step s.session (some root.source)).2.filterMap (·.message)) } := rfl

private theorem pairs_refl {r : μ → μ → Prop} (refl : ∀ m, r m m) (xs : List (μ × Option Animation)) :
    Pairs (fun a b => r a.1 b.1 ∧ a.2 = b.2) xs xs := .refl (fun x => ⟨refl x.1,rfl⟩) _

/-- **`Route.present`.** A new view of the program. -/
theorem present_alike {r : μ → μ → Prop} (refl : ∀ m, r m m) {cfg : Config μ lim α} (blind : cfg.Blind)
    (unread : cfg.Unread) (focus : cfg.FocusBlind) {s t : State μ lim α} (same : s.Alike t) (now : Instant)
    {x y : LaidOut μ lim} (trees : x.veil = y.veil) (fresh : Bool)
    (keeps : fresh = true → s.keepsText x = t.keepsText y) :
    (present cfg s now x fresh).Alike r (present cfg t now y fresh) := by
  have next := installed_alike focus same now trees
  have old := same.session
  have pointer : s.pointer = t.pointer := same.part (·.pointer)
  have focused_ : s.focus = t.focus := same.part (·.focus)
  have contexts : Grab.ContextAlike cfg.accept
      {root := x,session := (installed cfg s now x).session,accept := cfg.accept}
      {root := y,session := (installed cfg t now y).session,accept := cfg.accept} :=
    ⟨trees,next.session,rfl,rfl,rfl,rfl,rfl⟩
  have pinches := Magnify.repair_alike contexts same.pinch
  have says : (Lifecycle.step s.session (some x.source)).2 = (Lifecycle.step t.session (some y.source)).2 :=
    Lifecycle.events_alike same.ids same.callbacks next.ids next.callbacks
  -- the press
  have repaired := Grab.repair_alike unread.accept contexts same.grab
  have grabs : (regrabbed cfg s x).state.map (fun h => {h with recipient := h.recipient.veil}) =
        (regrabbed cfg t y).state.map (fun h => {h with recipient := h.recipient.veil}) ∧
      (regrabbed cfg s x).deliveries.map Grab.Delivery.veil = (regrabbed cfg t y).deliveries.map Grab.Delivery.veil := by
    have lost {a b : Grab.State μ lim} (h : a.map (fun h => {h with recipient := h.recipient.veil}) =
        b.map fun h => {h with recipient := h.recipient.veil}) :
        a.any (fun h => !stays cfg s x h.recipient) = b.any fun h => !stays cfg t y h.recipient := by
      cases a <;> cases b <;> simp only [Option.map_none,Option.map_some,Option.some.injEq,reduceCtorEq] at h
      · rfl
      · simp only [Option.any_some,stays_alike blind same trees (congrArg (·.recipient) h)]
    have lost := lost repaired.1
    unfold regrabbed
    dsimp only
    change (Option.any _ (Grab.repair {root := x,session := (Lifecycle.step s.session (some x.source)).1,accept := cfg.accept}
      s.grab).state) = Option.any _ (Grab.repair {root := y,session := (Lifecycle.step t.session (some y.source)).1
                                                  accept := cfg.accept} t.grab).state at lost
    rw [lost]
    split
    · have grabs := same.grab
      cases a : s.grab <;> cases b : t.grab <;> rw [a,b] at grabs <;>
        simp only [Option.map_none,Option.map_some,Option.some.injEq,reduceCtorEq] at grabs
      · exact ⟨rfl,rfl⟩
      · have views := congrArg (·.recipient) grabs
        have button := congrArg (·.button) grabs
        dsimp only at views button
        exact ⟨rfl,by simp only [Grab.finish,List.map_cons,List.map_nil,Grab.Delivery.veil,views,button]⟩
    · exact repaired
  have cancels (s : State μ lim α) (x : LaidOut μ lim) :
      ∀ d ∈ (regrabbed cfg s x).deliveries, ∃ b, d.signal = .cancel b := by
    unfold regrabbed
    dsimp only
    split
    · exact Grab.finish_cancels _
    · exact Grab.repair_cancels _ _
  -- the four steps
  have a := (dispatch_alike (r := r) cfg _ _ (fun _ _ => True) next grabs.1 grabs.2 trivial fun u v d e _ alike _ left _ views =>
    have ⟨_,cancel⟩ := cancels s x d left
    ⟨delivery_cancel refl unread blind.tells
      {root := x,session := (installed cfg s now x).session,accept := cfg.accept}
      {root := y,session := (installed cfg t now y).session,accept := cfg.accept} alike views cancel _,trivial⟩).1
  have b := refreshContest_alike refl unread a.state contexts
  have c := track_alike refl unread b.state t.pointer false false none
  have stands (s : State μ lim α) (x : LaidOut μ lim) (p : Option Point) := (track_stands cfg _ p).trans ((refresh_stands cfg
      {root := x,session := (installed cfg s now x).session,accept := cfg.accept} _).trans
    (dispatch_stands cfg {root := x,session := (installed cfg s now x).session,accept := cfg.accept}
      (installed cfg s now x) (regrabbed cfg s x) (cancels s x)))
  have left := stands s x t.pointer
  have right := stands t y t.pointer
  have scope : (installed cfg s now x).scope = (installed cfg t now y).scope := next.part (·.scope)
  rw [present_eq,present_eq]
  dsimp only
  rw [pointer,focused_,scope,says,pinches.2]
  revert a b c left right
  generalize dispatch cfg _ _ (regrabbed cfg s x) = a
  generalize dispatch cfg _ _ (regrabbed cfg t y) = a'
  generalize refreshContest cfg _ a.state = b
  generalize refreshContest cfg _ a'.state = b'
  generalize track cfg b.state t.pointer = c
  generalize track cfg b'.state t.pointer = c'
  intro ha hb hc left right
  rw [hc.state.part (·.behind)]
  have ready : ({c.state with scope := (installed cfg t now y).scope,behind := c'.state.behind && !fresh} : State μ lim α).Alike
      {c'.state with scope := (installed cfg t now y).scope,behind := c'.state.behind && !fresh} :=
    {hc.state with
      rest := congrArg (fun u : State μ lim α => 
        {u with scope := (installed cfg t now y).scope,behind := c'.state.behind && !fresh}) hc.state.rest}
  have f := focusAt_alike (r := r) ready t.focus fresh none true ?_
  · have out := merge_alike ha (merge_alike hb (merge_alike hc f))
    revert out
    generalize merge a _ = o
    generalize merge a' _ = o'
    intro out
    have transfer : o.state.transfer = o'.state.transfer := out.state.part (·.transfer)
    have claim : o.state.dragClaim = o'.state.dragClaim := out.state.part (·.dragClaim)
    have token := Grab.token_alike grabs.1
    have drop := Grab.token_alike (Grab.repair_alike unread.accept contexts grabs.1).1
    have activation : (installed cfg s now x).activation = (installed cfg t now y).activation := next.part (·.activation)
    have drop : DragDrop.repair {root := x,session := (installed cfg s now x).session,accept := cfg.accept}
          (regrabbed cfg s x).state o.state.transfer =
        DragDrop.repair {root := y,session := (installed cfg t now y).session,accept := cfg.accept}
          (regrabbed cfg t y).state o'.state.transfer := by
      simp only [DragDrop.repair,DragDrop.live,drop,transfer]
    refine ⟨?_,((pairs_refl refl _).append out.emissions).append (pairs_refl refl _),out.errors,out.clips⟩
    exact {
      root := next.root
      ids := next.ids
      callbacks := next.callbacks
      frame := next.frame
      births := next.births
      editor := out.state.editor
      grab := grabs.1
      pinch := pinches.1
      hover := out.state.hover
      contest := out.state.contest
      shapeless := next.shapeless
      rest := by
        have := congrArg (fun u : State μ lim α => {u with
          activation := (installed cfg t now y).activation,scope := (installed cfg t now y).scope
          transfer := DragDrop.repair {root := y,session := (installed cfg t now y).session,accept := cfg.accept}
            (regrabbed cfg t y).state o'.state.transfer
          dragClaim := o'.state.dragClaim.filter fun k => Grab.token (regrabbed cfg t y).state == some k}) out.state.rest
        simp only [State.bare,drop,claim,token,activation] at this ⊢
        exact this }
  · intro new e k u v old old' view view' hidden kind secret own
    dsimp only at old old' view view' own
    rw [left.2.2.1] at old
    rw [right.2.2.1] at old'
    have moved : ({c.state with focus := (installed cfg t now y).scope.repair t.focus} : State μ lim α).Alike
        {c'.state with focus := (installed cfg t now y).scope.repair t.focus} :=
      {hc.state with rest := congrArg (fun u : State μ lim α =>
        {u with focus := (installed cfg t now y).scope.repair t.focus}) hc.state.rest}
    have views := focused_alike moved
    rw [show focused {c.state with focus := _} = some u from view,show focused {c'.state with focus := _} = some v from view']
      at views
    have same_view := Option.some.inj views
    have here {w : HitTarget μ lim} {u : State μ lim α} {root : LaidOut μ lim} (view : focused u = some w)
        (tree : u.root = some root) :
        (HitTarget.frontToBack root).find? (fun t => t.id == w.id && EventDispatch.soundPath t) = some w := by
      obtain ⟨i,_,view⟩ := Option.bind_eq_some_iff.mp view
      obtain ⟨r,at_,view⟩ := Option.bind_eq_some_iff.mp view
      cases tree.symm.trans at_
      have := List.find?_some view
      simp only [Bool.and_eq_true,beq_iff_eq] at this
      rw [this.1]
      exact view
    have id : u.id = v.id := HitTarget.veil_part same_view (·.id) HitTarget.veil_id
    have mine : e.owner.id = u.id := by
      unfold Lifecycle.owner? at own
      split at own
      · exact congrArg (·.id) (Option.some.inj own).symm
      · cases own
    have editors := same.editor
    rw [show s.editor = some e from old,show t.editor = some k from old'] at editors
    cases editors with
    | some alike =>
    have keeps := keeps new
    unfold State.keepsText at keeps
    have a := here view (left.1.trans rfl)
    have b := here view' (right.1.trans rfl)
    rw [show s.editor = some e from old,show t.editor = some k from old'] at keeps
    simp only [Option.bind_eq_bind,Option.bind_some,← alike.owner,mine,a,← alike.hidden,hidden,secret] at keeps
    rw [id,b] at keeps
    have there : hides v = true := hides_alike same_view ▸ secret
    simpa [guard,there] using keeps

end Route
end LeanGtk
