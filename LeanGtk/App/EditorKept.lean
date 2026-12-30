import LeanGtk.App.LoginRoute.Present

/-! # A view that is not new keeps every editor (Plan.md §4.6 H-5, H-10, §4.9 X-6, review/PLAN.md §4b.stale)

A window is drawn again for many reasons. If the program has said nothing since its last view, `Route.present` gets
`fresh := false`. Then no editor gets another text, another caret or another history. `Route.State.Keeps` says so for two
states of the router, and `present_request_keeps` for a view with the request for the focus that may follow it.
`App/EditorHistory.lean` brings this to every run. No running code uses this module. -/

namespace LeanGtk

variable {μ α : Type} {lim : Limits}

namespace Route

/-! ## Finding an editor of several lines -/

namespace Editors

/-- A new editor for one view adds nothing for another. -/
theorem lookup_set_other {m : Editors lim} {q o : Lifecycle.Owner} {e x : EditorInput.State lim} (other : o ≠ q)
    (found : (m.set q e).lookup o = some x) : m.lookup o = some x := by
  unfold lookup set at *
  dsimp only at found
  have prefix_ (xs : List (Lifecycle.Owner × EditorInput.State lim)) (n : Nat) (h : (xs.take n).lookup o = some x) :
      xs.lookup o = some x := by
    induction xs generalizing n with
    | nil => simp at h
    | cons y ys ih =>
      obtain ⟨p,z⟩ := y
      cases n with
      | zero => simp at h
      | succ n =>
        simp only [List.take_succ_cons,List.lookup_cons] at h ⊢
        cases same : o == p <;> simp only [same] at h ⊢
        · exact ih n h
        · exact h
  have found := prefix_ _ _ found
  simp only [List.lookup_cons,beq_eq_false_iff_ne.mpr other] at found
  generalize m.entries = xs at found
  induction xs with
  | nil => simp at found
  | cons y ys ih =>
    obtain ⟨p,z⟩ := y
    by_cases erased : p = q
    · subst erased
      simpa [List.eraseP_cons,List.lookup_cons,beq_eq_false_iff_ne.mpr other] using found
    · simp only [List.eraseP_cons,beq_eq_false_iff_ne.mpr erased,Bool.false_eq_true,↓reduceIte,List.lookup_cons] at found ⊢
      cases same : o == p <;> simp only [same] at found ⊢
      · exact ih found
      · exact found

end Editors

/-! ## The editors after a request for the focus -/

private theorem sync_line {u v : State μ lim α} (root : u.root = v.root) (session : u.session = v.session)
    (focus : u.focus = v.focus) {ed ed' : Editor lim} (old : v.editor = some ed)
    (new : syncEditor u false none = .ok (some ed')) (owner : ed'.owner = ed.owner)
    (secret : ed'.input.secret = ed.input.secret) : syncEditor v false none = .ok (some ed) := by
  have view : focused u = focused v := by unfold focused; rw [root,focus]
  unfold syncEditor at new ⊢
  rw [view,session] at new
  rw [old]
  cases shown : focused v with
  | none => rw [shown] at new; cases new
  | some t =>
    rw [shown] at new
    dsimp only at new ⊢
    split at new
    · cases new
    rename_i kind
    rw [ite_eq_right kind]
    cases life : Lifecycle.owner? v.session t.id with
    | none => rw [life] at new; cases new
    | some o =>
      rw [life] at new
      dsimp only at new ⊢
      simp only [Option.bind_none,bind,Except.bind,pure,Except.pure] at new ⊢
      -- a new or a kept editor has the owner and the kind of the view
      have facts : ed'.owner = o ∧ ed'.input.secret =
          (t.node.source.handlers.secretInput.isSome || t.node.source.props.accessibilityRole == some .secureField) := by
        cases kept : u.editor.filter (fun ed => ed.owner == o && ed.input.secret ==
            (t.node.source.handlers.secretInput.isSome || t.node.source.props.accessibilityRole == some .secureField) &&
              (!false || !((t.node.source.handlers.secretInput.isSome ||
                t.node.source.props.accessibilityRole == some .secureField) && ed.stale) &&
                ed.input.buffer.text == Field.singleLine
                ((t.node.source.handlers.secretInput.map (· ())).getD t.node.source.props.text))) with
        | some e =>
          rw [kept] at new
          cases new
          have := (Option.filter_eq_some_iff.mp kept).2
          simp only [Bool.not_false,Bool.true_or,Bool.and_true,Bool.and_eq_true,beq_iff_eq] at this
          exact ⟨rfl,this.2⟩
        | none =>
          rw [kept] at new
          dsimp only at new
          split at new <;> cases new
          exact ⟨rfl,rfl⟩
      have stays : (some ed).filter (fun ed => ed.owner == o && ed.input.secret ==
          (t.node.source.handlers.secretInput.isSome || t.node.source.props.accessibilityRole == some .secureField) &&
            (!false || !((t.node.source.handlers.secretInput.isSome ||
                t.node.source.props.accessibilityRole == some .secureField) && ed.stale) &&
                ed.input.buffer.text == Field.singleLine
              ((t.node.source.handlers.secretInput.map (· ())).getD t.node.source.props.text))) = some ed := by
        refine Option.filter_eq_some_iff.mpr ⟨rfl,?_⟩
        simp only [Bool.not_false,Bool.true_or,Bool.and_true,Bool.and_eq_true,beq_iff_eq]
        exact ⟨owner.symm.trans facts.1,secret.symm.trans facts.2⟩
      rw [stays]
      dsimp only
      simp only [Option.map_some,Option.getD_some]
      have mine : ed.owner = o := owner.symm.trans facts.1
      rw [← mine]

/-- The view of this lifetime is there and takes text of several lines. -/
private def Bound (s : State μ lim α) (o : Lifecycle.Owner) : Prop :=
  Lifecycle.owner? s.session o.id = some o ∧ ∃ r, s.root = some r ∧
    ∃ t, (HitTarget.frontToBack r).find? (·.id == o.id) = some t ∧ (editorBinding t).isSome = true

/-- The lifetime of a view has its address. -/
theorem owner_id {s : Lifecycle.Session μ} {id : NodeId} {o : Lifecycle.Owner}
    (h : Lifecycle.owner? s id = some o) : o.id = id := by
  unfold Lifecycle.owner? at h
  split at h
  · exact congrArg (·.id) (Option.some.inj h).symm
  · cases h

private theorem area_kept {s : State μ lim α} {k : Bool} {o : Lifecycle.Owner} {e' : EditorInput.State lim}
    (found : (syncMultiline s false k).lookup o = some e') :
    Bound s o ∧ ((s.written o = some e'.edits.history) ∨ s.focus = some o.id) := by
  unfold syncMultiline at found
  cases tree : s.root with
  | none => rw [tree] at found; cases found
  | some r =>
  rw [tree] at found
  simp only [Id.run,pure] at found
  split at found
  · cases found
  generalize entries : Editors.filterMap _ s.multiline = m at found
  have old {e' : EditorInput.State lim} (found : m.lookup o = some e') :
      Bound s o ∧ s.written o = some e'.edits.history := by
    rw [← entries,Editors.lookup_filterMap] at found
    obtain ⟨e,there,found⟩ := Option.bind_eq_some_iff.mp found
    have asked (c : Prop) [Decidable c] (x : Unit) : (guard c : Option Unit) = some x ↔ c := by
      unfold guard
      split <;> simp_all [failure]
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,asked] at found
    obtain ⟨_,life,t,target,b,binding,_,_,found⟩ := found
    refine ⟨⟨eq_of_beq life,r,tree,t,target,by rw [binding]; rfl⟩,?_⟩
    have same (e : EditorInput.State lim) : (if s.focus == some o.id then e else e.reset).edits.history = e.edits.history := by
      split <;> rfl
    unfold State.written
    rw [there,Option.map_some]
    have same := same e
    generalize (if s.focus == some o.id then e else e.reset) = x at found same
    rw [← same]
    split at found
    · cases found; rfl
    split at found
    · cases found; rfl
    · cases found; rfl
  have kept {e' : EditorInput.State lim} (found : m.lookup o = some e') :
      Bound s o ∧ (s.written o = some e'.edits.history ∨ s.focus = some o.id) := ⟨(old found).1,.inl (old found).2⟩
  split at found
  · rename_i id focus
    split at found
    · rename_i q life
      split at found
      · exact kept found
      split at found
      · rename_i t target
        split at found
        · rename_i l layout
          by_cases same : o = q
          · subst same
            have id_ := owner_id life
            subst id_
            exact ⟨⟨life,r,tree,t,target,by rw [editorBinding_eq,layout]; rfl⟩,.inr focus⟩
          · exact kept (Editors.lookup_set_other same found)
        · exact kept found
      · exact kept found
    · exact kept found
  · exact kept found

private theorem area_stays {s : State μ lim α} {k : Bool} {o : Lifecycle.Owner} {h : EditCommands.History lim}
    (bound : Bound s o) (old : s.written o = some h) (focus : s.focus = some o.id) :
    ∃ e, (syncMultiline s false k).lookup o = some e ∧ e.edits.history = h := by
  obtain ⟨life,r,tree,t,target,binding⟩ := bound
  obtain ⟨b,binding⟩ := Option.isSome_iff_exists.mp binding
  obtain ⟨e,there,rfl⟩ := Option.map_eq_some_iff.mp old
  unfold syncMultiline
  rw [tree]
  simp only [Id.run,pure]
  split
  · rename_i none
    rw [focus] at none
    simp at none
  generalize entries : Editors.filterMap _ s.multiline = m
  have found : ∃ e', m.lookup o = some e' ∧ e'.edits.history = e.edits.history := by
    rw [← entries,Editors.lookup_filterMap,there,Option.bind_some]
    simp only [life,beq_self_eq_true,guard,↓reduceIte,Option.bind_eq_bind,Option.bind_some,target,binding,
      Bool.not_false,Bool.true_or,focus,pure]
    split
    · exact ⟨_,rfl,rfl⟩
    split
    · exact ⟨_,rfl,rfl⟩
    · exact ⟨_,rfl,rfl⟩
  obtain ⟨e',found,same⟩ := found
  rw [focus]
  dsimp only
  rw [life]
  dsimp only
  rw [found]
  exact ⟨e',found,same⟩

/-! ## A whole view -/

/-- Each editor of the first state is the same in the second, if the same view has the keyboard. The editor of one line has the
same text, caret, selection and history if it belongs to the same view and both are for a secret or neither is. An editor of
several lines has them if it is still there. -/
structure State.Keeps (a b : State μ lim α) : Prop where
  line : ∀ ed ed', a.editor = some ed → b.editor = some ed' → ed'.owner = ed.owner →
    ed'.input.secret = ed.input.secret → ed' = ed
  areas : ∀ o h h', a.written o = some h → b.written o = some h' → h' = h

/-- What `focusAt` leaves without a comparison: its choice, and an editor of one line that would be made for the same view. -/
private theorem focusAt_line {s u : State μ lim α} {f : Focus.State} {k : Bool} {ed ed' : Editor lim}
    (old : s.editor = some ed) (root : u.root = s.root) (session : u.session = s.session)
    (focus : u.focus = s.scope.repair f) (new : syncEditor u false none = .ok (some ed')) (owner : ed'.owner = ed.owner)
    (secret : ed'.input.secret = ed.input.secret) : (focusAt s f false none k).state.editor = some ed := by
  dsimp only [focusAt]
  rw [sync_line (v := {s with focus := s.scope.repair f
                              keyboard := s.keyboard.filter fun pair => s.scope.repair f == some pair.1
                              multiline := _}) root session focus old new owner secret]

private theorem focusAt_made {s : State μ lim α} {f : Focus.State} {k : Bool} {ed : Editor lim}
    (made : (focusAt s f false none k).state.editor = some ed) :
    ∃ u : State μ lim α, u.root = s.root ∧ u.session = s.session ∧ u.focus = s.scope.repair f ∧
      syncEditor u false none = .ok (some ed) := by
  dsimp only [focusAt] at made
  split at made
  · rename_i ok
    cases made
    exact ⟨{s with
      focus := s.scope.repair f,keyboard := s.keyboard.filter fun pair => s.scope.repair f == some pair.1
      multiline := _},rfl,rfl,rfl,ok⟩
  · cases made

private theorem focusAt_rest (s : State μ lim α) (f : Focus.State) (k : Bool) :
    let t := (focusAt s f false none k).state
    t.root = s.root ∧ t.session = s.session ∧ t.scope = s.scope ∧ t.focus = s.scope.repair f ∧
      ∃ u : State μ lim α, u.root = s.root ∧ u.session = s.session ∧ u.focus = s.scope.repair f ∧
        u.multiline = s.multiline ∧ t.multiline = syncMultiline u false k := by
  dsimp only [focusAt]
  split <;> exact ⟨rfl,rfl,rfl,rfl,{s with
    focus := s.scope.repair f,keyboard := s.keyboard.filter fun pair => s.scope.repair f == some pair.1},rfl,rfl,rfl,rfl,rfl⟩

private theorem focusAt_areas {s : State μ lim α} {f : Focus.State} {k : Bool} {o : Lifecycle.Owner}
    {h' : EditCommands.History lim} (new : (focusAt s f false none k).state.written o = some h') :
    Bound s o ∧ (s.written o = some h' ∨ s.scope.repair f = some o.id) := by
  obtain ⟨_,_,_,_,u,root,session,focus,many,made⟩ := focusAt_rest s f k
  unfold State.written at new
  rw [made] at new
  obtain ⟨e,found,rfl⟩ := Option.map_eq_some_iff.mp new
  have := area_kept found
  unfold Bound State.written at *
  rwa [root,session,focus,many] at this

private theorem focusAt_stays {s : State μ lim α} {f : Focus.State} {k : Bool} {o : Lifecycle.Owner}
    {h : EditCommands.History lim} (bound : Bound s o) (old : s.written o = some h) (focus : s.scope.repair f = some o.id) :
    (focusAt s f false none k).state.written o = some h := by
  obtain ⟨_,_,_,_,u,root,session,there,many,made⟩ := focusAt_rest s f k
  have bound : Bound u o := by unfold Bound at *; rwa [root,session]
  have old : u.written o = some h := by unfold State.written at *; rwa [many]
  obtain ⟨e,found,rfl⟩ := area_stays (k := k) bound old (there.trans focus)
  unfold State.written
  rw [made,found]
  rfl

private theorem focusAt_keeps (s : State μ lim α) (f : Focus.State) (k : Bool) :
    s.Keeps (focusAt s f false none k).state where
  line ed ed' old new owner secret := by
    obtain ⟨u,root,session,focus,made⟩ := focusAt_made new
    exact Option.some.inj (new.symm.trans (focusAt_line old root session focus made owner secret))
  areas o h h' old new := by
    obtain ⟨bound,same | focus⟩ := focusAt_areas new
    · exact Option.some.inj (same.symm.trans old)
    · exact Option.some.inj (new.symm.trans (focusAt_stays bound old focus))

/-- Two requests in a row, if the keyboard is at the end where the first one put it. `p` is like the state after the first. -/
private theorem focusAt_twice {s p : State μ lim α} {f g : Focus.State} {k l : Bool} (root : p.root = s.root)
    (session : p.session = s.session) (scope : p.scope = s.scope) (line : p.editor = (focusAt s f false none k).state.editor)
    (areas : ∀ o, p.written o = (focusAt s f false none k).state.written o) (there : s.scope.repair g = s.scope.repair f) :
    s.Keeps (focusAt p g false none l).state := by
  constructor
  · intro ed ed' old new owner secret
    obtain ⟨u,root',session',focus',made⟩ := focusAt_made new
    rw [scope,there] at focus'
    have mid := focusAt_line (k := k) old (root'.trans root) (session'.trans session) focus' made owner secret
    exact (focusAt_keeps p g l).line ed ed' (line.trans mid) new owner secret
  · intro o h h' old new
    obtain ⟨bound,same | focus'⟩ := focusAt_areas new
    · exact (focusAt_keeps s f k).areas o h h' old ((areas o).symm.trans same)
    · have bound : Bound s o := by unfold Bound at *; rwa [root,session] at bound
      rw [scope,there] at focus'
      have mid := focusAt_stays (k := k) bound old focus'
      exact (focusAt_keeps p g l).areas o h h' ((areas o).trans mid) new

/-- The claim reads the editors alone. -/
theorem State.Keeps.congr {a b c d : State μ lim α} (h : b.Keeps c) (editor : a.editor = b.editor)
    (areas : ∀ o, a.written o = b.written o) (editor' : d.editor = c.editor) (areas' : ∀ o, d.written o = c.written o) :
    a.Keeps d where
  line ed ed' old new := h.line ed ed' (editor.symm.trans old) (editor'.symm.trans new)
  areas o x y old new := h.areas o x y ((areas o).symm.trans old) ((areas' o).symm.trans new)

/-- The state from which a view gives the keyboard, and what the view makes of it. -/
theorem present_focus_at (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) (root : LaidOut μ lim) (fresh : Bool) :
    ∃ c : State μ lim α, c.editor = s.editor ∧ (∀ o, c.written o = s.written o) ∧
      let f := (focusAt c s.focus fresh none true).state
      let p := (present cfg s now root fresh).state
      p.root = f.root ∧ p.session = f.session ∧ p.scope = f.scope ∧ p.focus = f.focus ∧ p.editor = f.editor ∧
        p.multiline = f.multiline ∧ p.behind = f.behind := by
  let session := (Lifecycle.step s.session (some root.source)).1
  let ctx : Grab.Context μ lim := {root,session,accept := cfg.accept}
  let repaired := Grab.repair ctx s.grab
  let result := if repaired.state.any fun h => !stays cfg s root h.recipient then Grab.finish s.grab else repaired
  have cancels : ∀ d ∈ result.deliveries, ∃ b, d.signal = .cancel b := by
    dsimp only [result]
    split
    · exact Grab.finish_cancels _
    · exact Grab.repair_cancels _ _
  have done (next : State μ lim α) (editor : next.editor = s.editor) (areas : ∀ o, next.written o = s.written o)
      (shown : next.root = some root) (life : next.session = session) :
      let a := dispatch cfg ctx next result
      let b := refreshContest cfg ctx a.state
      let c := track cfg b.state s.pointer
      c.state.editor = s.editor ∧ (∀ o, c.state.written o = s.written o) ∧ c.state.root = some root ∧
        c.state.session = session := by
    intro a b c
    have all : Stands c.state next :=
      (track_stands cfg _ _).trans ((refresh_stands cfg ctx _).trans (dispatch_stands cfg ctx next result cancels))
    exact ⟨all.2.2.1.trans editor,fun o => (all.2.2.2.1 o).trans (areas o),all.1.trans shown,all.2.1.trans life⟩
  let next : State μ lim α := {s with
    root := some root,shapeless := !Pointing.anywhere root,shapeless_ok := by
      intro h r eq; cases eq; simpa using h
    session,scope := Focus.Scope.ofTree root cfg.focusable,activation := s.activation.tick lim now,scrollTo := none}
  have facts := done next rfl (fun _ => rfl) rfl rfl
  let c : State μ lim α := {(track cfg (refreshContest cfg ctx (dispatch cfg ctx next result).state).state s.pointer).state with
    scope := Focus.Scope.ofTree root cfg.focusable,behind := (track cfg (refreshContest cfg ctx
      (dispatch cfg ctx next result).state).state s.pointer).state.behind && !fresh}
  have rest : let t := (focusAt c s.focus fresh none true).state
      t.root = c.root ∧ t.session = c.session ∧ t.scope = c.scope := by
    dsimp only [focusAt]
    split <;> exact ⟨rfl,rfl,rfl⟩
  refine ⟨c,facts.1,facts.2.1,?_⟩
  exact ⟨facts.2.2.1.symm.trans rest.1.symm,facts.2.2.2.symm.trans rest.2.1.symm,
    show Focus.Scope.ofTree root cfg.focusable = _ from rest.2.2.symm,rfl,rfl,rfl,rfl⟩

/-- **A view that is not new keeps each editor**, if the same view has the keyboard afterwards. -/
theorem present_keeps_editors (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) (root : LaidOut μ lim) :
    s.Keeps (present cfg s now root false).state := by
  obtain ⟨c,editor,areas,_,_,_,_,line,many,_⟩ := present_focus_at cfg s now root false
  exact (focusAt_keeps c s.focus true).congr editor.symm (fun o => (areas o).symm) line fun o => by
    unfold State.written; rw [many]

/-- The same, if a command asks for the focus right after it and the keyboard stays. -/
theorem present_request_keeps (cfg cfg' : Config μ lim α) (s : State μ lim α) (now : Instant) (root : LaidOut μ lim)
    (id : NodeId) :
    let t := (requestFocus cfg' (present cfg s now root false).state id).state
    t.focus = s.focus → s.Keeps t := by
  intro t stays
  obtain ⟨c,editor,areas,root',session,scope,_,line,many,_⟩ := present_focus_at cfg s now root false
  have rest := focusAt_rest c s.focus true
  let p := (present cfg s now root false).state
  let g := p.scope.request id <|> p.focus
  have goal : c.scope.repair g = s.focus := by
    have := (focusAt_rest p g false).2.2.2.1
    rw [show p.scope = c.scope from scope.trans rest.2.2.1] at this
    exact this.symm.trans stays
  have there : c.scope.repair g = c.scope.repair s.focus := by
    cases held : s.focus with
    | none => rw [goal,held]; rfl
    | some i =>
      rw [held] at goal
      rw [goal]
      exact ((c.scope.repair_some _ i).mpr ⟨rfl,((c.scope.repair_some _ i).mp goal).2⟩).symm
  exact (focusAt_twice (root'.trans rest.1) (session.trans rest.2.1) (scope.trans rest.2.2.1) line
    (fun o => by unfold State.written; rw [many]) there).congr editor.symm (fun o => (areas o).symm) rfl fun _ => rfl

/-- A new scale ends gestures and presses. It keeps each editor. -/
theorem rescale_stands (cfg : Config μ lim α) (s : State μ lim α) (ratio : Rat) :
    (rescale cfg s ratio).state.editor = s.editor ∧ (∀ o, (rescale cfg s ratio).state.written o = s.written o) ∧
      (rescale cfg s ratio).state.focus = s.focus := by
  have all (c : Grab.Context μ lim) (t : State μ lim α) := dispatch_stands cfg c t _ (Grab.finish_cancels t.grab)
  have gesture (t : State μ lim α) : Stands (cancelContest cfg t).state t := cancel_stands cfg t
  unfold rescale
  extract_lets told t cancelled result
  have one : Stands cancelled.state t := by
    dsimp only [cancelled]
    split
    · exact .refl _
    · exact all _ _
  have two : Stands result.state t := (gesture _).trans one
  exact ⟨two.2.2.1,two.2.2.2.1,two.2.2.2.2⟩

end Route

/-- **A published view of a window that is not new keeps each editor**, if the same view has the keyboard afterwards. -/
theorem Runtime.Installed.keeps {σ : Type} {s next : Runtime.State σ μ lim} (h : Runtime.Installed s next)
    (old : s.renewal ≠ .due) (focus : next.host.route.focus = s.host.route.focus) :
    s.host.route.Keeps next.host.route := by
  obtain ⟨_,cfg,cfg',r,before,now,root,after⟩ := h
  have same : r.editor = s.host.route.editor ∧ (∀ o, r.written o = s.host.route.written o) ∧
      r.focus = s.host.route.focus := by
    rcases before with rfl | ⟨cfg,k,rfl⟩
    · exact ⟨rfl,fun _ => rfl,rfl⟩
    · exact Route.rescale_stands cfg (s.host.route.arm s.stagedDrag) k
  rw [show (s.renewal == .due) = false from beq_eq_false_iff_ne.mpr old] at after
  have keeps : r.Keeps next.host.route := by
    rcases after with eq | ⟨id,eq⟩
    · rw [eq]; exact Route.present_keeps_editors ..
    · rw [eq] at focus ⊢
      exact Route.present_request_keeps cfg cfg' r now root id (focus.trans same.2.2.symm)
  exact keeps.congr same.1.symm (fun o => (same.2.1 o).symm) rfl fun _ => rfl

end LeanGtk
