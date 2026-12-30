import LeanGtk.App.LoginRoute.Dispatch

/-! # A window ends, and a window gets another scale (review/PLAN.md §4b.route.focus)

Both break off what the user is doing: the press, the gesture, the pinch. The end of the window also takes the keyboard and
the editor, and each view hears that it is gone. The parts are in `LoginRoute/Dispatch.lean`.

No running code uses this module.
-/

namespace LeanGtk

variable {μ α : Type} {lim : Limits}

/-- **What the views hear when they come and go** depends on no private text. -/
theorem Lifecycle.events_alike {a b c d : Roster μ} (left : a.ids = c.ids)
    (left' : ∀ i : NodeId, a.callbacks[i]?.map (Handlers.veil lim) = c.callbacks[i]?.map (Handlers.veil lim))
    (right : b.ids = d.ids)
    (right' : ∀ i : NodeId, b.callbacks[i]?.map (Handlers.veil lim) = d.callbacks[i]?.map (Handlers.veil lim)) :
    events a b = events c d := by
  have one {a c : Roster μ}
      (same : ∀ i : NodeId, a.callbacks[i]?.map (Handlers.veil lim) = c.callbacks[i]?.map (Handlers.veil lim))
      (change : Change) (i : NodeId) : event a change i = event c change i := by
    unfold event
    congr 1
    refine Route.part_alike (same i) (fun h => h.bind fun h => match change with
      | .appear => h.onAppear
      | .disappear => h.onDisappear) fun h => ?_
    cases h <;> cases change <;> rfl
  unfold events
  rw [show event a .disappear = event c .disappear from funext (one left' _),
    show event b .appear = event d .appear from funext (one right' _)]
  simp only [alive_same left,alive_same right,left,right]

namespace Route

variable {r : μ → μ → Prop} {cfg : Config μ lim α} {s t : State μ lim α}

private theorem State.Alike.lost {a b : State μ lim α} (same : a.Alike b) :
    ({a with
      grab := none, barDrag := none, approved := none, approvedCommand := none, focus := none,
      keyboard := none, editor := none, multiline := a.multiline.filterMap fun _ ed => some ed.reset} : State μ lim α).Alike
    {b with
      grab := none, barDrag := none, approved := none, approvedCommand := none, focus := none,
      keyboard := none, editor := none, multiline := b.multiline.filterMap fun _ ed => some ed.reset} :=
  {same with
    editor := .none, grab := rfl
    rest := congrArg (fun u : State μ lim α =>
      {u with barDrag := none, approved := none, approvedCommand := none, focus := none, keyboard := none
              multiline := u.multiline.filterMap fun _ ed => some ed.reset}) same.rest}

/-- **`Route.lose`.** The window loses the input. -/
theorem lose_alike (refl : ∀ m, r m m) (unread : cfg.Unread) (tells : cfg.Tells) (same : s.Alike t) :
    (lose cfg s).Alike r (lose cfg t) := by
  have contexts := context_alike cfg same
  unfold lose
  have first : (match context cfg s with
      | none => ({state := s} : Output μ lim α)
      | some ctx => dispatch cfg ctx s (Grab.finish s.grab)).Alike r (match context cfg t with
      | none => ({state := t} : Output μ lim α)
      | some ctx => dispatch cfg ctx t (Grab.finish t.grab)) := by
    cases x : context cfg s <;> cases y : context cfg t <;> rw [x,y] at contexts <;> cases contexts
    · exact .quiet same
    · exact finish_alike refl unread tells _ _ same
  have over := cancelContest_alike refl unread first.state
  exact merge_alike first (merge_alike over (track_alike refl unread over.state.lost _ _ _ _))

/-- **`Route.reset`.** The same, and the view that follows a pinch hears that it is over. -/
theorem reset_alike (refl : ∀ m, r m m) (unread : cfg.Unread) (tells : cfg.Tells) (same : s.Alike t) :
    (reset cfg s).Alike r (reset cfg t) :=
  have told := endPinch_alike refl same
  merge_alike told (lose_alike refl unread tells told.state)

/-- **`Route.close`.** The window ends. -/
theorem close_alike (refl : ∀ m, r m m) (unread : cfg.Unread) (tells : cfg.Tells) (same : s.Alike t) :
    (close cfg s).Alike r (close cfg t) := by
  have out := reset_alike refl unread tells same
  have clock : s.activation = t.activation := same.part (·.activation)
  have gate := out.state.part (·.gate)
  have gone : (Lifecycle.step s.session none).2 = (Lifecycle.step t.session none).2 :=
    Lifecycle.events_alike (lim := lim) same.ids same.callbacks rfl fun _ => rfl
  have session := same.session.advance (r := Lifecycle.roster (μ := μ) none) (s := Lifecycle.roster none) rfl
  unfold close
  refine ⟨?_,out.emissions.append (by rw [gone]; exact .refl (fun x => ⟨refl x.1,rfl⟩) _),out.errors,out.clips⟩
  dsimp only
  rw [gate,clock,same.part (·.behind)]
  exact {
    root := rfl, ids := session.ids, callbacks := fun _ => rfl, frame := session.frame, births := session.births
    editor := .none, grab := rfl, pinch := rfl, hover := rfl, contest := rfl, shapeless := rfl, rest := rfl }

/-- **`Route.withdraw`.** The view is taken away. -/
theorem withdraw_alike (refl : ∀ m, r m m) (unread : cfg.Unread) (tells : cfg.Tells) (same : s.Alike t) :
    (withdraw cfg s).Alike r (withdraw cfg t) := by
  have out := close_alike refl unread tells same
  refine {out with state := ?_}
  unfold withdraw
  dsimp only
  rw [same.part (·.stream),same.part (·.tickets)]
  exact {out.state with rest := congrArg (fun w : State μ lim α =>
    {w with stream := t.stream,tickets := t.tickets,behind := true}) out.state.rest}

private theorem State.Alike.moved {a b u v : State μ lim α} (same : a.Alike b) (old : u.Alike v) {p q : Option Point}
    (place : p = q) {x y : Validator.State} (events : x = y) {c d : Activation.State} (clock : c = d) :
    ({a with
      grab := none, barDrag := none, approved := none, approvedCommand := none, transfer := none, dragClaim := none,
      contest := none, pointer := p, stream := x, session := u.session, activation := c} : State μ lim α).Alike
    {b with
      grab := none, barDrag := none, approved := none, approvedCommand := none, transfer := none, dragClaim := none,
      contest := none, pointer := q, stream := y, session := v.session, activation := d} := by
  subst place events clock
  exact {same with
    ids := old.ids, callbacks := old.callbacks, frame := old.frame, births := old.births
    grab := rfl, contest := rfl
    rest := congrArg (fun w : State μ lim α =>
      {w with barDrag := none, approved := none, approvedCommand := none, transfer := none, dragClaim := none, pointer := p, stream := x
              activation := c}) same.rest}

/-- **`Route.rescale`.** The window gets another scale. -/
theorem rescale_alike (refl : ∀ m, r m m) (unread : cfg.Unread) (tells : cfg.Tells) (same : s.Alike t) (ratio : Rat) :
    (rescale cfg s ratio).Alike r (rescale cfg t ratio) := by
  have told := endPinch_alike refl same
  have contexts := context_alike cfg told.state
  have first : (match context cfg (endPinch s).state with
      | none => ({state := (endPinch s).state} : Output μ lim α)
      | some ctx => dispatch cfg ctx (endPinch s).state (Grab.finish (endPinch s).state.grab)).Alike r
      (match context cfg (endPinch t).state with
      | none => ({state := (endPinch t).state} : Output μ lim α)
      | some ctx => dispatch cfg ctx (endPinch t).state (Grab.finish (endPinch t).state.grab)) := by
    cases x : context cfg (endPinch s).state <;> cases y : context cfg (endPinch t).state <;> rw [x,y] at contexts <;>
      cases contexts
    · exact .quiet told.state
    · exact finish_alike refl unread tells _ _ told.state
  have whole := merge_alike told (merge_alike first (cancelContest_alike refl unread first.state))
  have clock := told.state.part (·.activation)
  have pointer := told.state.part (·.pointer)
  have stream := told.state.part (·.stream)
  exact ⟨State.Alike.moved whole.state told.state (by rw [pointer]) (by rw [stream]) clock,whole.emissions,whole.errors,
    whole.clips⟩

end Route
end LeanGtk
