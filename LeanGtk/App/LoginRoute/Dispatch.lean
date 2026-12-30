import LeanGtk.App.LoginRoute.Base

/-! # What the classes of events share: hover, gestures and deliveries (review/PLAN.md §4b.route)

A pointer event, a new view, the clock, a new scale and the end of a window all go through a few parts of the router.
Here is one lemma for each: `hover_alike`, `track_alike`, `advance_alike`, `cancelContest_alike`, `notify_alike`,
`endPinch_alike`, `finish_alike`, and `dispatch_alike` for any list of deliveries, given a lemma for one delivery.

**`Config.Unread`** says that the settings look at no private text when they decide about the pointer: which view takes it,
which gestures a view knows and what they tell, what a view answers, and whether a protected view was seen long enough. It
also holds while one event is handled (`Config.Unread.during`).

No running code uses this module.
-/

namespace LeanGtk

variable {μ α : Type} {lim : Limits}

/-! ## Views under the pointer -/

namespace Grab

/-- The same for one delivery. -/
def Delivery.veil (d : Delivery μ lim) : Delivery μ lim := {d with recipient := d.recipient.veil}

@[simp] theorem Recipient.veil_owner (r : Recipient μ lim) : r.veil.owner = r.owner := by
  simp [Recipient.owner,Recipient.veil]

theorem Recipient.owner_alike {r q : Recipient μ lim} (same : r.veil = q.veil) : r.owner = q.owner := by
  rw [← r.veil_owner,same,q.veil_owner]

/-- Two such views show the same texts, since a private text is shown as bullets. -/
theorem words_alike {t u : HitTarget μ lim} (same : t.veil = u.veil) : t.node.words = u.node.words := by
  have := congrArg (fun t => (HitTarget.node t).words) same
  simpa only [HitTarget.veil,LaidOut.veil_cover,LaidOut.words_cover] using this

/-- Two contexts that differ in the private texts alone. -/
structure ContextAlike (accept : Retained μ → Bool) (c d : Context μ lim) : Prop where
  root : c.root.veil = d.root.veil
  session : c.session.Same d.session
  left : c.accept = accept
  right : d.accept = accept
  primary : c.primary = d.primary
  slop : c.slop = d.slop
  tapLimit : c.tapLimit = d.tapLimit

variable {accept : Retained μ → Bool} {c d : Context μ lim}

private theorem covered (blind : ∀ v : Retained μ, accept (v.veil lim) = accept v) (v : Retained μ) :
    accept (v.cover (veiled lim)) = accept v := by rw [← Retained.veil_cover]; exact blind v

theorem pick_alike (blind : ∀ v : Retained μ, accept (v.veil lim) = accept v) (same : ContextAlike accept c d) (p : Point) :
    (pick c p).map Recipient.veil = (pick d p).map Recipient.veil := by
  have one (c : Context μ lim) (left : c.accept = accept) : (pick c p).map Recipient.veil =
      (hitTest c.root.veil p accept).bind fun t =>
        if EventDispatch.soundPath t then (Lifecycle.owner? c.session t.id).map fun o => {target := t,birth := o.birth} else none := by
    rw [LaidOut.veil_cover,hitTest_cover _ _ _ _ (covered blind)]
    unfold pick
    rw [left]
    cases hitTest c.root p accept with
    | none => rfl
    | some t =>
      simp only [Option.bind_eq_bind,Option.bind_some,Option.map_some,← HitTarget.veil_cover,HitTarget.soundPath_veil,
        HitTarget.veil_id]
      cases EventDispatch.soundPath t <;> cases Lifecycle.owner? c.session t.id <;> rfl
  rw [one c same.left,one d same.right]
  simp only [same.root,same.session.owner]

theorem refresh_alike (blind : ∀ v : Retained μ, accept (v.veil lim) = accept v) (same : ContextAlike accept c d)
    {r q : Recipient μ lim} (views : r.veil = q.veil) : (refresh c r).map Recipient.veil = (refresh d q).map Recipient.veil := by
  have root := same.root
  rw [LaidOut.veil_cover,LaidOut.veil_cover] at root
  have target : r.target.veil = q.target.veil := congrArg (·.target) views
  rw [HitTarget.veil_cover,HitTarget.veil_cover] at target
  have := refresh_same root same.session (same.left.trans same.right.symm)
    (fun v => by rw [same.right]; exact covered blind v) target (congrArg (·.birth) views) (congrArg (·.press) views)
    (congrArg (·.spent) views)
  simp only [← HitTarget.veil_cover] at this
  exact this

/-- **The pointer is over the same view in both runs.** -/
theorem hoverAt_alike (blind : ∀ v : Retained μ, accept (v.veil lim) = accept v) (same : ContextAlike accept c d)
    {s t : State μ lim} (held : s.map (fun h => {h with recipient := h.recipient.veil}) =
      t.map fun h => {h with recipient := h.recipient.veil}) (p : Point) :
    (hoverAt c s p).map Recipient.veil = (hoverAt d t p).map Recipient.veil := by
  have found : (match s with | none => pick c p | some h => refresh c h.recipient).map Recipient.veil =
      (match t with | none => pick d p | some h => refresh d h.recipient).map Recipient.veil := by
    cases s <;> cases t <;> simp only [Option.map_none,Option.map_some,Option.some.injEq,reduceCtorEq] at held
    · exact pick_alike blind same p
    · exact refresh_alike blind same (congrArg (·.recipient) held)
  have one (c : Context μ lim) (left : c.accept = accept) (o : Option (Recipient μ lim)) :
      (o.bind fun r => if r.target.accepts c.accept p then some {target := r.target,birth := r.birth} else none).map
          Recipient.veil =
        (o.map Recipient.veil).bind fun r =>
          if r.target.accepts accept p then some {target := r.target,birth := r.birth} else none := by
    cases o with
    | none => rfl
    | some r =>
      have : r.veil.target.accepts accept p = r.target.accepts accept p := by
        change r.target.veil.accepts accept p = _
        rw [HitTarget.veil_cover]
        exact HitTarget.accepts_cover _ _ (covered blind) _ _
      simp only [Option.bind_some,Option.map_some,this,left]
      split <;> rfl
  have plain (c : Context μ lim) (s : State μ lim) : hoverAt c s p =
      (match s with | none => pick c p | some h => refresh c h.recipient).bind fun r =>
        if r.target.accepts c.accept p then some {target := r.target,birth := r.birth} else none := by
    unfold hoverAt
    cases s <;> dsimp only [Option.bind_eq_bind] <;> congr 1 <;> funext r <;> cases r.target.accepts c.accept p <;> rfl
  rw [plain,plain,one c same.left,one d same.right,found]

end Grab

namespace Route

open Gesture

/-- **The settings decide about the pointer without a look at a private text.** -/
structure Config.Unread (cfg : Config μ lim α) : Prop where
  handler : ∀ id sig (v : EventDispatch.Slot μ lim), cfg.handler id sig ⟨v.phase,v.node.veil⟩ = cfg.handler id sig v
  accept : ∀ v : Retained μ, cfg.accept (v.veil lim) = cfg.accept v
  recognizers : ∀ t : HitTarget μ lim, cfg.recognizers t.veil = cfg.recognizers t
  onGesture : ∀ (t : HitTarget μ lim) a, cfg.onGesture t.veil a = cfg.onGesture t a
  observe : ∀ gate {c d : Grab.Context μ lim} now p, Grab.ContextAlike cfg.accept c d →
    cfg.observe gate c now p = cfg.observe gate d now p
  permit : ∀ gate {c d : Grab.Context μ lim} now {u v : HitTarget μ lim} p, Grab.ContextAlike cfg.accept c d →
    u.veil = v.veil → cfg.permit gate c now u p = cfg.permit gate d now v p

/-- It holds while one event is handled, too. -/
theorem Config.Unread.during {cfg : Config μ lim α} (unread : cfg.Unread) (token : Option UserActivation) :
    (cfg.during token).Unread := by
  refine {unread with handler := fun id sig v => ?_}
  cases token with
  | none => exact unread.handler id sig v
  | some token =>
    simp only [Config.during]
    rw [LaidOut.veil_cover,tellRow_cover,← LaidOut.veil_cover]
    exact unread.handler id sig {v with node := tellRow (some token) cfg.commands.activated v.node}

/-- A view gives the same answers. -/
theorem Config.Unread.emissions {cfg : Config μ lim α} (unread : cfg.Unread) (d : Grab.Delivery μ lim) :
    EventDispatch.emissions (d.veil.calls cfg.handler) = EventDispatch.emissions (d.calls cfg.handler) := by
  change EventDispatch.emissions (EventDispatch.run d.recipient.target.veil _ _) = _
  rw [HitTarget.veil_cover]
  exact EventDispatch.emissions_same (fun id sig v => by rw [← LaidOut.veil_cover]; exact unread.handler id sig v) _ _

/-- Also when the release of a protected view finds the message of the press. -/
theorem Config.Unread.told {cfg : Config μ lim α} (unread : cfg.Unread) (command : Option (UserActivation → μ))
    (d : Grab.Delivery μ lim) :
    EventDispatch.emissions (calls cfg command d.veil) = EventDispatch.emissions (calls cfg command d) := by
  obtain ⟨⟨t,birth,press⟩,signal⟩ := d
  cases press with
  | none => cases signal <;> exact unread.emissions _
  | some p =>
    cases signal <;> try exact unread.emissions _
    change EventDispatch.emissions (EventDispatch.run (pinned p command cfg.token t.veil) _ _) = _
    rw [HitTarget.veil_cover,pinned_cover]
    exact EventDispatch.emissions_same (fun id sig v => by rw [← LaidOut.veil_cover]; exact unread.handler id sig v) _ _

/-- What does not look at the private text is equal for two views that differ in it alone. -/
theorem part_alike {β γ : Type} {g : β → β} {x y : Option β} (same : x.map g = y.map g) (f : Option β → γ)
    (public_ : ∀ x, f (x.map g) = f x) : f x = f y := by rw [← public_ x,same,public_]

theorem context_alike (cfg : Config μ lim α) {s t : State μ lim α} (same : s.Alike t) :
    Option.Rel (Grab.ContextAlike cfg.accept) (context cfg s) (context cfg t) := by
  have trees := same.root
  unfold context
  cases x : s.root <;> cases y : t.root <;> rw [x,y] at trees <;>
    simp only [Option.map_none,Option.map_some,Option.some.injEq,reduceCtorEq] at trees
  · exact .none
  · exact .some ⟨trees,same.session,rfl,rfl,rfl,rfl,rfl⟩

/-! ## Joining outputs -/

/-- The same messages. -/
theorem Output.Alike.told {r : μ → μ → Prop} (refl : ∀ m, r m m) {s t : State μ lim α} (same : s.Alike t)
    {xs ys : List (μ × Option Animation)} (messages : xs = ys) :
    ({state := s,emissions := xs} : Output μ lim α).Alike r {state := t,emissions := ys} :=
  messages ▸ ⟨same,.refl (fun x => ⟨refl x.1,rfl⟩) _,rfl,rfl⟩

theorem merge_alike {r : μ → μ → Prop} {a b c d : Output μ lim α} (first : a.Alike r c) (then_ : b.Alike r d) :
    (merge a b).Alike r (merge c d) :=
  ⟨then_.state,first.emissions.append then_.emissions,by simp only [merge,first.errors,then_.errors],rfl⟩

/-! ## The view under the pointer -/

/-- What `hover` does to the recognizer, and what it says. -/
private def hovered (cfg : Config μ lim α) (old next : Option (Grab.Recipient μ lim)) (arena : Option Arena.State)
    (time : Instant) (point : Point) (move synthetic : Bool) : Option Arena.State × List (μ × Option Animation) :=
  let changes := Grab.hoverChange old next
  if changes.isEmpty then
    match next,arena with
    | some r,some a =>
      if move then
        let (arena,ms) := hoverStep cfg r a time point .move synthetic
        (some arena,plain ms)
      else (some a,[])
    | _,_ => (arena,[])
  else
    let leave := match old,arena with
      | some r,some a => (hoverStep cfg r a time point .leave synthetic).2
      | _,_ => []
    let (arena,enter) := match next with
      | none => (none,[])
      | some r =>
        let specs := cfg.recognizers r.target
        if specs.contains .hover then
          let (a,ms) := hoverStep cfg r (Arena.start specs) time point .enter false
          (some a,ms)
        else (none,[])
    (arena,(changes.flatMap fun d => EventDispatch.emissions (d.calls cfg.handler)) ++ plain (leave ++ enter))

private theorem hover_eq (cfg : Config μ lim α) (s : State μ lim α) (next : Option (Grab.Recipient μ lim))
    (move synthetic : Bool) (sample : Option Point) : hover cfg s next move synthetic sample =
      let h := hovered cfg s.hover next s.hoverArena s.activation.now ((sample <|> s.pointer).getD s.stream.last) move synthetic
      {state := {s with hover := next,hoverArena := h.1},emissions := h.2} := by
  unfold hover hovered
  dsimp only
  cases a : s.hoverArena <;> cases next <;> cases move <;> split <;>
    first | rfl | (simp only [a]; done) | (simp only [a]; rfl)

private theorem hovered_veil {cfg : Config μ lim α} (unread : cfg.Unread) (old next : Option (Grab.Recipient μ lim))
    (arena : Option Arena.State) (time : Instant) (point : Point) (move synthetic : Bool) :
    hovered cfg (old.map Grab.Recipient.veil) (next.map Grab.Recipient.veil) arena time point move synthetic =
      hovered cfg old next arena time point move synthetic := by
  have changes : Grab.hoverChange (old.map Grab.Recipient.veil) (next.map Grab.Recipient.veil) =
      (Grab.hoverChange old next).map Grab.Delivery.veil := by
    unfold Grab.hoverChange
    simp only [Option.map_map,Function.comp_def,Grab.Recipient.veil_owner]
    split
    · rfl
    · cases old <;> cases next <;> rfl
  have step (r : Grab.Recipient μ lim) a action s : hoverStep cfg r.veil a time point action s =
      hoverStep cfg r a time point action s := by
    simp only [hoverStep,show r.veil.target = r.target.veil from rfl,
      show cfg.onGesture r.target.veil = cfg.onGesture r.target from funext (unread.onGesture _)]
  have known (r : Grab.Recipient μ lim) : cfg.recognizers r.veil.target = cfg.recognizers r.target := unread.recognizers _
  unfold hovered
  simp only [changes,List.isEmpty_map,List.flatMap_map,unread.emissions]
  cases old <;> cases next <;> cases arena <;> simp only [Option.map_none,Option.map_some,step,known]

/-- **`Route.hover`.** The pointer goes to a view, in both runs to the same one. -/
theorem hover_alike {r : μ → μ → Prop} (refl : ∀ m, r m m) {cfg : Config μ lim α} (unread : cfg.Unread)
    {s t : State μ lim α} (same : s.Alike t) {x y : Option (Grab.Recipient μ lim)}
    (views : x.map Grab.Recipient.veil = y.map Grab.Recipient.veil) (move synthetic : Bool) (sample : Option Point) :
    (hover cfg s x move synthetic sample).Alike r (hover cfg t y move synthetic sample) := by
  have arena : s.hoverArena = t.hoverArena := same.part (·.hoverArena)
  have clock : s.activation = t.activation := same.part (·.activation)
  have pointer : s.pointer = t.pointer := same.part (·.pointer)
  have stream : s.stream = t.stream := same.part (·.stream)
  have eq : hovered cfg s.hover x s.hoverArena s.activation.now ((sample <|> s.pointer).getD s.stream.last) move synthetic =
      hovered cfg t.hover y t.hoverArena t.activation.now ((sample <|> t.pointer).getD t.stream.last) move synthetic := by
    rw [arena,clock,pointer,stream,← hovered_veil unread,same.hover,views,hovered_veil unread]
  rw [hover_eq,hover_eq,eq]
  generalize hovered cfg t.hover y t.hoverArena t.activation.now ((sample <|> t.pointer).getD t.stream.last) move synthetic = h
  have next : ({s with hover := x,hoverArena := h.1} : State μ lim α).Alike {t with hover := y,hoverArena := h.1} :=
    {same with hover := views,rest := congrArg (fun u : State μ lim α => {u with hoverArena := h.1}) same.rest}
  exact .told refl next rfl

/-- Another place of the pointer, with what the monitor of protected actions makes of it. -/
theorem State.Alike.aimed {s t : State μ lim α} (same : s.Alike t) (p : Option Point) (g : α) :
    ({s with pointer := p,gate := g} : State μ lim α).Alike {t with pointer := p,gate := g} :=
  {same with rest := congrArg (fun u : State μ lim α => {u with pointer := p,gate := g}) same.rest}

/-- **`Route.track`.** The pointer is at a place, or gone. -/
theorem track_alike {r : μ → μ → Prop} (refl : ∀ m, r m m) {cfg : Config μ lim α} (unread : cfg.Unread)
    {s t : State μ lim α} (same : s.Alike t) (point : Option Point) (move synthetic : Bool) (sample : Option Point) :
    (track cfg s point move synthetic sample).Alike r (track cfg t point move synthetic sample) := by
  have clock : s.activation = t.activation := same.part (·.activation)
  have gate : s.gate = t.gate := same.part (·.gate)
  have contexts := context_alike cfg same
  unfold track
  cases x : context cfg s <;> cases y : context cfg t <;> rw [x,y] at contexts <;> cases contexts
  · have next : ({s with pointer := point} : State μ lim α).Alike {t with pointer := point} :=
      {same with rest := congrArg (fun u : State μ lim α => {u with pointer := point}) same.rest}
    exact hover_alike refl unread next rfl _ _ _
  rename_i c d contexts
  dsimp only
  have seen : cfg.observe s.gate c s.activation.now point = cfg.observe t.gate d t.activation.now point := by
    rw [clock,gate,unread.observe t.gate t.activation.now point contexts]
  rw [seen]
  refine hover_alike refl unread (same.aimed _ _) ?_ _ _ _
  cases point with
  | none => rfl
  | some p => exact Grab.hoverAt_alike unread.accept contexts same.grab p

/-! ## Gestures -/

private def bare (c : Contest μ lim) : Contest μ lim := {c with recipient := c.recipient.veil}

/-- The same view gets the drag that a view declares. -/
theorem declared_alike {cfg : Config μ lim α} (unread : cfg.Unread) {s t : State μ lim α}
    (session : s.session.Same t.session) {u v : HitTarget μ lim} (views : u.veil = v.veil) :
    declared cfg s u = declared cfg t v := by
  have moved : declared cfg s u = declared cfg t u := by unfold declared; simp only [session.owner]
  rw [moved]
  refine HitTarget.veil_part views (declared cfg t) fun u => ?_
  unfold declared
  have path : u.veil.node :: u.veil.ancestors = (u.node :: u.ancestors).map LaidOut.veil := rfl
  rw [path,List.find?_map]
  have asked : ((fun n : LaidOut μ lim => n.source.handlers.drag.isSome && cfg.accept n.source) ∘ LaidOut.veil) =
      fun n : LaidOut μ lim => n.source.handlers.drag.isSome && cfg.accept n.source := by
    funext n
    simp only [Function.comp_apply,LaidOut.veil_source,Retained.veil_handlers,unread.accept,Handlers.veil]
  rw [asked]
  cases (u.node :: u.ancestors).find? _ with
  | none => rfl
  | some n => simp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,LaidOut.veil_id,LaidOut.veil_source,
      Retained.veil_handlers,Handlers.veil]

/-- A view may get a gesture in both runs or in neither. -/
theorem authorized_alike (cfg : Config μ lim α) {s t : State μ lim α} (approved : s.approved = t.approved)
    {u v : Grab.Recipient μ lim} (views : u.veil = v.veil) : authorized cfg s u = authorized cfg t v := by
  have one (s : State μ lim α) (u : Grab.Recipient μ lim) : authorized cfg s u.veil = authorized cfg s u := by
    unfold authorized
    simp only [Grab.Recipient.veil_owner]
    simp only [Grab.Recipient.veil,HitTarget.veil,HitTarget.id,List.any_map,Function.comp_def,LaidOut.veil_id]
  rw [← one s,views,one]
  unfold authorized
  rw [approved]

private theorem dragMessage_alike {cfg : Config μ lim α} (unread : cfg.Unread) {s t : State μ lim α} (same : s.Alike t)
    {c d : Contest μ lim} (contests : bare c = bare d) (i : Arena.Input) (a : Arena.Delivery) :
    dragMessage cfg s c i a = dragMessage cfg t d i a := by
  have drag : c.drag = d.drag := congrArg (·.drag) contests
  have views : c.recipient.veil = d.recipient.veil := congrArg (·.recipient) contests
  have target : c.recipient.target.veil = d.recipient.target.veil := congrArg (·.target) views
  have gesture : cfg.onGesture c.recipient.target = cfg.onGesture d.recipient.target :=
    funext fun a => by rw [← unread.onGesture,target,unread.onGesture]
  unfold dragMessage
  rw [drag,gesture,authorized_alike cfg (same.part (·.approved)) views,declared_alike unread same.session target]

/-- **`Route.advance`.** One input for the recognizers. -/
theorem advance_alike {r : μ → μ → Prop} (refl : ∀ m, r m m) {cfg : Config μ lim α} (unread : cfg.Unread)
    {s t : State μ lim α} (same : s.Alike t) (i : Arena.Input) : (advance cfg s i).Alike r (advance cfg t i) := by
  have contests := same.contest
  unfold advance
  cases x : s.contest <;> cases y : t.contest <;> rw [x,y] at contests <;>
    simp only [Option.map_none,Option.map_some,Option.some.injEq,reduceCtorEq] at contests
  · exact .told refl same rfl
  rename_i c d
  have arena : c.arena = d.arena := congrArg (·.arena) contests
  have says : dragMessage cfg s c i = dragMessage cfg t d i := funext fun a => dragMessage_alike unread same contests i a
  dsimp only
  rw [arena,says]
  have next : ({s with contest := some {c with arena := (Arena.step d.arena i).1}} : State μ lim α).Alike
      {t with contest := some {d with arena := (Arena.step d.arena i).1}} :=
    {same with
      contest := congrArg some (congrArg (fun c : Contest μ lim => {c with arena := (Arena.step d.arena i).1}) contests)
      rest := same.rest}
  exact .told refl next rfl

/-- **`Route.cancelContest`.** The recognizers end. -/
theorem cancelContest_alike {r : μ → μ → Prop} (refl : ∀ m, r m m) {cfg : Config μ lim α} (unread : cfg.Unread)
    {s t : State μ lim α} (same : s.Alike t) : (cancelContest cfg s).Alike r (cancelContest cfg t) :=
  have out := advance_alike refl unread same .cancel
  {out with state := {out.state with contest := rfl,rest := out.state.rest}}

/-- **`Route.endPinch`.** The view that follows a pinch hears that it is over. -/
theorem endPinch_alike {r : μ → μ → Prop} (refl : ∀ m, r m m) {s t : State μ lim α} (same : s.Alike t) :
    (endPinch s).Alike r (endPinch t) := by
  have next : ({s with pinch := none} : State μ lim α).Alike {t with pinch := none} :=
    {same with pinch := rfl,rest := same.rest}
  refine .told refl next (congrArg plain ?_)
  refine part_alike same.pinch (fun s => Magnify.messages (Magnify.finish s)) fun s => ?_
  cases s with
  | none => rfl
  | some h =>
    simp only [Magnify.finish,Magnify.messages,Magnify.Delivery.message,Option.map_some,Option.toList_some,List.map_cons,
      List.map_nil,List.filterMap_cons,List.filterMap_nil,Grab.Recipient.veil,HitTarget.veil_handlers,Handlers.veil,
      show h.recipient.target.veil.node = h.recipient.target.node.veil from rfl,LaidOut.veil_cover,LaidOut.cover_origin]

/-! ## Deliveries -/

/-- **`Route.notify`.** A view hears what happened to it. -/
theorem notify_alike {r : μ → μ → Prop} (refl : ∀ m, r m m) {cfg : Config μ lim α} (unread : cfg.Unread) (tells : cfg.Tells)
    {s t : State μ lim α} (same : s.Alike t) {x y : Grab.Delivery μ lim} (deliveries : x.veil = y.veil)
    (command : Option (UserActivation → μ) := none) : (notify cfg s x command).Alike r (notify cfg t y command) := by
  have signal : x.signal = y.signal := congrArg (·.signal) deliveries
  have views : x.recipient.veil = y.recipient.veil := congrArg (·.recipient) deliveries
  have owner := Grab.Recipient.owner_alike views
  have props : x.recipient.target.node.source.props = y.recipient.target.node.source.props := by
    have := congrArg (fun r : Grab.Recipient μ lim => r.target.node.source.props) views
    simpa only [Grab.Recipient.veil,HitTarget.veil,LaidOut.veil_source,Retained.veil_props] using this
  have many : s.multiline = t.multiline := same.part (·.multiline)
  have claim : s.dragClaim = t.dragClaim := same.part (·.dragClaim)
  have button : s.grab.any (·.button == 1) = t.grab.any (·.button == 1) :=
    part_alike same.grab (·.any (·.button == 1)) fun o => by cases o <;> rfl
  have first : ({state := s,emissions := EventDispatch.emissions (calls cfg command x)} : Output μ lim α).Alike r
      {state := t,emissions := EventDispatch.emissions (calls cfg command y)} :=
    .told refl same (by rw [← unread.told,deliveries,unread.told])
  have area (e : Event) := merge_alike first (multiline_alike refl tells same e (some y.recipient.owner)).2
  unfold notify
  dsimp only
  rw [props,signal,owner,button]
  split
  · exact first
  split
  · have gone : ∀ e e' : Editors lim, e = e' →
        ({s with multiline := e} : State μ lim α).Alike {t with multiline := e'} := fun e _ eq => eq ▸ same.many e
    exact {first with state := gone _ _ (by rw [many])}
  · exact area _
  · exact area _
  · rw [claim]
    split
    · exact area _
    · exact first
  · exact first

/-- **A break-off is delivered.** This is all that the end of a grab delivers. -/
theorem delivery_cancel {r : μ → μ → Prop} (refl : ∀ m, r m m) {cfg : Config μ lim α} (unread : cfg.Unread)
    (tells : cfg.Tells) (c d : Grab.Context μ lim) {s t : State μ lim α} (same : s.Alike t) {x y : Grab.Delivery μ lim}
    (deliveries : x.veil = y.veil) {b : UInt8} (cancel : x.signal = .cancel b)
    (command : Option (UserActivation → μ) := none) : (delivery cfg c s x command).Alike r (delivery cfg d t y command) := by
  have cancel' : y.signal = .cancel b := (congrArg (·.signal) deliveries).symm.trans cancel
  unfold delivery
  rw [cancel,cancel']
  have free : ({s with approved := none,approvedCommand := none,barDrag := none,transfer := none,dragClaim := none} : State μ lim α).Alike
      {t with approved := none,approvedCommand := none,barDrag := none,transfer := none,dragClaim := none} :=
    {same with rest := congrArg (fun u : State μ lim α =>
      {u with approved := none,approvedCommand := none,barDrag := none,transfer := none,dragClaim := none}) same.rest}
  have first := cancelContest_alike refl unread free
  exact merge_alike first (notify_alike refl unread tells first.state deliveries)

/-- **`Route.dispatch`**, given a lemma for one delivery. `I` is what the states keep from one delivery to the next. -/
theorem dispatch_alike {r : μ → μ → Prop} (cfg : Config μ lim α) (c d : Grab.Context μ lim)
    (I : State μ lim α → State μ lim α → Prop) {s t : State μ lim α} (same : s.Alike t) {p q : Option Grab.Token}
    {a : Grab.Batch μ lim p} {b : Grab.Batch μ lim q}
    (grab : a.state.map (fun h => {h with recipient := h.recipient.veil}) =
      b.state.map fun h => {h with recipient := h.recipient.veil})
    (deliveries : a.deliveries.map Grab.Delivery.veil = b.deliveries.map Grab.Delivery.veil)
    (start : I {s with grab := a.state} {t with grab := b.state})
    (one : ∀ s t x y command, s.Alike t → I s t → x ∈ a.deliveries → y ∈ b.deliveries → x.veil = y.veil →
      (delivery cfg c s x command).Alike r (delivery cfg d t y command) ∧
        I (delivery cfg c s x command).state (delivery cfg d t y command).state) :
    (dispatch cfg c s a).Alike r (dispatch cfg d t b) ∧ I (dispatch cfg c s a).state (dispatch cfg d t b).state := by
  unfold dispatch
  have held : ({s with grab := a.state} : State μ lim α).Alike {t with grab := b.state} :=
    {same with grab := grab,rest := same.rest}
  have begun : ({state := {s with grab := a.state}} : Output μ lim α).Alike r {state := {t with grab := b.state}} :=
    .quiet held
  have start : I ({state := {s with grab := a.state}} : Output μ lim α).state
    ({state := {t with grab := b.state}} : Output μ lim α).state := start
  generalize ({state := {s with grab := a.state}} : Output μ lim α) = o at begun start
  generalize ({state := {t with grab := b.state}} : Output μ lim α) = o' at begun start
  rw [show s.approvedCommand = t.approvedCommand from same.part (·.approvedCommand)]
  revert one deliveries
  generalize a.deliveries = xs
  generalize b.deliveries = ys
  intro deliveries one
  induction xs generalizing ys o o' with
  | nil =>
    cases ys with
    | nil => exact ⟨begun,start⟩
    | cons => cases deliveries
  | cons x xs ih =>
    cases ys with
    | nil => cases deliveries
    | cons y ys =>
      obtain ⟨head,tail⟩ := List.cons.inj deliveries
      have step := one o.state o'.state x y t.approvedCommand begun.state start (.head _) (.head _) head
      exact ih _ _ (merge_alike begun step.1) step.2 _ tail
        fun s t x y command same inv left right => one s t x y command same inv (.tail _ left) (.tail _ right)

/-- **The end of a grab.** The view that has the pointer hears of it. -/
theorem finish_alike {r : μ → μ → Prop} (refl : ∀ m, r m m) {cfg : Config μ lim α} (unread : cfg.Unread) (tells : cfg.Tells)
    (c d : Grab.Context μ lim) {s t : State μ lim α} (same : s.Alike t) :
    (dispatch cfg c s (Grab.finish s.grab)).Alike r (dispatch cfg d t (Grab.finish t.grab)) := by
  have grabs := same.grab
  refine (dispatch_alike cfg c d (fun _ _ => True) same ?_ ?_ trivial fun _ _ x y _ same' _ left _ views => ⟨?_,trivial⟩).1
  · cases s.grab <;> cases t.grab <;> rfl
  · cases a : s.grab <;> cases b : t.grab <;> rw [a,b] at grabs <;>
      simp only [Option.map_none,Option.map_some,Option.some.injEq,reduceCtorEq] at grabs
    · have views := congrArg (·.recipient) grabs
      have button := congrArg (·.button) grabs
      dsimp only at views button
      simp only [Grab.finish,List.map_cons,List.map_nil,Grab.Delivery.veil,views,button]
  · cases a : s.grab <;> rw [a] at left
    · cases left
    · cases List.mem_singleton.mp left
      exact delivery_cancel refl unread tells c d same' views rfl _

end Route
end LeanGtk
