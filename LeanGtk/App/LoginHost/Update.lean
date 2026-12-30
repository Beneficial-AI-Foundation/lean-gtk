import LeanGtk.App.LoginHost.Input

/-! # One portion of messages in two runs (Plan.md §4.9 X-6, §4.11 C-5, review/PLAN.md §4b.host)

`Runtime.receiveInput` gives an input to the host of a window, and `Runtime.update` gives a portion of the waiting messages
to the program. Then it moves the scroll positions, reads the clock of the animations and says whether a new picture is
necessary. Here all of this makes alike windows from alike windows (`Runtime.State.Alike`).

`Windows` gives `Runtime.update` a program that keeps its commands for later (`Windows.capture`), so no command is carried
out here. That is the hypothesis `calm`. What the program makes of its messages is in `App/LoginHost.lean`.

No running code uses this module. -/

namespace LeanGtk

variable {σ μ ε ρ : Type} {lim : Limits}

/-- What the picture of a control depends on besides the view: the pointer, the focus and the caret, but no text of a
secret. -/
theorem ControlInput.ofRoute_alike {α : Type} {s t : Route.State μ lim α} (same : s.Alike t) :
    ControlInput.ofRoute s = ControlInput.ofRoute t := by
  have rest {β : Type} (f : Route.State μ lim α → β) : f s.bare = f t.bare := congrArg f same.rest
  have hover : s.hover.map (·.target.id) = t.hover.map (·.target.id) :=
    Route.part_alike same.hover (·.map (·.target.id)) fun x => by
      cases x <;> simp [Grab.Recipient.veil]
  have grab : s.grab.map (·.recipient.target.id) = t.grab.map (·.recipient.target.id) :=
    Route.part_alike same.grab (·.map (·.recipient.target.id)) fun x => by
      cases x <;> simp [Grab.Recipient.veil]
  have caret : s.editor.map (fun ed => (ed.input.buffer.anchor,ed.input.buffer.caret)) =
      t.editor.map fun ed => (ed.input.buffer.anchor,ed.input.buffer.caret) := by
    have h := same.editor
    revert h
    generalize s.editor = a,t.editor = b
    intro h
    cases h with
    | none => rfl
    | some h =>
      rename_i a b
      cases hidden : a.input.secret with
      | false => rw [h.plain hidden]
      | true =>
        have now := congrArg (fun o => o.current) (h.secret hidden).1.outline
        exact congrArg some (Prod.ext (congrArg (·.anchor) now) (congrArg (·.caret) now))
  unfold ControlInput.ofRoute
  dsimp only
  rw [hover,grab,caret,show s.focus = t.focus from rest (·.focus),show s.keyboard = t.keyboard from rest (·.keyboard),
    show s.multiline = t.multiline from rest (·.multiline)]

/-- The scroll motion reads the same of both. -/
theorem Route.State.Alike.scrolls {α : Type} {s t : Route.State μ lim α} (same : s.Alike t) :
    ScrollMotion.Agree (veiled lim) s t where
  session := same.session
  root := by
    have h := same.root
    rwa [show (LaidOut.veil : LaidOut μ lim → LaidOut μ lim) = LaidOut.cover (veiled lim) from funext LaidOut.veil_cover] at h
  scrollTo := congrArg (·.scrollTo) same.rest
  barDrag := congrArg (·.barDrag) same.rest

namespace Runtime

/-- **Two windows that nobody can tell apart**, up to the relation `r` of messages. The models may be any two: what they
have in common is a matter of the program. -/
structure State.Alike (r : μ → μ → Prop) (s t : State σ μ lim) : Prop where
  host : s.host.Alike r t.host
  tree : s.tree.map (Retained.veil lim) = t.tree.map (Retained.veil lim)
  rest : s = {t with host := s.host,tree := s.tree,model := s.model}

variable {r : μ → μ → Prop} {s t : State σ μ lim}

theorem State.Alike.refl (refl : ∀ m, r m m) (s : State σ μ lim) : s.Alike r s := ⟨.refl refl _,rfl,rfl⟩

theorem State.Alike.part {β : Type} (same : s.Alike r t) (f : State σ μ lim → β)
    (public_ : ∀ (u : State σ μ lim) host tree model, f {u with host,tree,model} = f u := by intros; rfl) : f s = f t := by
  rw [same.rest,public_]

/-- Another model in each. -/
theorem State.Alike.remodel {τ : Type} (same : s.Alike r t) (a b : τ) :
    ({s with model := a} : State τ μ lim).Alike r {t with model := b} :=
  ⟨same.host,same.tree,congrArg (fun u : State σ μ lim => ({u with model := a} : State τ μ lim)) same.rest⟩

/-- **`Machine.single`**: the window takes the next serial number for an action of the user. -/
theorem State.Alike.reserve (same : s.Alike r t) (n : Nat) :
    ({s with host.route.activation := s.host.route.activation.reserve n} : State σ μ lim).Alike r
      {t with host.route.activation := t.host.route.activation.reserve n} where
  host := same.host.reroute {same.host.route with
    rest := congrArg (fun u : Route.State μ lim SecureAction.State => {u with activation := u.activation.reserve n})
      same.host.route.rest}
  tree := same.tree
  rest := by conv => lhs; rw [same.rest]

/-- **`State.dispatchHost`**: a drag that waits goes to the router. -/
theorem dispatchHost_alike (same : s.Alike r t) : s.dispatchHost.Alike r t.dispatchHost := by
  unfold State.dispatchHost
  rw [show s.stagedDrag = t.stagedDrag from same.part (·.stagedDrag)]
  exact same.host.reroute (same.host.route.arm _)

/-- **`State.heed`**: a new scale becomes the same messages. Other inputs stay as they are. -/
theorem heed_alike (refl : ∀ m, r m m) (same : s.Alike r t) {i j : HostInput μ ρ}
    (inputs : Host.InputAlike r s.host.route t.host.route i j) :
    Host.InputAlike r s.dispatchHost.route t.dispatchHost.route (s.heed i) (t.heed j) := by
  cases inputs with
  | native event => exact .native (event.armed _ _)
  | pasted ticket paste => exact .pasted ticket (paste.armed _ _)
  | retry messages => exact .retry messages
  | same i event paste =>
    have one : s.heed i = t.heed i := same.part (·.heed i)
    rw [one]
    cases i with
    | native e => exact absurd rfl (event e)
    | pasted n x => exact absurd rfl (paste n x)
    | scale value =>
      unfold State.heed
      dsimp only
      split
      · exact .same _ (by simp) (by simp)
      · split
        · exact .same _ (by simp) (by simp)
        · exact .retry (.refl (Host.Pending.Alike.refl refl) _)
    | retry xs => exact .retry (.refl (Host.Pending.Alike.refl refl) _)
    | _ => exact .same _ (by simp [State.heed]) (by simp [State.heed])

/-- **`Runtime.receiveInput`** -/
theorem receiveInput_alike [Unicode.LineEndsAlone] (refl : ∀ m, r m m) {p q : Program σ μ ε ρ}
    (effects : ∀ id x, p.onEffect id x = q.onEffect id x) (same : s.Alike r t)
    (quiet : s.cfg.host.Discreet s.subscriptions) (ready : s.host.route.Ready (Route.Speaks lim r))
    (every : t.host.route.Every (Route.Speaks lim r)) {i j : HostInput μ ρ}
    (inputs : Host.InputAlike r s.host.route t.host.route i j) :
    (receiveInput p s i).Alike r (receiveInput q t j) ∧
      (receiveInput p s i).events.map Event.kind = (receiveInput q t j).events.map Event.kind := by
  have hosts := dispatchHost_alike same
  have heard := heed_alike refl same inputs
  have cfg : s.cfg = t.cfg := same.part (·.cfg)
  have subs : s.subscriptions = t.subscriptions := same.part (·.subscriptions)
  have armed : s.dispatchHost.route.Ready (Route.Speaks lim r) :=
    Route.call_ready ready (.drag s.stagedDrag) trivial (cfg := Host.routing s.cfg.host [])
  unfold receiveInput
  rw [← cfg,← subs]
  exact ⟨Host.input_alike (p := {p with subscriptions := fun _ => s.subscriptions})
      (q := {q with subscriptions := fun _ => s.subscriptions}) (a := s.model) (b := t.model) refl rfl rfl effects quiet
      hosts armed (every.arm _) heard,Host.events_alike _ _ _ _ hosts heard⟩

/-! ## The portion -/

/-- **Two results of a portion** that nobody can tell apart. -/
structure Work.Alike (r : μ → μ → Prop) (x y : Work σ μ ε lim) : Prop where
  state : x.state.Alike r y.state
  processed : Pairs r x.processed y.processed
  records : x.issued.records = y.issued.records
  retry : x.issued.retry = y.issued.retry
  errors : x.errors = y.errors
  refused : x.refused = y.refused
  added : x.added = y.added

/-- A key and a text change nothing of the window. -/
private theorem window_kind (s : State σ μ lim) (e : Event) : window s e.kind = window s e := by
  obtain ⟨raw,_⟩ := e
  cases raw <;> rfl

private theorem window_part (t : State σ μ lim) (host : Host.State μ lim) (tree : Option (Retained μ)) (model : σ)
    (e : Event) : window {t with host,tree,model} e = {window t e with host,tree,model} := by
  obtain ⟨raw,_⟩ := e
  cases raw with
  | window w => cases w <;> rfl
  | _ => rfl

private theorem windows_part (xs : List Event) (t : State σ μ lim) (host : Host.State μ lim) (tree : Option (Retained μ))
    (model : σ) : xs.foldl window {t with host,tree,model} = {xs.foldl window t with host,tree,model} := by
  induction xs generalizing t with
  | nil => rfl
  | cons e xs ih => rw [List.foldl_cons,List.foldl_cons,window_part,ih]

private theorem windows_kind (xs : List Event) (s : State σ μ lim) :
    (xs.map Event.kind).foldl window s = xs.foldl window s := by
  rw [List.foldl_map]
  exact congrArg (fun f => xs.foldl f s) (funext fun s => funext fun e => window_kind s e)

/-- Only the animations of the messages count. -/
private theorem accept_alike (s : WindowAnimation.State) {xs ys : List (μ × Option Animation)}
    (same : Pairs (fun a b => r a.1 b.1 ∧ a.2 = b.2) xs ys) : s.accept xs = s.accept ys := by
  have go (xs : List (μ × Option Animation)) : s.accept xs =
      {s with pending := (xs.map Prod.snd).foldl (fun prev a => a <|> prev) s.pending} := by
    rw [List.foldl_map]; rfl
  have second : xs.map Prod.snd = ys.map Prod.snd := by
    have h := same.map (q := Eq) (f := Prod.snd) (g := Prod.snd) fun _ _ h => h.2
    refine List.ext_getElem? fun i => ?_
    cases a : (xs.map Prod.snd)[i]? with
    | none =>
      rw [List.getElem?_eq_none_iff,h.1] at a
      exact (List.getElem?_eq_none_iff.mpr a).symm
    | some x =>
      cases b : (ys.map Prod.snd)[i]? with
      | none =>
        rw [List.getElem?_eq_none_iff,← h.1] at b
        rw [List.getElem?_eq_none_iff.mpr b] at a
        cases a
      | some y => rw [h.2 i x y a b]
  rw [go,go,second]

-- A copy of the private `scaleContext` of `App/Runtime.lean`, equal to it by definition.
private def scaled (cfg : Config μ lim) (input : HostInput μ ρ) : Option (Snapshot.Context lim) × List Error := Id.run do
  let .scale scale := input | return (none,[])
  if scale == cfg.context.scale then return (none,[])
  let logical := fun n : Nat => Len.ofRat ((n : Rat) / scale.factor)
  let size : Size := ⟨logical cfg.target.w,logical cfg.target.h⟩
  if max size.w.units size.h.units > (lim.side : Int)*64 ||
      scale.edge size.w != cfg.target.w || scale.edge size.h != cfg.target.h then
    return (none,[.invalidArgument "unrepresentable monitor scale for window"])
  return (some {cfg.context with scale, constraints := .tight size},[])

-- The window after a portion without commands: `w` has read the events, and the other arguments are what else counts.
private def moved (w : State Unit μ lim) (animation : WindowAnimation.State × Bool) (scroll : ScrollMotion.Output)
    (stagedDrag : DragDrop.State lim) (current : ControlInput) (quiet : Bool) (scale : Option (Snapshot.Context lim))
    (input : HostInput μ ρ) (host : Host.State μ lim) (tree : Option (Retained μ)) (model : σ) : State σ μ lim :=
  let beforeScale := w.beforeScale <|> scale.map (fun _ => w.cfg.context)
  let controls : ControlInput := if beforeScale.isSome then {current with pressed := none} else current
  let ctx := scale.getD w.cfg.context
  let (env,reflow) := match input with
    | .appearance a => (a.install ctx.env,true)
    | _ => (ctx.env,false)
  {w with
    beforeScale
    cfg.target.force := w.cfg.target.force || scale.isSome
    animation := {animation.1 with scroll := scroll.state}, scrollFix := []
    model := model
    host := host
    tree := tree
    stagedDrag := stagedDrag
    cfg.context := {ctx with controls,env}
    dirty := w.dirty || reflow || scale.isSome || stagedDrag.isSome || animation.2 || scroll.dirty || !quiet ||
      controls != w.cfg.context.controls
    renewal := w.renewal.heard (!quiet)
    focus := w.focus
    closing := w.closing || false || false}

-- The scroll positions after the input.
private def scrolled (s : State σ μ lim) (incoming : Host.Output μ lim) (animation : WindowAnimation.State × Bool) :
    ScrollMotion.Output :=
  s.animation.scroll.update s.host.route incoming.state.route incoming.events [] animation.1.clock.animation
    animation.1.forceReduce

private theorem work_ext {x y : Work σ μ ε lim} (state : x.state = y.state) (processed : x.processed = y.processed)
    (issued : x.issued = y.issued) (errors : x.errors = y.errors) (refused : x.refused = y.refused)
    (added : x.added = y.added) : x = y := by
  cases x; cases y; cases state; cases processed; cases issued; cases errors; cases refused; cases added; rfl

/-- What `Runtime.update` does if nobody gives it a command. -/
private theorem update_calm (p : Program σ μ ε ρ) (calm : ∀ m ms, (Snapshot.fold p m ms).commands = []) (s : State σ μ lim)
    (incoming : Host.Output μ lim) (silent : incoming.clips = []) (input : HostInput μ ρ) (drive : Scheduler.Drive) :
    update .ordinary p s incoming [] input drive =
      let portion := Host.drain incoming.state
      let animation := animate s input portion.transactions drive
      let scroll := scrolled s incoming animation
      let w := incoming.events.foldl window {s with model := ()}
      let current := ControlInput.ofRoute incoming.state.route
      { state := moved w animation scroll
          (if incoming.events.isEmpty && incoming.state.route.transfer.isNone then s.stagedDrag else none)
          {current with focused := (w.focus.bind incoming.state.route.scope.request) <|> current.focused}
          portion.messages.isEmpty (scaled w.cfg input).1 input portion.state
          (s.tree.map ({scroll with writes := scroll.writes ++ s.scrollFix}.applyTo incoming.state.route.session))
          (Snapshot.fold p s.model portion.messages).model
        processed := portion.messages
        issued := ⟨incoming.state.commands,[],[],none⟩
        errors := scroll.errors ++ (scaled w.cfg input).2
        refused := []
        added := {}} := by
  have writes : incoming.writes (ε := ε) = [] := by unfold Host.Output.writes; rw [silent]; rfl
  have fold (m : σ) (ms : List μ) : Snapshot.fold p m ms = ⟨(Snapshot.fold p m ms).model,[]⟩ :=
    congrArg (Snapshot.Batch.mk _) (calm m ms)
  unfold update
  dsimp only
  rw [fold,writes]
  refine work_ext rfl rfl rfl rfl ?_ rfl
  change (if (_ || true) = true then [] else _) = []
  rw [Bool.or_true,ite_eq_left rfl]

private theorem animate_alike (same : s.Alike r t) {u v : Route.State μ lim SecureAction.State} {i j : HostInput μ ρ}
    (inputs : Host.InputAlike r u v i j) {xs ys : List (μ × Option Animation)}
    (accepted : Pairs (fun a b => r a.1 b.1 ∧ a.2 = b.2) xs ys) (drive : Scheduler.Drive) :
    animate s i xs drive = animate t j ys drive := by
  have motion : s.animation = t.animation := same.part (·.animation)
  have cfg : s.cfg = t.cfg := same.part (·.cfg)
  unfold animate
  rw [motion,cfg,accept_alike t.animation accepted]
  cases inputs <;> rfl

private theorem scaled_alike (cfg : Config μ lim) {u v : Route.State μ lim SecureAction.State} {i j : HostInput μ ρ}
    (inputs : Host.InputAlike r u v i j) : scaled cfg i = scaled cfg j := by
  cases inputs <;> rfl

private theorem moved_alike (w : State Unit μ lim) (animation : WindowAnimation.State × Bool) (scroll : ScrollMotion.Output)
    (drag : DragDrop.State lim) (current : ControlInput) (quiet : Bool) (scale : Option (Snapshot.Context lim))
    {u v : Route.State μ lim SecureAction.State} {i j : HostInput μ ρ} (inputs : Host.InputAlike r u v i j)
    {h k : Host.State μ lim} (hosts : h.Alike r k) {x y : Option (Retained μ)}
    (trees : x.map (Retained.veil lim) = y.map (Retained.veil lim)) (a b : σ) :
    (moved w animation scroll drag current quiet scale i h x a).Alike r
      (moved w animation scroll drag current quiet scale j k y b) := by
  cases inputs <;> exact ⟨hosts,trees,rfl⟩

/-- **`Runtime.update` makes alike windows from alike windows**, if the program sends no command. The same number of
messages goes to the program, and errors, refusals and what the window wants next are equal. -/
theorem update_alike {p q : Program σ μ ε ρ} (calm : ∀ m ms, (Snapshot.fold p m ms).commands = [])
    (calm' : ∀ m ms, (Snapshot.fold q m ms).commands = []) (same : s.Alike r t) {x y : Host.Output μ lim}
    (into : x.Alike r y) (events : x.events.map Event.kind = y.events.map Event.kind) (silent : x.clips = [])
    {u v : Route.State μ lim SecureAction.State} {i j : HostInput μ ρ} (inputs : Host.InputAlike r u v i j)
    (drive : Scheduler.Drive) :
    (update .ordinary p s x [] i drive).Alike r (update .ordinary q t y [] j drive) := by
  rw [update_calm p calm s x silent,update_calm q calm' t y (into.clips ▸ silent)]
  have route := into.state.route
  have rest {β : Type} (f : Route.State μ lim SecureAction.State → β) : f x.state.route.bare = f y.state.route.bare :=
    congrArg f route.rest
  obtain ⟨hosts,_⟩ := Host.drain_alike into.state
  have messages := Host.messages_alike into.state
  have animation := animate_alike same inputs (Host.transactions_alike into.state) drive
  have scroll : scrolled s x (animate s i (Host.drain x.state).transactions drive) =
      scrolled t y (animate t j (Host.drain y.state).transactions drive) := by
    unfold scrolled
    rw [animation,show s.animation = t.animation from same.part (·.animation),
      ScrollMotion.State.update_same same.host.route.scrolls route.scrolls,← ScrollMotion.State.update_kind,events,
      ScrollMotion.State.update_kind]
  have window : x.events.foldl window {s with model := ()} =
      {y.events.foldl window {t with model := ()} with host := s.host,tree := s.tree} := by
    rw [← windows_kind,events,windows_kind]
    have := windows_part y.events ({t with model := ()} : State Unit μ lim) s.host s.tree ()
    rw [← this]
    exact congrArg (y.events.foldl window ·) (congrArg (fun u : State σ μ lim => ({u with model := ()} : State Unit μ lim))
      same.rest)
  have none : x.events.isEmpty = y.events.isEmpty := by
    have := congrArg List.isEmpty events
    simpa only [List.isEmpty_map] using this
  have quiet : (Host.drain x.state).messages.isEmpty = (Host.drain y.state).messages.isEmpty := by
    rw [Bool.eq_iff_iff,List.isEmpty_iff_length_eq_zero,List.isEmpty_iff_length_eq_zero,messages.1]
  have trees (out : ScrollMotion.Output) : (s.tree.map (out.applyTo x.state.route.session)).map (Retained.veil lim) =
      (t.tree.map (out.applyTo y.state.route.session)).map (Retained.veil lim) := by
    have one (z : Option (Retained μ)) (a : Lifecycle.Session μ) (alike : a.Same y.state.route.session) :
        (z.map (out.applyTo a)).map (Retained.veil lim) =
          (z.map (Retained.veil lim)).map (out.applyTo y.state.route.session) := by
      cases z with
      | none => rfl
      | some z =>
        refine congrArg some ?_
        rw [Retained.veil_cover,Retained.veil_cover]
        exact (ScrollMotion.Output.applyTo_cover _ out ⟨alike.ids.symm,alike.frame.symm,alike.births.symm⟩ z).symm
    rw [one _ _ route.session,one _ _ ⟨rfl,rfl,rfl⟩,same.tree]
  dsimp only
  rw [animation] at scroll ⊢
  rw [scroll,window,none,quiet,ControlInput.ofRoute_alike route,show s.stagedDrag = t.stagedDrag from same.part (·.stagedDrag),
    show s.scrollFix = t.scrollFix from same.part (·.scrollFix),
    show x.state.route.transfer = y.state.route.transfer from rest (·.transfer),
    show x.state.route.scope = y.state.route.scope from rest (·.scope),scaled_alike _ inputs]
  exact ⟨moved_alike _ _ _ _ _ _ _ inputs hosts (trees _) _ _,messages,rfl,rfl,rfl,rfl,rfl⟩

/-- Another program with another model does the same to the window. Only the model is its own. -/
theorem update_other {τ : Type} {p : Program σ μ ε ρ} {q : Program τ μ ε ρ} (calm : ∀ m ms, (Snapshot.fold p m ms).commands = [])
    (calm' : ∀ m ms, (Snapshot.fold q m ms).commands = []) (s : State σ μ lim) (model : τ) (x : Host.Output μ lim)
    (silent : x.clips = []) (i : HostInput μ ρ) (drive : Scheduler.Drive) :
    let a := update .ordinary p s x [] i drive
    update .ordinary q {s with model} x [] i drive =
      ⟨{a.state with model := (Snapshot.fold q model (Host.drain x.state).messages).model},a.processed,a.issued,a.errors,
        a.refused,a.added⟩ := by
  intro a
  rw [show a = _ from update_calm p calm s x silent i drive,update_calm q calm' _ x silent i drive]
  rfl

end Runtime
end LeanGtk
