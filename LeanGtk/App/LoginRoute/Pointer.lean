import LeanGtk.App.LoginRoute.Present
import LeanGtk.App.LoginRoute.Keys

/-! # The pointer in two runs (Plan.md §4.6 H-4, §4.9 X-6, review/PLAN.md §4b.route)

An event of the pointer, of the wheel, of a pinch or of the window itself, and the loss of the pointing device. They are the
same in both runs. The question is whether a secret decides about anything that follows.

* **Who gets the event** is read from the frames, the clips and the handlers (`Grab.step_same`, `Magnify.pick_alike`).
* **A press in the password field** sets the caret, and a drag moves it. Both places are read from the picture of the field,
  which has one bullet for each character, and from the old caret and its anchor (`cursor_alike`). A second or third press
  does nothing more than the first one: a field of one line selects no word, where the length of a word could be seen.
* **Unfinished text of an input method** is never in a password field, so a press can break nothing off there that the
  other run does not have.
* **A press on a protected view** is permitted by the monitor, which knows places and times alone (`Config.Unread.permit`).

**A held button whose message changes.** A protected view sends the message that it had at the press (`Grab.Press`), and every
other view the one that it has when the button is let go. Both runs keep the same at the press, since the two views differ in
the private text alone, and it shows as bullets (`grasp_alike`). So they send the same (`up_alike`).

No running code uses this module. -/

namespace LeanGtk

variable {μ α : Type} {lim : Limits}

/-! ## Who gets the event -/

namespace Grab

variable {accept : Retained μ → Bool} {c d : Context μ lim}

theorem ContextAlike.covered (blind : ∀ v : Retained μ, accept (v.veil lim) = accept v) (same : ContextAlike accept c d) :
    Context.Same (veiled lim) c d where
  root := by have := same.root; rwa [LaidOut.veil_cover,LaidOut.veil_cover] at this
  session := same.session
  accept := same.left.trans same.right.symm
  blind v := by rw [same.right,← Retained.veil_cover]; exact blind v
  primary := same.primary
  slop := same.slop
  tapLimit := same.tapLimit

private theorem held_cover (s : State μ lim) :
    s.map (Held.cover (veiled lim)) = s.map fun h => {h with recipient := h.recipient.veil} := by
  congr 1; funext h; simp only [Held.cover,Recipient.cover,Recipient.veil,HitTarget.veil_cover]

private theorem deliveries_cover (xs : List (Delivery μ lim)) :
    xs.map (Delivery.cover (veiled lim)) = xs.map Delivery.veil := by
  congr 1; funext h; simp only [Delivery.cover,Delivery.veil,Recipient.cover,Recipient.veil,HitTarget.veil_cover]

/-- **One event goes to the same views in both runs.** -/
theorem step_alike (blind : ∀ v : Retained μ, accept (v.veil lim) = accept v) (same : ContextAlike accept c d)
    {s t : State μ lim} (held : s.map (fun h => {h with recipient := h.recipient.veil}) =
      t.map fun h => {h with recipient := h.recipient.veil}) (now : Nat) (e : Event) :
    (step c s now e).state.map (fun h => {h with recipient := h.recipient.veil}) =
        (step d t now e).state.map (fun h => {h with recipient := h.recipient.veil}) ∧
      (step c s now e).deliveries.map Delivery.veil = (step d t now e).deliveries.map Delivery.veil := by
  have out := step_same (same.covered blind) (s := s) (t := t) (by rw [held_cover,held_cover,held]) now e
  have state := out.state
  have deliveries := out.deliveries
  rw [held_cover,held_cover] at state
  rw [deliveries_cover,deliveries_cover] at deliveries
  exact ⟨state,deliveries⟩

end Grab

namespace Magnify

private theorem climb_cover (g : String → String) (p : Point) (t : LaidOut μ lim) (as : List (LaidOut μ lim)) :
    climb p (t.cover g) (as.map (LaidOut.cover g)) = (climb p t as).map (HitTarget.cover g) := by
  have one (t : LaidOut μ lim) : (names (t.cover g).source ∧ (t.cover g).frame.contains p) =
      (names t.source ∧ t.frame.contains p) := by
    simp only [names,LaidOut.cover_source,Retained.cover_handlers,Handlers.cover,LaidOut.cover_frame]
  induction as generalizing t with
  | nil => simp only [List.map_nil,climb,one]; split <;> rfl
  | cons a as ih => simp only [List.map_cons,climb,one,ih]; split <;> rfl

/-- The same view gets a pinch that begins here. -/
theorem pick_alike {accept : Retained μ → Bool} {c d : Grab.Context μ lim}
    (blind : ∀ v : Retained μ, accept (v.veil lim) = accept v) (same : Grab.ContextAlike accept c d) (p : Point) :
    (pick c p).map Grab.Recipient.veil = (pick d p).map Grab.Recipient.veil := by
  have one (c : Grab.Context μ lim) (left : c.accept = accept) : (pick c p).map Grab.Recipient.veil =
      (hitTest c.root.veil p fun r => accept r || names r).bind fun f => (climb p f.node f.ancestors).bind fun t =>
        if EventDispatch.soundPath t then (Lifecycle.owner? c.session t.id).map fun o => {target := t,birth := o.birth} else none := by
    rw [LaidOut.veil_cover,hitTest_cover _ _ _ _ fun r => by
      rw [← Retained.veil_cover,blind]; simp only [names,Retained.veil_handlers,Handlers.veil]]
    unfold pick
    rw [left]
    cases hitTest c.root p fun r => accept r || names r with
    | none => rfl
    | some f =>
      simp only [Option.bind_eq_bind,Option.bind_some,Option.map_some,HitTarget.cover,climb_cover]
      cases climb p f.node f.ancestors with
      | none => rfl
      | some t =>
        simp only [Option.bind_some,Option.map_some]
        change _ = if EventDispatch.soundPath (t.cover (veiled lim)) = true then
          (Lifecycle.owner? c.session (t.cover (veiled lim)).id).map fun o =>
            ({target := t.cover (veiled lim),birth := o.birth} : Grab.Recipient μ lim) else none
        rw [← HitTarget.veil_cover]
        simp only [HitTarget.soundPath_veil,HitTarget.veil_id]
        cases EventDispatch.soundPath t <;> cases Lifecycle.owner? c.session t.id <;> rfl
  rw [one c same.left,one d same.right]
  simp only [same.root,same.session.owner]

end Magnify

namespace Route

variable {r : μ → μ → Prop} {cfg : Config μ lim α} {s t : State μ lim α}

/-- **`Route.magnify`.** A pinch goes to the same view, which hears the same. -/
theorem magnify_alike (refl : ∀ m, r m m) (unread : cfg.Unread) (same : s.Alike t) (e : MagnifyEvent) :
    (magnify cfg s e).Alike r (magnify cfg t e) := by
  have chosen (p : Point) : (magnifyTarget cfg s p).map Grab.Recipient.veil =
      (magnifyTarget cfg t p).map Grab.Recipient.veil := by
    have held : s.grab.isSome = t.grab.isSome := by have := congrArg Option.isSome same.grab; simpa using this
    have contexts := context_alike cfg same
    unfold magnifyTarget
    rw [held]
    split
    · rfl
    cases x : context cfg s <;> cases y : context cfg t <;> rw [x,y] at contexts <;> cases contexts
    rename_i contexts
    exact Magnify.pick_alike unread.accept contexts p
  have says (r : Grab.Recipient μ lim) (e : MagnifyEvent) :
      Magnify.Delivery.message ⟨r.veil,e⟩ = Magnify.Delivery.message ⟨r,e⟩ := by
    simp only [Magnify.Delivery.message,Grab.Recipient.veil,HitTarget.veil_handlers,Handlers.veil,
      show r.target.veil.node = r.target.node.veil from rfl,LaidOut.veil_cover,LaidOut.cover_origin]
  have hears {u v : Grab.Recipient μ lim} (same : u.veil = v.veil) (e : MagnifyEvent) :
      Magnify.Delivery.message ⟨u,e⟩ = Magnify.Delivery.message ⟨v,e⟩ := by rw [← says u,same,says]
  have pinches := same.pinch
  have step : (Magnify.step (magnifyTarget cfg s) s.pinch e).1.map (fun h => {h with recipient := h.recipient.veil}) =
        (Magnify.step (magnifyTarget cfg t) t.pinch e).1.map (fun h => {h with recipient := h.recipient.veil}) ∧
      Magnify.messages (Magnify.step (magnifyTarget cfg s) s.pinch e).2 =
        Magnify.messages (Magnify.step (magnifyTarget cfg t) t.pinch e).2 := by
    have at_ := chosen e.position
    unfold Magnify.step
    cases x : s.pinch <;> cases y : t.pinch <;> rw [x,y] at pinches <;>
      simp only [Option.map_none,Option.map_some,Option.some.injEq,reduceCtorEq] at pinches
    · cases e.phase <;> dsimp only <;> first | exact ⟨rfl,rfl⟩ | skip
      cases a : magnifyTarget cfg s e.position <;> cases b : magnifyTarget cfg t e.position <;> rw [a,b] at at_ <;>
        simp only [Option.map_none,Option.map_some,Option.some.injEq,reduceCtorEq] at at_
      · exact ⟨rfl,rfl⟩
      · exact ⟨by simp only [Option.map_some,at_],by
          simp only [Magnify.finish,Magnify.messages,Option.toList_none,List.map_nil,List.nil_append,List.filterMap_cons,
            hears at_]⟩
    · rename_i h k
      have views : h.recipient.veil = k.recipient.veil := congrArg (·.recipient) pinches
      have last : h.last = k.last := congrArg (·.last) pinches
      cases e.phase <;> dsimp only
      · cases a : magnifyTarget cfg s e.position <;> cases b : magnifyTarget cfg t e.position <;> rw [a,b] at at_ <;>
          simp only [Option.map_none,Option.map_some,Option.some.injEq,reduceCtorEq] at at_
        · exact ⟨rfl,by simp only [Magnify.finish,Magnify.messages,Option.toList_some,List.map_cons,List.map_nil,
            List.filterMap_cons,hears views,last]⟩
        · exact ⟨by simp only [Option.map_some,at_],by
            simp only [Magnify.finish,Magnify.messages,Option.toList_some,List.map_cons,List.map_nil,List.cons_append,
              List.nil_append,List.filterMap_cons,hears views,hears at_,last]⟩
      all_goals exact ⟨by simp only [Option.map_some,Option.map_none,views],by
        simp only [Magnify.messages,Option.toList_some,List.map_cons,List.map_nil,List.filterMap_cons,hears views]⟩
  have next : ({s with pinch := (Magnify.step (magnifyTarget cfg s) s.pinch e).1} : State μ lim α).Alike
      {t with pinch := (Magnify.step (magnifyTarget cfg t) t.pinch e).1} := {same with pinch := step.1,rest := same.rest}
  exact .told refl next (congrArg plain step.2)

/-! ## The caret -/

/-- **`Route.dragSelection`.** A drag moves the caret of the field to the same place. In a password field only the picture
of bullets, the caret and its anchor decide about it. -/
theorem dragSelection_alike (same : s.Alike t) {x y : Grab.Recipient μ lim} (views : x.veil = y.veil) (p : Point) :
    (dragSelection s x p).Alike (dragSelection t y p) := by
  have pair := same.editor
  have owner := Grab.Recipient.owner_alike views
  have target : x.target.veil = y.target.veil := congrArg (·.target) views
  unfold dragSelection
  cases a : s.editor <;> cases b : t.editor <;> rw [a,b] at pair <;> cases pair
  · exact same
  rename_i c d alike
  have own : c.owner = d.owner := alike.owner
  have parts : c.input.buffer.anchor = d.input.buffer.anchor ∧ c.input.buffer.caret = d.input.buffer.caret := by
    cases hidden : c.input.secret with
    | false => cases alike.plain hidden; exact ⟨rfl,rfl⟩
    | true => exact ⟨congrArg Shape.anchor (alike.secret hidden).1.shape,congrArg Shape.caret (alike.secret hidden).1.shape⟩
  simp only [Id.run,pure]
  rw [own,owner,cursor_alike target parts.1 parts.2 p]
  split
  · exact same
  cases cursor y.target d.input p with
  | none => exact same
  | some i =>
    refine same.typed (.some ?_)
    cases hidden : c.input.secret with
    | false => cases alike.plain hidden; rw [hidden]; exact .refl _
    | true =>
      obtain ⟨text,_⟩ := alike.secret hidden
      have hidden' : d.input.secret = true := alike.hidden ▸ hidden
      refine ⟨rfl,hidden'.symm,alike.stale,fun no => (by cases no),fun _ => ⟨⟨rfl,hidden',?_⟩,rfl⟩⟩
      have shape : Shape.of (c.input.buffer.select c.input.buffer.anchor i) =
          Shape.of (d.input.buffer.select d.input.buffer.anchor i) := by
        rw [Shape.of_select,Shape.of_select,text.shape,parts.1]
      have outline := text.outline
      simp only [TextInput.outline,TextInput.Outline.mk.injEq] at outline ⊢
      exact ⟨shape,outline.2.1,outline.2.2.1,outline.2.2.2.1,trivial⟩

/-! ## A press -/

/-- A press on a view counts in both runs or in neither, also if the view is a protected one. -/
theorem allowed_alike (unread : cfg.Unread) (same : s.Alike t) {c d : Grab.Context μ lim}
    (contexts : Grab.ContextAlike cfg.accept c d) {u v : HitTarget μ lim} (views : u.veil = v.veil) (p : Point) :
    allowed cfg c s u p = allowed cfg d t v p := by
  have gate : s.gate = t.gate := same.part (·.gate)
  have clock : s.activation = t.activation := same.part (·.activation)
  have id := HitTarget.veil_part views (·.id) HitTarget.veil_id
  have path := HitTarget.veil_part views (fun t => t.ancestors.any fun a => cfg.secure a.id) fun t => by
    simp only [HitTarget.veil,List.any_map,Function.comp_def,LaidOut.veil_id]
  unfold allowed
  rw [path,id,gate,clock,unread.permit _ _ _ contexts views]

private abbrev shade (c : Contest μ lim) : Contest μ lim := {c with recipient := c.recipient.veil}

private theorem attachDrag_alike (unread : cfg.Unread) (session : s.session.Same t.session) (origin : Option Point)
    {c d : Contest μ lim} (contests : shade c = shade d) : shade (attachDrag cfg s origin c) = shade (attachDrag cfg t origin d) := by
  obtain ⟨u,arena,drag⟩ := c
  obtain ⟨v,arena',drag'⟩ := d
  have views : u.veil = v.veil := congrArg (·.recipient) contests
  cases (congrArg (·.arena) contests : arena = arena')
  cases (congrArg (·.drag) contests : drag = drag')
  have declares := declared_alike unread session (congrArg (·.target) views : u.target.veil = v.target.veil)
  unfold attachDrag
  simp only [Id.run,pure,declares]
  cases arena with
  | racing ms =>
    cases origin with
    | none => simp only [shade,views]
    | some p => cases declared cfg t v.target <;> simp only [shade,views]
  | _ => simp only [shade,views]

private theorem State.Alike.contested (same : s.Alike t) {c d : Option (Contest μ lim)} (contests : c.map shade = d.map shade) :
    ({s with contest := c} : State μ lim α).Alike {t with contest := d} :=
  {same with contest := contests,rest := same.rest}

/-- **`Route.beginContest`.** The gestures of the pressed view start, or go on after the first of two presses. -/
theorem beginContest_alike (refl : ∀ m, r m m) (unread : cfg.Unread) (same : s.Alike t) {x y : Grab.Recipient μ lim}
    (views : x.veil = y.veil) (origin : Option Point) :
    (beginContest cfg s x origin).Alike r (beginContest cfg t y origin) := by
  have owner := Grab.Recipient.owner_alike views
  have target : x.target.veil = y.target.veil := congrArg (·.target) views
  have knows := HitTarget.veil_part target cfg.recognizers unread.recognizers
  have first {o q : Output μ lim α} (outs : o.Alike r q) :
      (beginContest.start cfg s x origin o).Alike r (beginContest.start cfg t y origin q) := by
    have next := attachDrag_alike unread same.session origin (c := ⟨x,Gesture.Arena.start (cfg.recognizers x.target),none⟩)
      (d := ⟨y,Gesture.Arena.start (cfg.recognizers y.target),none⟩) (by simp only [shade,views,knows])
    have drag : (attachDrag cfg s origin ⟨x,Gesture.Arena.start (cfg.recognizers x.target),none⟩).drag =
        (attachDrag cfg t origin ⟨y,Gesture.Arena.start (cfg.recognizers y.target),none⟩).drag := congrArg (·.drag) next
    unfold beginContest.start
    dsimp only
    rw [drag,knows]
    rw [knows] at next
    split
    · exact outs
    · exact {outs with state := outs.state.contested (congrArg some next)}
  have contests := same.contest
  unfold beginContest
  cases a : s.contest <;> cases b : t.contest <;> rw [a,b] at contests <;>
    simp only [Option.map_none,Option.map_some,Option.some.injEq,reduceCtorEq] at contests
  · exact first (.quiet same)
  rename_i c d
  have arena : c.arena = d.arena := congrArg (·.arena) contests
  have holder := Grab.Recipient.owner_alike (congrArg (·.recipient) contests : c.recipient.veil = d.recipient.veil)
  dsimp only
  rw [owner,holder,arena]
  split
  · have next : shade {c with recipient := x} = shade {d with recipient := y} := by
      have := congrArg (fun c : Contest μ lim => {c with recipient := y.veil}) contests
      simpa only [shade,views] using this
    have grown : (some (attachDrag cfg s origin {c with recipient := x})).map shade =
        (some (attachDrag cfg t origin {d with recipient := y})).map shade :=
      congrArg some (attachDrag_alike unread same.session origin next)
    rw [arena] at grown
    exact .quiet (same.contested grown)
  · exact first (cancelContest_alike refl unread same)

/-- The route when the button goes down on a view that takes it: a protected view is noted, and a press on the bar of a
viewport moves it. -/
private def grasp (cfg : Config μ lim α) (c : Grab.Context μ lim) (s : State μ lim α) (x : Grab.Recipient μ lim) (b : UInt8)
    (p : PointerEvent) : State μ lim α :=
  let n := x.target.node
  let next := {s with approved := if cfg.secure x.target.id then some x.owner else none,approvedAt := s.activation.now
                      approvedCommand := cfg.vow x,grab := takes cfg x p.gestureTimeMs s.grab}
  if b == c.primary && n.source.kind == .scrollView then
    match Scroll.barHit n.box n.origin p.position ((n.env.read .layoutDirection).toOption == some .rtl) with
    | some pos => {next with scrollTo := some (n.id,pos),barDrag := some x.owner}
    | none => next
  else next

private theorem delivery_down (cfg : Config μ lim α) (c : Grab.Context μ lim) (s : State μ lim α) (x : Grab.Recipient μ lim)
    (b : UInt8) (p : PointerEvent) (command : Option (UserActivation → μ)) : delivery cfg c s ⟨x,.down b p⟩ command =
      if !allowed cfg c s x.target p.position then cancelContest cfg {s with approved := none,approvedCommand := none,grab := none} else
        let f := if b == c.primary then focusAt (grasp cfg c s x b p) (some x.target.id) false (some p.position)
          else {state := grasp cfg c s x b p}
        let a := beginContest cfg f.state x (if b == c.primary then some p.position else none)
        let g := advance cfg a.state (.event s.activation.now ⟨.pointer p,false⟩)
        merge f (merge a (merge g (notify cfg g.state ⟨x,.down b p⟩))) := by
  have next : (Id.run do
      if b == c.primary && x.target.node.source.kind == .scrollView then
        let t := x.target.node
        let rtl := (t.env.read .layoutDirection).toOption == some .rtl
        if let some pos := Scroll.barHit t.box t.origin p.position rtl then
          return {({s with approved := if cfg.secure x.target.id then some x.owner else none,
                           approvedAt := s.activation.now,approvedCommand := cfg.vow x,
                           grab := takes cfg x p.gestureTimeMs s.grab} : State μ lim α) with
                    scrollTo := some (t.id,pos),barDrag := some x.owner}
      return {s with approved := if cfg.secure x.target.id then some x.owner else none,approvedAt := s.activation.now,
                      approvedCommand := cfg.vow x,grab := takes cfg x p.gestureTimeMs s.grab}) =
      grasp cfg c s x b p := by
    unfold grasp
    dsimp only [Id.run,pure]
    split
    · generalize Scroll.barHit _ _ _ _ = hit
      cases hit <;> rfl
    · rfl
  rw [← next]
  rfl

private theorem grasp_alike (same : s.Alike t) {c d : Grab.Context μ lim} (contexts : Grab.ContextAlike cfg.accept c d)
    {x y : Grab.Recipient μ lim} (views : x.veil = y.veil) (b : UInt8) (p : PointerEvent) :
    (grasp cfg c s x b p).Alike (grasp cfg d t y b p) := by
  have owner := Grab.Recipient.owner_alike views
  have target : x.target.veil = y.target.veil := congrArg (·.target) views
  have id := HitTarget.veil_part target (·.id) HitTarget.veil_id
  have name : x.target.node.id = y.target.node.id := id
  have kind := HitTarget.veil_part target (·.node.source.kind) HitTarget.veil_kind
  have box := HitTarget.veil_part target (·.node.box) HitTarget.veil_box
  have origin := HitTarget.veil_part target (·.node.origin) fun t => by simp only [HitTarget.veil,LaidOut.veil_eq]
  have env := HitTarget.veil_part target (·.node.env) fun t => by simp only [HitTarget.veil,LaidOut.veil_eq]
  have clock : s.activation.now = t.activation.now := same.part (·.activation.now)
  have vow : cfg.vow x = cfg.vow y := by
    unfold Config.vow
    rw [id,HitTarget.veil_part target Grab.commandOf fun t => by rw [HitTarget.veil_cover,Grab.commandOf_cover]]
  have taken : (takes cfg x p.gestureTimeMs s.grab).map (fun h => {h with recipient := h.recipient.veil}) =
      (takes cfg y p.gestureTimeMs t.grab).map fun h => {h with recipient := h.recipient.veil} := by
    have grabs := same.grab
    unfold takes
    rw [id,HitTarget.veil_part target (Grab.Press.of · p.gestureTimeMs) fun t => by rw [HitTarget.veil_cover,Grab.Press.of_cover]]
    split
    · cases was : s.grab <;> cases old : t.grab <;> rw [was,old] at grabs <;>
        simp only [Option.map_none,Option.map_some,Option.some.injEq,reduceCtorEq] at grabs
      exact congrArg (fun h : Grab.Held μ lim => some {h with recipient := {h.recipient with press := some (.of y.target p.gestureTimeMs)}}) grabs
    · exact grabs
  have noted (o : Option Lifecycle.Owner) (n : Instant) :
      ({s with approved := o,approvedAt := n,approvedCommand := cfg.vow y,grab := takes cfg x p.gestureTimeMs s.grab} : State μ lim α).Alike
        {t with approved := o,approvedAt := n,approvedCommand := cfg.vow y,grab := takes cfg y p.gestureTimeMs t.grab} :=
    {same with
      grab := taken
      rest := congrArg (fun u : State μ lim α => {u with approved := o,approvedAt := n,approvedCommand := cfg.vow y}) same.rest}
  unfold grasp
  dsimp only
  rw [owner,id,name,kind,box,origin,env,clock,contexts.primary,vow]
  split
  · split
    · rename_i pos _
      exact {same with grab := taken,rest := congrArg (fun u : State μ lim α =>
        {u with approved := if cfg.secure y.target.id then some y.owner else none,approvedAt := t.activation.now,
                approvedCommand := cfg.vow y,
                scrollTo := some (y.target.node.id,pos),barDrag := some y.owner}) same.rest}
    · exact noted _ _
  · exact noted _ _

/-- **The button goes down on a view.** The focus goes there, the caret to the place of the press, the gestures start and
the view is told. -/
theorem down_alike (refl : ∀ m, r m m) (unread : cfg.Unread) (tells : cfg.Tells) (same : s.Alike t)
    {c d : Grab.Context μ lim} (contexts : Grab.ContextAlike cfg.accept c d) {x y : Grab.Recipient μ lim}
    (views : x.veil = y.veil) (b : UInt8) (p : PointerEvent) (command : Option (UserActivation → μ)) :
    (delivery cfg c s ⟨x,.down b p⟩ command).Alike r (delivery cfg d t ⟨y,.down b p⟩ command) := by
  have target : x.target.veil = y.target.veil := congrArg (·.target) views
  have id := HitTarget.veil_part target (·.id) HitTarget.veil_id
  have clock : s.activation.now = t.activation.now := same.part (·.activation.now)
  rw [delivery_down,delivery_down,allowed_alike unread same contexts target,contexts.primary,clock,id]
  split
  · have refused : ({s with approved := none,approvedCommand := none,grab := none} : State μ lim α).Alike
        {t with approved := none,approvedCommand := none,grab := none} :=
      {same with grab := rfl,rest := congrArg (fun u : State μ lim α =>
        {u with approved := none,approvedCommand := none}) same.rest}
    exact cancelContest_alike refl unread refused
  have held := grasp_alike same contexts views b p
  have f : (if b == d.primary then focusAt (grasp cfg c s x b p) (some y.target.id) false (some p.position)
        else ({state := grasp cfg c s x b p} : Output μ lim α)).Alike r
      (if b == d.primary then focusAt (grasp cfg d t y b p) (some y.target.id) false (some p.position)
        else {state := grasp cfg d t y b p}) := by
    split
    · exact focusAt_alike held _ false _ _ fun no => by cases no
    · exact .quiet held
  have a := beginContest_alike refl unread f.state views (if b == d.primary then some p.position else none)
  have g := advance_alike refl unread a.state (.event t.activation.now ⟨.pointer p,false⟩)
  exact merge_alike f (merge_alike a (merge_alike g (notify_alike refl unread tells g.state
    (x := ⟨x,.down b p⟩) (y := ⟨y,.down b p⟩) (by simp only [Grab.Delivery.veil,views]))))

/-- **The button is let go.** A protected view sends the message of the press, any other view the one that it has now. It is the
same in both runs. -/
theorem up_alike (refl : ∀ m, r m m) (unread : cfg.Unread) (tells : cfg.Tells) (same : s.Alike t)
    (c d : Grab.Context μ lim) {x y : Grab.Recipient μ lim} (views : x.veil = y.veil) (b : UInt8) (p : PointerEvent)
    (tap : Bool) (command : Option (UserActivation → μ)) :
    (delivery cfg c s ⟨x,.up b p tap⟩ command).Alike r (delivery cfg d t ⟨y,.up b p tap⟩ command) := by
  have clock : s.activation = t.activation := same.part (·.activation)
  have claim : s.dragClaim = t.dragClaim := same.part (·.dragClaim)
  unfold delivery
  dsimp only
  rw [clock,claim]
  have a := advance_alike refl unread same (.event t.activation.now ⟨.pointer p,false⟩)
  generalize advance cfg s _ = o at a ⊢
  generalize advance cfg t _ = q at a ⊢
  have contests := a.state.contest
  have won : (o.state.contest.any fun c => c.arena.winner.isSome || awaitingSecond c.arena) =
      q.state.contest.any fun c => c.arena.winner.isSome || awaitingSecond c.arena :=
    part_alike contests (·.any fun c => c.arena.winner.isSome || awaitingSecond c.arena) fun o => by cases o <;> rfl
  have keep : (o.state.contest.filter fun c => awaitingSecond c.arena).map shade =
      (q.state.contest.filter fun c => awaitingSecond c.arena).map shade := by
    cases x : o.state.contest <;> cases y : q.state.contest <;> rw [x,y] at contests <;>
      simp only [Option.map_none,Option.map_some,Option.some.injEq,reduceCtorEq] at contests
    rename_i c d
    · have arena : c.arena = d.arena := congrArg (·.arena) contests
      simp only [Option.filter,arena]
      split
      · exact congrArg some contests
      · rfl
  rw [won]
  have next := a.state.contested keep
  have free := congrArg (fun u : State μ lim α =>
    {u with approved := none,approvedCommand := none,barDrag := none,transfer := none,dragClaim := none}) next.rest
  refine merge_alike a (notify_alike refl unread tells ?_ (by simp only [Grab.Delivery.veil,views]) command)
  exact {next with rest := free}

/-- **A movement or the wheel over a view**: gestures, the answer of the view, the bar or the text of a viewport, and the
caret during a drag. -/
theorem input_alike (refl : ∀ m, r m m) (unread : cfg.Unread) (tells : cfg.Tells) (same : s.Alike t)
    {c d : Grab.Context μ lim} (contexts : Grab.ContextAlike cfg.accept c d) {x y : Grab.Recipient μ lim}
    (views : x.veil = y.veil) (e : Event) (command : Option (UserActivation → μ)) :
    (delivery cfg c s ⟨x,.input e⟩ command).Alike r (delivery cfg d t ⟨y,.input e⟩ command) := by
  have clock : s.activation = t.activation := same.part (·.activation)
  have claim : s.dragClaim = t.dragClaim := same.part (·.dragClaim)
  have owner := Grab.Recipient.owner_alike views
  have target : x.target.veil = y.target.veil := congrArg (·.target) views
  have id := HitTarget.veil_part target (·.id) HitTarget.veil_id
  have name : x.target.node.id = y.target.node.id := id
  have box := HitTarget.veil_part target (·.node.box) HitTarget.veil_box
  have origin := HitTarget.veil_part target (·.node.origin) fun t => by simp only [HitTarget.veil,LaidOut.veil_eq]
  have adjusts (p : Point) := HitTarget.veil_part target (fun t => EventDispatch.adjustPoint t.node p) fun t => by
    simp only [EventDispatch.adjustPoint,EventDispatch.adjust,show t.veil.node = t.node.veil from rfl,LaidOut.veil_cover,
      LaidOut.cover_source,Retained.cover_handlers,Handlers.cover,LaidOut.cover_origin,LaidOut.cover_box]
  have button : (s.grab.any fun h => h.button == d.primary) = t.grab.any fun h => h.button == d.primary :=
    part_alike same.grab (·.any fun h => h.button == d.primary) fun o => by cases o <;> rfl
  have a := advance_alike refl unread same (.event t.activation.now e)
  have out := merge_alike a (notify_alike refl unread tells a.state (x := ⟨x,.input e⟩) (y := ⟨y,.input e⟩)
    (by simp only [Grab.Delivery.veil,views]))
  unfold delivery
  dsimp only
  rw [clock]
  generalize merge (advance cfg s _) _ = o at out ⊢
  generalize merge (advance cfg t _) _ = q at out ⊢
  obtain ⟨raw,made⟩ := e
  cases made <;> cases raw <;> dsimp only <;> try exact out
  · rename_i p
    rw [claim,contexts.primary,button,id]
    split
    · have bar : (o.state.barDrag == some y.owner) = (q.state.barDrag == some y.owner) := out.state.part (·.barDrag == some y.owner)
      rw [owner,bar,name,box,origin,adjusts p.position]
      have moved : (if q.state.barDrag == some y.owner then
            {o with state.scrollTo := some (y.target.node.id,Scroll.barDrag y.target.node.box y.target.node.origin p.position)}
          else o).Alike r
          (if q.state.barDrag == some y.owner then
            {q with state.scrollTo := some (y.target.node.id,Scroll.barDrag y.target.node.box y.target.node.origin p.position)}
          else q) := by
        split
        · exact {out with state := out.state.scrolled _}
        · exact out
      exact {moved with
        state := dragSelection_alike moved.state views p.position
        emissions := moved.emissions.append
          (.refl (fun x => ⟨refl x.1,rfl⟩) (EventDispatch.adjustPoint y.target.node p.position).emission.toList)}
    · exact out
  · rename_i w
    have silent : o.emissions.isEmpty = q.emissions.isEmpty := by
      have := out.emissions.1
      cases a : o.emissions <;> cases b : q.emissions <;> rw [a,b] at this <;> first | rfl | cases this
    rw [silent]
    split
    · exact {out with state := scroll_alike out.state target fun old => some (Scroll.wheel old w)}
    · exact out

/-- **`Route.delivery`.** -/
theorem delivery_alike (refl : ∀ m, r m m) (unread : cfg.Unread) (tells : cfg.Tells) (same : s.Alike t)
    {c d : Grab.Context μ lim} (contexts : Grab.ContextAlike cfg.accept c d) {x y : Grab.Delivery μ lim}
    (deliveries : x.veil = y.veil) (command : Option (UserActivation → μ)) :
    (delivery cfg c s x command).Alike r (delivery cfg d t y command) := by
  have views : x.recipient.veil = y.recipient.veil := congrArg (·.recipient) deliveries
  obtain ⟨u,sig⟩ := x
  obtain ⟨v,sig'⟩ := y
  cases (congrArg (·.signal) deliveries : sig = sig')
  cases sig with
  | down b p => exact down_alike refl unread tells same contexts views b p command
  | up b p tap => exact up_alike refl unread tells same c d views b p tap command
  | input e => exact input_alike refl unread tells same contexts views e command
  | cancel b => exact delivery_cancel refl unread tells c d same deliveries rfl command
  | _ => exact notify_alike refl unread tells same deliveries

/-! ## One event -/

/-- A press beside all views takes the keyboard away, and everything else goes to the views. -/
private def handed (cfg : Config μ lim α) (c : Grab.Context μ lim) (clears : Bool) (s : State μ lim α)
    {start : Option Grab.Token} (batch : Grab.Batch μ lim start) : Output μ lim α :=
  bif clears then focusAt s none false else dispatch cfg c s batch

/-- After that the pointer is over a view. -/
private def rested (cfg : Config μ lim α) (c : Grab.Context μ lim) (point : Option Point) (a out : Output μ lim α) :
    Output μ lim α := merge a (merge out (hover cfg out.state (point.bind (Grab.hoverAt c out.state.grab))))

/-- What `Route.pointer` does after the monitor has seen the place (`a`). `press` is the button that goes down. -/
private def pointed (cfg : Config μ lim α) (now : Instant) (free : Bool) (e : Event) (point : Option Point)
    (press : Option UInt8) (a : Output μ lim α) : Output μ lim α :=
  match context cfg a.state with
  | none => a
  | some c =>
    let routed := Grab.step c a.state.grab now e
    rested cfg c point a (handed cfg c (press.any fun b => b == c.primary && free && routed.deliveries.isEmpty) a.state routed)

private theorem pointer_eq (cfg : Config μ lim α) (e : Event) : ∃ point move sample press, ∀ s : State μ lim α,
    pointer cfg s e =
      pointed cfg s.activation.now s.grab.isNone e point press (track cfg s point move e.synthetic sample) := by
  refine ⟨match e.raw with
    | .pointer p => if p.action == PointerAction.leave then none else some p.position
    | .scroll p => some p.position
    | _ => none,match e.raw with | .pointer p => p.action == PointerAction.move | _ => false,
    match e.raw with | .pointer p => some p.position | _ => none,
    match e.raw with | .pointer {action := .down b,..} => some b | _ => none,fun s => ?_⟩
  obtain ⟨raw,made⟩ := e
  cases raw with
  | pointer p =>
    obtain ⟨action,_,_,_⟩ := p
    cases action <;>
    · simp only [pointer,pointed,rested,handed,Option.any_none,Option.any_some,Bool.cond_eq_ite]
      rfl
  | _ =>
    simp only [pointer,pointed,rested,handed,Option.any_none,Bool.cond_eq_ite]
    rfl

private theorem handed_alike (refl : ∀ m, r m m) (unread : cfg.Unread) (tells : cfg.Tells) {c d : Grab.Context μ lim}
    (contexts : Grab.ContextAlike cfg.accept c d) (clears : Bool) (same : s.Alike t) {p q : Option Grab.Token}
    {a : Grab.Batch μ lim p} {b : Grab.Batch μ lim q}
    (grab : a.state.map (fun h => {h with recipient := h.recipient.veil}) =
      b.state.map fun h => {h with recipient := h.recipient.veil})
    (deliveries : a.deliveries.map Grab.Delivery.veil = b.deliveries.map Grab.Delivery.veil) :
    (handed cfg c clears s a).Alike r (handed cfg d clears t b) := by
  cases clears with
  | true =>
    change (focusAt s none false).Alike r (focusAt t none false)
    exact focusAt_alike same _ false _ _ fun no => by cases no
  | false => exact (dispatch_alike cfg c d (fun _ _ => True) same grab deliveries trivial
      fun _ _ _ _ _ same _ _ _ views => ⟨delivery_alike refl unread tells same contexts views _,trivial⟩).1

private theorem rested_alike (refl : ∀ m, r m m) (unread : cfg.Unread) {c d : Grab.Context μ lim}
    (contexts : Grab.ContextAlike cfg.accept c d) (point : Option Point) {a b out out' : Output μ lim α} (first : a.Alike r b)
    (next : out.Alike r out') : (rested cfg c point a out).Alike r (rested cfg d point b out') := by
  refine merge_alike first (merge_alike next (hover_alike refl unread next.state ?_ _ _ _))
  cases point with
  | none => rfl
  | some p => exact Grab.hoverAt_alike unread.accept contexts next.state.grab p

private theorem pointed_alike (refl : ∀ m, r m m) (unread : cfg.Unread) (tells : cfg.Tells) (now : Instant) (free : Bool)
    (e : Event) (point : Option Point) (press : Option UInt8) {o q : Output μ lim α} (a : o.Alike r q) :
    (pointed cfg now free e point press o).Alike r (pointed cfg now free e point press q) := by
  have contexts := context_alike cfg a.state
  unfold pointed
  cases x : context cfg o.state <;> cases y : context cfg q.state <;> rw [x,y] at contexts <;> cases contexts
  · exact a
  rename_i c d contexts
  have steps := Grab.step_alike unread.accept contexts a.state.grab now e
  have none_ : (Grab.step c o.state.grab now e).deliveries.isEmpty = (Grab.step d q.state.grab now e).deliveries.isEmpty := by
    rw [← List.isEmpty_map (f := Grab.Delivery.veil),steps.2,List.isEmpty_map]
  dsimp only
  rw [contexts.primary,none_]
  exact rested_alike refl unread contexts point a (handed_alike refl unread tells contexts _ a.state steps.1 steps.2)

/-- **`Route.pointer`.** -/
theorem pointer_alike (refl : ∀ m, r m m) (unread : cfg.Unread) (tells : cfg.Tells) (same : s.Alike t) (e : Event) :
    (pointer cfg s e).Alike r (pointer cfg t e) := by
  have clock : s.activation.now = t.activation.now := same.part (·.activation.now)
  have free : s.grab.isNone = t.grab.isNone := by have := congrArg Option.isNone same.grab; simpa using this
  obtain ⟨point,move,sample,press,eq⟩ := pointer_eq cfg e
  rw [eq,eq,clock,free]
  exact pointed_alike refl unread tells _ _ e point press (track_alike refl unread same point move e.synthetic sample)

/-- The event is no key and no text: it belongs to the pointer, to a pinch or to the window. -/
def spatial : RawEvent → Bool
  | .key _ | .text _ => false
  | _ => true

/-- **`Route.routeEvent`** for such an event. -/
theorem routeSpatial_alike (refl : ∀ m, r m m) (unread : cfg.Unread) (tells : cfg.Tells) (same : s.Alike t) {e : Event}
    (kind : spatial e.raw = true) : (routeEvent cfg s e).Alike r (routeEvent cfg t e) := by
  obtain ⟨raw,made⟩ := e
  unfold routeEvent
  split
  · exact reset_alike refl unread tells same
  cases raw with
  | key | text => cases kind
  | pointer | scroll => exact pointer_alike refl unread tells same _
  | magnify m => exact magnify_alike refl unread same m
  | window => exact .quiet same

/-! ## A drag of text between views -/

private theorem dropHandler_alike {c d : Grab.Context μ lim} (contexts : Grab.ContextAlike cfg.accept c d)
    (o : Lifecycle.Owner) : dropHandler cfg c o = dropHandler cfg d o := by
  have plain (c : Grab.Context μ lim) : dropHandler cfg c o = (do
      guard (Lifecycle.owner? c.session o.id == some o)
      let t ← (HitTarget.frontToBack c.root).find? (·.id == o.id)
      guard (!cfg.secure t.id && !t.ancestors.any (fun a => cfg.secure a.id))
      t.handlers.onDrop <|> t.ancestors.findSome? (·.source.handlers.onDrop)) := rfl
  have one (c : Grab.Context μ lim) : dropHandler cfg {c with root := c.root.veil} o = dropHandler cfg c o := by
    rw [plain,plain]
    simp only [HitTarget.frontToBack_veil,List.find?_map,Function.comp_def,HitTarget.veil_id]
    cases (HitTarget.frontToBack c.root).find? (·.id == o.id) with
    | none => rfl
    | some t =>
      simp only [Option.map_some,bind,Option.bind_some,HitTarget.veil_id,HitTarget.veil_handlers,Handlers.veil,
        show t.veil.ancestors = t.ancestors.map LaidOut.veil from rfl,List.any_map,Function.comp_def,LaidOut.veil_id,
        List.findSome?_map,LaidOut.veil_source,Retained.veil_handlers]
  rw [← one c,← one d,contexts.root,plain,plain]
  simp only [contexts.session.owner]

/-- **`Route.transferEvent`.** The text that is dragged is dropped on the same view, or nowhere. -/
theorem transferEvent_alike (unread : cfg.Unread) (same : s.Alike t) {c d : Grab.Context μ lim} (left : context cfg s = some c)
    (right : context cfg t = some d) (e : Event) : transferEvent cfg c s e = transferEvent cfg d t e := by
  have contexts := context_alike cfg same
  rw [left,right] at contexts
  cases contexts with
  | some contexts =>
    have live : DragDrop.live c s.grab = DragDrop.live d t.grab :=
      Grab.token_alike (Grab.repair_alike unread.accept contexts same.grab).1
    have waits : s.transfer = t.transfer := same.part (·.transfer)
    have handler := funext (dropHandler_alike contexts)
    have accepts : acceptsDrop cfg c = acceptsDrop cfg d := by unfold acceptsDrop; rw [handler]
    have root := contexts.root
    rw [LaidOut.veil_cover,LaidOut.veil_cover] at root
    have front : DragDrop.front c = DragDrop.front d := funext fun p =>
      SecureAction.candidate_same (a := {c with accept := fun _ => true}) (b := {d with accept := fun _ => true}) root
        contexts.session rfl (fun _ => rfl) (some p)
    have repaired : DragDrop.repair c s.grab t.transfer = DragDrop.repair d t.grab t.transfer := by
      simp only [DragDrop.repair,live,contexts.primary]
    unfold transferEvent DragDrop.step
    simp only [waits,repaired,accepts,handler,DragDrop.targetAt,front]

/-- **`Route.receive`** for an event that is no key and no text. -/
theorem receiveSpatial_alike (refl : ∀ m, r m m) (unread : cfg.Unread) (tells : cfg.Tells) (same : s.Alike t) {e : Event}
    (kind : spatial e.raw = true) : (receive cfg s e).Alike r (receive cfg t e) := by
  have waits : s.transfer = t.transfer := same.part (·.transfer)
  have contexts := context_alike cfg same
  have goes (x : DragDrop.State lim) := routeSpatial_alike refl unread tells (same.carry x) kind
  unfold receive
  simp only [Id.run,pure,waits]
  split
  · exact routeSpatial_alike refl unread tells same kind
  cases x : context cfg s <;> cases y : context cfg t <;> rw [x,y] at contexts <;> cases contexts
  · exact goes none
  rename_i c d _
  dsimp only
  rw [transferEvent_alike unread same x y]
  have out := goes (transferEvent cfg d t e).1
  exact {out with emissions := .append (.refl (fun x => ⟨refl x.1,rfl⟩) _) out.emissions}

end Route
end LeanGtk
