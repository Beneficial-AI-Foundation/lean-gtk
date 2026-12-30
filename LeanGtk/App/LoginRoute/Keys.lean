import LeanGtk.App.LoginRoute.Focus

/-! # A key in two runs (Plan.md §4.6 H-7, H-10, §4.9 X-6, §4.11 C-5, review/PLAN.md §4b.route)

Two keys that type may take each other's place while a password field has the keyboard (`KeyAlike`). So nothing on the way
of a key may tell them apart: no subscription, no shortcut, no view (`Config.Deaf`, `State.Fielded`). All other keys are
the same in both runs. They do the same to both editors (`key_twin`), and the rest of the router does not look at the
private text.

The general part is in `App/LoginRoute/Base.lean`. No running code uses this module. -/

namespace LeanGtk.Route

variable {μ α : Type} {lim : Limits}

/-- Nobody but the view with the keyboard hears a key that types: there is no subscription to keys, and no shortcut on
such a key. -/
structure Config.Deaf (cfg : Config μ lim α) : Prop where
  subscriptions : ∀ e token, subscribed cfg.subscriptions e token = []
  chords : ∀ b ∈ cfg.commands.shortcuts.bindings, ∀ k, types k = true → b.chord.normalized ≠ Shortcut.Chord.ofKey k

/-- The view with the keyboard edits one text, and a password field has no handler for taps. -/
structure State.Fielded (s : State μ lim α) : Prop where
  /-- If there is an editor of one line, the view has no editor of several lines. -/
  one : s.editor.isSome = true → activeEditor s = none
  /-- The press of Space in a password field is a character and no tap. -/
  field : s.secretField.isSome = true → ∀ t, focused s = some t → t.handlers.onTap = none

/-! ## What does not look at the private text -/

/-- The view with the keyboard answers a key in the same way in both runs. -/
theorem reply_alike {cfg : Config μ lim α} (blind : cfg.Blind) (token : Option UserActivation) {t u : HitTarget μ lim}
    (same : t.veil = u.veil) (k : KeyEvent) : (cfg.during token).keyReply t k = (cfg.during token).keyReply u k := by
  refine HitTarget.veil_part same ((cfg.during token).keyReply · k) fun t => ?_
  rw [HitTarget.veil_cover]
  cases token with
  | none => simp only [Config.during,blind.keyReply,EventDispatch.widgetReply_cover]
  | some x =>
    simp only [Config.during,blind.keyReply]
    refine Eq.trans ?_ (EventDispatch.widgetReply_cover (veiled lim) _ k)
    congr 1
    simp only [HitTarget.cover,tellRow_cover]

/-- It has no answer to a key that types, but for Space. -/
theorem reply_typed {cfg : Config μ lim α} (blind : cfg.Blind) (token : Option UserActivation) (t : HitTarget μ lim)
    {k : KeyEvent} (types : types k = true) (quiet : k.down = false ∨ t.handlers.onTap = none) :
    (cfg.during token).keyReply t k = none := by
  have kind : EventDispatch.keyAdjustment k.logical = none ∧ k.logical ≠ .enter := by
    simp only [Route.types,Bool.and_eq_true] at types
    cases l : k.logical <;> simp [l] at types ⊢ <;> rfl
  cases token with
  | none =>
    simp only [Config.during,blind.keyReply]
    exact EventDispatch.widgetReply_typed t k kind quiet
  | some x =>
    simp only [Config.during,blind.keyReply]
    refine EventDispatch.widgetReply_typed _ k kind (quiet.imp_right fun none_ => ?_)
    have none_ : t.node.source.handlers.onTap = none := none_
    simp only [HitTarget.handlers,tellRow]
    split
    · exact none_
    · simp only [none_,Option.map_none]

private theorem tellKeys_chord (token : Option UserActivation) (bs : List (Shortcut.Binding μ))
    (fs : List (Option (UserActivation → μ))) : ∀ b ∈ tellKeys token bs fs, ∃ c ∈ bs, b.chord = c.chord := by
  induction bs,fs using tellKeys.induct with
  | case1 b bs f fs ih =>
    intro c mem
    rw [tellKeys] at mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨b,.head _,rfl⟩
    · obtain ⟨d,here,eq⟩ := ih c mem
      exact ⟨d,.tail _ here,eq⟩
  | case2 bs fs no =>
    intro c mem
    rw [tellKeys.eq_2 _ _ _ no] at mem
    exact ⟨c,mem,rfl⟩

/-- No shortcut takes a key that types. -/
theorem resolve_typed {cfg : Config μ lim α} (deaf : cfg.Deaf) (token : Option UserActivation) (scopes : List Shortcut.Scope)
    {k : KeyEvent} (types : types k = true) : Shortcut.resolve (cfg.during token).shortcuts scopes k = none := by
  have chords : ∀ b ∈ (cfg.during token).shortcuts.bindings, b.chord.normalized ≠ Shortcut.Chord.ofKey k := by
    intro b mem
    cases token with
    | none => exact deaf.chords b mem k types
    | some x =>
      obtain ⟨c,here,eq⟩ := tellKeys_chord _ _ _ b mem
      rw [eq]
      exact deaf.chords c here k types
  unfold Shortcut.resolve
  rw [List.findSome?_eq_none_iff]
  intro scope _
  unfold Shortcut.lookup
  rw [List.find?_eq_none]
  intro b mem
  have := chords b mem
  simp [Shortcut.accepts,Shortcut.Binding.address,this]

/-- Another place of a viewport. -/
theorem State.Alike.scrolled {s t : State μ lim α} (same : s.Alike t) (to : Option (NodeId × Len)) :
    ({s with scrollTo := to} : State μ lim α).Alike {t with scrollTo := to} :=
  {same with rest := congrArg (fun u : State μ lim α => {u with scrollTo := to}) same.rest}

/-- The first viewport on the way that moves. -/
private def moves (old : Option (NodeId × Len)) (f : Scroll.State → Option Scroll.State) :
    List (LaidOut μ lim) → Option (NodeId × Len)
  | [] => old
  | t :: ts =>
    if t.source.kind == .scrollView && !t.style.disabled then
      let current := t.box.scrollState
      let now := match old with
        | some (id,pos) => if id == t.id then current.axis.atOffset pos else current
        | none => current
      match f now with
      | some moved => if moved.offset != now.offset then some (t.id,moved.offset) else moves old f ts
      | none => moves old f ts
    else moves old f ts

private theorem scroll_eq (s : State μ lim α) (t : HitTarget μ lim) (f : Scroll.State → Option Scroll.State) :
    scroll s t f = {s with scrollTo := moves s.scrollTo f (t.node :: t.ancestors)} := by
  unfold scroll
  generalize t.node :: t.ancestors = xs
  rcases to : s.scrollTo with _ | ⟨id,pos⟩ <;>
  · induction xs with
    | nil => simp only [moves,← to]; rfl
    | cons x xs ih =>
      simp only [Id.run,bind,pure,List.forIn_cons,moves] at ih ⊢
      by_cases view : (x.source.kind == .scrollView && !x.style.disabled) = true
      · simp only [view,↓reduceIte]
        cases f _ with
        | none => exact ih
        | some m =>
          dsimp only
          generalize (m.offset != _) = far
          cases far with
          | true => rfl
          | false => exact ih
      · simp only [view]; exact ih

/-- Scrolling by a key changes nothing but the place of a viewport. -/
theorem scroll_only (s : State μ lim α) (t : HitTarget μ lim) (f : Scroll.State → Option Scroll.State) :
    ∃ to, scroll s t f = {s with scrollTo := to} := ⟨_,scroll_eq s t f⟩

private theorem moves_cover (g : String → String) (old : Option (NodeId × Len)) (f : Scroll.State → Option Scroll.State)
    (xs : List (LaidOut μ lim)) : moves old f (xs.map (LaidOut.cover g)) = moves old f xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,moves,ih,LaidOut.cover_source,Retained.cover_kind,LaidOut.cover_id,
      LaidOut.cover_box,show (x.cover g).style = x.style from by rw [LaidOut.cover_eq]]

theorem scroll_alike {s t : State μ lim α} (same : s.Alike t) {u v : HitTarget μ lim} (views : u.veil = v.veil)
    (f : Scroll.State → Option Scroll.State) : (scroll s u f).Alike (scroll t v f) := by
  have to : s.scrollTo = t.scrollTo := same.part (·.scrollTo)
  have way := HitTarget.veil_part views (fun t => moves s.scrollTo f (t.node :: t.ancestors)) fun t => by
    rw [HitTarget.veil_cover]
    exact moves_cover (veiled lim) _ f (t.node :: t.ancestors)
  rw [scroll_eq,scroll_eq,← to,way]
  exact same.scrolled _

/-! ## A key that is no part of a dead-key sequence -/

/-- The route after the release of this key: no view waits for it any more. -/
def State.lifted (s : State μ lim α) (k : KeyEvent) : State μ lim α :=
  if k.down then s else {s with keyboard := s.keyboard.filter fun pair => pair.2 != k.physical}

/-- What the view with the keyboard answers to the key. -/
def replied (cfg : Config μ lim α) (s : State μ lim α) (k : KeyEvent) : Option (EventDispatch.Reply μ) := do
  let n ← focused s
  guard (!cfg.secure n.id)
  cfg.keyReply n k

/-- What a key does if it is not for the text. -/
def others (cfg : Config μ lim α) (s : State μ lim α) (k : KeyEvent) : Output μ lim α :=
  match Shortcut.route cfg.shortcuts (scopes (focused s)) (fun _ => none)
      (fun key => if tab s key then some none else (replied cfg s k).map (·.message)) k with
  | none =>
    match focused s with
    | some n =>
      if k.logical == .space && (s.editor.isSome || (activeEditor s).isSome) then {state := s}
      else {state := scroll s n (Scroll.key · k)}
    | none => {state := s}
  | some d =>
    match d.consumer with
    | .text => {state := s}
    | .widget =>
      if tab s k then
        focusAt s (if k.modifiers.shift then s.scope.tabPrev s.focus else s.scope.tabNext s.focus) false
      else
        let held := if k.down && (k.logical == .enter || k.logical == .space) then
            s.focus.map (·, k.physical)
          else s.keyboard
        { state := {s with keyboard := held}
          emissions := ((replied cfg s k).bind (·.emission)).toList }
    | .shortcut _ => { state := s, emissions := plain d.message.toList }

/-- **The text comes first.** -/
theorem keys_eq (cfg : Config μ lim α) (s : State μ lim α) (k : KeyEvent) : keys cfg s k =
    match s.editor.bind fun ed => editKey ed.input k with
    | some result => changed cfg (s.lifted k) (s.editor.elim .move (keyAct ·.input k)) result
    | none => others cfg (s.lifted k) k := by
  have editor : (s.lifted k).editor = s.editor := by unfold State.lifted; split <;> rfl
  rw [← editor]
  unfold keys
  dsimp only
  rw [show (if k.down then s else {s with keyboard := s.keyboard.filter fun pair => pair.2 != k.physical}) = s.lifted k
    from rfl]
  generalize s.lifted k = s
  cases h : s.editor.bind fun ed => editKey ed.input k with
  | some result => simp only [Shortcut.route,Option.map_some]
  | none =>
    unfold others
    simp only [Option.map_none]
    rfl

theorem State.Alike.lifted {s t : State μ lim α} (same : s.Alike t) (k : KeyEvent) : (s.lifted k).Alike (t.lifted k) := by
  have keyboard : s.keyboard = t.keyboard := same.part (·.keyboard)
  unfold State.lifted
  split
  · exact same
  · rw [keyboard]
    exact {same with rest := congrArg (fun u : State μ lim α =>
      {u with keyboard := t.keyboard.filter fun pair => pair.2 != k.physical}) same.rest}

/-- No view waits for this key. -/
theorem lifted_free {s : State μ lim α} {k : KeyEvent} (free : s.free k) : s.lifted k = s := by
  unfold State.lifted
  split
  · rfl
  · have : s.keyboard.filter (fun pair => pair.2 != k.physical) = s.keyboard := by
      cases held : s.keyboard with
      | none => rfl
      | some pair =>
        refine Option.filter_eq_some_iff.mpr ⟨rfl,?_⟩
        rw [bne_iff_ne]
        intro eq
        exact free pair.1 (by rw [held,← eq])
    rw [this]

/-- **The same key, if it is not for the text.** -/
theorem others_alike {r : μ → μ → Prop} (refl : ∀ m, r m m) {cfg : Config μ lim α} (blind : cfg.Blind)
    (token : Option UserActivation) {s t : State μ lim α} (same : s.Alike t) (k : KeyEvent) :
    (others (cfg.during token) s k).Alike r (others (cfg.during token) t k) := by
  have views := focused_alike same
  have active : activeEditor s = activeEditor t := by
    simp only [activeEditor,same.part (·.focus),same.part (·.multiline),same.session.owner]
  have editor : s.editor.isSome = t.editor.isSome := by
    have := same.editor
    cases x : s.editor <;> cases y : t.editor <;> rw [x,y] at this <;> cases this <;> rfl
  have moves : tab s = tab t := by funext k; simp only [tab,active]
  have answer : replied (cfg.during token) s k = replied (cfg.during token) t k := by
    unfold replied
    cases x : focused s <;> cases y : focused t <;> rw [x,y] at views <;>
      simp only [Option.map_none,Option.map_some,Option.some.injEq,reduceCtorEq] at views
    simp only [Option.bind_eq_bind,Option.bind_some,reply_alike blind token views,
      HitTarget.veil_part views (·.id) HitTarget.veil_id]
  have places : scopes (focused s) = scopes (focused t) := by
    have one (t : Option (HitTarget μ lim)) : scopes (t.map HitTarget.veil) = scopes t := by
      cases t with
      | none => rfl
      | some t => simp [scopes,HitTarget.veil,Function.comp_def]
    rw [← one,views,one]
  have same_ (ms : List (μ × Option Animation)) : Pairs (fun a b => r a.1 b.1 ∧ a.2 = b.2) ms ms :=
    .refl (fun _ => ⟨refl _,rfl⟩) ms
  unfold others
  rw [moves,answer,places,active,editor]
  split
  · cases x : focused s <;> cases y : focused t <;> rw [x,y] at views <;>
      simp only [Option.map_none,Option.map_some,Option.some.injEq,reduceCtorEq] at views
    · exact .quiet same
    · dsimp only
      split
      · exact .quiet same
      · exact .quiet (scroll_alike same views _)
  · split
    · exact .quiet same
    · split
      · rw [same.part (·.scope),same.part (·.focus)]
        exact focusAt_alike same _ _ _ _ fun no => by cases no
      · have next : (if k.down && (k.logical == .enter || k.logical == .space) then s.focus.map (·,k.physical)
            else s.keyboard) = if k.down && (k.logical == .enter || k.logical == .space) then t.focus.map (·,k.physical)
            else t.keyboard := by rw [same.part (·.focus),same.part (·.keyboard)]
        dsimp only
        rw [next]
        have held (h : Option (NodeId × UInt32)) : ({s with keyboard := h} : State μ lim α).Alike {t with keyboard := h} :=
          {same with rest := congrArg (fun u : State μ lim α => {u with keyboard := h}) same.rest}
        exact ⟨held _,same_ _,rfl,rfl⟩
    · exact ⟨same,same_ _,rfl,rfl⟩

/-- **A key that types does nothing** if it is not for the text, but for the press of Space in a view that is no field. -/
theorem others_typed {cfg : Config μ lim α} (blind : cfg.Blind) (deaf : cfg.Deaf) (token : Option UserActivation)
    (s : State μ lim α) {k : KeyEvent} (typed : types k = true)
    (quiet : k.down = false ∨ s.editor.isSome = true ∧ ∀ t, focused s = some t → t.handlers.onTap = none) :
    others (cfg.during token) s k = {state := s} := by
  have silent : replied (cfg.during token) s k = none := by
    unfold replied
    cases x : focused s with
    | none => rfl
    | some t =>
      simp only [Option.bind_eq_bind,Option.bind_some,
        reply_typed blind token t typed (quiet.imp_right fun q => q.2 t x)]
      cases guard (f := Option) ((!(cfg.during token).secure t.id) = true) <;> rfl
  have still : tab s k = false := by
    simp only [types,Bool.and_eq_true] at typed
    unfold tab
    cases l : k.logical <;> simp [l] at typed ⊢
  unfold others
  simp only [Shortcut.route,resolve_typed deaf token _ typed,still,silent,Bool.false_eq_true,↓reduceIte,Option.map_none]
  cases x : focused s with
  | none => rfl
  | some n =>
    dsimp only
    split
    · rfl
    · rename_i open_
      have none_ : (Scroll.key · k) = fun _ => none := by
        funext at_
        rcases quiet with up | ⟨editor,_⟩
        · simp [Scroll.key,guard,up]
        · have char : ∃ c, k.logical = .character c := by
            simp only [types,Bool.and_eq_true] at typed
            cases l : k.logical <;> simp [l,editor] at typed open_ ⊢
          obtain ⟨c,l⟩ := char
          simp [Scroll.key,l]
      rw [none_,scroll_eq]
      have keep (xs : List (LaidOut μ lim)) : moves s.scrollTo (fun _ => none) xs = s.scrollTo := by
        induction xs with
        | nil => rfl
        | cons x xs ih => simp only [moves,ih,ite_self]
      rw [keep]

/-- Two keys of which one may stand for the other: the same key, or two that type and that no view waits for. -/
def KeyPair (s t : State μ lim α) (k l : KeyEvent) : Prop :=
  k = l ∨ k.down = l.down ∧ types k = true ∧ types l = true ∧ s.free k ∧ t.free l

theorem KeyPair.lifted {s t : State μ lim α} {k l : KeyEvent} (pair : KeyPair s t k l) (same : s.Alike t) :
    (s.lifted k).Alike (t.lifted l) := by
  rcases pair with rfl | ⟨_,_,_,free,free'⟩
  · exact same.lifted k
  · rw [lifted_free free,lifted_free free']; exact same

private theorem lifted_parts (s : State μ lim α) (k : KeyEvent) :
    (s.lifted k).editor = s.editor ∧ focused (s.lifted k) = focused s := by
  unfold State.lifted; split <;> exact ⟨rfl,rfl⟩

private theorem others_pair {r : μ → μ → Prop} (refl : ∀ m, r m m) {cfg : Config μ lim α} (blind : cfg.Blind)
    (deaf : cfg.Deaf) (token : Option UserActivation) {s t : State μ lim α} (same : s.Alike t) {k l : KeyEvent}
    (pair : KeyPair s t k l)
    (quiet : k.down = false ∨ s.editor.isSome = true ∧ ∀ t, focused s = some t → t.handlers.onTap = none) :
    (others (cfg.during token) (s.lifted k) k).Alike r (others (cfg.during token) (t.lifted l) l) := by
  have next := pair.lifted same
  rcases pair with rfl | ⟨down,left,right,_,_⟩
  · exact others_alike refl blind token next k
  · rw [others_typed blind deaf token _ left (by rw [(lifted_parts s k).1,(lifted_parts s k).2]; exact quiet),
      others_typed blind deaf token _ right (by
        rw [(lifted_parts t l).1,(lifted_parts t l).2,← down]
        refine quiet.imp_right fun ⟨editor,tap⟩ => ⟨?_,fun v view => ?_⟩
        · have := same.editor
          cases x : s.editor <;> cases y : t.editor <;> rw [x,y] at this <;> cases this
          · rw [x] at editor; cases editor
          · rfl
        · have views := focused_alike same
          rw [view] at views
          obtain ⟨u,found,eq⟩ := Option.map_eq_some_iff.mp views
          have := congrArg (fun t => (HitTarget.handlers t).onTap) eq
          simp only [HitTarget.veil_handlers,Handlers.veil] at this
          rw [← this,tap u found])]
    exact .quiet next

/-- A new text is told by the ordinary handler, also while a key has a token. -/
theorem Config.Blind.during {cfg : Config μ lim α} (blind : cfg.Blind) (token : Option UserActivation) :
    (cfg.during token).Tells := by
  intro t value
  cases token with
  | none => simp only [Config.during,blind.handler]
  | some x =>
    have same : (cfg.during (some x)).handler t.id (.changed value) = EventDispatch.controls t.id (.changed value) := by
      funext slot
      simp only [Config.during,blind.handler,EventDispatch.controls,tellRow]
      cases slot.node.source.props.command <;> rfl
    unfold EventDispatch.run
    rw [same]

/-- A release. -/
theorem keysUp_alike {r : μ → μ → Prop} (refl : ∀ m, r m m) {cfg : Config μ lim α} (blind : cfg.Blind) (deaf : cfg.Deaf)
    (token : Option UserActivation) {s t : State μ lim α} (same : s.Alike t) {k l : KeyEvent} (pair : KeyPair s t k l)
    (up : k.down = false) (up' : l.down = false) :
    (keys (cfg.during token) s k).Alike r (keys (cfg.during token) t l) := by
  have none_ (s : State μ lim α) {k : KeyEvent} (up : k.down = false) :
      (s.editor.bind fun ed => editKey ed.input k) = none := by
    cases s.editor <;> simp [editKey,up]
  rw [keys_eq,keys_eq,none_ s up,none_ t up']
  exact others_pair refl blind deaf token same pair (.inl up)

/-- The same key for the same public text. -/
theorem keysPublic_alike {r : μ → μ → Prop} (refl : ∀ m, r m m) {cfg : Config μ lim α} (blind : cfg.Blind)
    (token : Option UserActivation) {s t : State μ lim α} (same : s.Alike t) (editor : s.editor = t.editor) (k : KeyEvent) :
    (keys (cfg.during token) s k).Alike r (keys (cfg.during token) t k) := by
  rw [keys_eq,keys_eq,editor]
  split
  · exact changed_same refl (blind.during token) (same.lifted k)
      (by rw [(lifted_parts s k).1,(lifted_parts t k).1,editor]) _ _
  · exact others_alike refl blind token (same.lifted k) k

/-- A key for two alike secrets. -/
theorem keysSecret_alike [Unicode.LineEndsAlone] {r : μ → μ → Prop} (refl : ∀ m, r m m) {cfg : Config μ lim α}
    (blind : cfg.Blind) (deaf : cfg.Deaf) (token : Option UserActivation) {s t : State μ lim α} (same : s.Alike t)
    {k l : KeyEvent} (pair : KeyPair s t k l) {a b : Editor lim} {u v : HitTarget μ lim} (left : s.editor = some a)
    (right : t.editor = some b) (view : focused s = some u) (view' : focused t = some v) (speaks : Speaks lim r u.handlers)
    (tap : u.handlers.onTap = none) (hidden : a.input.secret = true) (own : a.input.history.Lined)
    (own' : b.input.history.Lined)
    (backward : k.logical = .backspace → k.modifiers.alt = false → a.input.composition = none →
      Shape.delete a.input.buffer .deleteBackward = Shape.delete b.input.buffer .deleteBackward)
    (forward : k.logical = .delete → k.modifiers.alt = false → a.input.composition = none →
      Shape.delete a.input.buffer .deleteForward = Shape.delete b.input.buffer .deleteForward) :
    (keys (cfg.during token) s k).Alike r (keys (cfg.during token) t l) := by
  have alike := same.editor
  rw [left,right] at alike
  cases alike with
  | some alike =>
    have twin := key_twin (alike.secret hidden).1 k l (pair.imp_right fun p => ⟨p.1,p.2.1,p.2.2.1⟩) backward forward
    rw [keys_eq,keys_eq,left,right]
    simp only [Option.bind_some,Option.elim_some]
    cases x : editKey a.input k <;> cases y : editKey b.input l <;> rw [x,y] at twin <;> cases twin
    · exact others_pair refl blind deaf token same pair (.inr ⟨by rw [left]; rfl,fun t found => by
        cases view.symm.trans found; exact tap⟩)
    · rename_i twin
      exact changed_alike refl (blind.during token) (pair.lifted same) (by rw [(lifted_parts s k).1,left])
        (by rw [(lifted_parts t l).1,right]) (by rw [(lifted_parts s k).2,view]) (by rw [(lifted_parts t l).2,view'])
        speaks hidden twin (fun _ ok => editKey_lined own (ok ▸ x)) (fun _ ok => editKey_lined own' (ok ▸ y))

/-! ## With dead keys -/

theorem physicalPublic_alike {r : μ → μ → Prop} (refl : ∀ m, r m m) {cfg : Config μ lim α} (blind : cfg.Blind)
    (token : Option UserActivation) {s t : State μ lim α} (same : s.Alike t) (editor : s.editor = t.editor) (k : KeyEvent) :
    (physical (cfg.during token) s k).Alike r (physical (cfg.during token) t k) := by
  unfold physical
  split
  · exact keysPublic_alike refl blind token same editor k
  split
  · rw [← editor]
    refine keysPublic_alike refl blind token (same.typed ?_) rfl k
    cases s.editor with
    | none => exact .none
    | some ed => exact .some (.refl _)
  rw [← editor]
  cases s.editor with
  | none => exact .quiet same
  | some ed => exact changed_same refl (blind.during token) (same.typed (.some (.refl _))) rfl _ _

theorem physicalSecret_alike [Unicode.LineEndsAlone] {r : μ → μ → Prop} (refl : ∀ m, r m m) {cfg : Config μ lim α}
    (blind : cfg.Blind) (deaf : cfg.Deaf) (token : Option UserActivation) {s t : State μ lim α} (same : s.Alike t)
    {k l : KeyEvent} (key : KeyAlike s t k l) (down : k.down = true) {a b : Editor lim} {u v : HitTarget μ lim}
    (does : PressAlike a b k l) (left : s.editor = some a) (right : t.editor = some b) (view : focused s = some u)
    (view' : focused t = some v) (speaks : Speaks lim r u.handlers) (tap : u.handlers.onTap = none)
    (hidden : a.input.secret = true) (own : a.input.history.Lined) (own' : b.input.history.Lined) :
    (physical (cfg.during token) s k).Alike r (physical (cfg.during token) t l) := by
  have pair : KeyPair s t k l := key.other.imp_right fun p => ⟨key.down,p⟩
  have alike := same.editor
  rw [left,right] at alike
  have ended (e : Editor lim) : e.endLocal.input.secret = e.input.secret ∧ e.endLocal.input.history = e.input.history := by
    unfold Editor.endLocal; split <;> exact ⟨rfl,rfl⟩
  have buffer (e : Editor lim) : e.endLocal.input.buffer = e.input.buffer := congrArg EditHistory.current (ended e).2
  cases alike with
  | some alike =>
    unfold physical
    rw [← key.down,← key.part,down,left,right]
    simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte,Option.map_some]
    by_cases plain : k.composition = .plain
    · simp only [plain,beq_self_eq_true,↓reduceIte]
      refine keysSecret_alike refl blind deaf token (same.typed (.some alike.endLocal)) pair rfl rfl view view' speaks tap
        ((ended a).1.trans hidden) ((ended a).2 ▸ own) ((ended b).2 ▸ own') ?_ ?_
      · rw [buffer,buffer]; exact does.backward plain
      · rw [buffer,buffer]; exact does.forward plain
    · simp only [beq_iff_eq,plain,↓reduceIte]
      have step := does.dead plain
      have twin := step.twin (alike.secret hidden).1
      have line := fun i ok => a.composition_lined own k (input := i) ok
      have line' := fun i ok => b.composition_lined own' l (input := i) ok
      have next {c d : Editor lim} (h : c.Alike d) (hid : c.input.secret = true) :
          Editor.Alike {c with compose := (a.composition k).state} {d with compose := (b.composition l).state} :=
        ⟨h.owner,h.hidden,h.stale,fun no => (by rw [show c.input.secret = false from no] at hid; cases hid),
          fun _ => ⟨(h.secret hid).1,step.idle⟩⟩
      have both : (a.composition k).state = .idle ↔ (b.composition l).state = .idle := by
        have := step.idle
        constructor <;> intro h <;> simpa [h] using this
      by_cases idle : (a.composition k).state = .idle
      · simp only [idle,both.mp idle,↓reduceIte] at next ⊢
        exact changed_alike refl (blind.during token) (same.typed (.some (next alike.endLocal ((ended a).1.trans hidden))))
          rfl rfl view view' speaks ((ended a).1.trans hidden) twin.endLocal line line'
      · simp only [idle,mt both.mpr idle,↓reduceIte]
        exact changed_alike refl (blind.during token) (same.typed (.some (next alike hidden)))
          rfl rfl view view' speaks hidden twin line line'

/-! ## The keys of the clipboard -/

theorem concealed_alike {t u : HitTarget μ lim} (same : t.veil = u.veil) : concealed t = concealed u := hides_alike same

/-- **Copy, cut and paste.** A password field gives nothing to the clipboard, and its paste asks in the same way. -/
theorem fieldAnswer_alike {r : μ → μ → Prop} (refl : ∀ m, r m m) {cfg : Config μ lim α} (tells : cfg.Tells)
    (token : Option UserActivation) (held : Bool) {s t : State μ lim α} (same : s.Alike t) {f g : LiveField μ lim}
    (fields : LiveAlike f g) (action : TextField.Action) :
    (fieldAnswer cfg token held s f action).Alike r (fieldAnswer cfg token held t g action) := by
  have conceal := concealed_alike fields.target
  have asked : (s.ask f.owner).Alike (t.ask f.owner) := by
    unfold State.ask
    rw [same.part (·.tickets)]
    exact {same with rest := congrArg (fun u : State μ lim α =>
      {u with pasting := some ⟨t.tickets,f.owner⟩,tickets := t.tickets+1}) same.rest}
  have waits : s.pasting.isSome = t.pasting.isSome := same.part (·.pasting.isSome)
  have composing := fields.composing
  obtain ⟨u,o,x⟩ := f
  obtain ⟨v,o',y⟩ := g
  cases (show o = o' from fields.owner)
  have views : u.veil = v.veil := fields.target
  have public_ (x : FieldText lim) : (fieldAnswer cfg token held s ⟨u,o,x⟩ action).Alike r
      (fieldAnswer cfg token held t ⟨v,o,x⟩ action) := by
    have secret : LiveField.secret ⟨u,o,x⟩ = LiveField.secret ⟨v,o,x⟩ := by
      simp only [LiveField.secret,show concealed u = concealed v from conceal]
    unfold fieldAnswer
    simp only [secret,← waits]
    split
    · split
      · exact .quiet (same.setField o _)
      · exact .quiet same
    split
    · split
      · exact .quiet same
      · rw [same.part (·.tickets)]; exact .quiet asked
    split
    · exact .quiet same
    split
    · exact .quiet same
    · split
      · exact .quiet same
      · refine ⟨same.setField o _,?_,rfl,rfl⟩
        dsimp only
        split
        · exact ⟨rfl,fun _ _ _ no => by cases no⟩
        · rw [tells,tells]
          exact told_alike views fun _ _ => refl _
    · exact .quiet same
  rcases fields.text with ⟨a,b,rfl,rfl,alike⟩ | ⟨e,rfl,rfl⟩
  · cases hidden : a.input.secret with
    | false => cases alike.plain hidden; exact public_ _
    | true =>
      have dead : (FieldText.line a).dead = (FieldText.line b).dead := by
        simp only [FieldText.dead,bne,(alike.secret hidden).2]
      unfold fieldAnswer
      simp only [LiveField.secret,← alike.hidden,hidden,Bool.or_true,Bool.true_or,↓reduceIte,← waits] at composing ⊢
      rw [← composing]
      split
      · rw [dead]
        split
        · exact .quiet (same.typed (.some alike.endLocal))
        · exact .quiet same
      split
      · split
        · exact .quiet same
        · rw [same.part (·.tickets)]; exact .quiet asked
      · exact .quiet same
  · exact public_ _

/-! ## The whole key -/

/-- A key press ends a drop that waits only if it is Escape. -/
theorem receive_key (cfg : Config μ lim α) (s : State μ lim α) (k : KeyEvent) :
    receive cfg s ⟨.key k,false⟩ =
      routeEvent cfg {s with transfer := if k.down && k.logical == .escape then none else carried cfg s} ⟨.key k,false⟩ := by
  have same (none_ : s.transfer = none) : ({s with transfer := none} : State μ lim α) = s := by
    obtain ⟨⟩ := s; cases none_; rfl
  have step (c : Grab.Context μ lim) : DragDrop.step c (acceptsDrop cfg c) s.grab s.transfer ⟨.key k,false⟩ =
      (if k.down && k.logical == .escape then none else DragDrop.repair c s.grab s.transfer,none) := by
    unfold DragDrop.step
    cases DragDrop.repair c s.grab s.transfer with
    | none => simp
    | some d =>
      change (if (k.down && k.logical == .escape) = true then _ else _) = _
      split <;> rfl
  unfold receive carried
  simp only [Id.run,pure]
  cases waits : s.transfer with
  | none =>
    have : ((context cfg s).bind fun c => DragDrop.repair c s.grab none) = none := by cases context cfg s <;> rfl
    simp only [Option.isNone_none,↓reduceIte,this,ite_self,same waits]
  | some d =>
    simp only [Option.isNone_some,Bool.false_eq_true,↓reduceIte]
    cases context cfg s with
    | none => simp only [Option.bind_none,ite_self]
    | some c =>
      simp only [Option.bind_some,transferEvent]
      rw [← waits,step]
      rfl

/-- What the router does with a key. -/
theorem routeEvent_key (cfg : Config μ lim α) (s : State μ lim α) (k : KeyEvent) : routeEvent cfg s ⟨.key k,false⟩ =
    if (multilineInput cfg s ⟨.key k,false⟩).1 then (multilineInput cfg s ⟨.key k,false⟩).2
    else physical cfg (multilineInput cfg s ⟨.key k,false⟩).2.state k := by
  simp only [routeEvent,RawEvent.resets,Bool.false_eq_true,↓reduceIte]

/-- An event for a field of several lines leaves the text of one line. -/
theorem multiline_kept (cfg : Config μ lim α) (s : State μ lim α) (e : Event) :
    (multilineInput cfg s e).2.state.editor = s.editor ∧ (multilineInput cfg s e).2.state.keyboard = s.keyboard := by
  simp only [multilineInput,Id.run,pure]
  repeat' split
  all_goals exact ⟨rfl,rfl⟩

-- A field of several lines does the same with every release.
private theorem multiline_up (cfg : Config μ lim α) (s : State μ lim α) {k l : KeyEvent} (up : k.down = false)
    (up' : l.down = false) : multilineInput cfg s ⟨.key k,false⟩ = multilineInput cfg s ⟨.key l,false⟩ ∧
      (multilineInput cfg s ⟨.key k,false⟩).1 = false := by
  have quiet {k : KeyEvent} (up : k.down = false) (ed : EditorInput.State lim) (l : EditorLayout lim) (n : Nat) (o : Point)
      (z : Size) (d : Option Bidi.Direction) : ed.handle l n o z ⟨.key k,false⟩ d = .ok (ed,false) := by
    simp [EditorInput.State.handle,EditorInput.State.key,RawEvent.resets,up,pure,Except.pure]
  simp only [multilineInput,Id.run,pure,quiet up,quiet up']
  refine ⟨trivial,?_⟩
  repeat' split
  all_goals rfl

/-- One text has the keyboard, and it is no field of several lines. -/
private theorem multiline_none (cfg : Config μ lim α) {s : State μ lim α} {f : LiveField μ lim} {ed : Editor lim}
    (live : s.liveField = some f) (line : f.text = .line ed) (e : Event) : multilineInput cfg s e = (false,{state := s}) := by
  obtain ⟨view,_,owner,many,_⟩ := line_live live line
  simp only [multilineInput,Id.run,pure,view,owner,many]
  split
  · rfl
  · split <;> rfl

/-- **One key** after those of the clipboard. -/
theorem routeKey_alike [Unicode.LineEndsAlone] {r : μ → μ → Prop} (refl : ∀ m, r m m) {cfg : Config μ lim α}
    (blind : cfg.Blind) (deaf : cfg.Deaf) (token : Option UserActivation) {s t : State μ lim α} (same : s.Alike t)
    (left : s.Every (Speaks lim r)) (right : t.Every (Speaks lim r)) (seated : s.Seated) (fielded : s.Fielded)
    {k l : KeyEvent} (keys : EventAlike s t (.key k) (.key l)) :
    (routeEvent (cfg.during token) s ⟨.key k,false⟩).Alike r (routeEvent (cfg.during token) t ⟨.key l,false⟩) := by
  have up_ (pair : KeyPair s t k l) (up : k.down = false) (up' : l.down = false) :
      (routeEvent (cfg.during token) s ⟨.key k,false⟩).Alike r (routeEvent (cfg.during token) t ⟨.key l,false⟩) := by
    obtain ⟨eq,quiet⟩ := multiline_up (cfg.during token) t up' up
    have next := (multiline_alike refl (blind.during token) same ⟨.key k,false⟩ none)
    rw [eq] at quiet
    rw [routeEvent_key,routeEvent_key,eq,next.1,quiet]
    simp only [Bool.false_eq_true,↓reduceIte,physical,up,up',Bool.not_false]
    refine keysUp_alike refl blind deaf token next.2.state (pair.imp_right fun p => ⟨p.1,p.2.1,p.2.2.1,?_,?_⟩) up up'
    · intro i held; exact p.2.2.2.1 i (by rw [← held]; exact (multiline_kept ..).2.symm)
    · intro i held; exact p.2.2.2.2 i (by rw [← held]; exact (multiline_kept ..).2.symm)
  have press_ {a b : Editor lim} (field : s.secretField = some a) (field' : t.secretField = some b)
      (key : KeyAlike s t k l) (does : PressAlike a b k l) :
      (routeEvent (cfg.during token) s ⟨.key k,false⟩).Alike r (routeEvent (cfg.during token) t ⟨.key l,false⟩) := by
    cases down : k.down with
    | false => exact up_ (key.other.imp_right fun p => ⟨key.down,p⟩) down (key.down ▸ down)
    | true =>
      obtain ⟨f,live,line,hidden⟩ := secret_live field
      obtain ⟨g,live',line',_⟩ := secret_live field'
      obtain ⟨view,_,_,_,here⟩ := line_live live line
      obtain ⟨view',_,_,_,here'⟩ := line_live live' line'
      rw [routeEvent_key,routeEvent_key,multiline_none _ live line,multiline_none _ live' line']
      exact physicalSecret_alike refl blind deaf token same key down does here here' view view'
        (live_every left live _ (.head _)) (fielded.field (by rw [field]; rfl) _ view) hidden
        (left.2.2.2.2.2.2 a here) (right.2.2.2.2.2.2 b here')
  cases keys with
  | same _ elsewhere =>
    have public_ : s.secretField = none := elsewhere.elim id fun no => absurd rfl ((no .cancel).2 k)
    have editor : s.editor = t.editor := by
      have pair := same.editor
      cases p : s.editor <;> cases q : t.editor <;> rw [p,q] at pair <;> cases pair
      rename_i c d alike
      obtain ⟨f,live,line⟩ := seated.live p (fielded.one (by rw [p]; rfl))
      cases secret : c.input.secret with
      | false => rw [alike.plain secret]
      | true => simp [State.secretField,live,line,secret] at public_
    have next := multiline_alike refl (blind.during token) same ⟨.key k,false⟩ none
    rw [routeEvent_key,routeEvent_key,← next.1]
    split
    · exact next.2
    · exact physicalPublic_alike refl blind token next.2.state
        (by rw [(multiline_kept ..).1,(multiline_kept ..).1,editor]) k
  | release key up => exact up_ (key.other.imp_right fun p => ⟨key.down,p⟩) up (key.down ▸ up)
  | press field field' key does => exact press_ field field' key does

/-- Alike routes have the same clipboard keys, and a key that types is none. -/
private theorem answer_key (cfg : Config μ lim α) (token : Option UserActivation) (s : State μ lim α) (k : KeyEvent) :
    answer cfg token s ⟨.key k,false⟩ = match fieldChord k,s.liveField with
      | some action,some f => fieldAnswer cfg token k.repeat s f action
      | _,_ => receive cfg s ⟨.key k,false⟩ := by
  unfold answer fieldKey
  simp only [Bool.false_eq_true,↓reduceIte]
  cases fieldChord k <;> cases s.liveField <;> rfl

private theorem typed_chord {k : KeyEvent} (typed : types k = true) : fieldChord k = none := by
  simp only [types,Bool.and_eq_true,Bool.not_eq_true'] at typed
  unfold fieldChord TextField.shortcut
  split
  · simp [typed.1.1.1,typed.1.2,guard]
  · rfl

private theorem typed_escape {k : KeyEvent} (typed : types k = true) : (k.down && k.logical == .escape) = false := by
  simp only [types,Bool.and_eq_true] at typed
  cases l : k.logical <;> simp [l] at typed ⊢

/-- The two keys are the same, or both type a character. -/
theorem EventAlike.pair {s t : State μ lim α} {k l : KeyEvent} (keys : EventAlike s t (.key k) (.key l)) :
    k = l ∨ k.down = l.down ∧ k.repeat = l.repeat ∧ types k = true ∧ types l = true := by
  cases keys with
  | same => exact .inl rfl
  | release key => exact key.other.imp_right fun p => ⟨key.down,key.again,p.1,p.2.1⟩
  | press _ _ key => exact key.other.imp_right fun p => ⟨key.down,key.again,p.1,p.2.1⟩

/-- Both issue a token for the program or neither does. -/
theorem EventAlike.observed {s t : State μ lim α} {k l : KeyEvent} (keys : EventAlike s t (.key k) (.key l))
    (a : Activation.State) : a.observe ⟨.key k,false⟩ = a.observe ⟨.key l,false⟩ := by
  rcases keys.pair with rfl | ⟨down,again,_⟩
  · rfl
  · simp only [Activation.State.observe,Activation.genuine,down,again]
    rfl

/-- The same pair of keys at another time. -/
theorem EventAlike.at_ {s t : State μ lim α} {e f : RawEvent} (event : EventAlike s t e f) (v w : Validator.State)
    (a b : Activation.State) :
    EventAlike {s with stream := v,activation := a} {t with stream := w,activation := b} e f := by
  cases event with
  | same _ elsewhere => exact .same _ elsewhere
  | release key up => exact .release ⟨key.down,key.again,key.part,key.other⟩ up
  | press field field' key does => exact .press field field' ⟨key.down,key.again,key.part,key.other⟩ does
  | text field field' does => exact .text field field' does

/-- **`Route.answer` for a key**: a clipboard key of the live field, or the ordinary way. -/
theorem answerKey_alike [Unicode.LineEndsAlone] {r : μ → μ → Prop} (refl : ∀ m, r m m) {cfg : Config μ lim α}
    (blind : cfg.Blind) (deaf : cfg.Deaf) {s t : State μ lim α} (same : s.Alike t) (left : s.Every (Speaks lim r))
    (right : t.Every (Speaks lim r)) (seated : s.Seated) (fielded : s.Fielded) (token : Option UserActivation) {k l : KeyEvent}
    (keys : EventAlike s t (.key k) (.key l)) :
    (answer (cfg.during token) token s ⟨.key k,false⟩).Alike r (answer (cfg.during token) token t ⟨.key l,false⟩) := by
  have pair := keys.pair
  rw [answer_key,answer_key]
  have rest : (receive (cfg.during token) s ⟨.key k,false⟩).Alike r (receive (cfg.during token) t ⟨.key l,false⟩) := by
    have escape : (k.down && k.logical == .escape) = (l.down && l.logical == .escape) := by
      rcases pair with rfl | ⟨_,_,typed,typed'⟩
      · rfl
      · rw [typed_escape typed,typed_escape typed']
    have kept : carried (cfg.during token) s = carried (cfg.during token) t := carried_alike blind same
    rw [receive_key,receive_key,← escape,← kept]
    generalize (if (k.down && k.logical == .escape) = true then none else carried (cfg.during token) s) = drop
    refine routeKey_alike refl blind deaf token (same.carry drop) left right seated
      ⟨fielded.one,fielded.field⟩ ?_
    cases keys with
    | same _ elsewhere => exact .same _ elsewhere
    | release key up => exact .release ⟨key.down,key.again,key.part,key.other⟩ up
    | press field field' key does => exact .press field field' ⟨key.down,key.again,key.part,key.other⟩ does
  have live := live_alike same
  rcases pair with rfl | ⟨_,_,typed,typed'⟩
  · cases fieldChord k with
    | none => exact rest
    | some action =>
      cases x : s.liveField <;> cases y : t.liveField <;> rw [x,y] at live <;> cases live
      · exact rest
      · rename_i fields
        exact fieldAnswer_alike refl (blind.during token) token k.repeat same fields action
  · rw [typed_chord typed,typed_chord typed']
    exact rest

/-- **`Route.native` for a key.** -/
theorem nativeKey_alike [Unicode.LineEndsAlone] {r : μ → μ → Prop} (refl : ∀ m, r m m) {cfg : Config μ lim α}
    (blind : cfg.Blind) (deaf : cfg.Deaf) {s t : State μ lim α} (same : s.Alike t) (left : s.Every (Speaks lim r))
    (right : t.Every (Speaks lim r)) (seated : s.Seated) (fielded : s.Fielded) (now : Instant) {k l : KeyEvent}
    (keys : EventAlike s t (.key k) (.key l)) : (native cfg s now (.key k)).Alike r (native cfg t now (.key l)) := by
  have lets (v : Validator.State) (k : KeyEvent) : Lets lim v (.key k) := ⟨rfl,rfl,fun no => by cases no⟩
  refine native_alike same now (lets _ k) (lets _ l) keys.observed (fun _ => rfl) rfl ?_ ?_
  · rw [deaf.subscriptions,deaf.subscriptions]
    exact ⟨rfl,fun _ _ _ no => by cases no⟩
  · have clock : s.activation = t.activation := same.part (·.activation)
    have ticked := same.at_ (s.activation.tick lim now)
    rw [← clock]
    exact answerKey_alike refl blind deaf ticked left right seated ⟨fielded.one,fielded.field⟩ _
      (keys.at_ s.stream t.stream (s.activation.tick lim now) (s.activation.tick lim now))

/-- **`Route.refusedCut`.** Only a public text can be cut, so both runs refuse the same text. -/
theorem refusedCut_alike {r : μ → μ → Prop} (refl : ∀ m, r m m) (cfg : Config μ lim α) {s t : State μ lim α}
    (same : s.Alike t) (now : Instant) (k : KeyEvent) {f g : LiveField μ lim} (hit : cutTarget? s k = some f)
    (hit' : cutTarget? t k = some g) : (refusedCut cfg s now k f hit).Alike r (refusedCut cfg t now k g hit') := by
  have clock : s.activation = t.activation := same.part (·.activation)
  have stream : s.stream = t.stream := same.part (·.stream)
  have live := live_alike same
  have found {s : State μ lim α} {f : LiveField μ lim} (hit : cutTarget? s k = some f) :
      s.liveField = some f ∧ f.secret = false := by
    unfold cutTarget? at hit
    split at hit
    · obtain ⟨live,test⟩ := Option.filter_eq_some_iff.mp hit
      simp only [Bool.and_eq_true,Bool.not_eq_true'] at test
      exact ⟨live,test.1.2⟩
    · cases hit
  rw [(found hit).1,(found hit').1] at live
  have text : f.text = g.text := by
    cases live with
    | some fields =>
      rcases fields.text with ⟨a,b,l,m,alike⟩ | ⟨e,l,m⟩
      · have plain := (found hit).2
        simp only [LiveField.secret,l,Bool.or_eq_false_iff] at plain
        rw [l,m,alike.plain plain.2]
      · rw [l,m]
  unfold refusedCut unheard
  rw [text,clock,stream]
  dsimp only
  refine ⟨{same with rest := congrArg (fun u : State μ lim α =>
    {u with activation := ((t.activation.tick lim now).observe ⟨.key k,false⟩).1
            stream := (Validator.run lim t.stream [.key k]).state}) same.rest},?_,rfl,rfl⟩
  exact .refl (fun _ => ⟨refl _,rfl⟩) _

/-- Alike routes agree on whether a cut can be refused. -/
theorem cutTarget_alike {s t : State μ lim α} (same : s.Alike t) (k : KeyEvent) :
    (cutTarget? s k).isSome = (cutTarget? t k).isSome := by
  have live := live_alike same
  unfold cutTarget?
  split
  · cases x : s.liveField <;> cases y : t.liveField <;> rw [x,y] at live <;> cases live
    rename_i f g fields
    have test : (!f.text.composing && !f.secret && !f.text.collapsed) =
        (!g.text.composing && !g.secret && !g.text.collapsed) := by
      rw [fields.composing]
      simp only [LiveField.secret,concealed_alike fields.target]
      rcases fields.text with ⟨a,b,l,m,alike⟩ | ⟨e,l,m⟩
      · rw [l,m]
        dsimp only
        rw [← alike.hidden]
        cases hidden : a.input.secret with
        | false => rw [alike.plain hidden]
        | true => simp
      · rw [l,m]
    simp only [Option.filter,test]
    split <;> rfl
  · rfl

end LeanGtk.Route
