import LeanGtk.App.LoginRelation
import LeanGtk.App.SecretPairs

/-! # What the router does in two runs of the sign-in program (Plan.md §4.9 X-6, §4.11 C-5, review/PLAN.md §4b.route)

Two routes are alike if they differ in the characters of a secret alone (`State.Alike`). Here every public function of
`App/Route.lean` gets one lemma, `…_alike`, in the file for its class of events. This file has what they share. From
alike routes and related inputs the function makes alike routes. The same errors are reported, the clipboard is asked for
the same, and the program gets the same number of messages, which differ in the secret alone (`Output.Alike`).

What the lemmas need besides `State.Alike`:

* **`Speaks`** for each view that is kept. If a view takes text, two texts for which a field shows the same number of
  characters give related messages. In the sign-in program only the password field takes text (`Login.Held`).
* **`State.Every`** for both routes. Its last part says that the text of the editor has no line end, so that what is shown
  can be read from the text itself.
* **`Config.Blind`**: the settings look at no private text. `Login.Quiet` gives it.
* **`State.Seated`** where an editor must not stay behind without the keyboard.

`Output.events` is not compared. The events have the keys and texts of the input, and the relation on inputs is about them.

No running code uses this module.
-/

namespace LeanGtk.Route

variable {μ α : Type} {lim : Limits}

/-- The settings look at no private text. The parts are those that the lemmas below use. -/
structure Config.Blind (cfg : Config μ lim α) : Prop where
  handler : cfg.handler = EventDispatch.controls
  keyReply : cfg.keyReply = EventDispatch.widgetReply
  clear : ∀ (root : LaidOut μ lim) id, cfg.clear root.veil id = cfg.clear root id
  accept : ∀ v : Retained μ, cfg.accept (v.veil lim) = cfg.accept v

/-- A new text is told by the ordinary handler. While one event is handled, the settings have another one, with a token
for the taps (`Config.during`), and this holds for both. -/
def Config.Tells (cfg : Config μ lim α) : Prop := ∀ (t : HitTarget μ lim) (value : String),
  EventDispatch.run t (.changed value) cfg.handler = EventDispatch.run t (.changed value)

theorem Config.Blind.tells {cfg : Config μ lim α} (blind : cfg.Blind) : cfg.Tells := fun _ _ => by rw [blind.handler]

/-- What a view says about a text depends, up to `r`, on the number of characters that a field shows for it. -/
def Speaks (lim : Limits) (r : μ → μ → Prop) (h : Handlers μ) : Prop :=
  ∀ f, h.onChange = some f → ∀ x y n, opened lim x = some n → opened lim y = some n → r (f x) (f y)

/-- **Two outputs that nobody can tell apart**, up to the relation `r` of messages. -/
structure Output.Alike (r : μ → μ → Prop) (x y : Output μ lim α) : Prop where
  state : x.state.Alike y.state
  emissions : Pairs (fun a b => r a.1 b.1 ∧ a.2 = b.2) x.emissions y.emissions
  errors : x.errors = y.errors
  clips : x.clips = y.clips

/-- **What does not look at the private text is equal in alike views.** -/
theorem _root_.LeanGtk.HitTarget.veil_part {t u : HitTarget μ lim} (same : t.veil = u.veil) {β : Type} (f : HitTarget μ lim → β)
    (public_ : ∀ t, f t.veil = f t) : f t = f u := by rw [← public_ t,same,public_]

/-- The row of a command gets its message with a token, whatever private text it has. -/
theorem tellRow_cover (g : String → String) (token : Option UserActivation) (a : ChosenCommands μ) (n : LaidOut μ lim) :
    tellRow token a (n.cover g) = (tellRow token a n).cover g := by
  unfold tellRow
  rw [LaidOut.cover_source,Retained.cover_props]
  cases n.source.props.command with
  | none => rfl
  | some ref => simp only [LaidOut.cover_eq,Retained.cover_eq,Handlers.cover]

/-! ## Parts that hold no secret -/

section
variable {a b : State μ lim α}

/-- Any part that is not named in `State.Alike` is equal. -/
theorem State.Alike.part (same : a.Alike b) {β : Type} (f : State μ lim α → β) (public_ : ∀ s, f s.bare = f s := by intro; rfl) :
    f a = f b := by rw [← public_ a,same.rest,public_]

/-- Forget the paste that waits. -/
theorem State.Alike.answered (same : a.Alike b) :
    ({a with pasting := none} : State μ lim α).Alike {b with pasting := none} :=
  {same with rest := congrArg (fun s : State μ lim α => {s with pasting := none}) same.rest}

/-- Another text in the field of one line. -/
theorem State.Alike.typed (same : a.Alike b) {c d : Option (Editor lim)} (editor : Option.Rel Editor.Alike c d) :
    ({a with editor := c} : State μ lim α).Alike {b with editor := d} := {same with editor,rest := same.rest}

theorem Output.Alike.quiet {r : μ → μ → Prop} (same : a.Alike b) {errors : List Error} {clips : List Clip} :
    ({state := a,errors,clips} : Output μ lim α).Alike r {state := b,errors,clips} :=
  ⟨same,⟨rfl,fun _ _ _ no => by cases no⟩,rfl,rfl⟩

end

/-! ## What a field says -/

/-- The number of characters that a field shows for the text of an editor of one line. -/
theorem opened_editor {b : TextBuffer lim} (line : Lined b.text) : opened lim b.text = some b.length := by
  have fits := b.bytes_le
  simp only [opened,line.singleLine,TextBuffer.ofString,fits,↓reduceDIte,Except.toOption,Option.map_some,
    TextBuffer.length,b.segmented]

/-- **An edit is told in both runs or in neither**, by a message for each that `r` relates. -/
theorem told_alike {r : μ → μ → Prop} {t u : HitTarget μ lim} (same : t.veil = u.veil) {x y : String}
    (says : ∀ f, t.handlers.onChange = some f → r (f x) (f y)) :
    Pairs (fun a b => r a.1 b.1 ∧ a.2 = b.2) (EventDispatch.emissions (EventDispatch.run t (.changed x)))
      (EventDispatch.emissions (EventDispatch.run u (.changed y))) := by
  have sound : EventDispatch.soundPath t = EventDispatch.soundPath u := by
    rw [← t.soundPath_veil,same,u.soundPath_veil]
  have change : t.handlers.onChange = u.handlers.onChange := by
    have := congrArg (fun t => (HitTarget.handlers t).onChange) same
    simpa [Handlers.veil] using this
  rw [EventDispatch.changed_emissions,EventDispatch.changed_emissions,sound,← change]
  split
  · cases has : t.handlers.onChange with
    | none => exact ⟨rfl,fun _ _ _ no => by cases no⟩
    | some f =>
      refine ⟨rfl,fun i p q left right => ?_⟩
      cases i with
      | zero => cases left; cases right; exact ⟨says f has,rfl⟩
      | succ => cases left
  · exact ⟨rfl,fun _ _ _ no => by cases no⟩

/-- Two editors that look the same say related things in their views. -/
theorem Editor.Alike.says {r : μ → μ → Prop} (refl : ∀ m, r m m) {h : Handlers μ} (speaks : Speaks lim r h)
    {c d : Editor lim} (same : c.Alike d) (left : c.input.history.Lined) (right : d.input.history.Lined) :
    ∀ f, h.onChange = some f → r (f c.input.buffer.text) (f d.input.buffer.text) := by
  intro f has
  cases hidden : c.input.secret with
  | false => rw [same.plain hidden]; exact refl _
  | true =>
    have count : c.input.buffer.length = d.input.buffer.length :=
      congrArg (fun o => o.current.count) (same.secret hidden).1.outline
    exact speaks f has _ _ _ (opened_editor left.current) (count ▸ opened_editor right.current)

/-! ## The field with the keyboard -/

/-- Both fields have unfinished text or neither. -/
theorem LiveAlike.composing {f g : LiveField μ lim} (same : LiveAlike f g) : f.text.composing = g.text.composing := by
  rcases same.text with ⟨c,d,l,r,alike⟩ | ⟨e,l,r⟩
  · rw [l,r]
    cases hidden : c.input.secret with
    | false => rw [alike.plain hidden]
    | true =>
      obtain ⟨text,idle⟩ := alike.secret hidden
      simp only [FieldText.composing,text.composing,bne,idle]
  · rw [l,r]

/-- The same new text in the same field. -/
theorem State.Alike.setField {a b : State μ lim α} (same : a.Alike b) (o : Lifecycle.Owner) (n : FieldText lim) :
    (a.setField o n).Alike (b.setField o n) := by
  cases n with
  | line ed => exact same.typed (.some (.refl ed))
  | area ed =>
    exact {same with
      rest := congrArg (fun s : State μ lim α => {s with multiline := s.multiline.set o ed}) same.rest}

/-- What is known about a route whose keyboard is in a field of one line. -/
theorem line_live {s : State μ lim α} {f : LiveField μ lim} {ed : Editor lim} (live : s.liveField = some f)
    (line : f.text = .line ed) : focused s = some f.target ∧ s.focus = some f.target.id ∧
      Lifecycle.owner? s.session f.target.id = some f.owner ∧ s.multiline.lookup f.owner = none ∧ s.editor = some ed := by
  unfold State.liveField at live
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at live
  obtain ⟨t,view,o,owner,live⟩ := live
  have focus : s.focus = some t.id := by
    unfold focused at view
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at view
    obtain ⟨i,at_,_,_,found⟩ := view
    have := List.find?_some found
    simp only [Bool.and_eq_true,beq_iff_eq] at this
    rw [at_,this.1]
  cases many : s.multiline.lookup o with
  | some e => rw [many] at live; cases live; cases line
  | none =>
    rw [many] at live
    simp only [Option.pure_def,Option.bind_eq_some_iff,Option.some.injEq] at live
    obtain ⟨e,here,rfl⟩ := live
    cases line
    exact ⟨view,focus,owner,many,here⟩

/-- If a password field has the keyboard, its editor is that of the live field. -/
theorem secret_live {s : State μ lim α} {e : Editor lim} (h : s.secretField = some e) :
    ∃ f, s.liveField = some f ∧ f.text = .line e ∧ e.input.secret = true := by
  obtain ⟨f,live,h⟩ := Option.bind_eq_some_iff.mp h
  cases text : f.text with
  | area e => rw [text] at h; cases h
  | line e =>
    rw [text] at h
    dsimp only at h
    split at h
    · cases h; exact ⟨f,live,text,by assumption⟩
    · cases h

/-- **An edit of two alike secrets.** -/
theorem changed_alike {r : μ → μ → Prop} (refl : ∀ m, r m m) {cfg : Config μ lim α} (tells : cfg.Tells)
    {s t : State μ lim α} (same : s.Alike t) {c d : Editor lim} {u v : HitTarget μ lim}
    (left : s.editor = some c) (right : t.editor = some d) (view : focused s = some u) (view' : focused t = some v)
    (speaks : Speaks lim r u.handlers) (hidden : c.input.secret = true) {act act' : TextInput.Act}
    {x y : Result (TextInput lim)} (twin : Twin c.input d.input act act' x y)
    (line : ∀ i, x = .ok i → i.history.Lined) (line' : ∀ i, y = .ok i → i.history.Lined) :
    (changed cfg s act x).Alike r (changed cfg t act' y) := by
  have pair := same.editor
  rw [left,right] at pair
  cases pair with
  | some alike =>
    rcases changed_pair cfg left right view view' hidden alike twin with ⟨e,p,q⟩ | ⟨m,n,ok,ok',next,silent,p,q⟩ <;> rw [p,q]
    · exact .quiet same
    · refine ⟨same.typed (.some next),?_,rfl,rfl⟩
      cases silent with
      | true => exact ⟨rfl,fun _ _ _ no => by cases no⟩
      | false =>
        have views := focused_alike same
        rw [view,view'] at views
        rw [tells,tells]
        exact told_alike (Option.some.inj views) (next.says refl speaks (line m ok) (line' n ok'))

/-- **The same edit of the same public text**, or of no text at all. -/
theorem changed_same {r : μ → μ → Prop} (refl : ∀ m, r m m) {cfg : Config μ lim α} (tells : cfg.Tells)
    {s t : State μ lim α} (same : s.Alike t) (editor : s.editor = t.editor) (act : TextInput.Act)
    (x : Result (TextInput lim)) : (changed cfg s act x).Alike r (changed cfg t act x) := by
  have views := focused_alike same
  unfold changed
  rw [← editor]
  cases s.editor.elim x (·.input.guarded act x) with
  | error e => exact .quiet same
  | ok input =>
    cases ed : s.editor with
    | none => exact .quiet same
    | some ed =>
      cases p : focused s <;> cases q : focused t <;> rw [p,q] at views <;>
        simp only [Option.map_none,Option.map_some,Option.some.injEq,reduceCtorEq] at views
      · exact .quiet same
      · refine ⟨same.typed (.some (.refl _)),?_,rfl,rfl⟩
        dsimp only
        split
        · exact ⟨rfl,fun _ _ _ no => by cases no⟩
        · rw [tells,tells]
          exact told_alike views fun _ _ => refl _

/-- Another list of texts of several lines. -/
theorem State.Alike.many {s t : State μ lim α} (same : s.Alike t) (e : Editors lim) :
    ({s with multiline := e} : State μ lim α).Alike {t with multiline := e} :=
  {same with rest := congrArg (fun u : State μ lim α => {u with multiline := e}) same.rest}

/-- **The same event for a field of several lines.** Its text is public. -/
theorem multiline_alike {r : μ → μ → Prop} (refl : ∀ m, r m m) {cfg : Config μ lim α} (tells : cfg.Tells)
    {s t : State μ lim α} (same : s.Alike t) (e : Event) (o : Option Lifecycle.Owner) :
    (multilineInput cfg s e o).1 = (multilineInput cfg t e o).1 ∧
      (multilineInput cfg s e o).2.Alike r (multilineInput cfg t e o).2 := by
  have views := focused_alike same
  have many : s.multiline = t.multiline := same.part (·.multiline)
  have clock : t.activation.now = s.activation.now := (same.part (·.activation.now)).symm
  simp only [multilineInput,Id.run,pure,← many,clock,tells _]
  split
  · exact ⟨rfl,.quiet same⟩
  cases p : focused s <;> cases q : focused t <;> rw [p,q] at views <;>
    simp only [Option.map_none,Option.map_some,Option.some.injEq,reduceCtorEq] at views
  · exact ⟨rfl,.quiet same⟩
  rename_i u v
  have id : u.id = v.id := by rw [← HitTarget.veil_id u,views,HitTarget.veil_id]
  have node : u.node.veil = v.node.veil := congrArg (·.node) views
  have source := congrArg LaidOut.source node
  simp only [LaidOut.veil_source] at source
  have props : u.node.source.props = v.node.source.props := by
    rw [← Retained.veil_props (lim := lim),source,Retained.veil_props]
  have binding : editorBinding u = editorBinding v := by
    have change := congrArg (fun t => (HitTarget.handlers t).onChange.isSome) views
    simp only [HitTarget.veil_handlers,Handlers.veil] at change
    simp only [editorBinding,change,props]
  have box : u.node.box = v.node.box := by
    have := congrArg LaidOut.box node
    simpa only [LaidOut.veil_eq] using this
  have origin : u.node.origin = v.node.origin := by
    have := congrArg LaidOut.origin node
    simpa only [LaidOut.veil_eq] using this
  simp only [id,same.session.owner,binding,box,origin,props]
  repeat' split
  all_goals first
    | exact ⟨rfl,.quiet same⟩
    | exact ⟨rfl,same.many _,⟨rfl,fun _ _ _ no => by cases no⟩,rfl,rfl⟩
    | exact ⟨rfl,same.many _,told_alike views fun _ _ => refl _,rfl,rfl⟩

/-- In a seated route the text of one line is that of the live field, or a field of several lines has the keyboard. -/
theorem State.Seated.live {s : State μ lim α} (seated : s.Seated) {ed : Editor lim} (here : s.editor = some ed)
    (alone : activeEditor s = none) : ∃ f, s.liveField = some f ∧ f.text = .line ed := by
  obtain ⟨t,view,_,alive⟩ := seated.1 (by rw [here]; rfl)
  obtain ⟨o,owner⟩ := Option.isSome_iff_exists.mp alive
  have focus : s.focus = some t.id := by
    unfold focused at view
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at view
    obtain ⟨i,at_,_,_,found⟩ := view
    have := List.find?_some found
    simp only [Bool.and_eq_true,beq_iff_eq] at this
    rw [at_,this.1]
  have many : s.multiline.lookup o = none := by
    simpa only [activeEditor,Option.bind_eq_bind,focus,Option.bind_some,owner] using alone
  exact ⟨⟨t,o,.line ed⟩,by simp only [State.liveField,Option.bind_eq_bind,view,Option.bind_some,owner,many,here]; rfl,rfl⟩

/-! ## One native event -/

/-- An event that the validator lets through as it is and that ends nothing. -/
structure Lets (lim : Limits) (v : Validator.State) (e : RawEvent) : Prop where
  clamp : e.clamp lim = e
  resets : e.resets = false
  allows : v.Allows e

/-- What the router does with such an event. -/
theorem native_one (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) {e : RawEvent} (lets : Lets lim s.stream e) :
    native cfg s now e =
      let ticked := {s with activation := s.activation.tick lim now}
      let act := ticked.activation.observe ⟨e,false⟩
      let out := answer (cfg.during act.2) act.2 ticked ⟨e,false⟩
      {state := {out.state with activation := act.1,session := s.session,stream := s.stream.advance ⟨e,false⟩},
       events := [⟨e,false⟩]
       emissions := out.emissions ++ plain (subscribed cfg.subscriptions ⟨e,false⟩ act.2)
       errors := out.errors,clips := out.clips} := by
  have run : Validator.run lim s.stream [e] = ⟨s.stream.advance ⟨e,false⟩,[⟨e,false⟩]⟩ := by
    change (⟨(Validator.step lim s.stream e).state,((Validator.step lim s.stream e).events.reverseAux []).reverse⟩ :
      Validator.Batch) = _
    simp only [Validator.step,lets.clamp,lets.resets,lets.allows,Bool.false_eq_true,↓reduceIte,List.reverseAux_cons,
      List.reverseAux_nil,List.reverse_cons,List.reverse_nil,List.nil_append]
  unfold native batch
  simp only [run,List.foldl_cons,List.foldl_nil,deliver,List.reverseAux_eq,List.append_nil,List.reverse_append,
    List.reverse_reverse]

theorem _root_.LeanGtk.Pairs.append {β γ : Type} {r : β → γ → Prop} {xs xs' : List β} {ys ys' : List γ} (h : Pairs r xs ys)
    (k : Pairs r xs' ys') : Pairs r (xs ++ xs') (ys ++ ys') := by
  refine ⟨by rw [List.length_append,List.length_append,h.1,k.1],fun i x y left right => ?_⟩
  by_cases small : i < xs.length
  · rw [List.getElem?_append_left small] at left
    rw [List.getElem?_append_left (h.1 ▸ small)] at right
    exact h.2 i x y left right
  · have big : xs.length ≤ i := Nat.le_of_not_lt small
    rw [List.getElem?_append_right big] at left
    rw [List.getElem?_append_right (h.1 ▸ big),← h.1] at right
    exact k.2 _ x y left right

/-- **From the answer to the whole event.** What is left to show for an event is what `answer` does with it. -/
theorem native_alike {r : μ → μ → Prop} {cfg : Config μ lim α} {s t : State μ lim α} (same : s.Alike t) (now : Instant)
    {e f : RawEvent} (lets : Lets lim s.stream e) (lets' : Lets lim t.stream f)
    (observed : ∀ a : Activation.State, a.observe ⟨e,false⟩ = a.observe ⟨f,false⟩)
    (stream : ∀ v : Validator.State, v.advance ⟨e,false⟩ = v.advance ⟨f,false⟩)
    {token : Option UserActivation} (issued : ((s.activation.tick lim now).observe ⟨e,false⟩).2 = token)
    (heard : Pairs r (subscribed cfg.subscriptions ⟨e,false⟩ token) (subscribed cfg.subscriptions ⟨f,false⟩ token))
    (does : (answer (cfg.during token) token {s with activation := s.activation.tick lim now} ⟨e,false⟩).Alike r
        (answer (cfg.during token) token {t with activation := t.activation.tick lim now} ⟨f,false⟩)) :
    (native cfg s now e).Alike r (native cfg t now f) := by
  have clock : s.activation = t.activation := same.part (·.activation)
  have streams : s.stream = t.stream := same.part (·.stream)
  rw [native_one cfg s now lets,native_one cfg t now lets']
  dsimp only
  have out := does
  rw [← clock,← streams] at out ⊢
  rw [← observed,← stream,issued]
  refine ⟨?_,out.emissions.append ⟨by simp only [plain,List.length_map,heard.1],fun i x y left right => ?_⟩,
    out.errors,out.clips⟩
  · exact {out.state with
      ids := same.ids,callbacks := same.callbacks,frame := same.frame,births := same.births
      rest := congrArg (fun u : State μ lim α =>
        {u with activation := ((s.activation.tick lim now).observe ⟨e,false⟩).1,stream := s.stream.advance ⟨e,false⟩})
        out.state.rest}
  · simp only [plain,List.getElem?_map,Option.map_eq_some_iff] at left right
    obtain ⟨x,at_,rfl⟩ := left
    obtain ⟨y,at',rfl⟩ := right
    exact ⟨heard.2 i x y at_ at',rfl⟩

/-! ## A drop that waits during another event -/

private theorem live_eq (c : Grab.Context μ lim) (grab : Grab.State μ lim) : DragDrop.live c grab =
    grab.bind fun h => if (Grab.refresh c h.recipient).isSome then some ⟨h.recipient.owner,h.button⟩ else none := by
  unfold DragDrop.live Grab.repair
  cases grab with
  | none => rfl
  | some h =>
    dsimp only [Option.bind_some]
    split
    · rename_i none_
      rw [none_]; rfl
    · rename_i q found
      simp only [found,Grab.token,Option.map_some,Option.isSome_some,↓reduceIte,Grab.refresh_owner c _ _ found]

/-- The press that a drag needs is there in both runs or in neither. -/
theorem live_grab_alike {cfg : Config μ lim α} (blind : cfg.Blind) {s t : State μ lim α} (same : s.Alike t)
    {c d : Grab.Context μ lim} (left : context cfg s = some c) (right : context cfg t = some d) :
    DragDrop.live c s.grab = DragDrop.live d t.grab := by
  obtain ⟨root,at_,rfl⟩ := Option.map_eq_some_iff.mp left
  obtain ⟨root',at',rfl⟩ := Option.map_eq_some_iff.mp right
  have trees := same.root
  rw [at_,at'] at trees
  have trees : root.cover (veiled lim) = root'.cover (veiled lim) := by
    simpa only [Option.map_some,Option.some.injEq,LaidOut.veil_cover] using trees
  have grabs := same.grab
  rw [live_eq,live_eq]
  cases x : s.grab <;> cases y : t.grab <;> rw [x,y] at grabs <;>
    simp only [Option.map_none,Option.map_some,Option.some.injEq,reduceCtorEq] at grabs
  · rfl
  rename_i h k
  have button : h.button = k.button := congrArg (·.button) grabs
  have birth : h.recipient.birth = k.recipient.birth := congrArg (·.recipient.birth) grabs
  have press : h.recipient.press = k.recipient.press := congrArg (·.recipient.press) grabs
  have target : h.recipient.target.veil = k.recipient.target.veil := congrArg (·.recipient.target) grabs
  have owner : h.recipient.owner = k.recipient.owner := by
    simp only [Grab.Recipient.owner,birth,← h.recipient.target.veil_id,target,HitTarget.veil_id]
  rw [HitTarget.veil_cover,HitTarget.veil_cover] at target
  have accept : ∀ v : Retained μ, cfg.accept (v.cover (veiled lim)) = cfg.accept v := fun v => by
    rw [← Retained.veil_cover]; exact blind.accept v
  have kept := congrArg Option.isSome (Grab.refresh_same (a := {root,session := s.session,accept := cfg.accept})
    (b := {root := root',session := t.session,accept := cfg.accept}) trees same.session rfl accept target birth press
    (congrArg (·.recipient.spent) grabs))
  simp only [Option.isSome_map] at kept
  simp only [Option.bind_some,kept,owner,button]

/-- The drop that waits, after an event that has no part in it. -/
def carried (cfg : Config μ lim α) (s : State μ lim α) : DragDrop.State lim :=
  (context cfg s).bind fun c => DragDrop.repair c s.grab s.transfer

theorem carried_alike {cfg : Config μ lim α} (blind : cfg.Blind) {s t : State μ lim α} (same : s.Alike t) :
    carried cfg s = carried cfg t := by
  have live := @live_grab_alike _ _ _ cfg blind s t same
  have transfer : s.transfer = t.transfer := same.part (·.transfer)
  have trees := congrArg Option.isSome same.root
  unfold carried
  cases x : context cfg s <;> cases y : context cfg t
  · rfl
  · simp only [context,Option.map_eq_none_iff,Option.map_eq_some_iff] at x y
    obtain ⟨_,y,_⟩ := y
    rw [x,y] at trees; cases trees
  · simp only [context,Option.map_eq_none_iff,Option.map_eq_some_iff] at x y
    obtain ⟨_,x,_⟩ := x
    rw [x,y] at trees; cases trees
  · rename_i c d
    have primary : c.primary = d.primary := by
      obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp x
      obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp y
      rfl
    simp only [Option.bind_some,DragDrop.repair,live x y,transfer,primary]

theorem State.Alike.carry {s t : State μ lim α} (same : s.Alike t) (d : DragDrop.State lim) :
    ({s with transfer := d} : State μ lim α).Alike {t with transfer := d} :=
  {same with rest := congrArg (fun u : State μ lim α => {u with transfer := d}) same.rest}

/-- Another time. -/
theorem State.Alike.at_ {s t : State μ lim α} (same : s.Alike t) (a : Activation.State) :
    ({s with activation := a} : State μ lim α).Alike {t with activation := a} :=
  {same with rest := congrArg (fun u : State μ lim α => {u with activation := a}) same.rest}

end LeanGtk.Route
