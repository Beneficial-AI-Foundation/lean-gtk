import LeanGtk.App.LoginOrigin
import LeanGtk.App.SecretPairs

/-! # What the router does in two runs of the sign-in program (Plan.md §4.9 X-6, §4.11 C-5, review/PLAN.md §4b.route)

Two routes are alike if they differ in the characters of a secret alone (`State.Alike`). Here every public function of
`App/Route.lean` gets one lemma, `…_alike`: from alike routes and related inputs it makes alike routes. The same errors are
reported, the clipboard is asked for the same, and the program gets the same number of messages, which differ in the
secret alone (`Output.Alike`).

What the lemmas need besides `State.Alike`:

* **`Speaks`** for each view that is kept. If a view takes text, two texts for which a field shows the same number of
  characters give related messages. In the sign-in program only the password field takes text (`Login.Held`).
* **`State.Every`** for both routes. Its last part says that the text of the editor has no line end, so that what is shown
  can be read from the text itself.
* **`Config.Blind`**: the settings look at no private text. `Login.Quiet` gives it.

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

/-- What a view says about a text depends, up to `r`, on the number of characters that a field shows for it. -/
def Speaks (lim : Limits) (r : μ → μ → Prop) (h : Handlers μ) : Prop :=
  ∀ f, h.onChange = some f → ∀ x y n, opened lim x = some n → opened lim y = some n → r (f x) (f y)

/-- **Two outputs that nobody can tell apart**, up to the relation `r` of messages. -/
structure Output.Alike (r : μ → μ → Prop) (x y : Output μ lim α) : Prop where
  state : x.state.Alike y.state
  emissions : Pairs (fun a b => r a.1 b.1 ∧ a.2 = b.2) x.emissions y.emissions
  errors : x.errors = y.errors
  clips : x.clips = y.clips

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

/-! ## The answer to a paste -/

private theorem LiveAlike.composing {f g : LiveField μ lim} (same : LiveAlike f g) : f.text.composing = g.text.composing := by
  rcases same.text with ⟨c,d,l,r,alike⟩ | ⟨e,l,r⟩
  · rw [l,r]
    cases hidden : c.input.secret with
    | false => rw [alike.plain hidden]
    | true =>
      obtain ⟨text,idle⟩ := alike.secret hidden
      simp only [FieldText.composing,text.composing,bne,idle]
  · rw [l,r]

/-- The same new text in the same field. -/
private theorem State.Alike.setField {a b : State μ lim α} (same : a.Alike b) (o : Lifecycle.Owner) (n : FieldText lim) :
    (a.setField o n).Alike (b.setField o n) := by
  cases n with
  | line ed => exact same.typed (.some (.refl ed))
  | area ed =>
    exact {same with
      rest := congrArg (fun s : State μ lim α => {s with multiline := s.multiline.set o ed}) same.rest}

/-- **`Route.pasted`.** -/
theorem pasted_alike [Unicode.LineEndsAlone] {r : μ → μ → Prop} (refl : ∀ m, r m m) {cfg : Config μ lim α} (blind : cfg.Blind)
    {s t : State μ lim α} (same : s.Alike t) (left : s.Every (Speaks lim r)) (right : t.Every (Speaks lim r))
    {ticket : Nat} {x y : String} (paste : PasteAlike s t ticket x y) :
    (pasted cfg s ticket x).Alike r (pasted cfg t ticket y) := by
  have after := same.answered
  have pasting : s.pasting = t.pasting := same.part (·.pasting)
  have live := live_alike after
  have line := fun f (h : ({s with pasting := none} : State μ lim α).liveField = some f) =>
    live_lined (s := {s with pasting := none}) left h
  have line' := fun f (h : ({t with pasting := none} : State μ lim α).liveField = some f) =>
    live_lined (s := {t with pasting := none}) right h
  have own := fun f (h : ({s with pasting := none} : State μ lim α).liveField = some f) =>
    live_every (s := {s with pasting := none}) left h
  obtain ⟨hidden,other⟩ := paste
  unfold State.awaits State.secretField at hidden other
  change (match s.pasting,({s with pasting := none} : State μ lim α).liveField with
    | some p,some f => p.ticket == ticket && f.owner == p.owner && !f.text.composing
    | _,_ => false) = true → _ at hidden other
  unfold pasted
  rw [← pasting,blind.handler]
  cases asked : s.pasting with
  | none => exact .quiet same
  | some p =>
    dsimp only
    split
    · exact .quiet same
    rename_i ticketed
    have ticketed : (p.ticket == ticket) = true := by simpa using ticketed
    generalize lf : ({s with pasting := none} : State μ lim α).liveField = F at *
    generalize lg : ({t with pasting := none} : State μ lim α).liveField = G at *
    change s.liveField = _ at lf
    change t.liveField = _ at lg
    rw [asked] at hidden other
    rw [lf,lg] at hidden
    rw [lf] at other
    cases live with
    | none => exact .quiet after
    | @some f g h =>
      dsimp only
      rw [← h.owner,← h.composing]
      split
      · exact .quiet after
      rename_i wanted
      have wants : (p.ticket == ticket && f.owner == p.owner && !f.text.composing) = true := by
        simp only [Bool.or_eq_true,bne_iff_ne,ne_eq,not_or,Decidable.not_not,Bool.not_eq_true] at wanted
        simp [ticketed,wanted.1,wanted.2]
      have views := own f rfl
      -- What follows if both fields take the paste.
      have taken {m n : FieldText lim} (states : (({s with pasting := none} : State μ lim α).setField f.owner m).Alike
            (({t with pasting := none} : State μ lim α).setField f.owner n))
          (quiet : (f.text.buffer.text == m.buffer.text && !f.text.secret) =
            (g.text.buffer.text == n.buffer.text && !g.text.secret))
          (says : ∀ k, f.target.handlers.onChange = some k → r (k m.buffer.text) (k n.buffer.text)) :
          Output.Alike r
            {state := ({s with pasting := none} : State μ lim α).setField f.owner m,
             emissions := if f.text.buffer.text == m.buffer.text && !f.text.secret then [] else
               EventDispatch.emissions (EventDispatch.run f.target (.changed m.buffer.text) EventDispatch.controls)}
            {state := ({t with pasting := none} : State μ lim α).setField f.owner n,
             emissions := if g.text.buffer.text == n.buffer.text && !g.text.secret then [] else
               EventDispatch.emissions (EventDispatch.run g.target (.changed n.buffer.text) EventDispatch.controls)} := by
        refine ⟨states,?_,rfl,rfl⟩
        dsimp only
        rw [quiet]
        split
        · exact ⟨rfl,fun _ _ _ no => by cases no⟩
        · exact told_alike h.target says
      have equal (same_text : f.text = g.text) (same_paste : x = y) : Output.Alike r
          (match f.text.guarded (do lim.check .clipboard x.utf8ByteSize; f.text.paste x) with
            | .error err => {state := {s with pasting := none}, errors := [err]}
            | .ok next =>
              let emissions := if f.text.buffer.text == next.buffer.text && !f.text.secret then [] else
                EventDispatch.emissions (EventDispatch.run f.target (.changed next.buffer.text) EventDispatch.controls)
              {state := ({s with pasting := none} : State μ lim α).setField f.owner next, emissions})
          (match g.text.guarded (do lim.check .clipboard y.utf8ByteSize; g.text.paste y) with
            | .error err => {state := {t with pasting := none}, errors := [err]}
            | .ok next =>
              let emissions := if g.text.buffer.text == next.buffer.text && !g.text.secret then [] else
                EventDispatch.emissions (EventDispatch.run g.target (.changed next.buffer.text) EventDispatch.controls)
              {state := ({t with pasting := none} : State μ lim α).setField f.owner next, emissions}) := by
        subst same_paste
        rw [← same_text]
        cases f.text.guarded (do lim.check .clipboard x.utf8ByteSize; f.text.paste x) with
        | error e => exact .quiet after
        | ok next =>
          have := taken (m := next) (n := next) (after.setField _ _) (by rw [same_text]) fun _ _ => refl _
          rw [← same_text] at this
          exact this
      rcases h.text with ⟨c,d,l,l',alike⟩ | ⟨e,l,l'⟩
      · cases secret : c.input.secret with
        | false =>
          exact equal (by rw [l,l',alike.plain secret]) (other wants (by simp [l,secret]))
        | true =>
          have secret' : d.input.secret = true := alike.hidden ▸ secret
          obtain ⟨size,shape⟩ := hidden wants c d (by simp [l,secret]) (by simp [l',secret'])
          have lined := line f rfl
          have lined' := line' g rfl
          rcases paste_same alike secret size shape with ⟨e,p,q⟩ | ⟨m,n,p,q,new⟩
          · rw [l,l',p,q]; exact .quiet after
          · have left_line : (FieldText.line m).Lined := FieldText.Lined.pasted (l ▸ lined) p
            have right_line : (FieldText.line n).Lined := FieldText.Lined.pasted (l' ▸ lined') q
            have := taken (m := .line m) (n := .line n) (after.typed (.some new))
              (by simp [l,l',FieldText.secret,secret,secret'])
              (new.says refl (views _ (.head _)) left_line right_line)
            rw [l,l'] at this ⊢
            rw [p,q]
            exact this
      · exact equal (by rw [l,l']) (other wants (by simp [l]))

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
  have target : h.recipient.target.veil = k.recipient.target.veil := congrArg (·.recipient.target) grabs
  have owner : h.recipient.owner = k.recipient.owner := by
    simp only [Grab.Recipient.owner,birth,← h.recipient.target.veil_id,target,HitTarget.veil_id]
  rw [HitTarget.veil_cover,HitTarget.veil_cover] at target
  have accept : ∀ v : Retained μ, cfg.accept (v.cover (veiled lim)) = cfg.accept v := fun v => by
    rw [← Retained.veil_cover]; exact blind.accept v
  have kept := congrArg Option.isSome (Grab.refresh_same (a := {root,session := s.session,accept := cfg.accept})
    (b := {root := root',session := t.session,accept := cfg.accept}) trees same.session rfl accept target birth)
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

/-! ## Text -/

/-- A text event has no part in a drop. -/
theorem receive_text (cfg : Config μ lim α) (s : State μ lim α) (x : TextEvent) :
    receive cfg s ⟨.text x,false⟩ = routeEvent cfg {s with transfer := carried cfg s} ⟨.text x,false⟩ := by
  have same (none_ : s.transfer = none) : ({s with transfer := none} : State μ lim α) = s := by
    obtain ⟨⟩ := s; cases none_; rfl
  unfold receive carried
  simp only [Id.run,pure]
  cases waits : s.transfer with
  | none =>
    have : ((context cfg s).bind fun c => DragDrop.repair c s.grab none) = none := by cases context cfg s <;> rfl
    simp only [Option.isNone_none,↓reduceIte,this,same waits]
  | some d =>
    simp only [Option.isNone_some,Bool.false_eq_true,↓reduceIte]
    cases context cfg s with
    | none => rfl
    | some c =>
      simp only [Option.bind_some,transferEvent,DragDrop.step]
      rw [← waits]
      cases DragDrop.repair c s.grab s.transfer <;> rfl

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

/-- **An edit of two alike secrets.** -/
theorem changed_alike {r : μ → μ → Prop} (refl : ∀ m, r m m) {cfg : Config μ lim α} (blind : cfg.Blind)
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
        rw [blind.handler]
        exact told_alike (Option.some.inj views) (next.says refl speaks (line m ok) (line' n ok'))

/-- **The same edit of the same public text**, or of no text at all. -/
theorem changed_same {r : μ → μ → Prop} (refl : ∀ m, r m m) {cfg : Config μ lim α} (blind : cfg.Blind)
    {s t : State μ lim α} (same : s.Alike t) (editor : s.editor = t.editor) (act : TextInput.Act)
    (x : Result (TextInput lim)) : (changed cfg s act x).Alike r (changed cfg t act x) := by
  have views := focused_alike same
  unfold changed
  rw [← editor,blind.handler]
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
        · exact told_alike views fun _ _ => refl _

/-- Another list of texts of several lines. -/
theorem State.Alike.many {s t : State μ lim α} (same : s.Alike t) (e : Editors lim) :
    ({s with multiline := e} : State μ lim α).Alike {t with multiline := e} :=
  {same with rest := congrArg (fun u : State μ lim α => {u with multiline := e}) same.rest}

/-- **The same event for a field of several lines.** Its text is public. -/
theorem multiline_alike {r : μ → μ → Prop} (refl : ∀ m, r m m) {cfg : Config μ lim α} (blind : cfg.Blind)
    {s t : State μ lim α} (same : s.Alike t) (e : Event) (o : Option Lifecycle.Owner) :
    (multilineInput cfg s e o).1 = (multilineInput cfg t e o).1 ∧
      (multilineInput cfg s e o).2.Alike r (multilineInput cfg t e o).2 := by
  have views := focused_alike same
  have many : s.multiline = t.multiline := same.part (·.multiline)
  have clock : t.activation.now = s.activation.now := (same.part (·.activation.now)).symm
  simp only [multilineInput,Id.run,pure,← many,clock,blind.handler]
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

/-- An editor of one line is there only while a view has the keyboard. `focusAt` makes the editor for the view with the
keyboard and takes it away otherwise. That every reachable route has this property is **not proved yet**. -/
def State.Seated (s : State μ lim α) : Prop :=
  s.editor.isSome = true → ((focused s).bind fun t => Lifecycle.owner? s.session t.id).isSome = true

/-- In a seated route the text of one line is that of the live field, or a field of several lines has the keyboard. -/
theorem State.Seated.live {s : State μ lim α} (seated : s.Seated) {ed : Editor lim} (here : s.editor = some ed)
    (alone : activeEditor s = none) : ∃ f, s.liveField = some f ∧ f.text = .line ed := by
  obtain ⟨o,found⟩ := Option.isSome_iff_exists.mp (seated (by rw [here]; rfl))
  obtain ⟨t,view,owner⟩ := Option.bind_eq_some_iff.mp found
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

/-- Two texts for the window: for the password field two that may take each other's place, else the same one. -/
def TextsAlike (s t : State μ lim α) (x y : TextEvent) : Prop :=
  (s.secretField = none ∧ x = y) ∨ ∃ a b, s.secretField = some a ∧ t.secretField = some b ∧
    TextAlike a.input b.input (lined x) (lined y)

/-- The text event as the field of one line gets it. -/
def entered : TextEvent → TextEvent
  | .commit value => .commit (Field.singleLine value)
  | .replace old new => .replace old (Field.singleLine new)
  | other => other

/-- What the router does with a text, if no field of several lines has the keyboard. -/
theorem routeEvent_text (cfg : Config μ lim α) (s : State μ lim α) (x : TextEvent) (alone : activeEditor s = none) :
    routeEvent cfg s ⟨.text x,false⟩ = match s.editor with
      | none => {state := s}
      | some ed => if x.replaces && ed.compose != .idle then {state := s} else
        changed cfg {s with editor := some ed.endLocal} (entered x).act (ed.input.step (entered x)) := by
  simp only [routeEvent,RawEvent.resets,Bool.false_eq_true,↓reduceIte,alone,Option.isSome_none]
  cases s.editor with
  | none => rfl
  | some ed => cases x <;> rfl

/-- **One text event.** -/
theorem routeText_alike [Unicode.LineEndsAlone] {r : μ → μ → Prop} (refl : ∀ m, r m m) {cfg : Config μ lim α} (blind : cfg.Blind)
    {s t : State μ lim α} (same : s.Alike t) (left : s.Every (Speaks lim r)) (right : t.Every (Speaks lim r))
    (seated : s.Seated) {x y : TextEvent} (texts : TextsAlike s t x y) :
    (routeEvent cfg s ⟨.text x,false⟩).Alike r (routeEvent cfg t ⟨.text y,false⟩) := by
  have active : activeEditor s = activeEditor t := by
    simp only [activeEditor,same.part (·.focus),same.part (·.multiline),same.session.owner]
  have lines (z : TextEvent) : (entered z).Lined := by
    cases z with
    | commit | replace => exact .of_singleLine _
    | preedit | cancel => trivial
  have pair := same.editor
  rcases texts with ⟨public_,rfl⟩ | ⟨a,b,field,field',does⟩
  · cases alone : activeEditor s with
    | some e =>
      simp only [routeEvent,RawEvent.resets,Bool.false_eq_true,↓reduceIte,← active,alone,Option.isSome_some]
      exact (multiline_alike refl blind same _ _).2
    | none =>
      rw [routeEvent_text cfg s x alone,routeEvent_text cfg t x (active ▸ alone)]
      cases p : s.editor <;> cases q : t.editor <;> rw [p,q] at pair <;> cases pair
      · exact .quiet same
      rename_i c d alike
      have plain : c.input.secret = false := by
        obtain ⟨f,live,line⟩ := seated.live p alone
        cases secret : c.input.secret with
        | false => rfl
        | true => simp [State.secretField,live,line,secret] at public_
      cases alike.plain plain
      dsimp only
      split
      · exact .quiet same
      · exact changed_same refl blind (same.typed (.some (.refl _))) rfl _ _
  · have found {u : State μ lim α} {e : Editor lim} (h : u.secretField = some e) :
        ∃ f, u.liveField = some f ∧ f.text = .line e ∧ e.input.secret = true := by
      obtain ⟨f,live,h⟩ := Option.bind_eq_some_iff.mp h
      cases text : f.text with
      | area e => rw [text] at h; cases h
      | line e =>
        rw [text] at h
        dsimp only at h
        split at h
        · cases h; exact ⟨f,live,text,by assumption⟩
        · cases h
    obtain ⟨f,live,line,hidden⟩ := found field
    obtain ⟨g,live',line',_⟩ := found field'
    obtain ⟨view,focus,owner,many,here⟩ := line_live live line
    obtain ⟨view',_,_,_,here'⟩ := line_live live' line'
    have alone : activeEditor s = none := by
      simp only [activeEditor,Option.bind_eq_bind,focus,Option.bind_some,owner,many]
    have own := left.2.2.2.2.2.2 a here
    have own' := right.2.2.2.2.2.2 b here'
    rw [here,here'] at pair
    cases pair with
    | some alike =>
      obtain ⟨text,idle⟩ := alike.secret hidden
      have both : x.replaces = y.replaces := by
        cases x <;> cases y <;> first | rfl | cases does
      have twin := TextAlike.twin text (x := entered x) (y := entered y) (by
        cases x <;> cases y <;> first | exact does | exact .replace _ _ _ _ | cases does)
      rw [routeEvent_text cfg s x alone,routeEvent_text cfg t y (active ▸ alone)]
      simp only [here,here',both,bne,idle]
      split
      · exact .quiet same
      · exact changed_alike refl blind (same.typed (.some alike.endLocal)) rfl rfl view view'
          (live_every left live _ (.head _)) (by unfold Editor.endLocal; split <;> exact hidden) twin.endLocal
          (fun _ ok => a.input.step_lined own (lines x) ok) (fun _ ok => b.input.step_lined own' (lines y) ok)

/-- Another time. -/
theorem State.Alike.at_ {s t : State μ lim α} (same : s.Alike t) (a : Activation.State) :
    ({s with activation := a} : State μ lim α).Alike {t with activation := a} :=
  {same with rest := congrArg (fun u : State μ lim α => {u with activation := a}) same.rest}

/-- **`Route.native` for a text.** -/
theorem nativeText_alike [Unicode.LineEndsAlone] {r : μ → μ → Prop} (refl : ∀ m, r m m) {cfg : Config μ lim α}
    (blind : cfg.Blind) {s t : State μ lim α} (same : s.Alike t) (left : s.Every (Speaks lim r))
    (right : t.Every (Speaks lim r)) (seated : s.Seated) (now : Instant) {x y : TextEvent} (texts : TextsAlike s t x y) :
    (native cfg s now (.text x)).Alike r (native cfg t now (.text y)) := by
  have lets (v : Validator.State) (z : TextEvent) : Lets lim v (.text z) := ⟨rfl,rfl,fun no => by cases no⟩
  have unheard (z : TextEvent) : subscribed cfg.subscriptions ⟨.text z,false⟩ none = [] := by
    simp only [subscribed,Bool.false_eq_true,↓reduceIte]
    refine List.filterMap_eq_nil_iff.mpr fun sub _ => ?_
    cases sub <;> rfl
  refine native_alike same now (lets _ x) (lets _ y) (fun _ => rfl) (fun _ => rfl) (token := none) rfl ?_ ?_
  · rw [unheard,unheard]
    exact ⟨rfl,fun _ _ _ no => by cases no⟩
  · have ticked := same.at_ (s.activation.tick lim now)
    have clock : s.activation = t.activation := same.part (·.activation)
    have blind : (cfg.during none).Blind := ⟨blind.handler,blind.keyReply,blind.clear,blind.accept⟩
    change (receive (cfg.during none) _ ⟨.text x,false⟩).Alike r (receive (cfg.during none) _ ⟨.text y,false⟩)
    rw [receive_text,receive_text,← clock,← carried_alike blind ticked]
    exact routeText_alike refl blind (ticked.carry _) left right seated texts

/-! ## The sign-in program -/

/-- The settings of the sign-in program are blind. -/
theorem _root_.LeanGtk.Login.Quiet.blind {cfg : Host.Config Login.Msg lim} (quiet : Login.Quiet lim cfg)
    (subs : List (Sub Login.Msg)) : (Host.routing cfg subs).Blind where
  handler := quiet.handler
  keyReply := quiet.keyReply
  clear root id := by
    rw [LaidOut.veil_cover]
    exact SecureAction.clear_cover _ root id
  accept := quiet.accept

/-- **What the password field says depends on the number of characters alone**, and no other view takes text. -/
theorem _root_.LeanGtk.Login.Held.speaks [Unicode.LineEndsAlone] {k : Nat} {o : WindowRoster.Owner} {h : Handlers Login.Msg}
    (held : Login.Held k o h) : Speaks lim (Login.Msg.Alike lim) h := by
  rcases held with ⟨_,none,_⟩ | ⟨_,field,s,_,rfl⟩
  · intro f has
    rw [none] at has
    cases has
  · intro f has x y n left right
    cases has
    have line (x : String) : Field.singleLine (Field.singleLine x) = Field.singleLine x := (Lined.of_singleLine x).singleLine
    have bullets {x : String} (one : opened lim x = some n) : (Grapheme.clusters (Field.singleLine x)).size = n := by
      unfold opened at one
      cases made : TextBuffer.ofString lim (Field.singleLine x) with
      | error e => rw [made] at one; cases one
      | ok b =>
        rw [made] at one
        cases one
        change _ = b.clusters.size
        rw [b.segmented,TextBuffer.ofString_text made]
    refine .typed field ?_
    unfold Login.Secret.Alike Login.Secret.shown
    rw [Node.veil_cover,Node.veil_cover]
    refine Login.secure_alike (veiled lim) "" ⟨Field.singleLine x,fun _ => ()⟩ ⟨Field.singleLine y,fun _ => ()⟩ rfl ?_ ?_
    · simp only [A11y.masked,bullets left,bullets right]
    · simp only [veiled,opened,line]
      change (match opened lim x with | some n => _ | none => _) = match opened lim y with | some n => _ | none => _
      rw [left,right]

end LeanGtk.Route
