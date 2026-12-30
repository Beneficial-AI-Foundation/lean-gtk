import LeanGtk.App.LoginHost.Cut

/-! # The program hears each new text of the field (Plan.md §4.9 X-6, §4.6 H-5, review/PLAN.md §4b.host)

A fact about one run. Take a route in which a field of one line has the keyboard, and give it a text, a key other than Tab, or
the answer to a paste. After it either the field has the same text and nobody sent an edit, or the last edit that was sent
has exactly the text that the field has now (`Kept`). So the program never has another text than the field when all messages have
arrived, and the next view keeps the editor.

**Not here:** what moves the keyboard to another view, such as Tab or a press of the pointer. Then the editor is made from the
text of the view on the screen.

No running code uses this module. -/

namespace LeanGtk.Route

variable {μ α : Type} {lim : Limits}

/-- The text of the editor of one line, and whether it was made from an old view. -/
def State.text (s : State μ lim α) : Option (String × Bool) := s.editor.map fun ed => (ed.input.buffer.text,ed.stale)

/-- **What a call leaves behind** if the field had the text `x` and the mark `old` of an old view. `N` are the messages that are no edits, and `E m y` says that `m` is
an edit that brings the text `y`. -/
inductive Kept (N : μ → Prop) (E : μ → String → Prop) (x : String) (old : Bool) (out : Output μ lim α) :
    Prop where
  /-- The text is the same, and no message is an edit. -/
  | quiet (text : out.state.text = some (x,old)) (plain : ∀ m ∈ out.messages, N m)
  /-- There is one edit, and it has the new text. -/
  | told (before : List μ) (m : μ) (after : List μ) (y : String) (split : out.messages = before ++ m :: after)
      (early : ∀ n ∈ before, N n) (plain : ∀ n ∈ after, N n) (text : out.state.text = some (y,old)) (edit : E m y)

variable {N : μ → Prop} {E : μ → String → Prop}

/-- What these lemmas ask of the settings. -/
structure Config.Plain (N : μ → Prop) (cfg : Config μ lim α) : Prop where
  tells : ∀ token, (cfg.during token).Tells
  /-- No shortcut sends an edit. -/
  chords : ∀ token, ∀ b ∈ (cfg.during token).shortcuts.bindings, N b.message
  subscriptions : ∀ e token, subscribed cfg.subscriptions e token = []

/-- **What these lemmas ask of a route.** If there is an editor of one line, the view with the keyboard sends its new text, and
says nothing else to a key. -/
structure State.Telling (N : μ → Prop) (E : μ → String → Prop) (cfg : Config μ lim α) (s : State μ lim α) : Prop where
  alone : s.editor.isSome = true → activeEditor s = none
  change : s.editor.isSome = true → ∃ t f, focused s = some t ∧ t.handlers.onChange = some f ∧ ∀ x, E (f x) x
  reply : s.editor.isSome = true → ∀ t, focused s = some t → ∀ token k r, (cfg.during token).keyReply t k = some r →
    ∀ m, r.message = some m → N m

private theorem silent {out : Output μ lim α} {x : String} {old : Bool} (text : out.state.text = some (x,old)) (none : out.emissions = []) :
    Kept N E x old out := .quiet text fun m mem => by simp [Output.messages,none] at mem

private theorem emission {cfg : Config μ lim α} (tells : cfg.Tells) {s : State μ lim α} {t : HitTarget μ lim}
    (view : focused s = some t) {f : String → μ} (has : t.handlers.onChange = some f) (x : String) :
    EventDispatch.emissions (EventDispatch.run t (.changed x) cfg.handler) = [(f x,none)] := by
  have sound : EventDispatch.soundPath t = true := by
    unfold focused at view
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at view
    obtain ⟨_,_,_,_,found⟩ := view
    have := List.find?_some found
    simp only [Bool.and_eq_true] at this
    exact this.2
  rw [tells,EventDispatch.changed_emissions,ite_eq_left sound,has]
  rfl

/-- **`Route.changed`** -/
theorem changed_kept {cfg : Config μ lim α} (tells : cfg.Tells) {s : State μ lim α} {ed : Editor lim}
    (here : s.editor = some ed) {t : HitTarget μ lim} (view : focused s = some t) {f : String → μ}
    (has : t.handlers.onChange = some f) (edit : ∀ x, E (f x) x) (act : TextInput.Act) (result : Result (TextInput lim)) :
    Kept N E ed.input.buffer.text ed.stale (changed cfg s act result) := by
  have text : s.text = some (ed.input.buffer.text,ed.stale) := by unfold State.text; rw [here]; rfl
  unfold changed
  rw [here,view]
  dsimp only [Option.elim]
  cases ed.input.guarded act result with
  | error e => exact silent text rfl
  | ok input =>
    dsimp only
    split
    · rename_i same
      simp only [Bool.and_eq_true,beq_iff_eq] at same
      exact silent (congrArg (fun x => some (x,ed.stale)) same.1.symm) rfl
    · rw [emission tells view has]
      exact .told [] _ [] _ rfl (fun _ no => by cases no) (fun _ no => by cases no) rfl (edit _)

theorem Editor.endLocal_text (ed : Editor lim) : ed.endLocal.input.buffer.text = ed.input.buffer.text := by
  unfold Editor.endLocal
  split <;> rfl

variable {cfg : Config μ lim α} {s : State μ lim α} {ed : Editor lim}

/-- **`Route.routeEvent` for a text** -/
private theorem routeText_kept (token : Option UserActivation) (plain : cfg.Plain N) (telling : s.Telling N E cfg)
    (here : s.editor = some ed) (x : TextEvent) :
    Kept N E ed.input.buffer.text ed.stale (routeEvent (cfg.during token) s ⟨.text x,false⟩) := by
  have some_ : s.editor.isSome = true := by rw [here]; rfl
  obtain ⟨t,f,view,has,edit⟩ := telling.change some_
  rw [routeEvent_text _ s x (telling.alone some_),here]
  dsimp only
  split
  · exact silent (by unfold State.text; rw [here]; rfl) rfl
  · have := changed_kept (N := N) (E := E) (plain.tells token) (s := {s with editor := some ed.endLocal}) rfl view has edit
      (entered x).act (ed.input.step (entered x))
    rwa [ed.endLocal_text,ed.endLocal_stale] at this

/-- **The key does not move the keyboard to another view.** It is not Tab, or it belongs to a Compose sequence. -/
def Stays (s : State μ lim α) (k : KeyEvent) : Prop := tab s k = false ∨ (k.composition == .plain) = false

/-- A key that is released, or outside of a sequence, is not Tab. -/
theorem Stays.other {s : State μ lim α} {k : KeyEvent} (stays : Stays s k) (alone : k.down = false ∨ (k.composition == .plain) = true) :
    tab s k = false := by
  rcases stays with no | no
  · exact no
  · rcases alone with up | yes
    · unfold tab; rw [up]; rfl
    · rw [no] at yes; cases yes

/-- **A key that is not for the text**, but for Tab. -/
private theorem others_kept (token : Option UserActivation) (plain : cfg.Plain N) (telling : s.Telling N E cfg)
    (here : s.editor = some ed) {k : KeyEvent} (stays : tab s k = false) :
    Kept N E ed.input.buffer.text ed.stale (others (cfg.during token) s k) := by
  have text : s.text = some (ed.input.buffer.text,ed.stale) := by unfold State.text; rw [here]; rfl
  have some_ : s.editor.isSome = true := by rw [here]; rfl
  have scrolled (n : HitTarget μ lim) (g : Scroll.State → Option Scroll.State) : (scroll s n g).editor = s.editor := by
    obtain ⟨to,eq⟩ := scroll_only s n g
    rw [eq]
  unfold others
  split
  · split
    · split
      · exact silent text rfl
      · exact silent (by unfold State.text; rw [scrolled]; exact text) rfl
    · exact silent text rfl
  · rename_i d found
    split
    · exact silent text rfl
    · rw [stays]
      refine .quiet text fun m mem => ?_
      simp only [Output.messages,Bool.false_eq_true,↓reduceIte,List.mem_map,Option.mem_toList] at mem
      obtain ⟨⟨m,_⟩,said,rfl⟩ := mem
      obtain ⟨r,answered,said⟩ := Option.bind_eq_some_iff.mp said
      obtain ⟨t,view,answered⟩ := Option.bind_eq_some_iff.mp answered
      obtain ⟨_,_,answered⟩ := Option.bind_eq_some_iff.mp answered
      refine telling.reply some_ t view token k r answered m ?_
      obtain ⟨n,eq,same⟩ := Option.map_eq_some_iff.mp said
      cases same
      exact eq
    · rename_i scope eq
      refine .quiet text fun m mem => ?_
      obtain ⟨x,inner,rfl⟩ := List.mem_map.mp mem
      obtain ⟨n,core,rfl⟩ := List.mem_map.mp (show x ∈ Route.plain d.message.toList from inner)
      have core := Option.mem_toList.mp core
      unfold Shortcut.route at found
      dsimp only at found
      split at found
      · rename_i b first
        cases found
        cases core
        obtain ⟨_,_,_,_,⟨_,xs,ys,parts,_⟩,_⟩ := (Shortcut.first _ _ _ _).mp first
        exact plain.chords token _ (by rw [parts]; simp)
      · obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp found
        cases eq

/-- The conditions do not look at the text, nor at a drop, a held key or the time. -/
theorem State.Telling.other {t : State μ lim α} (telling : s.Telling N E cfg) (root : t.root = s.root) (focus : t.focus = s.focus)
    (session : t.session = s.session) (multiline : t.multiline = s.multiline) (editor : t.editor.isSome = s.editor.isSome) :
    t.Telling N E cfg := by
  have view : focused t = focused s := by unfold focused; rw [root,focus]
  have area : activeEditor t = activeEditor s := by unfold activeEditor; rw [focus,session,multiline]
  exact ⟨by rw [editor,area]; exact telling.alone,by rw [editor,view]; exact telling.change,
    by rw [editor,view]; exact telling.reply⟩

/-- **`Route.keys`**, but for Tab. -/
private theorem keys_kept (token : Option UserActivation) (plain : cfg.Plain N) (telling : s.Telling N E cfg)
    (here : s.editor = some ed) {k : KeyEvent} (stays : tab s k = false) :
    Kept N E ed.input.buffer.text ed.stale (keys (cfg.during token) s k) := by
  have some_ : s.editor.isSome = true := by rw [here]; rfl
  have parts : ∃ board, s.lifted k = {s with keyboard := board} := by
    unfold State.lifted; split <;> exact ⟨_,rfl⟩
  obtain ⟨board,lifted⟩ := parts
  rw [keys_eq,lifted]
  split
  · obtain ⟨t,f,view,has,edit⟩ := telling.change some_
    exact changed_kept (plain.tells token) (s := {s with keyboard := board}) here view has edit _ _
  · exact others_kept token plain (s := {s with keyboard := board}) (telling.other rfl rfl rfl rfl rfl) here stays

/-- No field of several lines has the keyboard. -/
private theorem multiline_skips (cfg : Config μ lim α) (alone : activeEditor s = none) (e : Event) :
    multilineInput cfg s e = (false,{state := s}) := by
  unfold multilineInput
  simp only [Id.run,pure]
  split
  · rfl
  cases view : focused s with
  | none => rfl
  | some t =>
    dsimp only
    cases owner : Lifecycle.owner? s.session t.id with
    | none => rfl
    | some o =>
      dsimp only
      split
      · rfl
      have focus : s.focus = some t.id := by
        unfold focused at view
        simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at view
        obtain ⟨i,at_,_,_,found⟩ := view
        have := List.find?_some found
        simp only [Bool.and_eq_true,beq_iff_eq] at this
        rw [at_,this.1]
      have : s.multiline.lookup o = none := by
        simpa only [activeEditor,Option.bind_eq_bind,focus,Option.bind_some,owner] using alone
      rw [this]

/-- **`Route.routeEvent` for a key**, but for Tab. -/
private theorem routeKey_kept (token : Option UserActivation) (plain : cfg.Plain N) (telling : s.Telling N E cfg)
    (here : s.editor = some ed) {k : KeyEvent} (stays : Stays s k) :
    Kept N E ed.input.buffer.text ed.stale (routeEvent (cfg.during token) s ⟨.key k,false⟩) := by
  have some_ : s.editor.isSome = true := by rw [here]; rfl
  rw [routeEvent_key,multiline_skips _ (telling.alone some_)]
  simp only [Bool.false_eq_true,↓reduceIte]
  unfold physical
  split
  · rename_i up
    exact keys_kept token plain telling here (stays.other (.inl (by simpa using up)))
  · split
    · rename_i alone
      have := keys_kept token plain (s := {s with editor := s.editor.map Editor.endLocal}) (ed := ed.endLocal)
        (telling.other rfl rfl rfl rfl (by rw [Option.isSome_map])) (by rw [here]; rfl)
        (stays.other (.inr alone))
      rwa [ed.endLocal_text,ed.endLocal_stale] at this
    · rw [here]
      dsimp only
      obtain ⟨t,f,view,has,edit⟩ := telling.change some_
      have := changed_kept (N := N) (E := E) (plain.tells token)
        (s := {s with editor := some {(if (ed.composition k).state == .idle then ed.endLocal else ed) with
          compose := (ed.composition k).state}}) rfl view has edit (TextInput.batchAct (ed.composition k).events)
        ((ed.composition k).apply ed.input)
      have same : (if (ed.composition k).state == .idle then ed.endLocal else ed).input.buffer.text =
          ed.input.buffer.text := by split <;> first | exact ed.endLocal_text | rfl
      have mark : (if (ed.composition k).state == .idle then ed.endLocal else ed).stale = ed.stale := by
        split <;> first | exact ed.endLocal_stale | rfl
      rw [same] at this
      exact mark ▸ this

/-- The live field is the one of the editor. -/
private theorem live_line (telling : s.Telling N E cfg) (here : s.editor = some ed) {f : LiveField μ lim}
    (live : s.liveField = some f) : f.text = .line ed ∧ focused s = some f.target := by
  have some_ : s.editor.isSome = true := by rw [here]; rfl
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
  have many : s.multiline.lookup o = none := by
    simpa only [activeEditor,Option.bind_eq_bind,focus,Option.bind_some,owner] using telling.alone some_
  rw [many] at live
  simp only [here,Option.pure_def,Option.bind_some,Option.some.injEq] at live
  cases live
  exact ⟨rfl,view⟩

/-- A field of one line with another text. -/
private theorem setField_kept {f : LiveField μ lim} {o : Lifecycle.Owner} {next : Editor lim} {clips : List Clip}
    (tells : cfg.Tells) (view : focused s = some f.target) {g : String → μ} (has : f.target.handlers.onChange = some g)
    (edit : ∀ x, E (g x) x) {same : Bool} (mark : next.stale = ed.stale)
    (told : same = true → next.input.buffer.text = ed.input.buffer.text) :
    Kept N E ed.input.buffer.text ed.stale ({
      state := s.setField o (.line next)
      emissions := if same then [] else
        EventDispatch.emissions (EventDispatch.run f.target (.changed (FieldText.line next).buffer.text) cfg.handler)
      clips} : Output μ lim α) := by
  cases same with
  | true => exact silent (congrArg some (Prod.ext (told rfl) mark)) rfl
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte]
    rw [emission tells view has]
    exact .told [] _ [] _ rfl (fun _ no => by cases no) (fun _ no => by cases no) (congrArg (fun x => some (_,x)) mark) (edit _)

/-- **`Route.fieldAnswer`** -/
private theorem fieldAnswer_kept (token : Option UserActivation) (plain : cfg.Plain N) (telling : s.Telling N E cfg)
    (here : s.editor = some ed) {f : LiveField μ lim} (live : s.liveField = some f) (held : Bool)
    (action : TextField.Action) :
    Kept N E ed.input.buffer.text ed.stale (fieldAnswer (cfg.during token) token held s f action) := by
  have some_ : s.editor.isSome = true := by rw [here]; rfl
  have text : s.text = some (ed.input.buffer.text,ed.stale) := by unfold State.text; rw [here]; rfl
  obtain ⟨line,view⟩ := live_line telling here live
  obtain ⟨t,g,view',has,edit⟩ := telling.change some_
  cases view.symm.trans view'
  unfold fieldAnswer
  split
  · split
    · rw [line]
      exact silent (by rw [← ed.endLocal_text,← ed.endLocal_stale]; rfl) rfl
    · exact silent text rfl
  split
  · split
    · exact silent text rfl
    · exact silent text rfl
  split
  · exact silent text rfl
  split
  · exact silent text rfl
  · rw [line]
    dsimp only [FieldText.cut]
    cases ed.input.edit (.insert "") with
    | error e => exact silent text rfl
    | ok input =>
      exact setField_kept (plain.tells _) view has edit rfl (fun same => (beq_iff_eq.mp same).symm)
  · exact silent text rfl

/-- **`Route.answer`** for a text, and for a key other than Tab. -/
private theorem answer_kept (token : Option UserActivation) (plain : cfg.Plain N) (telling : s.Telling N E cfg)
    (here : s.editor = some ed) {e : RawEvent} (kind : (∃ x, e = .text x) ∨ ∃ k, e = .key k ∧ Stays s k) :
    Kept N E ed.input.buffer.text ed.stale (answer (cfg.during token) token s ⟨e,false⟩) := by
  rcases kind with ⟨x,rfl⟩ | ⟨k,rfl,stays⟩
  · change Kept N E _ ed.stale (receive (cfg.during token) s ⟨.text x,false⟩)
    rw [receive_text]
    exact routeText_kept token plain (s := {s with transfer := carried (cfg.during token) s})
      (telling.other rfl rfl rfl rfl rfl) here x
  · rcases answer_cases (cfg.during token) token s ⟨.key k,false⟩ with eq | ⟨l,action,f,same,_,live,eq⟩
    · rw [eq,receive_key]
      generalize (if (k.down && k.logical == .escape) = true then none else carried (cfg.during token) s) = drop
      exact routeKey_kept token plain (s := {s with transfer := drop}) (telling.other rfl rfl rfl rfl rfl) here stays
    · rw [eq]
      exact fieldAnswer_kept token plain telling here live _ action

/-- **A text, or a key other than Tab.** Tab in a Compose sequence belongs to the sequence. After it the field has the text that it had, or the last edit brings the program the
new one. -/
theorem native_kept (plain : cfg.Plain N) (telling : s.Telling N E cfg) (here : s.editor = some ed) (now : Instant)
    {e : RawEvent} (kind : (∃ x, e = .text x) ∨ ∃ k, e = .key k ∧ Stays s k) :
    Kept N E ed.input.buffer.text ed.stale (native cfg s now e) := by
  have lets : Lets lim s.stream e := by
    rcases kind with ⟨_,rfl⟩ | ⟨_,rfl,_⟩ <;> exact ⟨rfl,rfl,fun no => by cases no⟩
  rw [native_one cfg s now lets]
  dsimp only
  rw [plain.subscriptions]
  have out := answer_kept ((s.activation.tick lim now).observe ⟨e,false⟩).2 plain
    (s := {s with activation := s.activation.tick lim now}) (telling.other rfl rfl rfl rfl rfl) here kind
  cases out with
  | quiet text none => exact .quiet text fun m mem => none m (by simpa [Output.messages,Route.plain] using mem)
  | told a m b y split early none text edit =>
    exact .told a m b y (by simpa [Output.messages,Route.plain] using split) early none text edit

/-- **The answer to a paste.** -/
theorem pasted_kept (plain : cfg.Plain N) (telling : s.Telling N E cfg) (here : s.editor = some ed) (ticket : Nat)
    (x : String) : Kept N E ed.input.buffer.text ed.stale (pasted cfg s ticket x) := by
  have some_ : s.editor.isSome = true := by rw [here]; rfl
  have text : s.text = some (ed.input.buffer.text,ed.stale) := by unfold State.text; rw [here]; rfl
  have tells : cfg.Tells := plain.tells none
  unfold pasted
  split
  · exact silent text rfl
  split
  · exact silent text rfl
  dsimp only
  have telling := telling.other (t := {s with pasting := none}) rfl rfl rfl rfl rfl
  split
  · exact silent text rfl
  rename_i f live
  obtain ⟨line,view⟩ := live_line telling here live
  obtain ⟨t,g,view',has,edit⟩ := telling.change some_
  cases view.symm.trans view'
  split
  · exact silent text rfl
  split
  · exact silent text rfl
  · rename_i next done
    have kind : ∃ n, next = .line n ∧ n.stale = ed.stale := by
      have made : ∃ r : Result (TextInput lim), (do lim.check .clipboard x.utf8ByteSize; f.text.paste x) =
          r.map fun input => FieldText.line {ed with input} := by
        rw [line]
        cases lim.check .clipboard x.utf8ByteSize with
        | error e => exact ⟨.error e,rfl⟩
        | ok => exact ⟨TextField.insert ed.input x,rfl⟩
      obtain ⟨r,made⟩ := made
      rw [made] at done
      unfold FieldText.guarded at done
      cases r with
      | error e => split at done <;> cases done
      | ok input =>
        dsimp only [Except.map] at done
        split at done
        · split at done
          · cases done; exact ⟨_,rfl,rfl⟩
          · cases done
        · cases done; exact ⟨_,rfl,rfl⟩
    obtain ⟨n,rfl,mark⟩ := kind
    refine setField_kept (s := {s with pasting := none}) tells view has edit mark fun same => ?_
    simp only [Bool.and_eq_true,beq_iff_eq] at same
    exact same.1.symm.trans (by rw [line]; rfl)

/-! ## Without an editor of one line -/

private theorem setField_none {o : Lifecycle.Owner} {f : FieldText lim} (none_ : s.editor = none)
    (area : ∃ e, f = .area e) : (s.setField o f).editor = none := by
  obtain ⟨e,rfl⟩ := area
  exact none_

private theorem live_area (none_ : s.editor = none) {f : LiveField μ lim} (live : s.liveField = some f) :
    ∃ e, f.text = .area e := by
  cases line : f.text with
  | area e => exact ⟨e,rfl⟩
  | line ed =>
    have := (line_live live line).2.2.2.2
    rw [none_] at this
    cases this

private theorem fieldAnswer_none (cfg : Config μ lim α) (token : Option UserActivation) (none_ : s.editor = none)
    {f : LiveField μ lim} (live : s.liveField = some f) (held : Bool) (action : TextField.Action) :
    (fieldAnswer cfg token held s f action).state.editor = none := by
  obtain ⟨e,area⟩ := live_area none_ live
  unfold fieldAnswer
  split
  · split
    · refine setField_none none_ ?_
      rw [area]
      unfold FieldText.endLocal
      dsimp only
      split <;> exact ⟨_,rfl⟩
    · exact none_
  split
  · split <;> exact none_
  split
  · exact none_
  split
  · exact none_
  · rw [area]
    dsimp only [FieldText.cut]
    cases e.command (.edit (.insert "")) with
    | error => exact none_
    | ok n => exact setField_none none_ ⟨n,rfl⟩
  · exact none_

private theorem others_none (cfg : Config μ lim α) (none_ : s.editor = none) {k : KeyEvent} (stays : tab s k = false) :
    (others cfg s k).state.editor = none := by
  unfold others
  split
  · split
    · split
      · exact none_
      · rename_i n _ _
        obtain ⟨to,eq⟩ := scroll_only s n (Scroll.key · k)
        rw [eq]
        exact none_
    · exact none_
  · split
    · exact none_
    · rw [stays]; exact none_
    · exact none_

private theorem routeEvent_none (cfg : Config μ lim α) (none_ : s.editor = none) {e : RawEvent}
    (kind : (∃ x, e = .text x) ∨ ∃ k, e = .key k ∧ Stays s k) : (routeEvent cfg s ⟨e,false⟩).state.editor = none := by
  have kept (e : Event) := (multiline_kept cfg s e).1.trans none_
  rcases kind with ⟨x,rfl⟩ | ⟨k,rfl,stays⟩
  · cases alone : activeEditor s with
    | none => rw [routeEvent_text cfg s x alone,none_]; exact none_
    | some =>
      simp only [routeEvent,RawEvent.resets,Bool.false_eq_true,↓reduceIte,alone,Option.isSome_some]
      exact kept _
  · rw [routeEvent_key]
    split
    · exact kept _
    · have stays : Stays (multilineInput cfg s ⟨.key k,false⟩).2.state k := by
        refine stays.imp_left fun stays => ?_
        cases active : activeEditor s with
        | none => rw [multiline_skips cfg active]; exact stays
        | some =>
          unfold tab at stays ⊢
          rw [active] at stays
          revert stays
          cases k.down <;> cases k.logical == .tab <;> cases k.modifiers.alt <;> cases k.modifiers.meta <;> simp
      have none_ := kept ⟨.key k,false⟩
      generalize (multilineInput cfg s ⟨.key k,false⟩).2.state = s at none_ stays
      have ordinary {s : State μ lim α} (none_ : s.editor = none) (stays : tab s k = false) :
          (keys cfg s k).state.editor = none := by
        rw [keys_eq,none_]
        dsimp only [Option.bind]
        have parts : ∃ board, s.lifted k = {s with keyboard := board} := by
          unfold State.lifted; split <;> exact ⟨_,rfl⟩
        obtain ⟨board,lifted⟩ := parts
        rw [lifted]
        exact others_none cfg (s := {s with keyboard := board}) none_ stays
      unfold physical
      split
      · rename_i up
        exact ordinary none_ (stays.other (.inl (by simpa using up)))
      · split
        · rename_i alone
          exact ordinary (by rw [none_]; rfl) (stays.other (.inr alone))
        · rw [none_]; exact none_

/-- **What a text or a key says.** No press is over, so nothing is asked of the command that a held button keeps. -/
theorem native_typed_says [Unicode.LineEndsAlone] {P : Handlers μ → Prop} {Q K : μ → Prop} {cfg : Config μ lim α} (given : cfg.Gives Q)
    (gives : ∀ h, P h → h.Gives Q) {s : State μ lim α} (h : s.Every P K) (now : Instant) {e : RawEvent}
    (kind : (∃ x, e = .text x) ∨ ∃ k, e = .key k) : (native cfg s now e).Says P Q K := by
  have lets : Lets lim s.stream e := by
    rcases kind with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> exact ⟨rfl,rfl,fun no => by cases no⟩
  rw [native_one cfg s now lets]
  have out := answer_says (given.during ((s.activation.tick lim now).observe ⟨e,false⟩).2) gives (given.kept _)
    ((s.activation.tick lim now).observe ⟨e,false⟩).2 (s := {s with activation := s.activation.tick lim now}) h ⟨e,false⟩
    fun text key => kind.elim (fun ⟨x,eq⟩ => absurd eq (text x)) fun ⟨k,eq⟩ => absurd eq (key k)
  refine ⟨⟨out.1.1,h.2.1,out.1.2.2⟩,fun m mem => ?_⟩
  simp only [Output.messages,Route.plain,List.map_append,List.mem_append,List.map_map] at mem
  refine mem.elim (out.2 m) fun mem => subscribed_gives given.subscriptions ⟨e,false⟩ ((s.activation.tick lim now).observe ⟨e,false⟩).2 m ?_
  simpa using mem

/-- **Without an editor of one line** these inputs make none. -/
theorem native_none (cfg : Config μ lim α) (none_ : s.editor = none) (now : Instant) {e : RawEvent}
    (kind : (∃ x, e = .text x) ∨ ∃ k, e = .key k ∧ Stays s k) : (native cfg s now e).state.editor = none := by
  have lets : Lets lim s.stream e := by
    rcases kind with ⟨_,rfl⟩ | ⟨_,rfl,_⟩ <;> exact ⟨rfl,rfl,fun no => by cases no⟩
  rw [native_one cfg s now lets]
  dsimp only
  generalize ((s.activation.tick lim now).observe ⟨e,false⟩).2 = token
  have rest (d : DragDrop.State lim) := routeEvent_none (cfg.during token)
    (s := {s with activation := s.activation.tick lim now,transfer := d}) none_ kind
  rcases answer_cases (cfg.during token) token {s with activation := s.activation.tick lim now} ⟨e,false⟩ with
    eq | ⟨l,action,f,same,_,live,eq⟩
  · rw [eq]
    rcases kind with ⟨x,rfl⟩ | ⟨k,rfl,_⟩
    · rw [receive_text]; exact rest _
    · rw [receive_key]; exact rest _
  · rw [eq]
    exact fieldAnswer_none (s := {s with activation := s.activation.tick lim now}) _ token none_ live _ action

theorem pasted_none (cfg : Config μ lim α) (none_ : s.editor = none) (ticket : Nat) (x : String) :
    (pasted cfg s ticket x).state.editor = none := by
  unfold pasted
  split
  · exact none_
  split
  · exact none_
  dsimp only
  split
  · exact none_
  rename_i f live
  obtain ⟨e,area⟩ := live_area (s := {s with pasting := none}) none_ live
  split
  · exact none_
  split
  · exact none_
  · rename_i next done
    refine setField_none (s := {s with pasting := none}) none_ ?_
    rw [area] at done
    unfold FieldText.guarded at done
    simp only [FieldText.secret,Bool.false_eq_true,↓reduceIte] at done
    dsimp only [FieldText.paste] at done
    cases ok : lim.check .clipboard x.utf8ByteSize with
    | error => rw [ok] at done; cases done
    | ok =>
      rw [ok] at done
      cases made : e.command (.edit (.insert x)) with
      | error => rw [made] at done; cases done
      | ok n => rw [made] at done; cases done; exact ⟨n,rfl⟩

end LeanGtk.Route
