import LeanGtk.App.LoginRoute.Base

/-! # A change of the focus in two runs (Plan.md §4.6 H-5, §4.9 X-6, review/PLAN.md §4b.route)

The view that gets the keyboard makes its editor from the text that it has. For a password this text is private, and two
alike views have texts of equal length there. So the two editors are alike, or both views refuse.

The general part is in `App/LoginRoute/Base.lean`. No running code uses this module. -/

namespace LeanGtk

variable {μ α : Type} {lim : Limits}

namespace HitTarget

theorem veil_source (t : HitTarget μ lim) : t.veil.node.source = t.node.source.veil lim := LaidOut.veil_source _
theorem veil_props (t : HitTarget μ lim) : t.veil.node.source.props = t.node.source.props := by
  rw [veil_source,Retained.veil_props]
theorem veil_kind (t : HitTarget μ lim) : t.veil.node.source.kind = t.node.source.kind := by
  rw [veil_source,Retained.veil_cover,Retained.cover_kind]
theorem veil_box (t : HitTarget μ lim) : t.veil.node.box = t.node.box := by
  simp only [veil,LaidOut.veil_eq]

end HitTarget

namespace Route

/-- The text from which a view of one line makes its editor. -/
def fieldText (t : HitTarget μ lim) : String :=
  Field.singleLine ((t.node.source.handlers.secretInput.map (· ())).getD t.node.source.props.text)

/-- The editor of this view is one for a secret. -/
def hides (t : HitTarget μ lim) : Bool :=
  t.node.source.handlers.secretInput.isSome || t.node.source.props.accessibilityRole == some .secureField

theorem hides_alike {t u : HitTarget μ lim} (same : t.veil = u.veil) : hides t = hides u :=
  HitTarget.veil_part same _ fun t => by
    simp only [hides,HitTarget.veil_source,Retained.veil_handlers,Retained.veil_props,Handlers.veil,Option.isSome_map]

private theorem veiled_inj {x y : String} (same : veiled lim x = veiled lim y) : opened lim x = opened lim y := by
  have wrong (n : Nat) : String.ofList (List.replicate n '•') ≠ "refused" := by
    intro eq
    have eq := congrArg String.toList eq
    rw [String.toList_ofList] at eq
    cases n with
    | zero => exact absurd eq (by decide)
    | succ n =>
      have := congrArg List.head? eq
      exact absurd this (by simp [List.replicate_succ])
  unfold veiled at same
  cases p : opened lim x <;> cases q : opened lim y <;> rw [p,q] at same <;> dsimp only at same
  · exact absurd same.symm (wrong _)
  · exact absurd same (wrong _)
  · have := congrArg (fun s => s.toList.length) same
    simp only [String.toList_ofList,List.length_replicate] at this
    rw [this]

/-- The texts of alike views: both are refused, or they have equal numbers of characters. A public text is equal. -/
private theorem fresh_alike {t u : HitTarget μ lim} (same : t.veil = u.veil) :
    TextBuffer.ofString lim (fieldText t) = TextBuffer.ofString lim (fieldText u) ∨ hides t = true ∧
      (TextBuffer.ofString lim (fieldText t)).toOption.map (·.length) =
        (TextBuffer.ofString lim (fieldText u)).toOption.map (·.length) := by
  have secret := congrArg (fun t => t.node.source.handlers.secretInput.map (· ())) same
  have props := HitTarget.veil_part same (·.node.source.props) HitTarget.veil_props
  simp only [HitTarget.veil_source,Retained.veil_handlers,Handlers.veil,Option.map_map,Function.comp_def] at secret
  unfold fieldText hides
  rw [← props]
  cases p : t.node.source.handlers.secretInput <;> cases q : u.node.source.handlers.secretInput <;> rw [p,q] at secret <;>
    simp only [Option.map_none,Option.map_some,Option.some.injEq,reduceCtorEq] at secret
  · exact .inl rfl
  · exact .inr ⟨rfl,veiled_inj secret⟩

-- The caret goes to a point of the window, if there is one.
private def aimed (t : HitTarget μ lim) (o : Lifecycle.Owner) (secret : Bool) (input : TextInput lim)
    (compose : Compose.State) (stale : Bool) (p : Option Point) : Editor lim :=
  match p.bind (cursor t input) with
  | none => {owner := o,input,compose,stale}
  | some i => {owner := o,input := {history := {input.history with current := input.buffer.select i i},secret},stale}

/-- What `syncEditor` does, in steps with names. -/
private theorem syncEditor_eq (s : State μ lim α) (m : Bool) (p : Option Point) : syncEditor s m p =
    match focused s with
    | none => .ok none
    | some t => if t.node.source.kind != .textField then .ok none else
      match Lifecycle.owner? s.session t.id with
      | none => .ok none
      | some o =>
        match s.editor.filter fun ed =>
            ed.owner == o && ed.input.secret == hides t &&
              (!m || !(hides t && ed.stale) && ed.input.buffer.text == fieldText t) with
        | some ed => .ok (some (aimed t o (hides t) ed.input ed.compose ed.stale p))
        | none => match TextBuffer.ofString lim (fieldText t) with
          | .ok b => .ok (some (aimed t o (hides t) {TextInput.start b with secret := hides t} .idle s.behind p))
          | .error e => .error (if hides t then .secretRefused else e) := by
  unfold syncEditor
  cases focused s with
  | none => rfl
  | some t =>
    simp only [bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw]
    split
    · rfl
    cases Lifecycle.owner? s.session t.id with
    | none => rfl
    | some o =>
      simp only [hides,fieldText,aimed]
      cases s.editor.filter _ with
      | some ed =>
        dsimp only [Option.map_some,Option.getD_some]
        cases p.bind (cursor t ed.input) <;> rfl
      | none =>
        dsimp only [Option.map_none,Option.getD_none]
        cases TextBuffer.ofString lim _ with
        | error e => rfl
        | ok b =>
          dsimp only
          cases p.bind (cursor t _) <;> rfl

/-- A place in the window is before the same character. -/
theorem cursor_alike {t u : HitTarget μ lim} (same : t.veil = u.veil) {i j : TextInput lim}
    (anchor : i.buffer.anchor = j.buffer.anchor) (caret : i.buffer.caret = j.buffer.caret) (p : Point) :
    cursor t i p = cursor u j p := by
  have node : t.node.veil = u.node.veil := congrArg (·.node) same
  have para : t.node.paragraph = u.node.paragraph := by
    have := congrArg LaidOut.paragraph node; simpa only [LaidOut.veil_eq] using this
  have frame : t.node.frame = u.node.frame := by
    have := congrArg LaidOut.frame node; simpa only [LaidOut.frame,LaidOut.veil_eq] using this
  have origin : t.node.textOrigin = u.node.textOrigin := by
    have := congrArg LaidOut.textOrigin node; simpa only [LaidOut.veil_eq] using this
  simp only [cursor,para,frame,origin,anchor,caret]

private theorem aimed_alike {t u : HitTarget μ lim} (same : t.veil = u.veil) (o : Lifecycle.Owner) {c d : Editor lim}
    (editors : c.Alike d) (p : Option Point) :
    (aimed t o c.input.secret c.input c.compose c.stale p).Alike (aimed u o c.input.secret d.input d.compose d.stale p) := by
  cases hidden : c.input.secret with
  | false =>
    cases editors.plain hidden
    unfold aimed
    rw [show cursor t c.input = cursor u c.input from funext fun p => cursor_alike same rfl rfl p]
    exact .refl _
  | true =>
    obtain ⟨alike,idle⟩ := editors.secret hidden
    have anchor : c.input.buffer.anchor = d.input.buffer.anchor := congrArg Shape.anchor alike.shape
    have caret : c.input.buffer.caret = d.input.buffer.caret := congrArg Shape.caret alike.shape
    unfold aimed
    rw [show cursor t c.input = cursor u d.input from funext fun p => cursor_alike same anchor caret p]
    cases p.bind (cursor u d.input) with
    | none =>
      exact ⟨rfl,editors.hidden,editors.stale,fun no => (by rw [show c.input.secret = false from no] at hidden; cases hidden),
        fun _ => ⟨alike,idle⟩⟩
    | some i =>
      refine ⟨rfl,rfl,editors.stale,fun no => (by cases no),fun _ => ⟨⟨rfl,rfl,?_⟩,rfl⟩⟩
      have shape : Shape.of (c.input.buffer.select i i) = Shape.of (d.input.buffer.select i i) := by
        rw [Shape.of_select,Shape.of_select,alike.shape]
      have outline := alike.outline
      simp only [TextInput.outline,TextInput.Outline.mk.injEq] at outline ⊢
      exact ⟨shape,outline.2.1,outline.2.2.1,outline.2.2.2.1,trivial⟩

/-- **The editor of the view with the keyboard.** Both runs refuse to make one with the same error, or the editors are alike.
If the text of a password field decides whether its old editor stays, it has to decide so in both (`model`). -/
theorem syncEditor_alike {s t : State μ lim α} (same : s.Alike t) (m : Bool) (p : Option Point)
    (model : m = true → ∀ a b u v, s.editor = some a → t.editor = some b → focused s = some u → focused t = some v →
      a.input.secret = true → u.node.source.kind = .textField → hides u = true →
      Lifecycle.owner? s.session u.id = some a.owner →
        (!a.stale && a.input.buffer.text == fieldText u) = (!b.stale && b.input.buffer.text == fieldText v)) :
    (∃ e, syncEditor s m p = .error e ∧ syncEditor t m p = .error e) ∨
      ∃ c d, syncEditor s m p = .ok c ∧ syncEditor t m p = .ok d ∧ Option.Rel Editor.Alike c d := by
  have quiet : ∃ c d : Option (Editor lim), (.ok none : Result (Option (Editor lim))) = .ok c ∧
      (.ok none : Result (Option (Editor lim))) = .ok d ∧ Option.Rel Editor.Alike c d := ⟨_,_,rfl,rfl,.none⟩
  have views := focused_alike same
  rw [syncEditor_eq,syncEditor_eq]
  cases x : focused s <;> cases y : focused t <;> rw [x,y] at views <;>
    simp only [Option.map_none,Option.map_some,Option.some.injEq,reduceCtorEq] at views
  · exact .inr quiet
  rename_i u v
  have id := HitTarget.veil_part views (·.id) HitTarget.veil_id
  have kind := HitTarget.veil_part views (·.node.source.kind) HitTarget.veil_kind
  dsimp only
  rw [← id,← kind,← same.session.owner,← hides_alike views]
  split
  · exact .inr quiet
  rename_i field
  have field : u.node.source.kind = .textField := by simpa using field
  cases life : Lifecycle.owner? s.session u.id with
  | none => exact .inr quiet
  | some o =>
    dsimp only
    have old : Option.Rel (fun a b => Editor.Alike a b ∧ a.input.secret = hides u)
        (s.editor.filter fun ed => ed.owner == o && ed.input.secret == hides u &&
          (!m || !(hides u && ed.stale) && ed.input.buffer.text == fieldText u))
        (t.editor.filter fun ed => ed.owner == o && ed.input.secret == hides u &&
          (!m || !(hides u && ed.stale) && ed.input.buffer.text == fieldText v)) := by
      have pair := same.editor
      cases a : s.editor <;> cases b : t.editor <;> rw [a,b] at pair <;> cases pair
      · exact .none
      rename_i a' b' alike
      have test : (a'.owner == o && a'.input.secret == hides u &&
            (!m || !(hides u && a'.stale) && a'.input.buffer.text == fieldText u)) =
          (b'.owner == o && b'.input.secret == hides u &&
            (!m || !(hides u && b'.stale) && b'.input.buffer.text == fieldText v)) := by
        rw [← alike.owner,← alike.hidden]
        cases m with
        | false => rfl
        | true =>
          cases hidden : a'.input.secret with
          | true =>
            cases h : hides u with
            | false => simp
            | true =>
              by_cases own : a'.owner = o
              · simp only [Bool.true_and]; rw [model rfl _ _ _ _ a b x y hidden field h (own ▸ life)]
              · simp only [show (a'.owner == o) = false by simpa using own,Bool.false_and]
          | false =>
            cases alike.plain hidden
            cases h : hides u with
            | true => simp
            | false =>
              have text : fieldText u = fieldText v := by
                have props := HitTarget.veil_part views (·.node.source.props) HitTarget.veil_props
                have h' := hides_alike views ▸ h
                simp only [hides,Bool.or_eq_false_iff,Option.isSome_eq_false_iff,Option.isNone_iff_eq_none] at h h'
                simp only [fieldText,h.1,h'.1,props]
              rw [text]
      simp only [Option.filter,test]
      split
      · rename_i yes
        simp only [Bool.and_eq_true,beq_iff_eq] at yes
        exact .some ⟨alike,alike.hidden.trans yes.1.2⟩
      · exact .none
    cases p' : s.editor.filter _ <;> cases q' : t.editor.filter _ <;> rw [p',q'] at old <;> cases old
    · dsimp only
      rw [← same.part (·.behind)]
      rcases fresh_alike views with eq | ⟨hidden,count⟩
      · rw [eq]
        cases TextBuffer.ofString lim (fieldText v) with
        | error e => exact .inl ⟨_,rfl,rfl⟩
        | ok b =>
          exact .inr ⟨_,_,rfl,rfl,.some (aimed_alike views o
            (.refl {owner := o,input := {TextInput.start b with secret := hides u},stale := s.behind}) p)⟩
      · rw [hidden]
        cases l : TextBuffer.ofString lim (fieldText u) <;> cases r : TextBuffer.ofString lim (fieldText v) <;>
          rw [l,r] at count <;>
          simp only [Except.toOption,Option.map_none,Option.map_some,Option.some.injEq,reduceCtorEq] at count
        · exact .inl ⟨_,rfl,rfl⟩
        · rename_i a b
          have ends {x : String} {b : TextBuffer lim} (ok : TextBuffer.ofString lim x = .ok b) :
              Shape.of b = ⟨b.length,b.length,b.length⟩ := by
            unfold TextBuffer.ofString at ok
            split at ok <;> cases ok
            rfl
          refine .inr ⟨_,_,rfl,rfl,.some (aimed_alike views o
            (c := {owner := o,input := {TextInput.start a with secret := true},stale := s.behind})
            (d := {owner := o,input := {TextInput.start b with secret := true},stale := s.behind})
            ⟨rfl,rfl,rfl,fun no => (by cases no),fun _ => ⟨⟨rfl,rfl,?_⟩,rfl⟩⟩ p)⟩
          simp only [TextInput.outline,TextInput.start,EditHistory.start,ends l,ends r,count]
    · rename_i a b both
      dsimp only
      rw [← both.2]
      exact .inr ⟨_,_,rfl,rfl,.some (aimed_alike views o both.1 p)⟩

/-- The fields of several lines are public, so both runs keep the same ones. -/
theorem syncMultiline_alike {s t : State μ lim α} (same : s.Alike t) (m k : Bool) :
    syncMultiline s m k = syncMultiline t m k := by
  have many : s.multiline = t.multiline := same.part (·.multiline)
  have focus : s.focus = t.focus := same.part (·.focus)
  have trees := same.root
  unfold syncMultiline
  cases x : s.root <;> cases y : t.root <;> rw [x,y] at trees <;>
    simp only [Option.map_none,Option.map_some,Option.some.injEq,reduceCtorEq] at trees
  rename_i r q
  have found (i : NodeId) : ((HitTarget.frontToBack r).find? (·.id == i)).map HitTarget.veil =
      ((HitTarget.frontToBack q).find? (·.id == i)).map HitTarget.veil := by
    have one (r : LaidOut μ lim) : ((HitTarget.frontToBack r).find? (·.id == i)).map HitTarget.veil =
        (HitTarget.frontToBack r.veil).find? (·.id == i) := by
      rw [HitTarget.frontToBack_veil,List.find?_map]
      congr 2
      funext t
      simp
    rw [one,one,trees]
  have change (t : HitTarget μ lim) : t.veil.handlers.onChange = t.handlers.onChange := by
    simp only [HitTarget.veil_handlers,Handlers.veil]
  have layout {t u : HitTarget μ lim} (same : t.veil = u.veil) : layoutOf t = layoutOf u :=
    HitTarget.veil_part same _ fun t => by simp only [layoutOf,change,HitTarget.veil_props]
  have binding {t u : HitTarget μ lim} (same : t.veil = u.veil) : editorBinding t = editorBinding u := by
    rw [editorBinding_eq,editorBinding_eq,layout same]
  simp only [Id.run,pure,many,focus,same.session.owner]
  split
  · rfl
  generalize left : Editors.filterMap _ t.multiline = before
  generalize right : Editors.filterMap _ t.multiline = after
  have entries : before = after := by
    rw [← left,← right]
    congr 1
    funext owner ed
    have f := found owner.id
    cases a : (HitTarget.frontToBack r).find? (·.id == owner.id) <;>
      cases b : (HitTarget.frontToBack q).find? (·.id == owner.id) <;> rw [a,b] at f <;>
      simp only [Option.map_none,Option.map_some,Option.some.injEq,reduceCtorEq] at f
    simp only [Option.bind_eq_bind,Option.bind_some,binding f,HitTarget.veil_part f (·.node.source.props) HitTarget.veil_props,
      HitTarget.veil_part f (·.node.box) HitTarget.veil_box]
  rw [entries]
  cases t.focus with
  | none => rfl
  | some id =>
    have f := found id
    dsimp only
    cases Lifecycle.owner? t.session id with
    | none => rfl
    | some owner =>
      dsimp only
      split
      · rfl
      cases a : (HitTarget.frontToBack r).find? (·.id == id) <;>
        cases b : (HitTarget.frontToBack q).find? (·.id == id) <;> rw [a,b] at f <;>
        simp only [Option.map_none,Option.map_some,Option.some.injEq,reduceCtorEq] at f
      simp only [layout f]

/-- **Another focus.** -/
theorem focusAt_alike {r : μ → μ → Prop} {s t : State μ lim α} (same : s.Alike t) (choice : Focus.State) (m : Bool)
    (p : Option Point) (k : Bool)
    (model : m = true → ∀ a b u v, s.editor = some a → t.editor = some b →
      focused {s with focus := s.scope.repair choice} = some u → focused {t with focus := t.scope.repair choice} = some v →
      a.input.secret = true → u.node.source.kind = .textField → hides u = true →
      Lifecycle.owner? s.session u.id = some a.owner →
        (!a.stale && a.input.buffer.text == fieldText u) = (!b.stale && b.input.buffer.text == fieldText v)) :
    (focusAt s choice m p k).Alike r (focusAt t choice m p k) := by
  have scope : t.scope = s.scope := (same.part (·.scope)).symm
  have moved (o : Focus.State) (k : Option (NodeId × UInt32)) (e : Editors lim) :
      ({s with focus := o,keyboard := k,multiline := e} : State μ lim α).Alike
        {t with focus := o,keyboard := k,multiline := e} :=
    {same with rest := congrArg (fun u : State μ lim α => {u with focus := o,keyboard := k,multiline := e}) same.rest}
  have keyboard : t.keyboard = s.keyboard := (same.part (·.keyboard)).symm
  rw [scope] at model
  dsimp only [focusAt]
  rw [scope,keyboard]
  have first : ({s with focus := s.scope.repair choice
                        keyboard := s.keyboard.filter fun pair => s.scope.repair choice == some pair.1} : State μ lim α).Alike
      {t with focus := s.scope.repair choice
              keyboard := s.keyboard.filter fun pair => s.scope.repair choice == some pair.1} :=
    {same with rest := congrArg (fun u : State μ lim α =>
      {u with focus := s.scope.repair choice
              keyboard := s.keyboard.filter fun pair => s.scope.repair choice == some pair.1}) same.rest}
  have lists := syncMultiline_alike first m k
  rw [scope] at lists
  rw [← lists]
  have next := moved (s.scope.repair choice) (s.keyboard.filter fun pair => s.scope.repair choice == some pair.1)
    (syncMultiline {s with focus := s.scope.repair choice
                           keyboard := s.keyboard.filter fun pair => s.scope.repair choice == some pair.1} m k)
  have editors := syncEditor_alike next m p model
  rw [scope] at next editors
  rcases editors with ⟨e,l,r'⟩ | ⟨c,d,l,r',editors⟩
  · rw [l,r']
    exact .quiet (next.typed .none)
  · rw [l,r']
    exact .quiet (next.typed editors)

/-- **`Route.requestFocus`.** The old editor stays if it belongs to the view. Its text is not compared. -/
theorem requestFocus_alike {r : μ → μ → Prop} (cfg : Config μ lim α) {s t : State μ lim α} (same : s.Alike t) (id : NodeId) :
    (requestFocus cfg s id).Alike r (requestFocus cfg t id) := by
  have scope : s.scope = t.scope := same.part (·.scope)
  have focus : s.focus = t.focus := same.part (·.focus)
  unfold requestFocus
  rw [scope,focus]
  exact focusAt_alike same _ _ _ _ fun no => by cases no

end Route
end LeanGtk
