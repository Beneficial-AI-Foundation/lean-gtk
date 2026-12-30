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

/-! ## The sign-in program -/

/-- The settings of the sign-in program are blind. -/
theorem _root_.LeanGtk.Login.Quiet.blind {cfg : Host.Config Login.Msg lim} (quiet : Login.Quiet lim cfg)
    (subs : List (Sub Login.Msg)) : (Host.routing cfg subs).Blind where
  handler := quiet.handler
  keyReply := quiet.keyReply
  clear root id := by
    rw [LaidOut.veil_cover]
    exact SecureAction.clear_cover _ root id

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
