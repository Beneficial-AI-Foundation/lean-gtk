import LeanGtk.App.LoginRoute.Pointer
import LeanGtk.App.LoginRoute.Text

/-! # Several native events at once (Plan.md §4.6 H-3, H-4, §4.9 X-6, review/PLAN.md §4b.route)

The router gets native events one at a time (`native`), in groups (`batch`), or hears that the pointing device is gone
(`cancelPointer`). All three let the validator make a list of events, which may hold more than what came in: a button that
was held is let go first when the window loses the input. The list then goes through `deliver`, one event after the other.

* `deliver_alike` is one step of that.
* `nativeSpatial_alike` and `cancelPointer_alike` are about events that are no key and no text. They are the same in both
  runs, and so is what the validator makes of them.
* `batch_alike` is about any group. Each pair of events has to be one that may take each other's place **at the moment when
  it arrives** (`BatchAlike`), so after what came before it in the group.

No running code uses this module. -/

namespace LeanGtk

variable {μ α : Type} {lim : Limits}

theorem Pairs.reverse {β γ : Type} {r : β → γ → Prop} {xs : List β} {ys : List γ} (h : Pairs r xs ys) :
    Pairs r xs.reverse ys.reverse := by
  refine ⟨by simp only [List.length_reverse,h.1],fun i x y left right => ?_⟩
  have small : i < xs.length := by
    have := (List.getElem?_eq_some_iff.mp left).1; simpa only [List.length_reverse] using this
  rw [List.getElem?_reverse small] at left
  rw [List.getElem?_reverse (h.1 ▸ small),← h.1] at right
  exact h.2 _ x y left right

/-! ## What the validator makes of an event -/

namespace Validator

/-- The input `raws ++ [e]` is `raws`, and then one step. -/
theorem run_snoc (lim : Limits) (raws : List RawEvent) (e : RawEvent) (s : State) :
    run lim s (raws ++ [e]) = ⟨(step lim (run lim s raws).state e).state,
      (run lim s raws).events ++ (step lim (run lim s raws).state e).events⟩ := by
  induction raws generalizing s with
  | nil => simp only [List.nil_append,run_one,run_nil]
  | cons x xs ih => simp only [List.cons_append,run_cons,ih,List.append_assoc]

end Validator

namespace Route

theorem spatial_clamp (lim : Limits) (e : RawEvent) : spatial (e.clamp lim) = spatial e := by
  cases e with
  | window w => cases w <;> rfl
  | _ => rfl

/-- What completes the stream belongs to the pointer or to a pinch. -/
theorem spatial_repairs (v : Validator.State) : ∀ e ∈ Validator.repairs lim v, spatial e.raw = true := by
  intro e mem
  simp only [Validator.repairs,Validator.cancelPinch,List.mem_append,List.mem_map] at mem
  rcases mem with (⟨p,_,rfl⟩ | ⟨b,_,rfl⟩) | mem
  · rfl
  · rfl
  · split at mem
    · cases List.mem_singleton.mp mem; rfl
    · cases mem

/-- An event that is no key and no text gives only such events. -/
theorem spatial_step (v : Validator.State) {raw : RawEvent} (kind : spatial raw = true) :
    ∀ e ∈ (Validator.step lim v raw).events, spatial e.raw = true := by
  intro e mem
  have own : spatial (raw.clamp lim) = true := (spatial_clamp lim raw).trans kind
  unfold Validator.step at mem
  dsimp only at mem
  split at mem
  · rcases List.mem_append.mp mem with mem | mem
    · exact spatial_repairs v e mem
    · cases List.mem_singleton.mp mem; exact own
  split at mem
  · cases List.mem_singleton.mp mem; exact own
  · unfold Validator.State.refuse at mem
    split at mem
    · split at mem
      · rcases List.mem_append.mp mem with mem | mem
        · obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem; rfl
        · cases List.mem_singleton.mp mem; exact own
      · cases mem
    · cases mem

/-- A key or a text passes as it is, and the stream of the pointer stays. -/
theorem typed_step (v : Validator.State) {raw : RawEvent} (kind : spatial raw = false) :
    Validator.step lim v raw = ⟨v,[⟨raw,false⟩]⟩ := by
  cases raw with
  | key | text => simp [Validator.step,RawEvent.clamp,RawEvent.resets,Validator.State.Allows,Validator.State.advance]
  | _ => cases kind

/-! ## One event of the list -/

variable {r : μ → μ → Prop} {cfg : Config μ lim α} {s t : State μ lim α}

/-- **`Route.deliver`**, given what the router answers. The outputs have what came before. -/
theorem deliver_alike {a b : Output μ lim α} (same : a.Alike r b) {e f : Event} {token : Option UserActivation}
    (issued : (a.state.activation.observe e).2 = token)
    (observed : a.state.activation.observe e = a.state.activation.observe f)
    (heard : Pairs r (subscribed cfg.subscriptions e token) (subscribed cfg.subscriptions f token))
    (does : (answer (cfg.during token) token a.state e).Alike r (answer (cfg.during token) token b.state f)) :
    (deliver cfg a e).Alike r (deliver cfg b f) := by
  have clock : a.state.activation = b.state.activation := same.state.part (·.activation)
  have told : Pairs (fun a b => r a.1 b.1 ∧ a.2 = b.2) (plain (subscribed cfg.subscriptions e token))
      (plain (subscribed cfg.subscriptions f token)) := by
    refine ⟨by simp only [plain,List.length_map,heard.1],fun i x y left right => ?_⟩
    simp only [plain,List.getElem?_map,Option.map_eq_some_iff] at left right
    obtain ⟨x,at_,rfl⟩ := left
    obtain ⟨y,at',rfl⟩ := right
    exact ⟨heard.2 i x y at_ at',rfl⟩
  unfold deliver
  dsimp only
  rw [← clock,← observed,issued]
  refine ⟨?_,?_,?_,?_⟩
  · exact {does.state with
      ids := same.state.ids,callbacks := same.state.callbacks,frame := same.state.frame,births := same.state.births
      rest := congrArg (fun u : State μ lim α => {u with activation := (a.state.activation.observe e).1}) does.state.rest}
  · simp only [List.reverseAux_eq]
    exact told.reverse.append (does.emissions.reverse.append same.emissions)
  · simp only [does.errors,same.errors]
  · simp only [does.clips,same.clips]

/-- `Route.answer` for an event that is no key and no text. -/
theorem answerSpatial_alike (refl : ∀ m, r m m) (blind : cfg.Blind) (unread : cfg.Unread) (same : s.Alike t)
    (token : Option UserActivation) {e : Event} (kind : spatial e.raw = true) :
    (answer (cfg.during token) token s e).Alike r (answer (cfg.during token) token t e) := by
  have plain (s : State μ lim α) : answer (cfg.during token) token s e = receive (cfg.during token) s e := by
    obtain ⟨raw,made⟩ := e
    cases raw with
    | key | text => cases kind
    | _ => rfl
  rw [plain,plain]
  exact receiveSpatial_alike refl (unread.during token) (blind.during token) same kind

/-- A list of such events. -/
theorem deliverSpatial_alike (refl : ∀ m, r m m) (blind : cfg.Blind) (unread : cfg.Unread) (es : List Event)
    (kind : ∀ e ∈ es, spatial e.raw = true) {a b : Output μ lim α} (same : a.Alike r b) :
    (es.foldl (deliver cfg) a).Alike r (es.foldl (deliver cfg) b) := by
  induction es generalizing a b with
  | nil => exact same
  | cons e es ih =>
    exact ih (fun e mem => kind e (.tail _ mem)) (deliver_alike same rfl rfl (.refl refl _)
      (answerSpatial_alike refl blind unread same.state _ (kind e (.head _))))

/-! ## What the host calls -/

private theorem finished {a b : Output μ lim α} (same : a.Alike r b) {v w : Validator.State} (streams : v = w)
    {xs ys : List Event} : ({
      state := {a.state with stream := v},events := xs,emissions := a.emissions.reverse,errors := a.errors.reverse
      clips := a.clips.reverse} : Output μ lim α).Alike r {
      state := {b.state with stream := w},events := ys,emissions := b.emissions.reverse,errors := b.errors.reverse
      clips := b.clips.reverse} := by
  subst streams
  exact ⟨{same.state with rest := congrArg (fun u : State μ lim α => {u with stream := v}) same.state.rest},
    same.emissions.reverse,congrArg List.reverse same.errors,congrArg List.reverse same.clips⟩

private theorem begun (same : s.Alike t) (now : Instant) :
    ({state := {s with activation := s.activation.tick lim now}} : Output μ lim α).Alike r
      {state := {t with activation := t.activation.tick lim now}} := by
  have clock : s.activation = t.activation := same.part (·.activation)
  rw [← clock]
  exact .quiet (same.at_ _)

/-- **`Route.native`** for an event of the pointer, of the wheel, of a pinch or of the window. -/
theorem nativeSpatial_alike (refl : ∀ m, r m m) (blind : cfg.Blind) (unread : cfg.Unread) (same : s.Alike t) (now : Instant)
    {raw : RawEvent} (kind : spatial raw = true) : (native cfg s now raw).Alike r (native cfg t now raw) := by
  have streams : s.stream = t.stream := same.part (·.stream)
  unfold native batch
  dsimp only
  rw [Validator.run_one,Validator.run_one,show Validator.step lim t.stream raw = Validator.step lim s.stream raw by rw [streams]]
  exact finished (deliverSpatial_alike refl blind unread _ (spatial_step _ kind) (begun same now)) rfl

/-- **`Route.cancelPointer`.** The pointing device is gone. -/
theorem cancelPointer_alike (refl : ∀ m, r m m) (blind : cfg.Blind) (unread : cfg.Unread) (same : s.Alike t) (now : Instant) :
    (cancelPointer cfg s now).Alike r (cancelPointer cfg t now) := by
  have streams : s.stream = t.stream := same.part (·.stream)
  have out := deliverSpatial_alike refl blind unread (Validator.repairs lim s.stream) (spatial_repairs s.stream)
    (begun (r := r) same now)
  unfold cancelPointer
  dsimp only
  rw [show Validator.repairs lim t.stream = Validator.repairs lim s.stream by rw [streams]]
  have whole := finished out (congrArg (fun v : Validator.State => {v with held := [],inside := false,pinch := none}) streams)
    (xs := Validator.repairs lim s.stream) (ys := Validator.repairs lim s.stream)
  exact ⟨whole.state,whole.emissions,whole.errors,rfl⟩

/-! ## A group -/

/-- No view of this tree edits a text of several lines, and a text field has no handler for taps. -/
def _root_.LeanGtk.LaidOut.Plain (root : LaidOut μ lim) : Prop := ∀ t ∈ HitTarget.frontToBack root,
  t.node.source.props.editor = none ∧ (t.node.source.kind = .textField → t.handlers.onTap = none)

/-- The tree on the screen is such a tree. -/
def State.Plain (s : State μ lim α) : Prop := ∀ root, s.root = some root → root.Plain

/-- Then the view with the keyboard edits one text, and Space in a password field is a character. -/
theorem State.Plain.fielded {s : State μ lim α} (plain : s.Plain) (seated : s.Seated) : s.Fielded := by
  constructor
  · intro _
    cases found : activeEditor s with
    | none => rfl
    | some ed =>
      obtain ⟨_,_,found⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨_,_,found⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨r,root,t,mem,binding⟩ := seated.2 (Editors.lookup_nonempty found)
      unfold editorBinding at binding
      rw [(plain r root t mem).1] at binding
      cases a : t.handlers.onChange.isSome <;> rw [a] at binding <;> cases binding
  · intro secret t view
    obtain ⟨e,secret⟩ := Option.isSome_iff_exists.mp secret
    obtain ⟨f,live,text,_⟩ := secret_live secret
    obtain ⟨u,found,kind,_⟩ := seated.1 (by rw [(line_live live text).2.2.2.2]; rfl)
    cases view.symm.trans found
    unfold focused at view
    obtain ⟨_,_,view⟩ := Option.bind_eq_some_iff.mp view
    obtain ⟨r,root,view⟩ := Option.bind_eq_some_iff.mp view
    exact (plain r root t (List.mem_of_find?_eq_some view)).2 kind

/-- **Two groups of events that nobody can tell apart.** They are equally long, and each pair may take each other's place
in the routes that the events before it have made (`EventAlike`). -/
def BatchAlike (cfg : Config μ lim α) (s t : State μ lim α) (now : Instant) (es fs : List RawEvent) : Prop :=
  es.length = fs.length ∧ ∀ i e f, es[i]? = some e → fs[i]? = some f →
    EventAlike (batch cfg s now (es.take i)).state (batch cfg t now (fs.take i)).state e f

theorem BatchAlike.refl (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) (es : List RawEvent) :
    BatchAlike cfg s s now es es :=
  ⟨rfl,fun i e f left right => by cases left.symm.trans right; exact .refl _ e⟩

/-- Two texts that may come in each other's place are two texts for the field, or the same one. -/
theorem EventAlike.texts {x y : TextEvent} (event : EventAlike s t (.text x) (.text y)) : TextsAlike s t x y := by
  cases event with
  | same _ elsewhere =>
    rcases elsewhere with public_ | no
    · exact .inl ⟨public_,rfl⟩
    · exact absurd rfl (no x).1
  | text field field' does => exact .inr ⟨_,_,field,field',does⟩

/-- Every handler and every setting gives messages with the property that all messages have. -/
theorem handlers_any (h : Handlers μ) : h.Gives fun _ => True := by
  constructor <;> intros <;> first | trivial | exact ⟨fun _ => trivial,fun _ _ _ => trivial⟩

private theorem sub_any (sub : Sub μ) : sub.Gives fun _ => True := by
  induction sub with
  | every => trivial
  | activated => exact fun _ _ => trivial
  | commands => exact ⟨fun _ _ => trivial,fun _ _ _ => trivial,fun _ _ _ _ => trivial⟩
  | inWindow _ _ ih => exact ih
  | _ => exact fun _ => trivial

theorem gives_any (cfg : Config μ lim α) : cfg.Gives fun _ => True where
  subscriptions s _ := sub_any s
  commands := ⟨fun _ _ => trivial,fun _ _ _ => trivial,fun _ _ _ _ => trivial⟩
  handler _ _ _ _ _ _ := trivial
  onGesture _ _ _ _ _ := trivial
  keyReply _ _ _ _ _ _ _ := trivial

/-- An editor, the views and the handlers stay what they are during a group. -/
private theorem batch_every [Unicode.LineEndsAlone] {P : Handlers μ → Prop} (h : s.Every P) (now : Instant)
    (raw : List RawEvent) : (batch cfg s now raw).state.Every P :=
  (batch_says (Q := fun _ => True) (gives_any cfg) (fun h _ => handlers_any h) h now raw).1

/-- **`Route.batch`.** A group of native events. -/
theorem batch_alike [Unicode.LineEndsAlone] (refl : ∀ m, r m m) (blind : cfg.Blind) (unread : cfg.Unread) (deaf : cfg.Deaf)
    (same : s.Alike t) (left : s.Every (Speaks lim r)) (right : t.Every (Speaks lim r)) (seated : s.Seated) (plain : s.Plain)
    (now : Instant) {es fs : List RawEvent} (events : BatchAlike cfg s t now es fs) :
    (batch cfg s now es).Alike r (batch cfg t now fs) := by
  have streams : s.stream = t.stream := same.part (·.stream)
  let acc (s : State μ lim α) (es : List RawEvent) : Output μ lim α :=
    (Validator.run lim s.stream es).events.foldl (deliver cfg) {state := {s with activation := s.activation.tick lim now}}
  have snoc (s : State μ lim α) (es : List RawEvent) (e : RawEvent) : acc s (es ++ [e]) =
      (Validator.step lim (Validator.run lim s.stream es).state e).events.foldl (deliver cfg) (acc s es) := by
    simp only [acc,Validator.run_snoc,List.foldl_append]
  have all : ∀ n, n ≤ es.length → (acc s (es.take n)).Alike r (acc t (fs.take n)) ∧
      (Validator.run lim s.stream (es.take n)).state = (Validator.run lim t.stream (fs.take n)).state := by
    intro n
    induction n with
    | zero =>
      intro _
      simp only [List.take_zero,acc,Validator.run_nil,List.foldl_nil]
      exact ⟨begun same now,streams⟩
    | succ n ih =>
      intro small
      obtain ⟨before,stream⟩ := ih (Nat.le_of_succ_le small)
      have at_ : es[n]? = some es[n] := List.getElem?_eq_getElem small
      have small' : n < fs.length := events.1 ▸ small
      have at' : fs[n]? = some fs[n] := List.getElem?_eq_getElem small'
      have event := events.2 n _ _ at_ at'
      have every := batch_every (cfg := cfg) left now (es.take n)
      have every' := batch_every (cfg := cfg) right now (fs.take n)
      have seat := batch_seated cfg s now (es.take n) seated
      have shown : (batch cfg s now (es.take n)).state.Plain := by
        intro root at_
        rw [(batch_shows cfg s now (es.take n)).1] at at_
        exact plain root at_
      have fielded := shown.fielded seat
      rw [List.take_add_one,List.take_add_one,at_,at',Option.toList_some,Option.toList_some,snoc,snoc,Validator.run_snoc,
        Validator.run_snoc,← stream]
      generalize es[n] = e at event ⊢
      generalize fs[n] = f at event ⊢
      have event : EventAlike (acc s (es.take n)).state (acc t (fs.take n)).state e f :=
        event.at_ (acc s (es.take n)).state.stream (acc t (fs.take n)).state.stream (acc s (es.take n)).state.activation
          (acc t (fs.take n)).state.activation
      cases kind : spatial e with
      | true =>
        have eq : e = f := by cases event <;> first | rfl | cases kind
        subst eq
        exact ⟨deliverSpatial_alike refl blind unread _ (spatial_step _ kind) before,rfl⟩
      | false =>
        have kind' : spatial f = false := by cases event <;> first | exact kind | rfl
        rw [typed_step _ kind,typed_step _ kind']
        refine ⟨?_,rfl⟩
        simp only [List.foldl_cons,List.foldl_nil]
        cases e with
        | key k =>
          cases f with
          | key l =>
            refine deliver_alike before rfl (event.observed _) ?_ ?_
            · rw [deaf.subscriptions,deaf.subscriptions]
              exact ⟨rfl,fun _ _ _ no => by cases no⟩
            · exact answerKey_alike refl blind deaf before.state every every' seat ⟨fielded.one,fielded.field⟩ _ event
          | _ => cases event
        | text x =>
          cases f with
          | text y =>
            refine deliver_alike (token := none) before rfl rfl ?_ ?_
            · rw [subscribed_text,subscribed_text]
              exact ⟨rfl,fun _ _ _ no => by cases no⟩
            · exact answerText_alike refl blind before.state every every' seat event.texts
          | _ => cases event
        | _ => cases kind
  have whole := all es.length (Nat.le_refl _)
  rw [List.take_length,show fs.take es.length = fs by rw [events.1,List.take_length]] at whole
  exact finished whole.1 whole.2

end Route
end LeanGtk
