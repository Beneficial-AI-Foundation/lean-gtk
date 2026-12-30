import LeanGtk.App.LoginRoute.Base

/-! # A text event in two runs (Plan.md §4.9 X-6, §4.11 C-5, review/PLAN.md §4b.route)

The general part is in `App/LoginRoute/Base.lean`. No running code uses this module. -/

namespace LeanGtk.Route

variable {μ α : Type} {lim : Limits}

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
      exact (multiline_alike refl blind.tells same _ _).2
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
      · exact changed_same refl blind.tells (same.typed (.some (.refl _))) rfl _ _
  · obtain ⟨f,live,line,hidden⟩ := secret_live field
    obtain ⟨g,live',line',_⟩ := secret_live field'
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
      · exact changed_alike refl blind.tells (same.typed (.some alike.endLocal)) rfl rfl view view'
          (live_every left live _ (.head _)) (by unfold Editor.endLocal; split <;> exact hidden) twin.endLocal
          (fun _ ok => a.input.step_lined own (lines x) ok) (fun _ ok => b.input.step_lined own' (lines y) ok)

/-- A text issues no token, and nobody listens to it. -/
theorem subscribed_text (subs : List (Sub μ)) (x : TextEvent) : subscribed subs ⟨.text x,false⟩ none = [] := by
  simp only [subscribed,Bool.false_eq_true,↓reduceIte]
  refine List.filterMap_eq_nil_iff.mpr fun sub _ => ?_
  cases sub <;> rfl

/-- **`Route.answer` for a text.** -/
theorem answerText_alike [Unicode.LineEndsAlone] {r : μ → μ → Prop} (refl : ∀ m, r m m) {cfg : Config μ lim α}
    (blind : cfg.Blind) {s t : State μ lim α} (same : s.Alike t) (left : s.Every (Speaks lim r))
    (right : t.Every (Speaks lim r)) (seated : s.Seated) {x y : TextEvent} (texts : TextsAlike s t x y) :
    (answer (cfg.during none) none s ⟨.text x,false⟩).Alike r (answer (cfg.during none) none t ⟨.text y,false⟩) := by
  have blind : (cfg.during none).Blind := ⟨blind.handler,blind.keyReply,blind.clear,blind.accept⟩
  change (receive (cfg.during none) _ ⟨.text x,false⟩).Alike r (receive (cfg.during none) _ ⟨.text y,false⟩)
  rw [receive_text,receive_text,← carried_alike blind same]
  exact routeText_alike refl blind (same.carry (carried (cfg.during none) s)) left right seated texts

/-- **`Route.native` for a text.** -/
theorem nativeText_alike [Unicode.LineEndsAlone] {r : μ → μ → Prop} (refl : ∀ m, r m m) {cfg : Config μ lim α}
    (blind : cfg.Blind) {s t : State μ lim α} (same : s.Alike t) (left : s.Every (Speaks lim r))
    (right : t.Every (Speaks lim r)) (seated : s.Seated) (now : Instant) {x y : TextEvent} (texts : TextsAlike s t x y) :
    (native cfg s now (.text x)).Alike r (native cfg t now (.text y)) := by
  have lets (v : Validator.State) (z : TextEvent) : Lets lim v (.text z) := ⟨rfl,rfl,fun no => by cases no⟩
  refine native_alike same now (lets _ x) (lets _ y) (fun _ => rfl) (fun _ => rfl) (token := none) rfl ?_ ?_
  · rw [subscribed_text,subscribed_text]
    exact ⟨rfl,fun _ _ _ no => by cases no⟩
  · have clock : s.activation = t.activation := same.part (·.activation)
    rw [← clock]
    exact answerText_alike refl blind (same.at_ (s.activation.tick lim now)) left right seated texts

end LeanGtk.Route
