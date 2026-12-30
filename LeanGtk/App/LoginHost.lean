import LeanGtk.App.LoginHost.Said
import LeanGtk.App.LoginRoute
import LeanGtk.App.LoginTurn.Moved

/-! # One portion of a turn in two runs of the sign-in program (Plan.md §4.9 X-6, §4.11 C-5, review/PLAN.md §4b.host)

The files in `App/LoginHost/` say what one window does with an input and with a portion of messages, for any program. Here is the
sign-in program: what its model does, and why the text of the password field and the secret of the program stay in step
(`Login.settled`).

No running code uses this module. -/

namespace LeanGtk.Login

open Windows

variable {lim : Limits}

/-! ## The model -/

/-- The model after these messages. -/
def model (check : String → Outcome) (m : Model) (msgs : List Msg) : Model := msgs.foldl (fun m msg => step check msg m) m

theorem model_append (check : String → Outcome) (m : Model) (xs ys : List Msg) :
    model check m (xs ++ ys) = model check (model check m xs) ys := List.foldl_append

/-- **The two secrets look the same after alike messages**, whatever the checks say. -/
theorem model_secret (c d : String → Outcome) {xs ys : List Msg} (msgs : Pairs (Msg.Alike lim) xs ys) {a b : Model}
    (shown : a.shown = b.shown) (secret : a.secret.Alike lim b.secret) (answer : answers c a xs = answers d b ys) :
    (model c a xs).secret.Alike lim (model d b ys).secret := by
  induction xs generalizing a b ys with
  | nil => rcases msgs.elim with ⟨_,rfl⟩ | ⟨_,_,_,_,no,_⟩
           · exact secret
           · cases no
  | cons x xs ih =>
    rcases msgs.elim with ⟨no,_⟩ | ⟨_,y,_,ys,eq,rfl,head,tail⟩
    · cases no
    cases eq
    rw [answers_cons,answers_cons,← shown] at answer
    have next : (step c x a).secret.Alike lim (step d y b).secret := by
      cases head with
      | typed field same => simp only [step,shown]; split <;> first | exact same | exact secret
      | same =>
        cases x with
        | typed field s => simp only [step,shown]; split <;> first | rfl | exact secret
        | submit => simp only [step]; split <;> split <;> rfl
        | act => rfl
    cases head with
    | typed field same =>
      exact ih tail (step_alike (lim := lim) c d (.typed field same) shown (by simp)) next (by simpa using answer)
    | same =>
      cases x with
      | submit =>
        cases phase : a.shown.phase with
        | signedOut =>
          simp only [phase,List.singleton_append,List.cons.injEq] at answer
          exact ih tail (step_alike (lim := lim) c d (.same _) shown fun _ _ => answer.1) next answer.2
        | signedIn =>
          simp only [phase,List.nil_append] at answer
          exact ih tail (step_alike (lim := lim) c d (.same _) shown (by simp [phase])) next answer
      | _ => exact ih tail (step_alike (lim := lim) c d (.same _) shown (by simp)) next (by simpa using answer)

/-- Every edit is one of a field that has existed. -/
def Timely (k : Nat) (msgs : List Msg) : Prop := ∀ msg ∈ msgs, ∀ field s, msg = .typed field s → field ≤ k

private def Edit (msg : Msg) : Prop := ∃ field s, msg = .typed field s

private theorem plain_or (msg : Msg) : msg.Plain ∨ Edit msg := by
  cases msg with
  | typed field s => exact .inr ⟨field,s,rfl⟩
  | _ => exact .inl fun _ _ no => by cases no

/-- The secret is gone, and none of these messages can bring one. -/
private structure Shut (m : Model) (msgs : List Msg) : Prop where
  empty : m.secret = .empty
  timely : Timely m.shown.field msgs
  closed : m.shown.phase = .signedIn ∨ ∀ msg ∈ msgs, ∀ field s, msg = .typed field s → field < m.shown.field

private theorem Shut.step {m : Model} {x : Msg} {xs : List Msg} (h : Shut m (x :: xs)) (check : String → Outcome) :
    Shut (Login.step check x m) xs := by
  obtain ⟨⟨phase,failed,number⟩,secret⟩ := m
  obtain ⟨empty,timely,closed⟩ := h
  have rest : Timely number xs := fun msg mem => timely msg (.tail _ mem)
  have next : ∀ msg ∈ xs, ∀ field s, msg = .typed field s → field < number+1 :=
    fun msg mem field s eq => Nat.lt_succ_of_le (rest msg mem field s eq)
  have more : Timely (number+1) xs := fun msg mem field s eq => Nat.le_of_lt (next msg mem field s eq)
  have closed' := closed.imp_right fun h msg mem => h msg (.tail _ mem)
  cases x with
  | typed field s =>
    have no : ¬(phase = .signedOut ∧ field = number) := by
      rintro ⟨rfl,rfl⟩
      rcases closed with h | h
      · cases h
      · exact Nat.lt_irrefl _ (h _ (.head _) _ _ rfl)
    simp only [Login.step,no,ite_false]
    exact ⟨empty,rest,closed'⟩
  | submit =>
    cases phase with
    | signedIn => exact ⟨rfl,rest,.inl rfl⟩
    | signedOut =>
      simp only [Login.step]
      cases secret.release check
      · exact ⟨rfl,more,.inl rfl⟩
      · exact ⟨rfl,more,.inr next⟩
  | act a =>
    cases a <;> cases phase
    · exact ⟨rfl,more,.inr next⟩
    · exact ⟨rfl,rest,.inl rfl⟩
    · exact ⟨rfl,more,.inr next⟩
    · exact ⟨rfl,more,.inr next⟩

private theorem Shut.model {xs ys : List Msg} {m : Model} (h : Shut m (xs ++ ys)) (check : String → Outcome) :
    Shut (Login.model check m xs) ys := by
  induction xs generalizing m with
  | nil => exact h
  | cons x xs ih => exact ih (Shut.step h check)

/-- A message that is no edit shuts everything that came before. -/
private theorem shut {xs ys : List Msg} {m : Model} (timely : Timely m.shown.field (xs ++ ys)) (other : ∃ x ∈ xs, x.Plain)
    (check : String → Outcome) : Shut (Login.model check m xs) ys := by
  induction xs generalizing m with
  | nil => obtain ⟨_,no,_⟩ := other; cases no
  | cons x xs ih =>
    have rest : Timely m.shown.field (xs ++ ys) := fun msg mem => timely msg (.tail _ mem)
    rcases plain_or x with plain | ⟨field,s,rfl⟩
    · have : Shut (step check x m) (xs ++ ys) := by
        obtain ⟨⟨phase,failed,number⟩,secret⟩ := m
        have next : ∀ msg ∈ xs ++ ys, ∀ field s, msg = .typed field s → field < number+1 :=
          fun msg mem field s eq => Nat.lt_succ_of_le (rest msg mem field s eq)
        have more : Timely (number+1) (xs ++ ys) := fun msg mem field s eq => Nat.le_of_lt (next msg mem field s eq)
        cases x with
        | typed field s => exact absurd rfl (plain field s)
        | submit =>
          cases phase with
          | signedIn => exact ⟨rfl,rest,.inl rfl⟩
          | signedOut =>
            simp only [Login.step]
            cases secret.release check
            · exact ⟨rfl,more,.inl rfl⟩
            · exact ⟨rfl,more,.inr next⟩
        | act a =>
          cases a <;> cases phase
          · exact ⟨rfl,more,.inr next⟩
          · exact ⟨rfl,rest,.inl rfl⟩
          · exact ⟨rfl,more,.inr next⟩
          · exact ⟨rfl,more,.inr next⟩
      exact this.model check
    · have same : (step check (.typed field s) m).shown = m.shown := by simp only [step]; split <;> rfl
      refine ih (m := step check (.typed field s) m) (by rw [same]; exact rest) ?_
      obtain ⟨y,mem,plain⟩ := other
      rcases List.mem_cons.mp mem with rfl | mem
      · exact absurd rfl (plain field s)
      · exact ⟨y,mem,plain⟩

/-- The check that `Login.after` uses. -/
private def no : String → Outcome := fun _ => .refused

/-- Edits alone do the same with every check. -/
private theorem model_edits {xs : List Msg} (edits : ∀ x ∈ xs, Edit x) (c d : String → Outcome) (m : Model) :
    model c m xs = model d m xs := by
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨_,_,rfl⟩ := edits x (.head _)
    exact ih (fun y mem => edits y (.tail _ mem)) _

/-- **When the program takes messages, the secret that it will have in the end stays the same**, whatever the check says. -/
theorem taken_secret (check : String → Outcome) (m : Model) (xs ys : List Msg) (timely : Timely m.shown.field (xs ++ ys)) :
    (model (fun _ => .refused) (model check m xs) ys).secret = (model (fun _ => .refused) m (xs ++ ys)).secret := by
  rw [model_append]
  by_cases other : ∃ x ∈ xs, x.Plain
  · have one := (Shut.model (ys := []) (by simpa using shut timely other check) no).empty
    have two := (Shut.model (ys := []) (by simpa using shut timely other no) no).empty
    exact one.trans two.symm
  · rw [model_edits (fun x mem => (plain_or x).resolve_left fun h => other ⟨x,mem,h⟩) check (fun _ => .refused)]

/-- **Without a secret, edits of old fields bring none**, and neither do edits after the sign-in. -/
theorem empty_stays (check : String → Outcome) {m : Model} {msgs : List Msg} (empty : m.secret = .empty)
    (timely : Timely m.shown.field msgs)
    (closed : m.shown.phase = .signedIn ∨ ∀ msg ∈ msgs, ∀ field s, msg = .typed field s → field < m.shown.field) :
    (model check m msgs).secret = .empty :=
  (Shut.model (ys := []) ⟨empty,by simpa using timely,by simpa using closed⟩ check).empty

/-! ## The text of the field and the secret of the program -/

/-- The secret after all these messages, as `Login.after` counts it. -/
private def final (m : Model) (msgs : List Msg) : Secret := (model (fun _ => .refused) m msgs).secret

/-- The message is an edit of field `k` that brings this text. -/
def EditOf (k : Nat) (msg : Msg) (text : String) : Prop :=
  ∃ s, msg = .typed k s ∧ (Lined text → s.holds text = true)

/-- What one input sent, if the field had the text `x` before and has `y` now: no edit and the
same text, or one edit, which brings `y`. -/
def Follows (k : Nat) (x y : String) (sent : List Msg) : Prop :=
  (y = x ∧ ∀ m ∈ sent, m.Plain) ∨
    ∃ before m after, sent = before ++ m :: after ∧ (∀ n ∈ before, n.Plain) ∧ (∀ n ∈ after, n.Plain) ∧ EditOf k m y

theorem Timely.alike {k : Nat} {xs ys : List Msg} (same : Pairs (Msg.Alike lim) xs ys) (h : Timely k xs) :
    Timely k ys := by
  intro y mem field s eq
  obtain ⟨i,at_⟩ := List.getElem?_of_mem mem
  have small : i < xs.length := same.1 ▸ (List.getElem?_eq_some_iff.mp at_).1
  have one := same.2 i _ _ (List.getElem?_eq_getElem small) at_
  subst eq
  have mem' := List.getElem_mem small
  generalize xs[i] = x at one mem'
  cases one with
  | typed _ _ => exact h _ mem' _ _ rfl
  | same => exact h _ mem' _ _ rfl

private theorem other_alike {xs ys : List Msg} (same : Pairs (Msg.Alike lim) xs ys) :
    (∃ x ∈ xs, x.Plain) ↔ ∃ y ∈ ys, y.Plain := by
  have both {x y : Msg} (h : x.Alike lim y) : x.Plain ↔ y.Plain := by
    cases h with
    | typed => exact ⟨fun no => absurd rfl (no _ _),fun no => absurd rfl (no _ _)⟩
    | same => exact .rfl
  constructor
  · rintro ⟨x,mem,plain⟩
    obtain ⟨i,at_⟩ := List.getElem?_of_mem mem
    have small : i < ys.length := same.1 ▸ (List.getElem?_eq_some_iff.mp at_).1
    exact ⟨_,List.getElem_mem small,(both (same.2 i _ _ at_ (List.getElem?_eq_getElem small))).mp plain⟩
  · rintro ⟨y,mem,plain⟩
    obtain ⟨i,at_⟩ := List.getElem?_of_mem mem
    have small : i < xs.length := same.1 ▸ (List.getElem?_eq_some_iff.mp at_).1
    exact ⟨_,List.getElem_mem small,(both (same.2 i _ _ (List.getElem?_eq_getElem small) at_)).mpr plain⟩

private theorem final_plain {m : Model} {xs : List Msg} (timely : Timely m.shown.field xs) (other : ∃ x ∈ xs, x.Plain) :
    final m xs = .empty := (shut (ys := []) (by simpa using timely) other _).empty

theorem edits_shown {xs : List Msg} (edits : ∀ x ∈ xs, Edit x) (c : String → Outcome) (m : Model) :
    (model c m xs).shown = m.shown := by
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨_,_,rfl⟩ := edits x (.head _)
    refine (ih (fun y mem => edits y (.tail _ mem)) _).trans ?_
    simp only [step]; split <;> rfl

private theorem last_edit {k : Nat} {x y : String} {sent : List Msg} (follows : Follows k x y sent)
    (edits : ∀ m ∈ sent, Edit m) : (sent = [] ∧ y = x) ∨ ∃ s, sent = [.typed k s] ∧ (Lined y → s.holds y = true) := by
  have never {xs : List Msg} (plain : ∀ m ∈ xs, m.Plain) (edits : ∀ m ∈ xs, Edit m) : xs = [] := by
    cases xs with
    | nil => rfl
    | cons m _ =>
      obtain ⟨f,s,eq⟩ := edits m (.head _)
      exact absurd eq (plain m (.head _) f s)
  rcases follows with ⟨eq,plain⟩ | ⟨before,m,after,rfl,early,plain,s,rfl,has⟩
  · exact .inl ⟨never plain edits,eq⟩
  · cases never early fun m mem => edits m (by simp [mem])
    cases never plain fun m mem => edits m (by simp [mem])
    exact .inr ⟨s,rfl,has⟩

/-- **After one input the editors are in step with the secrets in both runs or in neither**, if they were before. -/
private theorem in_step {a b : Model} (shown : a.shown = b.shown) {q q' new new' later later' : List Msg}
    (queue : Pairs (Msg.Alike lim) q q') (sent : Pairs (Msg.Alike lim) new new') (rest : Pairs (Msg.Alike lim) later later')
    (timely : Timely a.shown.field (q ++ new ++ later)) (plain : ∀ m ∈ later, m.Plain) {k k' : Nat} {x x' y y' : String}
    (before : (final a (q ++ later)).holds x = (final b (q' ++ later')).holds x')
    (left : Follows k x y new) (right : Follows k' x' y' new')
    (current : final a q = .empty ∨ a.shown.phase = .signedOut ∧ k = a.shown.field)
    (current' : final b q' = .empty ∨ b.shown.phase = .signedOut ∧ k' = b.shown.field)
    (line : Lined y) (line' : Lined y') (empty : Secret.empty.holds y = Secret.empty.holds y') :
    (final a (q ++ new ++ later)).holds y = (final b (q' ++ new' ++ later')).holds y' := by
  have all := (queue.append sent).append rest
  by_cases other : ∃ m ∈ q ++ new ++ later, m.Plain
  · rw [final_plain timely other,final_plain (shown ▸ timely.alike all) ((other_alike all).mp other)]
    exact empty
  have edits : ∀ m ∈ q ++ new ++ later, Edit m := fun m mem => (plain_or m).resolve_left fun h => other ⟨m,mem,h⟩
  have edits' : ∀ m ∈ q' ++ new' ++ later', Edit m := fun m mem => (plain_or m).resolve_left fun h =>
    other ((other_alike all).mpr ⟨m,mem,h⟩)
  have done : later = [] := by
    cases later with
    | nil => rfl
    | cons m _ => exact absurd ⟨m,by simp,plain m (.head _)⟩ other
  subst done
  have done : later' = [] := List.length_eq_zero_iff.mp rest.1.symm
  subst done
  simp only [List.append_nil] at *
  rcases last_edit left fun m mem => edits m (List.mem_append_right _ mem) with ⟨rfl,rfl⟩ | ⟨s,rfl,has⟩
  · have none : new' = [] := List.length_eq_zero_iff.mp sent.1.symm
    subst none
    rcases last_edit right (by simp) with ⟨_,rfl⟩ | ⟨_,no,_⟩
    · simpa using before
    · cases no
  · rcases last_edit right fun m mem => edits' m (List.mem_append_right _ mem) with ⟨rfl,_⟩ | ⟨s',rfl,has'⟩
    · cases sent.1
    have number : k = k' := by
      cases sent.2 0 _ _ rfl rfl <;> rfl
    subst number
    have took (m : Model) (xs : List Msg) (s : Secret) (edits : ∀ x ∈ xs, Edit x) :
        final m (xs ++ [.typed k s]) =
          if m.shown.phase = .signedOut ∧ k = m.shown.field then s else final m xs := by
      unfold final
      rw [model_append]
      change (step no (.typed k s) (model no m xs)).secret = _
      simp only [step,edits_shown edits no]
      split <;> rfl
    rw [took a q s fun x mem => edits x (by simp [mem]),took b q' s' fun x mem => edits' x (by simp [mem]),← shown]
    split
    · rw [has line,has' line']
    · rename_i off
      rw [current.resolve_right off,current'.resolve_right (shown ▸ off)]
      exact empty

/-! ## What the field of the program sends -/

/-- The number of the password field that has the keyboard: the one that its next edit will name. -/
def number {α : Type} (s : Route.State Msg lim α) : Option Nat :=
  (Route.focused s).bind fun t => t.handlers.onChange.bind fun f => match f "" with
    | .typed field _ => some field
    | _ => none

/-- Every text field on the screen tells the program its new text. -/
def Telling (u : Nature Msg) : Prop := u.kind = .textField → u.handlers.onChange.isSome = true

private theorem telling (account : String) (m : Model) :
    (∀ n ∈ (main account m).nodes.toList, n.Each Telling) ∧ ∀ n ∈ (status m.shown).nodes.toList, n.Each Telling := by
  obtain ⟨⟨phase,failed,number⟩,s⟩ := m
  constructor <;> cases phase
  all_goals
    repeat' first
      | exact List.forall_mem_nil _
      | refine List.forall_mem_cons.mpr ⟨?_,?_⟩
      | refine Nested.Every.node (α := Node Msg) ?_ ?_
  all_goals exact fun h => by first | rfl | cases h

/-- **In every run each text field on the screen tells the program its new text.** -/
theorem telling_run {account : String} {check : String → Outcome} {profile : Option Windows.Restricted.Profile}
    {cfg : Runtime.Config Msg lim} {serialize : Bool} {m : Machine lim}
    {entries : List (Windows.History.Entry Model Msg Empty Unit lim)}
    (run : Windows.History.Run profile (program account check) cfg .ordinary serialize m entries) {o : WindowRoster.Owner}
    {w : Windows.WindowState Msg lim} (here : m.state.windows[o]? = some w) {r : LaidOut Msg lim}
    (root : w.host.route.root = some r) : r.Each Telling := by
  refine run.natures (fun h => by cases h) (fun s scale ws ok w mem n here => ?_) here root
  rw [Scene.checked_windows ok] at mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact (telling account s).1 n (Array.mem_toList_iff.mpr here)
  · cases List.mem_singleton.mp mem
    exact (telling account s).2 n (Array.mem_toList_iff.mpr here)

private theorem Quiet.speaks {cfg : Host.Config Msg lim} (quiet : Quiet lim cfg) : (Host.routing cfg []).Gives Msg.Plain where
  subscriptions := by simp [Host.routing]
  commands := quiet.commands
  handler target sig slot m own said := by
    change (cfg.routing.handler target sig slot).message = some m at said
    rw [quiet.handler] at said
    exact (Route.Config.Gives.default (lim := lim) (α := Unit) Msg.Plain).handler target sig slot m own said
  onGesture t a m _ said := quiet.gestures t a m said
  keyReply t key r m own answer said := by
    change cfg.routing.keyReply _ _ = _ at answer
    rw [quiet.keyReply] at answer
    exact (Route.Config.Gives.default (lim := lim) (α := Unit) Msg.Plain).keyReply t key r m own answer said

/-- Quiet settings bring no edit of the password. -/
theorem Quiet.gives_plain {cfg : Host.Config Msg lim} (quiet : Quiet lim cfg) : cfg.routing.Gives Msg.Plain where
  subscriptions := by rw [quiet.subscriptions]; simp
  commands := quiet.speaks.commands
  handler := quiet.speaks.handler
  onGesture := quiet.speaks.onGesture
  keyReply := quiet.speaks.keyReply

/-- What the lemmas about one route ask of the settings holds for quiet settings. -/
theorem Quiet.plain {cfg : Host.Config Msg lim} (quiet : Quiet lim cfg) :
    (Host.routing cfg []).Plain Msg.Plain where
  tells := (quiet.blind []).during
  chords token b mem := (quiet.speaks.during token).commands.shortcuts b mem
  subscriptions _ _ := by unfold Route.subscribed; split <;> rfl

/-- **Only a new text brings an edit of the password.** No view says one to a press, a key or a gesture, also while a token for
the taps is given. -/
theorem Quiet.mute {cfg : Host.Config Msg lim} (quiet : Quiet lim cfg) (k : Nat) (o : WindowRoster.Owner)
    (token : Option UserActivation) : ((Host.routing cfg []).during token).Mute (Held k o) Msg.Plain where
  calls t sig own other x sent := by
    obtain ⟨c,called,sent⟩ := List.mem_filterMap.mp sent
    obtain ⟨m,said,rfl⟩ := Option.map_eq_some_iff.mp sent
    obtain ⟨here,eq⟩ := EventDispatch.run_from called
    rw [eq] at said
    rcases own _ here with ⟨_,_,gives⟩ | ⟨_,field,secret,_,is⟩
    · exact (quiet.speaks.during token).handler _ _ _ _ gives said
    · exfalso
      have tap : c.slot.node.source.handlers.onTap = none := by rw [is]; rfl
      have adjust : c.slot.node.source.handlers.onAdjust = none := by rw [is]; rfl
      have over : c.slot.node.source.handlers.onHover = none := by rw [is]; rfl
      cases token with
      | none =>
        change (cfg.routing.handler t.id sig c.slot).message = _ at said
        rw [quiet.handler,EventDispatch.controls_mute tap adjust over _ other] at said
        cases said
      | some token =>
        change (cfg.routing.handler t.id sig {c.slot with node := Route.tellRow _ _ c.slot.node}).message = _ at said
        have parts (n : LaidOut Msg lim) (set) (tap : n.source.handlers.onTap = none) (adjust : n.source.handlers.onAdjust = none)
            (over : n.source.handlers.onHover = none) : (Route.tellRow (some token) set n).source.handlers.onTap = none ∧
              (Route.tellRow (some token) set n).source.handlers.onAdjust = none ∧
              (Route.tellRow (some token) set n).source.handlers.onHover = none := by
          unfold Route.tellRow
          split
          · exact ⟨tap,adjust,over⟩
          · exact ⟨by change Option.map _ _ = none; rw [tap]; rfl,adjust,over⟩
        obtain ⟨tap,adjust,over⟩ := parts c.slot.node (Host.routing cfg []).commands.activated tap adjust over
        rw [quiet.handler] at said
        have silent := EventDispatch.controls_mute (slot := {c.slot with
          node := Route.tellRow (some token) (Host.routing cfg []).commands.activated c.slot.node}) tap adjust over t.id other
        cases silent.symm.trans said
  onGesture t a m _ said := quiet.gestures t a m said
  drag h own g has := by
    rcases own with ⟨_,_,gives⟩ | ⟨_,_,_,_,rfl⟩
    · exact gives.drag g has
    · cases has
  onMagnify h own f e has := by
    rcases own with ⟨_,_,gives⟩ | ⟨_,_,_,_,rfl⟩
    · exact gives.onMagnify f e has
    · cases has
  onAdjust h own f a m has said := by
    rcases own with ⟨_,_,gives⟩ | ⟨_,_,_,_,rfl⟩
    · exact gives.onAdjust f a m has said
    · cases has
  onDrop h own f d has := by
    rcases own with ⟨_,_,gives⟩ | ⟨_,_,_,_,rfl⟩
    · exact gives.onDrop f d has
    · cases has
  pressed r g command b p tap has own vow x sent := by
    rw [Route.calls_pressed (Host.routing cfg []) token command r g has quiet.handler] at sent
    split at sent
    · obtain ⟨y,said,rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp sent)
      obtain ⟨u,_,from',rfl⟩ := own.2 g has
      obtain ⟨n,mem,said⟩ := List.exists_of_findSome?_eq_some said
      obtain ⟨m,tap,rfl⟩ := Option.map_eq_some_iff.mp said
      have plain : m.Plain := by
        rcases from' n mem with ⟨_,_,gives⟩ | ⟨_,_,_,_,is⟩
        · exact gives.onTap m tap
        · rw [is] at tap; cases tap
      change (Route.chosen token command m).Plain
      unfold Route.chosen
      cases token <;> cases command <;> first | exact plain | exact vow _ _ rfl
    · cases sent

/-- A command that a press keeps brings no edit of the password. -/
theorem Quiet.table {cfg : Host.Config Msg lim} (quiet : Quiet lim cfg) (token : Option UserActivation) (ref : CommandRef)
    (f : UserActivation → Msg) (x : UserActivation) (found : ((Host.routing cfg []).during token).table ref = some f) : (f x).Plain :=
  quiet.speaks.kept token ref f x found

/-- **A view that edits one line of text is the password field.** -/
theorem focused_field {s : Route.State Msg lim SecureAction.State} {k : Nat} {o : WindowRoster.Owner} (ready : s.Ready (Held k o))
    (tell : ∀ r, s.root = some r → r.Each Telling) (some_ : s.editor.isSome = true) :
    ∃ t field secret, Route.focused s = some t ∧ t.handlers = fieldHandlers field secret := by
  obtain ⟨t,found,kind,_⟩ := ready.seated.1 some_
  have held : Held k o t.handlers := Route.focused_every ready.every found t.node (by simp)
  rcases held with ⟨_,none,_⟩ | ⟨_,field,secret,_,eq⟩
  · obtain ⟨root,shown,mem⟩ : ∃ root, s.root = some root ∧ t ∈ HitTarget.frontToBack root := by
      have found := found
      unfold Route.focused at found
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at found
      obtain ⟨_,_,root,shown,found⟩ := found
      exact ⟨root,shown,List.mem_of_find?_eq_some found⟩
    have := t.nature_of_mem (tell root shown) mem kind
    change t.handlers.onChange.isSome = true at this
    rw [none] at this
    cases this
  · exact ⟨t,field,secret,found,eq⟩

/-- What they ask of a route holds in every run. -/
theorem said {cfg : Host.Config Msg lim} (quiet : Quiet lim cfg) {s : Route.State Msg lim SecureAction.State} {k : Nat}
    {o : WindowRoster.Owner} [Unicode.LineEndsAlone] (ready : s.Ready (Held k o))
    (tell : ∀ r, s.root = some r → r.Each Telling) :
    s.Telling Msg.Plain (EditOf ((number s).getD 0)) (Host.routing cfg []) := by
  have view := focused_field ready tell
  constructor
  · exact (ready.plain.fielded ready.seated).one
  · intro some_
    obtain ⟨t,field,secret,found,eq⟩ := view some_
    refine ⟨t,fun x => .typed field (.typed (Field.singleLine x)),found,by rw [eq]; rfl,fun x => ?_⟩
    have : (number s).getD 0 = field := by
      unfold number; rw [found]; dsimp only [Option.bind]; rw [eq]; rfl
    rw [this]
    refine ⟨_,rfl,fun line => ?_⟩
    change ((if Field.singleLine (Field.singleLine x) = x then Outcome.accepted else .refused) == .accepted) = true
    rw [line.singleLine,line.singleLine,ite_eq_left rfl]
    rfl
  · intro some_ t found token e r answer m has
    obtain ⟨t',field,secret,found',eq⟩ := view some_
    cases found.symm.trans found'
    have : r.message = none := by
      cases token with
      | none =>
        have answer : EventDispatch.widgetReply t e = some r := by rw [← quiet.keyReply]; exact answer
        exact EventDispatch.widgetReply_mute t e (by rw [eq]; rfl) (by rw [eq]; rfl) answer
      | some token =>
        change cfg.routing.keyReply _ e = some r at answer
        rw [quiet.keyReply] at answer
        refine EventDispatch.widgetReply_mute _ e ?_ ?_ answer
        · change (Route.tellRow _ _ _).source.handlers.onTap = none
          have : t.node.source.handlers.onTap = none := by change t.handlers.onTap = none; rw [eq]; rfl
          unfold Route.tellRow; split
          · exact this
          · change Option.map _ _ = none; rw [this]; rfl
        · change (Route.tellRow _ _ _).source.handlers.onAdjust = none
          have : t.node.source.handlers.onAdjust = none := by change t.handlers.onAdjust = none; rw [eq]; rfl
          unfold Route.tellRow; split <;> exact this
    rw [this] at has
    cases has

/-! ## One input of a window -/

/-- The secret that the program will have when the messages of this host and these later ones have arrived. -/
def ahead (m : Model) (h : Host.State Msg lim) (later : List (Host.Pending Msg)) : Secret :=
  (after m (h.queue.items.toList ++ later)).secret

/-- `Login.settled` for a model, a host and the messages that come later: the text of the editor is the one that the program
has or is about to get. There is no answer for an editor that was made from an old view. -/
def level (m : Model) (h : Host.State Msg lim) (later : List (Host.Pending Msg)) : Option Bool :=
  (h.route.editor.filter (!·.stale)).map fun ed => (ahead m h later).holds ed.input.buffer.text

theorem settled_level (m : Machine lim) (w : Windows.WindowState Msg lim) :
    settled m w = level m.state.model w.host (m.todo.flatMap (·.2.unread)) := rfl

/-- **The view with the keyboard is not behind the program in a way that counts.** The program is about to have no secret, or
the field with the keyboard is the one whose edits it takes. -/
def Current (m : Model) (h : Host.State Msg lim) (more : List (Host.Pending Msg)) : Prop :=
  ahead m h more = .empty ∨ m.shown.phase = .signedOut ∧ (h.route.editor.isSome = true → number h.route = some m.shown.field)

/-- **The host drops no waiting message.** A message may belong to a view, as the one of a button that a screen reader
presses. That view is still there. -/
def Arrives (h : Host.State Msg lim) (more : List (Host.Pending Msg)) : Prop :=
  ∀ x ∈ h.queue.items.toList ++ more, Commands.live h.route.session x.owner = true

/-- The inputs after which the keyboard is still in the same field: a text, a key other than Tab, the answer to a paste, the clock,
the answer of a task, and what does not reach the router. No timer and no task may bring an edit. Only a command makes one, and
the program has none. -/
def Kept (h : Host.State Msg lim) : HostInput Msg Unit → Prop
  | .native (.text _) => True
  | .native (.key k) => Route.Stays h.route k
  | .native _ => False
  | .clock _ => ∀ t ∈ h.commands.timers.entries, t.message.Plain
  | .taskDone _ m => m.Plain
  | _ => True

/-- What one input adds to the messages. -/
structure Adds (top : Nat) (h : Host.State Msg lim) (i : HostInput Msg Unit) (out : Host.Output Msg lim)
    (new : List (Host.Pending Msg)) : Prop where
  /-- They come behind those that wait. -/
  order : out.state.queue.items.toList ++ out.retry = h.queue.items.toList ++ (i.unread ++ new)
  /-- No host drops one of them. -/
  free : ∀ x ∈ new, Commands.live h.route.session x.owner = true
  /-- No edit is for a later field. -/
  timely : Timely top (new.map (·.message))

/-- The same, and what becomes of the editor. -/
private structure Took (top k : Nat) (h : Host.State Msg lim) (i : HostInput Msg Unit) (out : Host.Output Msg lim)
    (new : List (Host.Pending Msg)) : Prop extends Adds top h i out new where
  editor : ∀ ed, h.route.editor = some ed → ∃ next, out.state.route.editor = some next ∧
    Follows k ed.input.buffer.text next.input.buffer.text (new.map (·.message)) ∧ Lined next.input.buffer.text ∧
    next.stale = ed.stale
  none : h.route.editor = none → out.state.route.editor = none
  /-- Only an event or a paste brings an edit. -/
  calm : (∀ e, i ≠ .native e) → (∀ t x, i ≠ .pasted t x) → ∀ x ∈ new, x.message.Plain

/-- Messages that are no edits, and an editor with the same text. -/
private theorem same_took {top k : Nat} {h : Host.State Msg lim} {i : HostInput Msg Unit} {out : Host.Output Msg lim}
    {new : List (Host.Pending Msg)}
    (order : out.state.queue.items.toList ++ out.retry = h.queue.items.toList ++ (i.unread ++ new))
    (free : ∀ x ∈ new, Commands.live h.route.session x.owner = true) (plain : ∀ x ∈ new, x.message.Plain)
    (line : ∀ ed, h.route.editor = some ed → ed.input.history.Lined)
    (route : out.state.route.editor.map Route.Editor.tag = h.route.editor.map Route.Editor.tag) : Took top k h i out new where
  order := order
  free := free
  timely m mem field s eq := by
    obtain ⟨x,own,rfl⟩ := List.mem_map.mp mem
    exact absurd eq (plain x own field s)
  editor ed here := by
    rw [here] at route
    obtain ⟨next,has,tag⟩ := Option.map_eq_some_iff.mp route
    have text : next.input.buffer.text = ed.input.buffer.text := congrArg (·.2.2.2) tag
    refine ⟨next,has,.inl ⟨text,fun m mem => ?_⟩,text ▸ (line ed here).current,congrArg (·.2.2.1) tag⟩
    obtain ⟨x,own,rfl⟩ := List.mem_map.mp mem
    exact plain x own
  none here := by rw [here] at route; exact Option.map_eq_none_iff.mp route
  calm _ _ := plain

private theorem routed_took {top k : Nat} {o : WindowRoster.Owner} {h : Host.State Msg lim} {i : HostInput Msg Unit}
    {r : Route.Output Msg lim SecureAction.State}
    (own : i.unread = []) (typed : (∃ e, i = .native e) ∨ ∃ t x, i = .pasted t x)
    (editor : ∀ ed, h.route.editor = some ed → Route.Kept Msg.Plain (EditOf k) ed.input.buffer.text ed.stale r)
    (none : h.route.editor = none → r.state.editor = none)
    (line : ∀ ed, r.state.editor = some ed → ed.input.history.Lined)
    (sent : ∀ m ∈ r.messages, Sent top o m) {out : Host.Output Msg lim}
    (eq : out.state = (Host.enqueueTransactions {h with route := r.state} r.emissions).state)
    (eq' : out.retry = (Host.enqueueTransactions {h with route := r.state} r.emissions).retry) :
    Took top k h i out (r.emissions.map fun x => ⟨x.1,.none,x.2⟩) where
  order := by rw [eq,eq',own]; exact Host.offer_order ..
  free x mem := by obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem; rfl
  timely m mem field s eq := by
    refine (sent m ?_ field s eq).2
    simpa [Route.Output.messages] using mem
  editor ed here := by
    have route : out.state.route = r.state := by rw [eq]; rfl
    have said : (r.emissions.map fun x => (⟨x.1,.none,x.2⟩ : Host.Pending Msg)).map (·.message) = r.messages := by
      simp [Route.Output.messages]
    rw [route,said]
    cases editor ed here with
    | quiet text plain =>
      obtain ⟨next,has,text⟩ := Option.map_eq_some_iff.mp text
      exact ⟨next,has,.inl ⟨congrArg (·.1) text,plain⟩,(line next has).current,congrArg (·.2) text⟩
    | told a m b y split early late text edit =>
      obtain ⟨next,has,text⟩ := Option.map_eq_some_iff.mp text
      obtain rfl : _ = y := congrArg (·.1) text
      exact ⟨next,has,.inr ⟨a,m,b,split,early,late,edit⟩,(line next has).current,congrArg (·.2) text⟩
  none here := by rw [eq]; exact none here
  calm event paste := typed.elim (fun ⟨e,eq⟩ => absurd eq (event e)) fun ⟨t,x,eq⟩ => absurd eq (paste t x)

private theorem still {top k : Nat} {h : Host.State Msg lim} {i : HostInput Msg Unit} {out : Host.Output Msg lim}
    (order : out.state.queue.items.toList ++ out.retry = h.queue.items.toList ++ i.unread)
    (line : ∀ ed, h.route.editor = some ed → ed.input.history.Lined)
    (route : out.state.route.editor = h.route.editor) : Took top k h i out [] where
  order := by rw [order,List.append_nil]
  free := by simp
  timely := by simp [Timely]
  editor ed here := ⟨ed,route.trans here,.inl ⟨rfl,by simp⟩,(line ed here).current,rfl⟩
  none here := route.trans here
  calm _ _ := by simp

/-- **One input in one window** -/
private theorem took {account : String} {check : String → Outcome} {s : Runtime.State Model Msg lim}
    (quiet : Quiet lim s.cfg.host) (deaf : s.subscriptions = []) [Unicode.LineEndsAlone] {k : Nat}
    {o : WindowRoster.Owner} (ready : s.host.route.Ready (Held k o))
    (tell : ∀ r, s.host.route.root = some r → r.Each Telling) {i : HostInput Msg Unit} (kept : Kept s.host i) :
    ∃ new, Took k ((number s.host.route).getD 0) s.host i (Runtime.receiveInput (program account check) s i) new := by
  have say := (said quiet ready tell).other (t := s.dispatchHost.route) rfl rfl rfl rfl rfl
  have plain := quiet.plain
  have line := ready.every.2.2.2.2.2.2
  have every : s.dispatchHost.route.Every (Held k o) := by
    obtain ⟨a,b,c,d,e,f,g⟩ := ready.every
    exact ⟨a,b,c,d,e,fun x has => f x (by
      change (if _ then none else s.host.route.contest) = some x at has
      split at has
      · cases has
      · exact has),g⟩
  have given : (Host.routing s.cfg.host []).Gives (Sent k o) := {quiet.gives k o with subscriptions := by simp [Host.routing]}
  unfold Runtime.receiveInput
  rw [deaf]
  cases i with
  | native e =>
    have kind : (∃ x, e = .text x) ∨ ∃ k, e = .key k ∧ Route.Stays s.dispatchHost.route k := by
      cases e with
      | text x => exact .inl ⟨x,rfl⟩
      | key k => exact .inr ⟨k,rfl,kept⟩
      | _ => exact kept.elim
    have := routed_took (h := s.dispatchHost) (i := .native e)
      (r := Route.native (Host.routing s.cfg.host []) s.dispatchHost.route s.dispatchHost.clock.now e) rfl (.inl ⟨e,rfl⟩)
      (fun ed here => Route.native_kept plain say here _ kind) (fun none => Route.native_none _ none _ kind)
      (Route.native_typed_says given (fun _ (h : Held k o _) => h.gives) every _ (kind.imp id fun ⟨k,eq,_⟩ => ⟨k,eq⟩)).1.2.2.2.2.2.2
      (Route.native_typed_says given (fun _ (h : Held k o _) => h.gives) every _ (kind.imp id fun ⟨k,eq,_⟩ => ⟨k,eq⟩)).2
      (out := Host.native s.cfg.host [] s.dispatchHost e) rfl rfl
    exact ⟨_,⟨this.order,this.free,this.timely⟩,this.editor,this.none,this.calm⟩
  | pasted ticket x =>
    have := routed_took (h := s.dispatchHost) (i := .pasted ticket x)
      (r := Route.pasted (Host.routing s.cfg.host []) s.dispatchHost.route ticket x) rfl (.inr ⟨ticket,x,rfl⟩)
      (fun ed here => Route.pasted_kept plain say here _ _) (fun none => Route.pasted_none _ none _ _)
      (Route.pasted_says given (fun _ (h : Held k o _) => h.gives) every _ _).1.2.2.2.2.2.2
      (Route.pasted_says given (fun _ (h : Held k o _) => h.gives) every _ _).2
      (out := Host.pasted s.cfg.host [] s.dispatchHost ticket x) rfl rfl
    exact ⟨_,⟨this.order,this.free,this.timely⟩,this.editor,this.none,this.calm⟩
  | clock now =>
    have mute : (Host.routing s.cfg.host []).Mute (Held k o) Msg.Plain :=
      have h := quiet.mute k o none
      ⟨h.calls,h.onGesture,h.drag,h.onMagnify,h.onAdjust,h.onDrop,fun r g command b p tap has own vow x sent => by
        obtain ⟨c,called,sent⟩ := List.mem_filterMap.mp sent
        obtain ⟨m,said,rfl⟩ := Option.map_eq_some_iff.mp sent
        unfold Route.calls at called
        rw [has] at called
        obtain ⟨here,eq⟩ := EventDispatch.run_from called
        rw [eq,show (Host.routing s.cfg.host []).handler = _ from quiet.handler] at said
        have tapped : c.slot.node.source.handlers.onTap = some m := by
          cases tap <;> cases phase : c.slot.phase <;> simp_all [EventDispatch.controls]
        rcases List.mem_cons.mp here with same | around
        · rw [same] at tapped
          obtain ⟨y,tap,rfl⟩ := Option.map_eq_some_iff.mp tapped
          obtain ⟨u,_,from',rfl⟩ := own.2 g has
          obtain ⟨n,mem,told⟩ := List.exists_of_findSome?_eq_some tap
          obtain ⟨m,hit,rfl⟩ := Option.map_eq_some_iff.mp told
          have plain : m.Plain := by
            rcases from' n mem with ⟨_,_,gives⟩ | ⟨_,_,_,_,is⟩
            · exact gives.onTap m hit
            · rw [is] at hit; cases hit
          unfold Route.chosen
          split <;> first | exact plain | exact vow _ _ rfl
        · obtain ⟨n,_,same⟩ := List.mem_map.mp around
          rw [← same] at tapped; cases tapped⟩
    have calm := Route.clock_calm (cfg := Host.routing s.cfg.host []) (Q := Msg.Plain) mute every.views
      (Route.State.Plain.lone ready.plain ready.seated) (s.dispatchHost.clock.tick now).now
    obtain ⟨route,new,order,own⟩ := Host.clock_alone s.cfg.host s.dispatchHost now .grid kept calm.says
    have := same_took (top := k) (k := (number s.host.route).getD 0) (h := s.host) (i := .clock now)
      (out := Host.clock s.cfg.host [] s.dispatchHost now) order (fun x mem => by rw [(own x mem).1]; rfl)
      (fun x mem => (own x mem).2) line (by rw [route]; exact calm.still.editor)
    exact ⟨new,this⟩
  | taskDone id m =>
    have order := Host.offer_order {s.dispatchHost with
      commands := (Commands.taskDone s.dispatchHost.route.session s.dispatchHost.commands id m).1}
      ((Commands.taskDone s.dispatchHost.route.session s.dispatchHost.commands id m).2.toList.map fun m =>
        ⟨m,(s.dispatchHost.commands.jobs.find? (fun j => j.id == id)).bind Commands.Job.owner,Option.none⟩)
    have own : ∀ x ∈ (Commands.taskDone s.dispatchHost.route.session s.dispatchHost.commands id m).2.toList.map (fun m =>
        (⟨m,(s.dispatchHost.commands.jobs.find? (fun j => j.id == id)).bind Commands.Job.owner,Option.none⟩ : Host.Pending Msg)),
        Commands.live s.host.route.session x.owner = true ∧ x.message.Plain := by
      intro x mem
      obtain ⟨y,said,rfl⟩ := List.mem_map.mp mem
      have said := Option.mem_toList.mp said
      unfold Commands.taskDone at said
      cases found : s.dispatchHost.commands.jobs.find? (fun j => j.id == id) with
      | none => rw [found] at said; cases said
      | some j =>
        rw [found] at said
        dsimp only [Option.bind] at said ⊢
        cases owner : j.owner with
        | none => rw [owner] at said; cases said; exact ⟨rfl,kept⟩
        | some q =>
          rw [owner] at said
          dsimp only [Lifecycle.deliver] at said
          split at said <;> cases said
          rename_i live
          exact ⟨beq_iff_eq.mpr live,kept⟩
    exact ⟨_,same_took (out := Host.taskDone s.dispatchHost id m) order (fun x mem => (own x mem).1) (fun x mem => (own x mem).2)
      line rfl⟩
  | retry xs => exact ⟨[],still (Host.offer_order ..) line rfl⟩
  | effectDone id response =>
    have silent : (Commands.effectDone (program account check) s.dispatchHost.commands id response).2 = none := by
      unfold Commands.effectDone; dsimp only; split <;> rfl
    refine ⟨[],still ?_ line ?_⟩
    · let said := (Commands.effectDone (program account check) s.dispatchHost.commands id response).2.toList
      change (Host.enqueue _ said).state.queue.items.toList ++ (Host.enqueue _ said).retry = _
      dsimp only [said]
      rw [silent]
      exact Host.offer_order ..
    · rfl
  | scale value =>
    have : s.heed (.scale value) = (.scale value : HostInput Msg Unit) := by
      unfold Runtime.State.heed
      dsimp only
      split
      · rfl
      · rename_i next _
        have : Runtime.sizeNews s.subscriptions s.cfg.context.constraints next.constraints = [] := by
          rw [deaf]; unfold Runtime.sizeNews Route.subscribed
          repeat' split
          all_goals rfl
        rw [this]
    rw [this]
    exact ⟨[],still rfl line rfl⟩
  | appearance a => exact ⟨[],still (Host.offer_order s.dispatchHost []) line rfl⟩
  | _ => exact ⟨[],still (by simp [Host.input,Runtime.State.heed,HostInput.unread,Runtime.State.dispatchHost]) line rfl⟩

/-- The same if the profile may forbid a cut. -/
private theorem took_cut {account : String} {check : String → Outcome} (profile : Restricted.Profile)
    {s : Runtime.State Model Msg lim} (quiet : Quiet lim s.cfg.host) (deaf : s.subscriptions = [])
    [Unicode.LineEndsAlone] {k : Nat} {o : WindowRoster.Owner}
    (ready : s.host.route.Ready (Held k o)) (tell : ∀ r, s.host.route.root = some r → r.Each Telling) {i : HostInput Msg Unit}
    (kept : Kept s.host i) :
    ∃ new, Took k ((number s.host.route).getD 0) s.host i (Restricted.cutInput profile (program account check) s i) new := by
  unfold Restricted.cutInput
  split
  · exact took quiet deaf ready tell kept
  · rename_i r eq
    unfold Restricted.deniedCut? at eq
    split at eq <;> try contradiction
    split at eq <;> try contradiction
    dsimp only at eq
    split at eq <;> try contradiction
    cases eq
    refine ⟨[],still ?_ ready.every.2.2.2.2.2.2 rfl⟩
    have none : (Route.refusedCut (Host.routing s.cfg.host s.subscriptions) s.dispatchHost.route s.dispatchHost.clock.now _ _
        (by assumption)).emissions = [] := by
      rw [deaf]; unfold Route.refusedCut Route.unheard Route.subscribed; dsimp only; split <;> rfl
    rw [none]
    exact Host.offer_order s.dispatchHost []

/-- **What the window does with one input**, by the profile: a restricted one may forbid a cut. -/
def intake (profile : Option Restricted.Profile) (account : String) (check : String → Outcome) (s : Runtime.State Model Msg lim)
    (i : HostInput Msg Unit) : Host.Output Msg lim :=
  match profile with
  | none => Runtime.receiveInput (program account check) s i
  | some profile => Restricted.cutInput profile (program account check) s i

/-- An input keeps the view on the screen and the lifetimes of its parts. -/
theorem intake_shows (profile : Option Restricted.Profile) (account : String) (check : String → Outcome)
    (s : Runtime.State Model Msg lim) (i : HostInput Msg Unit) :
    Route.Shows (intake profile account check s i).state.route s.host.route := by
  cases profile with
  | none => exact (Runtime.receiveInput_shows ..).1
  | some cfg =>
    simp only [intake,Restricted.cutInput,Restricted.deniedCut?]
    split
    · exact (Runtime.receiveInput_shows ..).1
    rename_i r eq
    split at eq <;> try contradiction
    split at eq <;> try contradiction
    split at eq <;> try contradiction
    cases eq
    exact ⟨rfl,rfl⟩

private theorem took_any {account : String} {check : String → Outcome} (profile : Option Restricted.Profile)
    {s : Runtime.State Model Msg lim} (quiet : Quiet lim s.cfg.host) (deaf : s.subscriptions = [])
    [Unicode.LineEndsAlone] {k : Nat} {o : WindowRoster.Owner}
    (ready : s.host.route.Ready (Held k o)) (tell : ∀ r, s.host.route.root = some r → r.Each Telling) {i : HostInput Msg Unit}
    (kept : Kept s.host i) :
    ∃ new, Took k ((number s.host.route).getD 0) s.host i (intake profile account check s i) new := by
  cases profile with
  | none => exact took quiet deaf ready tell kept
  | some => exact took_cut _ quiet deaf ready tell kept


/-- What such an input adds to the messages. If it is no event and no paste, it adds no edit. -/
theorem intake_adds {account : String} {check : String → Outcome} (profile : Option Restricted.Profile)
    {s : Runtime.State Model Msg lim} (quiet : Quiet lim s.cfg.host) (deaf : s.subscriptions = [])
    [Unicode.LineEndsAlone] {k : Nat} {o : WindowRoster.Owner}
    (ready : s.host.route.Ready (Held k o)) (tell : ∀ r, s.host.route.root = some r → r.Each Telling) {i : HostInput Msg Unit}
    (kept : Kept s.host i) (event : ∀ e, i ≠ .native e) (paste : ∀ t x, i ≠ .pasted t x) :
    ∃ new, Adds k s.host i (intake profile account check s i) new ∧ ∀ x ∈ new, x.message.Plain := by
  obtain ⟨new,all⟩ := took_any (check := check) (account := account) profile quiet deaf ready tell kept
  exact ⟨new,all.toAdds,all.calm event paste⟩

/-- **One input in two windows** -/
theorem intake_alike [Unicode.LineEndsAlone] {account : String} {c d : String → Outcome}
    {s t : Runtime.State Model Msg lim} {k : Nat}
    {o : WindowRoster.Owner} {i j : HostInput Msg Unit} (profile : Option Restricted.Profile)
    (same : s.Alike (Msg.Alike lim) t) (quiet : Quiet lim s.cfg.host)
    (deaf : s.subscriptions = []) (ready : s.host.route.Ready (Held k o)) (ready' : t.host.route.Ready (Held k o))
    (inputs : Host.InputAlike (Msg.Alike lim) s.host.route t.host.route i j) :
    (intake profile account c s i).Alike (Msg.Alike lim) (intake profile account d t j) ∧
      (intake profile account c s i).events.map Event.kind = (intake profile account d t j).events.map Event.kind := by
  have discreet : s.cfg.host.Discreet s.subscriptions := by
    rw [deaf]
    exact ⟨quiet.blind [],quiet.unread [],quiet.focusBlind [],quiet.deaf⟩
  have speaks : s.host.route.Ready (Route.Speaks lim (Msg.Alike lim)) :=
    ⟨ready.every.mono fun _ h => h.speaks,ready.seated,ready.plain⟩
  have every := ready'.every.mono fun _ h => h.speaks (lim := lim)
  cases profile with
  | none => exact Runtime.receiveInput_alike .same (fun _ _ => rfl) same discreet speaks every inputs
  | some p => exact Restricted.cutInput_alike .same p (fun _ _ => rfl) same discreet speaks every inputs

/-- `Login.after` in the words of `Login.model`. -/
theorem after_model (m : Model) (xs : List (Host.Pending Msg)) :
    after m xs = model (fun _ => .refused) m (xs.map (·.message)) := by
  unfold after model; rw [List.foldl_map]

/-- All that waits for the model, in order. -/
def waiting (h : Host.State Msg lim) (later : List (Host.Pending Msg)) : List Msg :=
  (h.queue.items.toList ++ later).map (·.message)

private theorem pending_pairs {xs ys : List (Host.Pending Msg)} (h : Pairs (Host.Pending.Alike (Msg.Alike lim)) xs ys) :
    Pairs (Msg.Alike lim) (xs.map (·.message)) (ys.map (·.message)) := h.map fun _ _ h => h.message

/-- **After one input the editors are in step with the secrets in both runs or in neither**, if they were before. -/
theorem intake_level [Unicode.LineEndsAlone] {account : String} {c d : String → Outcome} (profile : Option Restricted.Profile)
    {s t : Runtime.State Model Msg lim} {k : Nat} {o : WindowRoster.Owner} (same : s.Alike (Msg.Alike lim) t)
    (shown : s.model.shown = t.model.shown) (quiet : Quiet lim s.cfg.host) (deaf : s.subscriptions = [])
    (ready : s.host.route.Ready (Held k o)) (ready' : t.host.route.Ready (Held k o))
    (tell : ∀ r, s.host.route.root = some r → r.Each Telling) (tell' : ∀ r, t.host.route.root = some r → r.Each Telling)
    {i j : HostInput Msg Unit} (inputs : Host.InputAlike (Msg.Alike lim) s.host.route t.host.route i j)
    (kept : Kept s.host i) (kept' : Kept t.host j) {later later' : List (Host.Pending Msg)}
    (rest : Pairs (Host.Pending.Alike (Msg.Alike lim)) later later') (plain : ∀ x ∈ later, x.message.Plain)
    (timely : Timely s.model.shown.field
      (waiting (intake profile account c s i).state ((intake profile account c s i).retry ++ later)))
    (current : Current s.model s.host i.unread) (current' : Current t.model t.host j.unread)
    (before : level s.model s.host (i.unread ++ later) = level t.model t.host (j.unread ++ later')) :
    level s.model (intake profile account c s i).state ((intake profile account c s i).retry ++ later) =
      level t.model (intake profile account d t j).state ((intake profile account d t j).retry ++ later') := by
  have out := (intake_alike (account := account) (c := c) (d := d) profile same quiet deaf ready ready' inputs).1
  obtain ⟨new,left⟩ := took_any (check := c) profile quiet deaf ready tell kept
  obtain ⟨new',right⟩ := took_any (account := account) (check := d) profile
    (show Quiet lim t.cfg.host from (same.part (·.cfg)) ▸ quiet)
    ((same.part (·.subscriptions)).symm.trans deaf) ready' tell' kept'
  have unread : Pairs (Host.Pending.Alike (Msg.Alike lim)) i.unread j.unread := by
    cases inputs with
    | native | pasted => exact .nil
    | retry messages => exact messages
    | same => exact .refl (Host.Pending.Alike.refl .same) _
  have waits := same.host.queue.append unread
  have sent : Pairs (Host.Pending.Alike (Msg.Alike lim)) new new' := by
    have all := out.state.queue.append out.retry
    rw [left.order,right.order,← List.append_assoc,← List.append_assoc] at all
    have := all.drop (s.host.queue.items.toList ++ i.unread).length
    rwa [List.drop_left,waits.1,List.drop_left] at this
  have order {h : Host.State Msg lim} {i : HostInput Msg Unit} {out : Host.Output Msg lim} {top k : Nat}
      {new : List (Host.Pending Msg)} (took : Took top k h i out new) (later : List (Host.Pending Msg)) :
      waiting out.state (out.retry ++ later) =
        (h.queue.items.toList ++ i.unread).map (·.message) ++ new.map (·.message) ++ later.map (·.message) := by
    unfold waiting
    rw [← List.append_assoc,took.order]
    simp only [List.map_append,List.append_assoc]
  have ahead_eq (m : Model) (h : Host.State Msg lim) (later : List (Host.Pending Msg)) :
      ahead m h later = final m (waiting h later) := by unfold ahead final waiting; rw [after_model]
  rw [order left] at timely
  have editors := same.host.route.editor
  unfold level at before ⊢
  simp only [ahead_eq,order left,order right] at before ⊢
  cases a : s.host.route.editor <;> cases b : t.host.route.editor <;> rw [a,b] at editors <;> cases editors
  · rw [left.none a,right.none b]; rfl
  · rename_i ed ed' editors
    obtain ⟨next,has,follows,line,mark⟩ := left.editor ed a
    obtain ⟨next',has',follows',line',mark'⟩ := right.editor ed' b
    have twins := out.state.route.editor
    rw [has,has'] at twins ⊢
    rw [a,b] at before
    cases twins with
    | some twins =>
    simp only [Option.filter,mark,mark',← editors.stale] at before ⊢
    cases old : ed.stale with
    | true => rfl
    | false =>
    simp only [old,Bool.not_false,↓reduceIte,Option.map_some] at before ⊢
    refine congrArg some (in_step shown (pending_pairs waits) (pending_pairs sent) (pending_pairs rest) timely ?_ ?_ follows
      follows' ?_ ?_ line line' twins.empty)
    · intro m mem
      obtain ⟨x,own,rfl⟩ := List.mem_map.mp mem
      exact plain x own
    · have := Option.some.inj before
      simpa only [waiting,List.map_append,List.append_assoc] using this
    · exact current.imp (fun h => (ahead_eq ..).symm.trans h) fun h => ⟨h.1,by rw [h.2 (by rw [a]; rfl)]; rfl⟩
    · exact current'.imp (fun h => (ahead_eq ..).symm.trans h) fun h => ⟨h.1,by rw [h.2 (by rw [b]; rfl)]; rfl⟩

/-! ## One portion of messages -/

/-- **When the program takes one portion, the text of the editor and the secret stay as much in step as they were.** No message
of the portion may be one that the host drops. -/
theorem portion_level {account : String} {check : String → Outcome} (s : Runtime.State Model Msg lim)
    (incoming : Host.Output Msg lim)
    (i : HostInput Msg Unit) (drive : Scheduler.Drive) (later : List (Host.Pending Msg))
    (free : ∀ x ∈ incoming.state.queue.items.toList, Commands.live incoming.state.route.session x.owner = true)
    (timely : Timely s.model.shown.field (waiting incoming.state later)) :
    let w := (Runtime.update .ordinary (program account check) s incoming [] i drive).state
    level w.model w.host later = level s.model incoming.state later := by
  have parts := (Host.drain_order incoming.state).1
  have all : (Host.drain incoming.state).messages = (Host.drain incoming.state).items.toList.map (·.message) := by
    unfold Host.Portion.messages
    have free : ∀ x ∈ (Host.drain incoming.state).items.toList,
        Commands.live (Host.drain incoming.state).state.route.session x.owner = true := fun x mem =>
      free x (parts ▸ List.mem_append_left _ mem)
    generalize (Host.drain incoming.state).items.toList = xs at free
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have one : x.deliver (Host.drain incoming.state).state.route.session = some x.message := by
        unfold Host.Pending.deliver; rw [ite_eq_left (free x (.head _))]
      rw [List.filterMap_cons_some one,List.map_cons,ih fun y mem => free y (.tail _ mem)]
  have fold (xs : List Msg) (m : Model) : (Snapshot.fold (program account check) m xs).model = model check m xs := by
    rw [Snapshot.fold_eq]
    generalize ([] : List (Cmd Msg Empty)) = cs
    induction xs generalizing m cs with
    | nil => rfl
    | cons x xs ih => exact ih _ _
  have whole : waiting incoming.state later = (Host.drain incoming.state).items.toList.map (·.message) ++
      waiting (Host.drain incoming.state).state later := by
    unfold waiting; rw [← parts]; simp only [List.map_append,List.append_assoc]
  intro w
  have taken : w.model = model check s.model (Host.drain incoming.state).messages := fold _ _
  have left : w.host.queue = (Host.drain incoming.state).state.queue := rfl
  have route : w.host.route = incoming.state.route := rfl
  unfold level
  rw [route]
  refine congrArg (Option.map · _) (funext fun ed => congrArg (Secret.holds · _) ?_)
  unfold ahead
  rw [after_model,after_model,left,taken,all]
  change _ = (model no s.model (waiting incoming.state later)).secret
  rw [whole] at timely ⊢
  exact taken_secret check s.model _ _ timely

/-! ## Two windows of the program -/

/-- The two forms of the relation of hosts say the same. -/
theorem hostAlike_iff {a b : Host.State Msg lim} : HostAlike a b ↔ a.Alike (Msg.Alike lim) b :=
  ⟨fun h => ⟨h.route,h.queue.mono fun _ _ x => ⟨x.message,x.owner,x.animation⟩,h.rest⟩,
    fun h => ⟨h.route,h.queue.mono fun _ _ x => ⟨x.message,x.owner,x.animation⟩,h.rest⟩⟩

/-- Two alike windows, each with its model. -/
theorem WindowAlike.with_ {v w : Windows.WindowState Msg lim} (same : WindowAlike v w) (a b : Model) :
    ({v with model := a} : Runtime.State Model Msg lim).Alike (Msg.Alike lim) {w with model := b} where
  host := hostAlike_iff.mp same.host
  tree := same.tree
  rest := by
    have := congrArg (fun u : Windows.WindowState Msg lim =>
      ({u with host := v.host,tree := v.tree,model := a} : Runtime.State Model Msg lim)) same.rest
    exact this

/-- And back. -/
theorem windowAlike {s t : Runtime.State Model Msg lim} (same : s.Alike (Msg.Alike lim) t) :
    WindowAlike {s with model := ()} {t with model := ()} where
  host := hostAlike_iff.mpr same.host
  tree := same.tree
  rest := by
    have := congrArg (fun u : Runtime.State Model Msg lim =>
      ({u with host := {},tree := none,model := ()} : Windows.WindowState Msg lim)) same.rest
    exact this

/-- The two windows in two related machines, as a turn takes them. -/
theorem Related.single {m n : Machine lim} (same : Related m n) {o : WindowRoster.Owner} {v w : Windows.WindowState Msg lim}
    (left : m.state.windows[o]? = some v) (right : n.state.windows[o]? = some w) :
    (m.single v).Alike (Msg.Alike lim) (n.single w) := by
  have windows := same.windows o
  rw [left,right] at windows
  have serial : m.state.serial = n.state.serial := congrArg (·.state.serial) (same.rest m.state.declared)
  cases windows with
  | some windows =>
    unfold Windows.Machine.single
    rw [serial]
    exact (windows.with_ m.state.model n.state.model).reserve _

/-- The next serial number for an action of the user changes nothing about the inputs. -/
theorem _root_.LeanGtk.Host.InputAlike.reserve {r : Msg → Msg → Prop} {s t : Route.State Msg lim SecureAction.State}
    {i j : HostInput Msg Unit} (h : Host.InputAlike r s t i j) (a b : Nat) :
    Host.InputAlike r {s with activation := s.activation.reserve a} {t with activation := t.activation.reserve b} i j := by
  cases h with
  | native event => exact .native (event.at_ s.stream t.stream (s.activation.reserve a) (t.activation.reserve b))
  | pasted ticket paste => exact .pasted ticket ⟨paste.1,paste.2⟩
  | retry messages => exact .retry messages
  | same i event paste => exact .same i event paste

/-- One window takes an input and one portion of messages. The commands that copy and cut ask for wait outside of the window, as
in `Windows`. -/
def taken (profile : Option Restricted.Profile) (account : String) (check : String → Outcome) (s : Runtime.State Model Msg lim)
    (i : HostInput Msg Unit) (drive : Scheduler.Drive) : Runtime.Work Model Msg Empty lim :=
  Runtime.update .ordinary (program account check) s {intake profile account check s i with clips := []} [] i drive

private theorem calm (account : String) (check : String → Outcome) (m : Model) (xs : List Msg) :
    Snapshot.fold (program account check) m xs = ⟨model check m xs,[]⟩ := by
  rw [Snapshot.fold_eq]
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih => exact ih _

variable [Unicode.LineEndsAlone] {account : String} {c d : String → Outcome} {s t : Runtime.State Model Msg lim} {k : Nat}
  {o : WindowRoster.Owner} {i j : HostInput Msg Unit}

/-- The messages that the program takes are alike, whatever the two checks say. -/
theorem taken_messages (profile : Option Restricted.Profile) (same : s.Alike (Msg.Alike lim) t) (quiet : Quiet lim s.cfg.host)
    (deaf : s.subscriptions = []) (ready : s.host.route.Ready (Held k o)) (ready' : t.host.route.Ready (Held k o))
    (inputs : Host.InputAlike (Msg.Alike lim) s.host.route t.host.route i j) (drive : Scheduler.Drive) :
    Pairs (Msg.Alike lim) (taken profile account c s i drive).processed (taken profile account d t j drive).processed := by
  obtain ⟨out,events⟩ := intake_alike (c := c) (d := d) (account := account) profile same quiet deaf ready ready' inputs
  have into : Host.Output.Alike (Msg.Alike lim) {intake profile account c s i with clips := []}
      {intake profile account d t j with clips := []} := {out with clips := rfl}
  exact (Runtime.update_alike (p := program account c) (q := program account d) (fun m ms => by rw [calm])
    (fun m ms => by rw [calm]) same into events rfl inputs drive).processed

/-- **One input and one portion of messages in two windows** -/
theorem taken_alike (profile : Option Restricted.Profile) (same : s.Alike (Msg.Alike lim) t)
    (shown : s.model.shown = t.model.shown) (secret : s.model.secret.Alike lim t.model.secret) (quiet : Quiet lim s.cfg.host)
    (deaf : s.subscriptions = []) (ready : s.host.route.Ready (Held k o)) (ready' : t.host.route.Ready (Held k o))
    (inputs : Host.InputAlike (Msg.Alike lim) s.host.route t.host.route i j) (drive : Scheduler.Drive)
    (answer : answers c s.model (taken profile account c s i drive).processed =
      answers d t.model (taken profile account d t j drive).processed) :
    (taken profile account c s i drive).Alike (Msg.Alike lim) (taken profile account d t j drive) ∧
      (taken profile account c s i drive).state.model.shown = (taken profile account d t j drive).state.model.shown ∧
      (taken profile account c s i drive).state.model.secret.Alike lim (taken profile account d t j drive).state.model.secret := by
  obtain ⟨out,events⟩ := intake_alike (c := c) (d := d) (account := account) profile same quiet deaf ready ready' inputs
  have into : Host.Output.Alike (Msg.Alike lim) {intake profile account c s i with clips := []}
      {intake profile account d t j with clips := []} := {out with clips := rfl}
  have work := Runtime.update_alike (p := program account c) (q := program account d) (fun m ms => by rw [calm])
    (fun m ms => by rw [calm]) same into events rfl inputs drive
  refine ⟨work,?_⟩
  have made (check : String → Outcome) (s : Runtime.State Model Msg lim) (i : HostInput Msg Unit) :
      (taken profile account check s i drive).state.model =
        model check s.model (taken profile account check s i drive).processed := by
    change (Snapshot.fold (program account check) s.model _).model = _
    rw [calm]; rfl
  rw [made,made]
  exact ⟨steps_alike c d _ _ _ _ work.processed shown answer,model_secret c d work.processed shown secret answer⟩

omit [Unicode.LineEndsAlone] in
/-- With the new messages no edit waits for a later field. -/
theorem Adds.waits {top : Nat} {h : Host.State Msg lim} {i : HostInput Msg Unit} {out : Host.Output Msg lim}
    {new later : List (Host.Pending Msg)} (adds : Adds top h i out new) (plain : ∀ x ∈ later, x.message.Plain)
    (timely : Timely top (waiting h i.unread)) : Timely top (waiting out.state (out.retry ++ later)) := by
  unfold waiting
  rw [← List.append_assoc,adds.order,← List.append_assoc,List.map_append,List.map_append]
  intro m mem
  rcases List.mem_append.mp mem with mem | mem
  · exact (List.mem_append.mp mem).elim (timely m) (adds.timely m)
  · obtain ⟨x,own,rfl⟩ := List.mem_map.mp mem
    exact fun field s eq => absurd eq (plain x own field s)

/-- **A portion after an input keeps the editors in step**, if the input does. The messages that the input adds are `new`. -/
theorem portion_after (profile : Option Restricted.Profile) (same : s.Alike (Msg.Alike lim) t)
    (shown : s.model.shown = t.model.shown) (quiet : Quiet lim s.cfg.host) (deaf : s.subscriptions = [])
    (ready : s.host.route.Ready (Held s.model.shown.field o)) (ready' : t.host.route.Ready (Held s.model.shown.field o))
    (inputs : Host.InputAlike (Msg.Alike lim) s.host.route t.host.route i j) {new : List (Host.Pending Msg)}
    (left : Adds s.model.shown.field s.host i (intake profile account c s i) new) {later later' : List (Host.Pending Msg)}
    (rest : Pairs (Host.Pending.Alike (Msg.Alike lim)) later later') (plain : ∀ x ∈ later, x.message.Plain)
    (free : Arrives s.host i.unread)
    (timely : Timely s.model.shown.field (waiting s.host i.unread))
    (moved : level s.model (intake profile account c s i).state ((intake profile account c s i).retry ++ later) =
      level t.model (intake profile account d t j).state ((intake profile account d t j).retry ++ later')) (drive : Scheduler.Drive) :
    level (taken profile account c s i drive).state.model (taken profile account c s i drive).state.host
        ((intake profile account c s i).retry ++ later) =
      level (taken profile account d t j drive).state.model (taken profile account d t j drive).state.host
        ((intake profile account d t j).retry ++ later') := by
  have out := (intake_alike (c := c) (d := d) (account := account) profile same quiet deaf ready ready' inputs).1
  have all : (intake profile account c s i).state.queue.items.toList ++ (intake profile account c s i).retry =
      s.host.queue.items.toList ++ i.unread ++ new := left.order.trans (List.append_assoc ..).symm
  have free (x) (mem : x ∈ (intake profile account c s i).state.queue.items.toList) :
      Commands.live (intake profile account c s i).state.route.session x.owner = true := by
    have mem := all ▸ List.mem_append_left _ mem
    rw [(intake_shows profile account c s i).2]
    exact (List.mem_append.mp mem).elim (free x) (left.free x)
  have timely := left.waits plain timely
  have free' (y) (mem : y ∈ (intake profile account d t j).state.queue.items.toList) :
      Commands.live (intake profile account d t j).state.route.session y.owner = true := by
    obtain ⟨n,at_⟩ := List.getElem?_of_mem mem
    have small := out.state.queue.1 ▸ (List.getElem?_eq_some_iff.mp at_).1
    have one := free _ (List.getElem_mem small)
    rw [(out.state.queue.2 n _ _ (List.getElem?_eq_getElem small) at_).owner] at one
    revert one
    cases y.owner with
    | none => exact id
    | some a => unfold Commands.live; dsimp only; rw [out.state.route.session.owner]; exact id
  have timely' : Timely t.model.shown.field
      (waiting (intake profile account d t j).state ((intake profile account d t j).retry ++ later')) :=
    shown ▸ timely.alike (pending_pairs (out.state.queue.append (out.retry.append rest)))
  exact (portion_level s {intake profile account c s i with clips := []} i drive _ free timely).trans
    (moved.trans (portion_level t {intake profile account d t j with clips := []} j drive _ free' timely').symm)

/-- **After an input and one portion the editors are in step with the secrets in both windows or in neither**, if they were
before. This is for the inputs that leave the keyboard in its field (`Kept`). -/
theorem taken_level (profile : Option Restricted.Profile) (same : s.Alike (Msg.Alike lim) t)
    (shown : s.model.shown = t.model.shown) (quiet : Quiet lim s.cfg.host) (deaf : s.subscriptions = [])
    (ready : s.host.route.Ready (Held s.model.shown.field o)) (ready' : t.host.route.Ready (Held s.model.shown.field o))
    (tell : ∀ r, s.host.route.root = some r → r.Each Telling) (tell' : ∀ r, t.host.route.root = some r → r.Each Telling)
    (inputs : Host.InputAlike (Msg.Alike lim) s.host.route t.host.route i j) (kept : Kept s.host i)
    (kept' : Kept t.host j) {later later' : List (Host.Pending Msg)}
    (rest : Pairs (Host.Pending.Alike (Msg.Alike lim)) later later') (plain : ∀ x ∈ later, x.message.Plain)
    (free : Arrives s.host i.unread)
    (timely : Timely s.model.shown.field (waiting s.host i.unread))
    (current : Current s.model s.host i.unread) (current' : Current t.model t.host j.unread)
    (before : level s.model s.host (i.unread ++ later) = level t.model t.host (j.unread ++ later')) (drive : Scheduler.Drive) :
    level (taken profile account c s i drive).state.model (taken profile account c s i drive).state.host
        ((intake profile account c s i).retry ++ later) =
      level (taken profile account d t j drive).state.model (taken profile account d t j drive).state.host
        ((intake profile account d t j).retry ++ later') := by
  obtain ⟨new,left⟩ := took_any (check := c) (account := account) profile quiet deaf ready tell kept
  exact portion_after profile same shown quiet deaf ready ready' inputs left.toAdds rest plain free timely
    (intake_level (c := c) (d := d) (account := account) profile same shown quiet deaf ready ready' tell tell' inputs
      kept kept' rest plain (left.waits plain timely) current current' before) drive

end LeanGtk.Login
