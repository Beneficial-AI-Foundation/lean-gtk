import LeanGtk.App.LoginHost.Publish
import LeanGtk.App.LoginHost.Said

/-! # What an input that types nothing does to the field (Plan.md §4.9 X-6, §4.6 H-5, review/PLAN.md §4b.turn, row 15)

The pointer, the wheel, a pinch, an event of the window, the clock and Tab type nothing. A fact about one run, for any program:

* they send no edit (`Output.Mute`): what a view says about a new text (`onChange`) is asked only when the text changes;
* the editor of one line keeps its text, or it is made for another field and begins with the text of the view on the screen
  (`State.Moved`). One event moves the keyboard at most once, so **whether the editor is a new one follows from its field alone**,
  and that is public.

This is for a tree whose fields have one line (`State.Lone`), as that of the sign-in program.

No running code uses this module. -/

namespace LeanGtk.Route

open Gesture

variable {μ α : Type} {lim : Limits}

/-! ## The editor -/

/-- What an editor of one line is, without its caret and its history: the field, whether it is for a secret, whether it was made
from an old view, and its text. -/
def Editor.tag (ed : Editor lim) : Lifecycle.Owner × Bool × Bool × String :=
  (ed.owner,ed.input.secret,ed.stale,ed.input.buffer.text)

/-- The editor `a` has the same field and the same text as before. Views and lifetimes are the same. -/
structure State.Still (a b : State μ lim α) : Prop where
  root : a.root = b.root
  session : a.session = b.session
  behind : a.behind = b.behind
  editor : a.editor.map Editor.tag = b.editor.map Editor.tag

/-- An editor that is new: it has the text of a field on the screen, and the editor before was not one for this field. -/
structure Fresh (b : State μ lim α) (ed : Editor lim) : Prop where
  stale : ed.stale = b.behind
  shown : ∃ r t, b.root = some r ∧ t ∈ HitTarget.frontToBack r ∧ t.node.source.kind = .textField ∧
    ed.input.buffer.text = fieldText t
  other : ∀ old, b.editor = some old → ¬(old.owner = ed.owner ∧ old.input.secret = ed.input.secret)

/-- **What one change of the keyboard does**: the editor is the one from before, or a new one (`Fresh`), or there is none. -/
structure State.Moved (a b : State μ lim α) : Prop where
  root : a.root = b.root
  session : a.session = b.session
  behind : a.behind = b.behind
  editor : ∀ ed, a.editor = some ed → (∃ old, b.editor = some old ∧ old.tag = ed.tag) ∨ Fresh b ed

namespace State

theorem Still.refl (s : State μ lim α) : s.Still s := ⟨rfl,rfl,rfl,rfl⟩

theorem Still.trans {a b c : State μ lim α} (x : a.Still b) (y : b.Still c) : a.Still c :=
  ⟨x.root.trans y.root,x.session.trans y.session,x.behind.trans y.behind,x.editor.trans y.editor⟩

theorem Still.moved {a b : State μ lim α} (x : a.Still b) : a.Moved b := by
  refine ⟨x.root,x.session,x.behind,fun ed here => .inl ?_⟩
  have same := x.editor
  rw [here] at same
  obtain ⟨old,there,eq⟩ := Option.map_eq_some_iff.mp same.symm
  exact ⟨old,there,eq⟩

theorem Moved.after {a b c : State μ lim α} (x : a.Moved b) (y : b.Still c) : a.Moved c := by
  refine ⟨x.root.trans y.root,x.session.trans y.session,x.behind.trans y.behind,fun ed here => ?_⟩
  have back (old) (h : b.editor = some old) : ∃ first, c.editor = some first ∧ first.tag = old.tag := by
    have same := y.editor
    rw [h] at same
    exact Option.map_eq_some_iff.mp same.symm
  rcases x.editor ed here with ⟨old,there,same⟩ | new
  · obtain ⟨first,at_,eq⟩ := back old there
    exact .inl ⟨first,at_,eq.trans same⟩
  · refine .inr ⟨new.stale.trans y.behind,?_,fun first at_ => ?_⟩
    · obtain ⟨r,t,root,rest⟩ := new.shown
      exact ⟨r,t,y.root.symm.trans root,rest⟩
    · have same := y.editor
      rw [at_] at same
      obtain ⟨old,there,eq⟩ := Option.map_eq_some_iff.mp same
      have := new.other old there
      rwa [show old.owner = first.owner from congrArg (·.1) eq,
        show old.input.secret = first.input.secret from congrArg (·.2.1) eq] at this

theorem Still.after {a b c : State μ lim α} (x : a.Still b) (y : b.Moved c) : a.Moved c := by
  refine ⟨x.root.trans y.root,x.session.trans y.session,x.behind.trans y.behind,fun ed here => ?_⟩
  have same := x.editor
  rw [here] at same
  obtain ⟨mid,there,eq⟩ := Option.map_eq_some_iff.mp same.symm
  have owner : mid.owner = ed.owner := congrArg (·.1) eq
  have secret : mid.input.secret = ed.input.secret := congrArg (·.2.1) eq
  have stale : mid.stale = ed.stale := congrArg (·.2.2.1) eq
  have text : mid.input.buffer.text = ed.input.buffer.text := congrArg (·.2.2.2) eq
  rcases y.editor mid there with ⟨old,at_,same⟩ | new
  · exact .inl ⟨old,at_,same.trans eq⟩
  · refine .inr ⟨stale ▸ new.stale,?_,fun old at_ => by rw [← owner,← secret]; exact new.other old at_⟩
    obtain ⟨r,t,root,mem,kind,same⟩ := new.shown
    exact ⟨r,t,root,mem,kind,text ▸ same⟩

/-- There is no editor. -/
theorem Moved.gone {a b : State μ lim α} (root : a.root = b.root) (session : a.session = b.session) (behind : a.behind = b.behind)
    (none_ : a.editor = none) : a.Moved b := ⟨root,session,behind,fun _ here => by rw [none_] at here; cases here⟩

end State

private theorem aimed_tag (t : HitTarget μ lim) (o : Lifecycle.Owner) {secret : Bool} {input : TextInput lim}
    (own : input.secret = secret) (compose : Compose.State) (stale : Bool) (p : Option Point) :
    (aimed t o secret input compose stale p).tag = (o,secret,stale,input.buffer.text) := by
  unfold aimed
  split
  · simp only [Editor.tag,own]
  · rfl

/-- **A choice of the keyboard.** -/
theorem focusAt_moved (s : State μ lim α) (f : Focus.State) (p : Option Point) (k : Bool) :
    (focusAt s f false p k).state.Moved s := by
  dsimp only [focusAt]
  split
  · rename_i editor ok
    refine ⟨rfl,rfl,rfl,fun ed here => ?_⟩
    dsimp only at here
    subst here
    rw [syncEditor_eq] at ok
    split at ok
    · cases ok
    rename_i t view
    split at ok
    · cases ok
    rename_i kind
    have kind : t.node.source.kind = .textField := by simpa using kind
    split at ok
    · cases ok
    split at ok
    · rename_i old kept
      obtain ⟨there,same⟩ := Option.filter_eq_some_iff.mp kept
      simp only [Bool.not_false,Bool.true_or,Bool.and_true,Bool.and_eq_true,beq_iff_eq] at same
      cases ok
      exact .inl ⟨old,there,by rw [aimed_tag t _ same.2,← same.1,← same.2]; rfl⟩
    · rename_i o _ _ none_
      split at ok
      · rename_i b made
        cases ok
        have tag := aimed_tag t o (secret := hides t) (input := {TextInput.start b with secret := hides t}) rfl .idle s.behind p
        refine .inr ⟨congrArg (·.2.2.1) tag,?_,fun old there both => ?_⟩
        · unfold focused at view
          obtain ⟨_,_,view⟩ := Option.bind_eq_some_iff.mp view
          obtain ⟨r,root,view⟩ := Option.bind_eq_some_iff.mp view
          exact ⟨r,t,root,List.mem_of_find?_eq_some view,kind,
            (congrArg (·.2.2.2) tag).trans (TextBuffer.ofString_text made)⟩
        · rw [show (aimed ..).owner = o from congrArg (·.1) tag,
            show (aimed ..).input.secret = hides t from congrArg (·.2.1) tag] at both
          have := Option.filter_eq_none_iff.mp none_ old there
          simp [both.1,both.2] at this
      · cases ok
  · exact .gone rfl rfl rfl rfl

/-! ## Fields of one line -/

/-- No editor of several lines is there, and no view on the screen has one. -/
def State.Lone (s : State μ lim α) : Prop := s.multiline.isEmpty = true ∧ s.Plain

/-- A route with its editors in their places has none if no view has one. -/
theorem State.Plain.lone {s : State μ lim α} (plain : s.Plain) (seated : s.Seated) : s.Lone := by
  refine ⟨?_,plain⟩
  cases some_ : s.multiline.isEmpty with
  | true => rfl
  | false =>
    obtain ⟨r,root,t,mem,binding⟩ := seated.2 some_
    unfold editorBinding at binding
    rw [(plain r root t mem).1] at binding
    cases a : t.handlers.onChange.isSome <;> rw [a] at binding <;> cases binding

private theorem lone_filter {m : Editors lim} (none_ : m.isEmpty = true)
    (f : Lifecycle.Owner → EditorInput.State lim → Option (EditorInput.State lim)) : (m.filterMap f).isEmpty = true := by
  have none_ : m.entries = [] := List.isEmpty_iff.mp none_
  simp only [Editors.isEmpty,Editors.filterMap,none_,List.filterMap_nil,List.isEmpty_nil]

private theorem lone_sync {s : State μ lim α} (lone : s.Lone) (m k : Bool) : (syncMultiline s m k).isEmpty = true := by
  simp only [syncMultiline,Id.run,pure]
  cases tree : s.root with
  | none => rfl
  | some r =>
    dsimp only
    have plain (t) (mem : t ∈ HitTarget.frontToBack r) : layoutOf t = none := by
      unfold layoutOf
      rw [(lone.2 r tree t mem).1]
      cases t.handlers.onChange.isSome <;> rfl
    repeat' split
    all_goals first
      | rfl
      | exact lone_filter lone.1 _
      | (have none_ := plain _ (List.mem_of_find?_eq_some (by assumption))
         have layout := ‹layoutOf _ = some _›
         rw [none_] at layout
         cases layout)

theorem State.Lone.focusAt {s : State μ lim α} (lone : s.Lone) (f : Focus.State) (m : Bool) (p : Option Point) (k : Bool) :
    (focusAt s f m p k).state.Lone := by
  dsimp only [Route.focusAt]
  split <;> exact ⟨lone_sync (s := {s with focus := _,keyboard := _}) (by exact lone) m k,lone.2⟩

private theorem lone_skips (cfg : Config μ lim α) {s : State μ lim α} (lone : s.Lone) (e : Event) (r : Option Lifecycle.Owner) :
    multilineInput cfg s e r = (false,{state := s}) := by
  unfold multilineInput
  rw [lone.1]
  rfl

/-! ## What the views say when nothing is typed -/

/-- Every view that the route keeps has handlers with this property. This is `State.Every` without the lifetimes and the
text. -/
structure State.Views (P : Handlers μ → Prop) (s : State μ lim α) : Prop where
  root : ∀ r, s.root = some r → r.Every P
  grab : Grab.Holds (HitTarget.Every P) s.grab
  pinch : Magnify.Holds (HitTarget.Every P) s.pinch
  hover : ∀ r, s.hover = some r → r.target.Every P
  contest : ∀ c, s.contest = some c → c.recipient.target.Every P

theorem State.Every.views {P : Handlers μ → Prop} {s : State μ lim α} (h : s.Every P) : s.Views P :=
  ⟨h.1,h.2.2.1.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1⟩

/-- **What the views and the policies say has `Q`, but for the answer to a new text.** The views have `P`. -/
structure Config.Mute (P : Handlers μ → Prop) (Q : μ → Prop) (cfg : Config μ lim α) : Prop where
  calls : ∀ (t : HitTarget μ lim) sig, t.Every P → (∀ x, sig ≠ .changed x) →
    ∀ x ∈ EventDispatch.emissions (EventDispatch.run t sig cfg.handler), Q x.1
  onGesture : ∀ (t : HitTarget μ lim) a m, t.Every P → cfg.onGesture t a = some m → Q m
  drag : ∀ h, P h → ∀ g, h.drag = some g → (∀ p, Q (g.changed p)) ∧ ∀ f p, g.ended = some f → Q (f p)
  onMagnify : ∀ h, P h → ∀ f e, h.onMagnify = some f → Q (f e)
  onAdjust : ∀ h, P h → ∀ f a m, h.onAdjust = some f → f a = some m → Q m
  onDrop : ∀ h, P h → ∀ f d, h.onDrop = some f → Q (f d)
  /-- Also the release of a protected view, which finds the message of the press. -/
  pressed : ∀ (r : Grab.Recipient μ lim) g command b p tap, r.press = some g → r.Has (HitTarget.Every P) →
    (∀ f token, command = some f → Q (f token)) → ∀ x ∈ EventDispatch.emissions (Route.calls cfg command ⟨r,.up b p tap⟩), Q x.1

/-- While something is held, the command that its press chose has only messages with `Q`. -/
def State.Vowed (Q : μ → Prop) (s : State μ lim α) : Prop :=
  s.grab.isSome = true → ∀ f token, s.approvedCommand = some f → Q (f token)

/-- What a step leaves: views with `P`, fields of one line, and messages with `Q`. -/
structure Output.Mute (P : Handlers μ → Prop) (Q : μ → Prop) (o : Output μ lim α) : Prop where
  views : o.state.Views P
  lone : o.state.Lone
  says : ∀ m ∈ o.messages, Q m

/-- A step that leaves the editor, or one that may change it once. -/
structure Calm (P : Handlers μ → Prop) (Q : μ → Prop) (s : State μ lim α) (o : Output μ lim α) : Prop extends o.Mute P Q where
  still : o.state.Still s

structure Turns (P : Handlers μ → Prop) (Q : μ → Prop) (s : State μ lim α) (o : Output μ lim α) : Prop extends o.Mute P Q where
  moved : o.state.Moved s

section
variable {P : Handlers μ → Prop} {Q : μ → Prop} {cfg : Config μ lim α} {s : State μ lim α}

private theorem Calm.turns {o : Output μ lim α} (h : Calm P Q s o) : Turns P Q s o := ⟨h.toMute,h.still.moved⟩

private theorem Output.Mute.merge {a b : Output μ lim α} (x : a.Mute P Q) (y : b.Mute P Q) : (Route.merge a b).Mute P Q := by
  refine ⟨y.views,y.lone,fun m mem => ?_⟩
  simp only [Output.messages,Route.merge,List.map_append,List.mem_append] at mem
  exact mem.elim (x.says m) (y.says m)

private theorem Calm.merge {a b : Output μ lim α} (x : Calm P Q s a) (y : Calm P Q a.state b) : Calm P Q s (Route.merge a b) :=
  ⟨x.toMute.merge y.toMute,y.still.trans x.still⟩

private theorem Calm.then_ {a b : Output μ lim α} (x : Calm P Q s a) (y : Turns P Q a.state b) : Turns P Q s (Route.merge a b) :=
  ⟨x.toMute.merge y.toMute,y.moved.after x.still⟩

private theorem Turns.merge {a b : Output μ lim α} (x : Turns P Q s a) (y : Calm P Q a.state b) : Turns P Q s (Route.merge a b) :=
  ⟨x.toMute.merge y.toMute,y.still.after x.moved⟩

/-- Another starting point with the same editor. -/
private theorem Calm.from_ {t : State μ lim α} {o : Output μ lim α} (h : Calm P Q t o) (same : t.Still s) : Calm P Q s o :=
  ⟨h.toMute,h.still.trans same⟩

private theorem Turns.from_ {t : State μ lim α} {o : Output μ lim α} (h : Turns P Q t o) (same : t.Still s) : Turns P Q s o :=
  ⟨h.toMute,h.moved.after same⟩

private theorem calm {t : State μ lim α} {errors : List Error} {xs : List μ} (views : t.Views P) (lone : t.Lone) (still : t.Still s)
    (say : ∀ m ∈ xs, Q m) : Calm P Q s ({state := t,emissions := plain xs,errors} : Output μ lim α) :=
  ⟨⟨views,lone,fun m mem => say m (by simpa [Output.messages,plain,Function.comp_def] using mem)⟩,still⟩

private theorem quiet_ {t : State μ lim α} {errors : List Error} (views : t.Views P) (lone : t.Lone) (still : t.Still s) :
    Calm P Q s ({state := t,errors} : Output μ lim α) := ⟨⟨views,lone,by simp [Output.messages]⟩,still⟩

private theorem declared_mute (mute : cfg.Mute P Q) {t : HitTarget μ lim} (own : t.Every P) {o : Lifecycle.Owner}
    {g : DragGesture μ} (found : declared cfg s t = some (o,g)) :
    (∀ p, Q (g.changed p)) ∧ ∀ f p, g.ended = some f → Q (f p) := by
  unfold declared at found
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at found
  obtain ⟨n,at',_,_,_,has,_,rfl⟩ := found
  exact mute.drag _ (own _ (List.mem_of_find?_eq_some at')) _ has

private theorem advance_calm (mute : cfg.Mute P Q) (views : s.Views P) (lone : s.Lone) (i : Arena.Input) :
    Calm P Q s (advance cfg s i) := by
  unfold advance
  split
  · exact quiet_ views lone (.refl _)
  rename_i c open'
  have own := views.contest c open'
  have views' (a : Arena.State) : ({s with contest := some {c with arena := a}} : State μ lim α).Views P :=
    ⟨views.root,views.grab,views.pinch,views.hover,fun d eq => by
      obtain rfl := Option.some.inj eq; exact own⟩
  change Calm P Q s {
    state := {s with contest := some {c with arena := (Arena.step c.arena i).1}}
    emissions := plain ((Arena.step c.arena i).2.bind (dragMessage cfg s c i)).toList}
  refine calm (views' _) lone
    ⟨rfl,rfl,rfl,rfl⟩ fun m mem => ?_
  obtain ⟨d,_,told⟩ := Option.bind_eq_some_iff.mp (Option.mem_toList.mp mem)
  unfold dragMessage at told
  split at told
  · split at told
    · exact mute.onGesture _ _ _ own (by simpa using told)
    · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at told
      obtain ⟨_,_,⟨o,g⟩,found,_,_,told⟩ := told
      have say := declared_mute mute own found
      split at told
      · split at told
        · cases told; exact say.1 _
        · obtain ⟨f,ended,rfl⟩ := Option.map_eq_some_iff.mp told
          exact say.2 f _ ended
        · contradiction
      · contradiction
  · exact mute.onGesture _ _ _ own told

private theorem cancel_calm (mute : cfg.Mute P Q) (views : s.Views P) (lone : s.Lone) : Calm P Q s (cancelContest cfg s) :=
  have out := advance_calm mute views lone .cancel
  ⟨⟨⟨out.views.root,out.views.grab,out.views.pinch,out.views.hover,fun _ no => (nomatch no)⟩,out.lone,out.says⟩,
    ⟨out.still.root,out.still.session,out.still.behind,out.still.editor⟩⟩

private theorem attach_same (t : State μ lim α) (p : Option Point) (c : Contest μ lim) :
    (attachDrag cfg t p c).recipient = c.recipient := by
  simp only [attachDrag,Id.run,pure]
  repeat' split
  all_goals rfl

private theorem begin_calm (mute : cfg.Mute P Q) (views : s.Views P) (lone : s.Lone) {r : Grab.Recipient μ lim}
    (own : r.target.Every P) (p : Option Point) : Calm P Q s (beginContest cfg s r p) := by
  have opened {o : Output μ lim α} (h : Calm P Q s o) {c : Contest μ lim} (same : c.recipient = r) :
      Calm P Q s {o with state := {o.state with contest := some c}} :=
    ⟨⟨⟨h.views.root,h.views.grab,h.views.pinch,h.views.hover,fun d eq => by cases eq; rw [same]; exact own⟩,h.lone,h.says⟩,
      ⟨h.still.root,h.still.session,h.still.behind,h.still.editor⟩⟩
  have start (o : Output μ lim α) (h : Calm P Q s o) : Calm P Q s (beginContest.start cfg s r p o) := by
    unfold beginContest.start
    dsimp only
    split
    · exact h
    · exact opened h (attach_same ..)
  unfold beginContest
  split
  · split
    · exact opened (o := {state := s}) (quiet_ views lone (.refl _)) (attach_same ..)
    · exact start _ (cancel_calm mute views lone)
  · exact start _ (quiet_ views lone (.refl _))

private theorem notify_calm (mute : cfg.Mute P Q) (views : s.Views P) (lone : s.Lone) {d : Grab.Delivery μ lim}
    (own : d.recipient.Has (HitTarget.Every P)) (typed : ∀ x, d.signal ≠ .changed x) {command : Option (UserActivation → μ)}
    (vow : (∃ b p tap, d.signal = .up b p tap) → ∀ f token, command = some f → Q (f token)) :
    Calm P Q s (notify cfg s d command) := by
  have out : Calm P Q s {state := s,emissions := EventDispatch.emissions (calls cfg command d)} := by
    refine ⟨⟨views,lone,fun m mem => ?_⟩,.refl _⟩
    obtain ⟨x,sent,rfl⟩ := List.mem_map.mp mem
    obtain ⟨r,sig⟩ := d
    by_cases kept : ∃ b p tap g, sig = .up b p tap ∧ r.press = some g
    · obtain ⟨b,p,tap,g,rfl,has⟩ := kept
      exact mute.pressed r g command b p tap has own (vow ⟨b,p,tap,rfl⟩) x sent
    · unfold calls at sent
      split at sent
      · exact absurd ⟨_,_,_,_,by assumption,by assumption⟩ kept
      · exact mute.calls _ _ own.1 typed x sent
  have skip (e : Event) (r : Option Lifecycle.Owner) : Calm P Q s (multilineInput cfg s e r).2 := by
    rw [lone_skips cfg lone]; exact quiet_ views lone (.refl _)
  unfold notify
  dsimp only
  split
  · exact out
  split
  · exact ⟨⟨⟨views.root,views.grab,views.pinch,views.hover,views.contest⟩,⟨lone_filter lone.1 _,lone.2⟩,out.says⟩,⟨rfl,rfl,rfl,rfl⟩⟩
  · exact out.merge (skip _ _)
  · exact out.merge (skip _ _)
  · split
    · exact out.merge (skip _ _)
    · exact out
  · exact out

private theorem dragSelection_only (s : State μ lim α) (r : Grab.Recipient μ lim) (p : Point) :
    ∃ ed, dragSelection s r p = {s with editor := ed} ∧ ed.map Editor.tag = s.editor.map Editor.tag := by
  simp only [dragSelection,Id.run,pure]
  repeat' split
  all_goals first
    | exact ⟨s.editor,rfl,rfl⟩
    | exact ⟨_,rfl,by rename_i eq _ _ _ _; rw [eq]; rfl⟩

/-- **Every delivery but a press leaves the editor.** -/
private theorem delivery_calm (mute : cfg.Mute P Q) (ctx : Grab.Context μ lim) (views : s.Views P) (lone : s.Lone)
    {d : Grab.Delivery μ lim} (own : d.recipient.Has (HitTarget.Every P)) (typed : ∀ x, d.signal ≠ .changed x)
    (lifted : ∀ b p, d.signal ≠ .down b p) {command : Option (UserActivation → μ)}
    (vow : (∃ b p tap, d.signal = .up b p tap) → ∀ f token, command = some f → Q (f token)) :
    Calm P Q s (delivery cfg ctx s d command) := by
  obtain ⟨r,sig⟩ := d
  unfold delivery
  dsimp only
  split
  · have a := cancel_calm (s := {s with approved := none, approvedCommand := none, barDrag := none, transfer := none, dragClaim := none}) mute
      ⟨views.root,views.grab,views.pinch,views.hover,views.contest⟩ lone
    exact (a.merge (notify_calm mute a.views a.lone own typed (fun ⟨_,_,_,no⟩ => (nomatch no)))).from_ ⟨rfl,rfl,rfl,rfl⟩
  · exact absurd rfl (lifted _ _)
  · rename_i b sample tap
    have a := advance_calm mute views lone (.event s.activation.now ⟨.pointer sample,false⟩)
    have told {u w : State μ lim α} (v : u.Views P) (l : u.Lone) (still : u.Still w) (tap : Bool) :=
      (notify_calm (d := ⟨r,.up b sample tap⟩) (command := command) mute v l own (by simp) (fun _ => vow ⟨_,_,_,rfl⟩)).from_ still
    refine a.merge (told ?_ (by exact a.lone) (by exact ⟨rfl,rfl,rfl,rfl⟩) _)
    exact ⟨a.views.root,a.views.grab,a.views.pinch,a.views.hover,fun c eq =>
      a.views.contest c (Option.eq_some_of_filter_eq_some eq)⟩
  · rename_i e
    have a := advance_calm mute views lone (.event s.activation.now e)
    have both := a.merge (notify_calm mute a.views a.lone own typed (command := none) (fun _ _ _ no => (nomatch no)))
    have place (o : Output μ lim α) (k : Calm P Q s o) (p : Point) :
        Calm P Q s {o with
          state := dragSelection o.state r p
          emissions := o.emissions ++ (EventDispatch.adjustPoint r.target.node p).emission.toList} := by
      obtain ⟨ed,eq,tag⟩ := dragSelection_only o.state r p
      rw [eq]
      refine ⟨⟨⟨k.views.root,k.views.grab,k.views.pinch,k.views.hover,k.views.contest⟩,k.lone,fun m told => ?_⟩,
        k.still.root,k.still.session,k.still.behind,tag.trans k.still.editor⟩
      simp only [Output.messages,List.map_append,List.mem_append] at told
      rcases told with old | new
      · exact k.says m old
      · simp only [EventDispatch.Reply.emission,List.mem_map,Option.mem_toList,Option.map_eq_some_iff] at new
        obtain ⟨_,⟨_,eq,rfl⟩,rfl⟩ := new
        obtain ⟨f,has,said⟩ := Option.bind_eq_some_iff.mp eq
        exact mute.onAdjust _ (own.1 _ (.head _)) f _ _ has said
    have pick (c : Bool) {a b : Output μ lim α} (x : Calm P Q s a) (y : Calm P Q s b) : Calm P Q s (if c then a else b) := by
      cases c
      · exact y
      · exact x
    have scrolls (o : Output μ lim α) (k : Calm P Q s o) (to) : Calm P Q s {o with state := {o.state with scrollTo := to}} :=
      ⟨⟨⟨k.views.root,k.views.grab,k.views.pinch,k.views.hover,k.views.contest⟩,k.lone,k.says⟩,
        ⟨k.still.root,k.still.session,k.still.behind,k.still.editor⟩⟩
    generalize merge (advance cfg s (.event s.activation.now e)) (notify cfg _ _) = out at both ⊢
    split
    · split
      · rename_i sample _
        obtain ⟨to,eq⟩ := scroll_only out.state r.target fun old => some (Scroll.wheel old sample)
        rw [eq]
        exact scrolls _ both to
      · exact both
    · split
      · exact pick _ (place _ (pick _ (scrolls _ both _) both) _) both
      · exact both
  · exact notify_calm mute views lone own typed (fun _ _ _ no => (nomatch no))

private theorem focusAt_turns (views : s.Views P) (lone : s.Lone) (f : Focus.State) (p : Option Point) (k : Bool) :
    Turns P Q s (focusAt s f false p k) := by
  refine ⟨⟨?_,lone.focusAt ..,?_⟩,focusAt_moved ..⟩
  · dsimp only [focusAt]
    split <;> exact ⟨views.root,views.grab,views.pinch,views.hover,views.contest⟩
  · dsimp only [focusAt]
    split <;> simp [Output.messages]

/-- **A press gives the keyboard to at most one view.** -/
private theorem delivery_turns (mute : cfg.Mute P Q) (ctx : Grab.Context μ lim) (views : s.Views P) (lone : s.Lone)
    {d : Grab.Delivery μ lim} (own : d.recipient.Has (HitTarget.Every P)) (typed : ∀ x, d.signal ≠ .changed x)
    {command : Option (UserActivation → μ)}
    (vow : (∃ b p tap, d.signal = .up b p tap) → ∀ f token, command = some f → Q (f token)) :
    Turns P Q s (delivery cfg ctx s d command) := by
  by_cases press : ∃ b p, d.signal = .down b p
  · obtain ⟨r,sig⟩ := d
    obtain ⟨b,sample,rfl⟩ := press
    unfold delivery
    dsimp only
    split
    · have := cancel_calm (s := {s with approved := none, approvedCommand := none, grab := none}) mute
        ⟨views.root,fun _ no => (nomatch no),views.pinch,views.hover,views.contest⟩ lone
      exact (this.from_ (s := s) ⟨rfl,rfl,rfl,rfl⟩).turns
    · have all (c : Prop) [Decidable c] (u : State μ lim α) (p q : Option Point) (i : Arena.Input)
          (k : u.Views P) (l : u.Lone) :
          let f := if c then focusAt u (some r.target.id) false p else {state := u}
          let a := beginContest cfg f.state r q
          let g := advance cfg a.state i
          Turns P Q u (merge f (merge a (merge g (notify cfg g.state ⟨r,.down b sample⟩)))) := by
        intro f a g
        have first : Turns P Q u f := by
          dsimp only [f]
          split
          · exact focusAt_turns k l _ _ _
          · exact (quiet_ k l (.refl _)).turns
        have second : Calm P Q f.state a := begin_calm mute first.views first.lone own.1 q
        have third : Calm P Q a.state g := advance_calm mute second.views second.lone i
        exact first.merge (second.merge (third.merge (notify_calm mute third.views third.lone own typed (fun ⟨_,_,_,no⟩ => (nomatch no)))))
      have took : Grab.Holds (HitTarget.Every P) (takes cfg r sample.gestureTimeMs s.grab) := by
        unfold takes
        split
        · exact views.grab.keep own.1 _
        · exact views.grab
      refine (all _ _ _ _ _ ?_ ?_).from_ ?_
      all_goals
        simp only [Id.run,pure]
        repeat' split
      all_goals first
        | exact ⟨views.root,took,views.pinch,views.hover,views.contest⟩
        | exact lone
        | exact ⟨rfl,rfl,rfl,rfl⟩
  · exact (delivery_calm mute ctx views lone own typed (fun b p eq => press ⟨b,p,eq⟩) vow).turns

private theorem deliveries_calm (mute : cfg.Mute P Q) (ctx : Grab.Context μ lim) {xs : List (Grab.Delivery μ lim)}
    (own : ∀ d ∈ xs, d.recipient.Has (HitTarget.Every P)) (typed : ∀ d ∈ xs, ∀ x, d.signal ≠ .changed x)
    (lifted : ∀ d ∈ xs, ∀ b p, d.signal ≠ .down b p) {command : Option (UserActivation → μ)}
    (vow : ∀ d ∈ xs, (∃ b p tap, d.signal = .up b p tap) → ∀ f token, command = some f → Q (f token))
    {o : Output μ lim α} (h : Calm P Q s o) :
    Calm P Q s (xs.foldl (fun out d => merge out (delivery cfg ctx out.state d command)) o) := by
  induction xs generalizing o with
  | nil => exact h
  | cons d xs ih =>
    exact ih (fun d mem => own d (.tail _ mem)) (fun d mem => typed d (.tail _ mem)) (fun d mem => lifted d (.tail _ mem))
      (fun d mem => vow d (.tail _ mem))
      (h.merge (delivery_calm mute ctx h.views h.lone (own d (.head _)) (typed d (.head _)) (lifted d (.head _))
        (vow d (.head _))))

/-- Deliveries of which at most the last one is a press. -/
private theorem dispatch_turns (mute : cfg.Mute P Q) (ctx : Grab.Context μ lim) (views : s.Views P) (lone : s.Lone)
    {start : Option Grab.Token} {batch : Grab.Batch μ lim start} (tells : batch.Tells (HitTarget.Every P))
    (typed : ∀ d ∈ batch.deliveries, ∀ x, d.signal ≠ .changed x) {xs ys : List (Grab.Delivery μ lim)}
    (parts : batch.deliveries = xs ++ ys) (first : ∀ d ∈ xs, ∃ b, d.signal = .cancel b) (few : ys.length ≤ 1)
    (vow : ∀ d ∈ batch.deliveries, (∃ b p tap, d.signal = .up b p tap) → ∀ f token, s.approvedCommand = some f → Q (f token)) :
    Turns P Q s (dispatch cfg ctx s batch) := by
  have base : Calm P Q s ({state := {s with grab := batch.state}} : Output μ lim α) :=
    quiet_ ⟨views.root,tells.1,views.pinch,views.hover,views.contest⟩ lone ⟨rfl,rfl,rfl,rfl⟩
  have own := tells.2
  unfold dispatch
  rw [parts] at own typed vow ⊢
  rw [List.foldl_append]
  have one := deliveries_calm mute ctx (fun d mem => own d (List.mem_append_left _ mem))
    (fun d mem => typed d (List.mem_append_left _ mem))
    (fun d mem b p eq => by obtain ⟨c,no⟩ := first d mem; rw [no] at eq; cases eq)
    (fun d mem => vow d (List.mem_append_left _ mem)) base
  cases ys with
  | nil => exact one.turns
  | cons d ys =>
    cases ys with
    | cons => simp at few
    | nil => exact one.then_ (delivery_turns mute ctx one.views one.lone (own d (by simp)) (typed d (by simp)) (vow d (by simp)))

/-- Deliveries without a press. -/
private theorem dispatch_calm (mute : cfg.Mute P Q) (ctx : Grab.Context μ lim) (views : s.Views P) (lone : s.Lone)
    {start : Option Grab.Token} {batch : Grab.Batch μ lim start} (tells : batch.Tells (HitTarget.Every P))
    (typed : ∀ d ∈ batch.deliveries, ∀ x, d.signal ≠ .changed x) (lifted : ∀ d ∈ batch.deliveries, ∀ b p, d.signal ≠ .down b p)
    (vow : ∀ d ∈ batch.deliveries, (∃ b p tap, d.signal = .up b p tap) → ∀ f token, s.approvedCommand = some f → Q (f token)) :
    Calm P Q s (dispatch cfg ctx s batch) :=
  deliveries_calm mute ctx tells.2 typed lifted vow
    (quiet_ ⟨views.root,tells.1,views.pinch,views.hover,views.contest⟩ lone ⟨rfl,rfl,rfl,rfl⟩)

private theorem finish_calm (mute : cfg.Mute P Q) (ctx : Grab.Context μ lim) (views : s.Views P) (lone : s.Lone) :
    Calm P Q s (dispatch cfg ctx s (Grab.finish s.grab)) := by
  have cancels : ∀ d ∈ (Grab.finish s.grab).deliveries, ∃ b, d.signal = .cancel b := by
    cases s.grab with
    | none => exact fun _ no => (nomatch no)
    | some h => simp [Grab.finish]
  exact dispatch_calm mute ctx views lone (Grab.finish_tells views.grab)
    (fun d mem x eq => by obtain ⟨b,no⟩ := cancels d mem; rw [no] at eq; cases eq)
    (fun d mem b p eq => by obtain ⟨b,no⟩ := cancels d mem; rw [no] at eq; cases eq)
    (fun d mem ⟨_,_,_,eq⟩ => by obtain ⟨b,no⟩ := cancels d mem; rw [no] at eq; cases eq)

private theorem hover_calm (mute : cfg.Mute P Q) (views : s.Views P) (lone : s.Lone) {next : Option (Grab.Recipient μ lim)}
    (own : ∀ r, next = some r → r.target.Every P) (m y : Bool) (p : Option Point) : Calm P Q s (hover cfg s next m y p) := by
  have after (a : Option Arena.State) {xs : List (μ × Option Animation)} (say : ∀ x ∈ xs, Q x.1) :
      Calm P Q s ({state := {s with hover := next,hoverArena := a},emissions := xs} : Output μ lim α) :=
    ⟨⟨⟨views.root,views.grab,views.pinch,own,views.contest⟩,lone,fun m mem => by
      obtain ⟨x,sent,rfl⟩ := List.mem_map.mp mem; exact say x sent⟩,⟨rfl,rfl,rfl,rfl⟩⟩
  have told {xs : List μ} (say : ∀ m ∈ xs, Q m) : ∀ x ∈ plain xs, Q x.1 := fun x mem => by
    obtain ⟨m,sent,rfl⟩ := List.mem_map.mp mem; exact say m sent
  have step {r : Grab.Recipient μ lim} (own : r.target.Every P) a time place action y :
      ∀ x ∈ (hoverStep cfg r a time place action y).2, Q x := by
    intro x told
    simp only [hoverStep,Option.mem_toList,Option.bind_eq_some_iff] at told
    obtain ⟨a,_,told⟩ := told
    exact mute.onGesture _ _ _ own told
  unfold hover
  dsimp only
  split
  · split
    · rename_i r a _ _
      split
      · exact after _ (told (step (own r rfl) _ _ _ _ _))
      · exact after _ (fun _ no => (nomatch no))
    · exact after _ (fun _ no => (nomatch no))
  · refine after _ fun x sent => ?_
    rcases List.mem_append.mp sent with old | new
    · obtain ⟨d,mem,told⟩ := List.mem_flatMap.mp old
      have both : d.recipient.target.Every P ∧ ∀ x, d.signal ≠ .changed x := by
        unfold Grab.hoverChange at mem
        split at mem
        · simp at mem
        · simp only [List.mem_append,List.mem_map,Option.mem_toList] at mem
          rcases mem with ⟨r,eq,rfl⟩ | ⟨r,eq,rfl⟩
          · exact ⟨views.hover r eq,by simp⟩
          · exact ⟨own r eq,by simp⟩
      exact mute.calls _ _ both.1 both.2 x told
    · refine told (fun m mem => ?_) x new
      rcases List.mem_append.mp mem with left | entered
      · split at left
        · rename_i r a eq _
          exact step (views.hover r eq) _ _ _ _ _ m left
        · simp at left
      · cases next with
        | none => simp at entered
        | some r =>
          dsimp only at entered
          split at entered
          · dsimp only at entered
            exact step (own r rfl) _ _ _ _ _ m entered
          · simp at entered

private theorem context_from (views : s.Views P) {ctx : Grab.Context μ lim} (found : context cfg s = some ctx) :
    ctx.root.Every P := by
  obtain ⟨r,shown,rfl⟩ := Option.map_eq_some_iff.mp found
  exact views.root r shown

private theorem hoverAt_every' {ctx : Grab.Context μ lim} (tree : ctx.root.Every P) (g : Grab.State μ lim)
    (p : Option Point) : ∀ r, p.bind (Grab.hoverAt ctx g) = some r → r.target.Every P := by
  intro r found
  obtain ⟨_,_,found⟩ := Option.bind_eq_some_iff.mp found
  exact Grab.hoverAt_from ctx (fun _ mem => .of_mem tree mem) g found

private theorem track_calm (mute : cfg.Mute P Q) (views : s.Views P) (lone : s.Lone) (point : Option Point) (m y : Bool)
    (p : Option Point) : Calm P Q s (track cfg s point m y p) := by
  unfold track
  split
  · exact (hover_calm (s := {s with pointer := point}) (next := none) mute
      ⟨views.root,views.grab,views.pinch,views.hover,views.contest⟩ lone (fun _ no => (nomatch no)) _ _ _).from_ ⟨rfl,rfl,rfl,rfl⟩
  · rename_i ctx found
    dsimp only
    refine Calm.from_ (hover_calm mute ?_ (by exact lone) (hoverAt_every' (context_from views found) _ _) _ _ _) ⟨rfl,rfl,rfl,rfl⟩
    exact ⟨views.root,views.grab,views.pinch,views.hover,views.contest⟩

private theorem step_typed (ctx : Grab.Context μ lim) (g : Grab.State μ lim) (now : Nat) (e : Event) :
    ∀ d ∈ (Grab.step ctx g now e).deliveries, ∀ x, d.signal ≠ .changed x := by
  have go {a b : Option Grab.Token} {ds : List (Grab.Delivery μ lim)} (h : Grab.Paired a ds b) :
      ∀ d ∈ ds, ∀ x, d.signal ≠ .changed x := by
    induction h with
    | nil => simp
    | down _ ih | up _ ih | cancel _ ih => exact List.forall_mem_cons.mpr ⟨by simp,ih⟩
    | observe obs _ _ ih =>
      refine List.forall_mem_cons.mpr ⟨fun x eq => ?_,ih⟩
      dsimp only at eq
      subst eq
      cases obs
  exact go (Grab.step ctx g now e).paired

/-- Only what is held can be released. -/
private theorem step_vowed (vowed : s.Vowed Q) (ctx : Grab.Context μ lim) (now : Nat) (e : Event) :
    ∀ d ∈ (Grab.step ctx s.grab now e).deliveries, (∃ b p tap, d.signal = .up b p tap) →
      ∀ f token, s.approvedCommand = some f → Q (f token) := by
  intro d mem ⟨b,p,tap,eq⟩
  refine vowed ?_
  cases held : s.grab with
  | some _ => rfl
  | none =>
    rw [held] at mem
    rcases Grab.idle_step ctx now e with ⟨_,_,_,_,_,_,_,all⟩ | ⟨_,all⟩
    · rw [all] at mem
      cases List.mem_singleton.mp mem
      cases eq
    · rw [all d mem] at eq; cases eq

/-- The pointer alone leaves the hold. -/
private theorem track_vowed (vowed : s.Vowed Q) (point : Option Point) (m y : Bool) (p : Option Point) :
    (track cfg s point m y p).state.Vowed Q := by
  have hold := track_hold cfg s point m y p
  intro held f token eq
  refine vowed ?_ f token ((congrArg (·.2.2.2) hold).symm.trans eq)
  have := congrArg (·.1.1.isSome) hold
  simpa [State.hold,Grab.token,held] using this.symm

/-- **The pointer and the wheel** -/
private theorem pointer_turns (mute : cfg.Mute P Q) (views : s.Views P) (lone : s.Lone) (vowed : s.Vowed Q) (e : Event) :
    Turns P Q s (pointer cfg s e) := by
  unfold pointer
  extract_lets point move sample a
  have a' : Calm P Q s a := track_calm mute views lone _ _ _ _
  split
  · exact a'.turns
  · rename_i ctx found
    have tree := context_from a'.views found
    extract_lets routed clear out final
    have out' : Turns P Q a.state out := by
      dsimp only [out]
      split
      · exact focusAt_turns a'.views a'.lone _ _ _
      · obtain ⟨xs,ys,parts,first,few⟩ := Grab.step_once ctx a.state.grab s.activation.now e
        exact dispatch_turns mute ctx a'.views a'.lone (Grab.step_tells ctx (fun _ mem => .of_mem tree mem) a'.views.grab _ _)
          (step_typed _ _ _ _) parts first few (step_vowed (track_vowed vowed _ _ _ _) _ _ _)
    exact a'.then_ (out'.merge (hover_calm mute out'.views out'.lone (hoverAt_every' tree _ _) _ _ _))

/-- **Without a press they leave the editor.** -/
private theorem pointer_calm (mute : cfg.Mute P Q) (views : s.Views P) (lone : s.Lone) (vowed : s.Vowed Q) (e : Event)
    (no : ∀ p b, e.raw = .pointer p → p.action ≠ .down b) : Calm P Q s (pointer cfg s e) := by
  unfold pointer
  extract_lets point move sample a
  have a' : Calm P Q s a := track_calm mute views lone _ _ _ _
  split
  · exact a'
  · rename_i ctx found
    have tree := context_from a'.views found
    extract_lets routed clear out final
    have never : clear = false := by
      dsimp only [clear]
      split
      · rename_i b _ _ _ eq
        exact absurd rfl (no _ b eq)
      · rfl
    have out' : Calm P Q a.state out := by
      dsimp only [out]
      rw [never]
      exact dispatch_calm mute ctx a'.views a'.lone (Grab.step_tells ctx (fun _ mem => .of_mem tree mem) a'.views.grab _ _)
        (step_typed _ _ _ _) (Grab.step_lifted _ _ _ _ no) (step_vowed (track_vowed vowed _ _ _ _) _ _ _)
    exact a'.merge (out'.merge (hover_calm mute out'.views out'.lone (hoverAt_every' tree _ _) _ _ _))

private theorem pinches (mute : cfg.Mute P Q) {ds : List (Magnify.Delivery μ lim)}
    (own : ∀ d ∈ ds, d.recipient.target.Every P) : ∀ m ∈ Magnify.messages ds, Q m := by
  intro m mem
  obtain ⟨d,told,said⟩ := List.mem_filterMap.mp mem
  obtain ⟨f,has,rfl⟩ := Option.map_eq_some_iff.mp said
  exact mute.onMagnify _ (own d told _ (.head _)) f _ has

private theorem magnify_calm (mute : cfg.Mute P Q) (views : s.Views P) (lone : s.Lone) (e : MagnifyEvent) :
    Calm P Q s (magnify cfg s e) := by
  have told := Magnify.step_tells (choose := magnifyTarget cfg s) (R := HitTarget.Every P) (fun p r found => by
    unfold magnifyTarget at found
    split at found
    · contradiction
    · obtain ⟨ctx,here,found⟩ := Option.bind_eq_some_iff.mp found
      exact .of_route (context_from views here) (Magnify.pick_some _ _ _ found).1) views.pinch e
  exact calm ⟨views.root,views.grab,told.1,views.hover,views.contest⟩ lone ⟨rfl,rfl,rfl,rfl⟩ (pinches mute told.2)

/-- **The window lost the input.** Then there is no editor. -/
private theorem reset_gone (mute : cfg.Mute P Q) (views : s.Views P) (lone : s.Lone) :
    Turns P Q s (reset cfg s) ∧ (reset cfg s).state.editor = none := by
  have told : Calm P Q s (endPinch s) :=
    calm ⟨views.root,views.grab,fun _ no => (nomatch no),views.hover,views.contest⟩ lone ⟨rfl,rfl,rfl,rfl⟩
      (pinches mute (Magnify.finish_tells views.pinch))
  unfold reset lose
  extract_lets first cancelled a
  have one : Calm P Q first.state cancelled := by
    dsimp only [cancelled]
    split
    · exact quiet_ told.views told.lone (.refl _)
    · exact finish_calm mute _ told.views told.lone
  have two : Calm P Q cancelled.state a := cancel_calm mute one.views one.lone
  have three := track_calm (s := { a.state with
    grab := none, barDrag := none, approved := none, approvedCommand := none, focus := none, keyboard := none, editor := none
    multiline := a.state.multiline.filterMap fun _ ed => some ed.reset }) mute
    ⟨two.views.root,fun _ no => (nomatch no),two.views.pinch,two.views.hover,two.views.contest⟩
    ⟨lone_filter two.lone.1 _,two.lone.2⟩ none false true none
  have gone : (track cfg { a.state with
      grab := none, barDrag := none, approved := none, approvedCommand := none, focus := none, keyboard := none, editor := none
      multiline := a.state.multiline.filterMap fun _ ed => some ed.reset } none false true).state.editor = none :=
    Option.map_eq_none_iff.mp three.still.editor
  refine ⟨told.then_ (one.then_ (two.then_ ⟨three.toMute,?_⟩)),gone⟩
  exact .gone three.still.root three.still.session three.still.behind gone

/-- An event after which the editor may be another one: a press of a button, and the loss of the input. -/
def Turning (e : RawEvent) : Prop := e.resets = true ∨ ∃ p b, e = .pointer p ∧ p.action = .down b

private theorem route_turns (mute : cfg.Mute P Q) (views : s.Views P) (lone : s.Lone) (vowed : s.Vowed Q) {e : Event} (kind : spatial e.raw = true) :
    Turns P Q s (routeEvent cfg s e) := by
  unfold routeEvent
  split
  · exact (reset_gone mute views lone).1
  split
  · exact pointer_turns mute views lone vowed e
  · exact pointer_turns mute views lone vowed e
  · exact (magnify_calm mute views lone _).turns
  · rename_i eq; rw [eq] at kind; cases kind
  · rename_i eq; rw [eq] at kind; cases kind
  · exact (quiet_ views lone (.refl _)).turns

private theorem route_calm (mute : cfg.Mute P Q) (views : s.Views P) (lone : s.Lone) (vowed : s.Vowed Q) {e : Event} (kind : spatial e.raw = true)
    (no : ¬Turning e.raw) : Calm P Q s (routeEvent cfg s e) := by
  have stays : ∀ p b, e.raw = .pointer p → p.action ≠ .down b := fun p b eq act => no (.inr ⟨p,b,eq,act⟩)
  unfold routeEvent
  split
  · rename_i yes; exact absurd (.inl yes) no
  split
  · exact pointer_calm mute views lone vowed e stays
  · exact pointer_calm mute views lone vowed e stays
  · exact magnify_calm mute views lone _
  · rename_i eq; rw [eq] at kind; cases kind
  · rename_i eq; rw [eq] at kind; cases kind
  · exact quiet_ views lone (.refl _)

/-- Where the handler of a drop comes from. This is what `Route.dropHandler` does. -/
private theorem dropped (mute : cfg.Mute P Q) {ctx : Grab.Context μ lim} (tree : ctx.root.Every P) {o : Lifecycle.Owner}
    {f : TextDrop → μ} (found : dropHandler cfg ctx o = some f) (d : TextDrop) : Q (f d) := by
  change (do
    guard (Lifecycle.owner? ctx.session o.id == some o)
    let t ← (HitTarget.frontToBack ctx.root).find? (·.id == o.id)
    guard (!cfg.secure t.id && !t.ancestors.any (fun a => cfg.secure a.id))
    t.handlers.onDrop <|> t.ancestors.findSome? (·.source.handlers.onDrop)) = some f at found
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at found
  obtain ⟨_,_,t,at',_,_,found⟩ := found
  have own : t.Every P := .of_mem tree (List.mem_of_find?_eq_some at')
  cases mine : t.handlers.onDrop with
  | some g =>
    rw [mine] at found
    cases found
    exact mute.onDrop _ (own _ (.head _)) _ _ mine
  | none =>
    rw [mine] at found
    obtain ⟨a,mem,eq⟩ := List.exists_of_findSome?_eq_some (show t.ancestors.findSome? _ = some f from found)
    exact mute.onDrop _ (own a (.tail _ mem)) _ _ eq

/-- **`Route.answer`** for an event of the pointer, the wheel, a pinch or the window. -/
private theorem answer_mute (mute : cfg.Mute P Q) (views : s.Views P) (lone : s.Lone) (vowed : s.Vowed Q) (token : Option UserActivation) {e : Event}
    (kind : spatial e.raw = true) :
    Turns P Q s (answer cfg token s e) ∧ (¬Turning e.raw → Calm P Q s (answer cfg token s e)) := by
  have carry (x : DragDrop.State lim) : ({s with transfer := x} : State μ lim α).Views P :=
    ⟨views.root,views.grab,views.pinch,views.hover,views.contest⟩
  have turns (x : DragDrop.State lim) := (route_turns mute (carry x) lone (by exact vowed) kind).from_ (s := s) ⟨rfl,rfl,rfl,rfl⟩
  have calms (x : DragDrop.State lim) (no) := (route_calm mute (carry x) lone (by exact vowed) kind no).from_ (s := s) ⟨rfl,rfl,rfl,rfl⟩
  have say {o : Output μ lim α} (h : o.Mute P Q) {xs : List μ} (own : ∀ m ∈ xs, Q m) :
      ({o with emissions := plain xs ++ o.emissions} : Output μ lim α).Mute P Q := by
    refine ⟨h.views,h.lone,fun m mem => ?_⟩
    simp only [Output.messages,List.map_append,List.mem_append] at mem
    rcases mem with mem | mem
    · exact own m (by simpa [plain,Function.comp_def] using mem)
    · exact h.says m mem
  have eq : answer cfg token s e = receive cfg s e := by
    rcases answer_cases cfg token s e with eq | ⟨k,_,_,same,_⟩
    · exact eq
    · rw [same] at kind; cases kind
  rw [eq]
  simp only [receive,Id.run,pure]
  split
  · exact ⟨route_turns mute views lone vowed kind,route_calm mute views lone vowed kind⟩
  split
  · rename_i ctx here
    have own : ∀ m ∈ (transferEvent cfg ctx s e).2.toList, Q m := fun m mem => by
      obtain ⟨_,d,handler,_,has,rfl⟩ := transferEvent_delivered _ _ _ _ _ (Option.mem_toList.mp mem)
      exact dropped mute (context_from views here) has _
    exact ⟨⟨say (turns _).toMute own,(turns _).moved⟩,fun no => ⟨say (calms _ no).toMute own,(calms _ no).still⟩⟩
  · exact ⟨turns _,calms _⟩

end

/-! ## What the host calls -/

/-- At most the last of these events may give another editor. -/
private theorem split_step (v : Validator.State) (raw : RawEvent) : ∃ xs ys,
    (Validator.step lim v raw).events = xs ++ ys ∧ (∀ e ∈ xs, ¬Turning e.raw) ∧ ys.length ≤ 1 ∧
      ∀ e ∈ ys, e.raw = raw.clamp lim := by
  have pinch : ∀ e ∈ Validator.cancelPinch lim v, ¬Turning e.raw := by
    intro e mem
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp mem
    rintro (no | ⟨_,_,no,_⟩) <;> cases no
  have fixes : ∀ e ∈ Validator.repairs lim v, ¬Turning e.raw := by
    intro e mem
    simp only [Validator.repairs,List.mem_append,List.mem_map] at mem
    rcases mem with (mem | ⟨b,_,rfl⟩) | mem
    · exact pinch e mem
    · rintro (no | ⟨_,_,no,act⟩)
      · cases no
      · cases no; cases act
    · split at mem
      · cases List.mem_singleton.mp mem
        rintro (no | ⟨_,_,no,act⟩)
        · cases no
        · cases no; cases act
      · cases mem
  unfold Validator.step
  dsimp only
  split
  · exact ⟨_,_,rfl,fixes,Nat.le_refl 1,by simp⟩
  split
  · exact ⟨[],_,rfl,by simp,Nat.le_refl 1,by simp⟩
  · unfold Validator.State.refuse
    split
    · split
      · exact ⟨_,_,rfl,pinch,Nat.le_refl 1,by simp_all⟩
      · exact ⟨[],[],rfl,by simp,by simp,by simp⟩
    · exact ⟨[],[],rfl,by simp,by simp,by simp⟩

section
variable {P : Handlers μ → Prop} {Q : μ → Prop} {cfg : Config μ lim α} {s : State μ lim α}

private theorem deliver_mute (mute : ∀ token, (cfg.during token).Mute P Q) (deaf : ∀ e token, subscribed cfg.subscriptions e token = [])
    {a : Output μ lim α} (h : a.Mute P Q) (vowed : a.state.Vowed Q) {e : Event} (kind : spatial e.raw = true) :
    Turns P Q a.state (deliver cfg a e) ∧ (¬Turning e.raw → Calm P Q a.state (deliver cfg a e)) := by
  obtain ⟨turns,calms⟩ := answer_mute (mute (a.state.activation.observe e).2) h.views h.lone vowed (a.state.activation.observe e).2 kind
  have out {o : Output μ lim α} (eq : o = answer (cfg.during (a.state.activation.observe e).2) (a.state.activation.observe e).2 a.state e)
      (own : o.Mute P Q) : (deliver cfg a e).Mute P Q := by
    subst eq
    refine ⟨⟨own.views.root,own.views.grab,own.views.pinch,own.views.hover,own.views.contest⟩,own.lone,fun m mem => ?_⟩
    unfold deliver at mem
    dsimp only at mem
    rw [deaf] at mem
    simp only [Output.messages,List.reverseAux_eq,plain,List.map_nil,List.reverse_nil,List.nil_append,List.map_append,
      List.map_reverse,List.mem_append,List.mem_reverse] at mem
    exact mem.elim (own.says m) (h.says m)
  exact ⟨⟨out rfl turns.toMute,turns.moved.root,turns.moved.session ▸ rfl,turns.moved.behind,turns.moved.editor⟩,
    fun no => ⟨out rfl (calms no).toMute,(calms no).still.root,(calms no).still.session ▸ rfl,(calms no).still.behind,
      (calms no).still.editor⟩⟩

/-- An event keeps this: the hold goes on with its command, or it is a new one with a command of the table. -/
theorem deliver_vowed (table : ∀ token ref f x, (cfg.during token).table ref = some f → Q (f x)) {a : Output μ lim α}
    (vowed : a.state.Vowed Q) (e : Event) : (deliver cfg a e).state.Vowed Q := by
  intro held f x eq
  obtain ⟨g,has⟩ := Option.isSome_iff_exists.mp held
  rcases deliver_hold cfg a.state e g has with ⟨same,oath,_⟩ | ⟨_,_,r,_,_,_,_,_,_,oath,_⟩
  · refine vowed ?_ f x ((congrArg (·.2.2) oath).symm.trans eq)
    have some_ : (Grab.token a.state.grab).isSome = true := by
      rw [same,show (after cfg a.state [e]).grab = some g from has]; rfl
    simpa [Grab.token] using some_
  · have vow : _ = some f := (congrArg (·.2.2) oath).symm.trans eq
    dsimp only at vow
    unfold Config.vow at vow
    split at vow
    · obtain ⟨ref,_,found⟩ := Option.bind_eq_some_iff.mp vow
      exact table _ ref f x found
    · cases vow

private theorem delivers_calm (mute : ∀ token, (cfg.during token).Mute P Q)
    (table : ∀ token ref f x, (cfg.during token).table ref = some f → Q (f x))
    (deaf : ∀ e token, subscribed cfg.subscriptions e token = []) {es : List Event} (kind : ∀ e ∈ es, spatial e.raw = true)
    (no : ∀ e ∈ es, ¬Turning e.raw) {a : Output μ lim α} (h : Calm P Q s a) (vowed : a.state.Vowed Q) :
    Calm P Q s (es.foldl (deliver cfg) a) ∧ (es.foldl (deliver cfg) a).state.Vowed Q := by
  induction es generalizing a with
  | nil => exact ⟨h,vowed⟩
  | cons e es ih =>
    exact ih (fun e mem => kind e (.tail _ mem)) (fun e mem => no e (.tail _ mem))
      (((deliver_mute mute deaf h.toMute vowed (kind e (.head _))).2 (no e (.head _))).from_ h.still)
      (deliver_vowed table vowed e)

/-- **An event of the pointer, the wheel, a pinch or the window**: no message is an edit, and the editor is the one from before or
a new one for another field (`State.Moved`). -/
theorem native_turns (mute : ∀ token, (cfg.during token).Mute P Q)
    (table : ∀ token ref f x, (cfg.during token).table ref = some f → Q (f x))
    (deaf : ∀ e token, subscribed cfg.subscriptions e token = [])
    (views : s.Views P) (lone : s.Lone) (vowed : s.Vowed Q) (now : Instant) {raw : RawEvent} (kind : spatial raw = true) :
    Turns P Q s (native cfg s now raw) := by
  obtain ⟨xs,ys,parts,first,few,_⟩ := split_step (lim := lim) s.stream raw
  have kinds := spatial_step (lim := lim) s.stream kind
  have base : Calm P Q s ({state := {s with activation := s.activation.tick lim now}} : Output μ lim α) :=
    quiet_ ⟨views.root,views.grab,views.pinch,views.hover,views.contest⟩ lone ⟨rfl,rfl,rfl,rfl⟩
  have whole : Turns P Q s ((Validator.step lim s.stream raw).events.foldl (deliver cfg)
      {state := {s with activation := s.activation.tick lim now}}) := by
    rw [parts] at kinds ⊢
    rw [List.foldl_append]
    have one := delivers_calm mute table deaf (fun e mem => kinds e (List.mem_append_left _ mem)) first base (by exact vowed)
    cases ys with
    | nil => exact one.1.turns
    | cons e ys =>
      cases ys with
      | cons => simp at few
      | nil => exact (deliver_mute mute deaf one.1.toMute one.2 (kinds e (by simp))).1.from_ one.1.still
  unfold native batch
  dsimp only
  rw [Validator.run_one]
  exact ⟨⟨⟨whole.views.root,whole.views.grab,whole.views.pinch,whole.views.hover,whole.views.contest⟩,whole.lone,
    fun m mem => whole.says m (by simpa [Output.messages] using mem)⟩,
    ⟨whole.moved.root,whole.moved.session,whole.moved.behind,whole.moved.editor⟩⟩

/-- **The passing of time** leaves the editor, and no message is an edit. -/
theorem clock_calm (mute : cfg.Mute P Q) (views : s.Views P) (lone : s.Lone) (now : Instant) :
    Calm P Q s (clock cfg s now) := by
  have late : Calm P Q s (expired cfg {s with activation := s.activation.tick lim now}) := by
    have views' : ({s with activation := s.activation.tick lim now} : State μ lim α).Views P :=
      ⟨views.root,views.grab,views.pinch,views.hover,views.contest⟩
    have done {o : Output μ lim α} (h : Calm P Q {s with activation := s.activation.tick lim now} o) :
        Calm P Q s {o with state := {o.state with grab := none,approved := none,approvedCommand := none}} :=
      ⟨⟨⟨h.views.root,fun _ no => (nomatch no),h.views.pinch,h.views.hover,h.views.contest⟩,h.lone,h.says⟩,
        ⟨h.still.root,h.still.session,h.still.behind,h.still.editor⟩⟩
    unfold expired
    split
    · dsimp only
      split
      · exact done (quiet_ views' lone (.refl _))
      · exact done (finish_calm mute _ views' lone)
    · exact quiet_ views' lone ⟨rfl,rfl,rfl,rfl⟩
  have out := late.merge (advance_calm mute late.views late.lone (.tick (s.activation.tick lim now).now))
  unfold clock
  dsimp only
  split
  · exact ⟨⟨⟨out.views.root,out.views.grab,out.views.pinch,out.views.hover,fun _ no => (nomatch no)⟩,out.lone,out.says⟩,
      ⟨out.still.root,out.still.session,out.still.behind,out.still.editor⟩⟩
  · exact out

end

/-! ## Tab -/

section
variable {N : μ → Prop} {cfg : Config μ lim α} {s : State μ lim α}

private theorem changed_still {ed : Editor lim} (here : s.editor = some ed) {input : TextInput lim}
    (secret : input.secret = ed.input.secret) (text : input.buffer.text = ed.input.buffer.text) :
    (changed cfg s .move (.ok input)).state.Still s ∧ (changed cfg s .move (.ok input)).emissions = [] := by
  have silent : ed.input.tells .move = false := by unfold TextInput.tells; simp
  unfold changed
  rw [here]
  dsimp only [Option.elim]
  have : ed.input.guarded .move (.ok input) = .ok input := by unfold TextInput.guarded; split <;> rfl
  rw [this]
  cases focused s with
  | none => exact ⟨.refl _,rfl⟩
  | some t =>
    dsimp only
    rw [text,silent]
    simp only [BEq.rfl,Bool.not_false,Bool.and_self,↓reduceIte,and_true]
    exact ⟨rfl,rfl,rfl,by rw [here]; simp only [Option.map_some,Editor.tag,secret,text]⟩

/-- **Tab** outside of a Compose sequence: no message is an edit, and the editor is the one from before or a new one for another
field. -/
theorem native_tab (plain : cfg.Plain N) (lone : s.Lone) (now : Instant) {k : KeyEvent} (tabs : tab s k = true)
    (alone : (k.composition == .plain) = true) :
    (native cfg s now (.key k)).state.Moved s ∧ ∀ m ∈ (native cfg s now (.key k)).messages, N m := by
  have goes {s : State μ lim α} (tabs : tab s k = true) (token : Option UserActivation) :
      (keys (cfg.during token) s k).state.Moved s ∧ ∀ m ∈ (keys (cfg.during token) s k).messages, N m := by
    have parts := tabs
    unfold tab at parts
    simp only [Bool.and_eq_true,beq_iff_eq] at parts
    obtain ⟨⟨⟨⟨down,key⟩,_⟩,alt⟩,_⟩ := parts
    have lifted : s.lifted k = s := by unfold State.lifted; rw [down]; rfl
    rw [keys_eq,lifted]
    split
    · rename_i result eq
      obtain ⟨ed,here,eq⟩ := Option.bind_eq_some_iff.mp eq
      cases writing : ed.input.composition.isSome with
      | false =>
        exfalso
        unfold editKey at eq
        dsimp only at eq
        rw [writing,key] at eq
        split at eq
        · cases eq
        · simp at eq
      | true =>
        have act : s.editor.elim .move (keyAct ·.input k) = .move := by
          rw [here]; dsimp only [Option.elim]; unfold keyAct; rw [writing]; rfl
        have same : result = .ok ed.input := by
          unfold editKey at eq
          dsimp only at eq
          rw [writing,key] at eq
          split at eq
          · cases eq
          · simpa using eq.symm
        rw [act,same]
        obtain ⟨still,none_⟩ := changed_still (cfg := cfg.during token) here (input := ed.input) rfl rfl
        exact ⟨still.moved,fun m mem => by simp [Output.messages,none_] at mem⟩
    · unfold others
      split
      · split
        · split
          · exact ⟨(State.Still.refl _).moved,fun m mem => by simp [Output.messages] at mem⟩
          · rename_i n _ _
            obtain ⟨to,eq⟩ := scroll_only s n (Scroll.key · k)
            rw [eq]
            exact ⟨State.Still.moved ⟨rfl,rfl,rfl,rfl⟩,fun m mem => by simp [Output.messages] at mem⟩
        · exact ⟨(State.Still.refl _).moved,fun m mem => by simp [Output.messages] at mem⟩
      · rename_i d found
        split
        · exact ⟨(State.Still.refl _).moved,fun m mem => by simp [Output.messages] at mem⟩
        · rw [tabs]
          refine ⟨focusAt_moved .., fun m mem => ?_⟩
          simp only [↓reduceIte] at mem
          unfold focusAt at mem
          dsimp only at mem
          split at mem <;> simp [Output.messages] at mem
        · rename_i scope eq
          refine ⟨(State.Still.refl _).moved,fun m mem => ?_⟩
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
  have lets : Lets lim s.stream (.key k) := ⟨rfl,rfl,fun no => by cases no⟩
  have key : k.logical = .tab := by
    unfold tab at tabs
    simp only [Bool.and_eq_true,beq_iff_eq] at tabs
    exact tabs.1.1.1.2
  have down : k.down = true := by
    unfold tab at tabs
    simp only [Bool.and_eq_true] at tabs
    exact tabs.1.1.1.1
  have chord : fieldChord k = none := by
    unfold fieldChord
    rw [alone]
    unfold TextField.shortcut
    rw [key]
    simp only [↓reduceIte,bind,Option.bind]
    split <;> rfl
  rw [native_one cfg s now lets]
  dsimp only
  rw [plain.subscriptions]
  generalize ((s.activation.tick lim now).observe ⟨.key k,false⟩).2 = token
  have eq : answer (cfg.during token) token {s with activation := s.activation.tick lim now} ⟨.key k,false⟩ =
      receive (cfg.during token) {s with activation := s.activation.tick lim now} ⟨.key k,false⟩ := by
    rcases answer_cases (cfg.during token) token {s with activation := s.activation.tick lim now} ⟨.key k,false⟩ with
      eq | ⟨l,_,_,same,no,_⟩
    · exact eq
    · cases same; rw [chord] at no; cases no
  rw [eq,receive_key,routeEvent_key]
  generalize (if (k.down && k.logical == .escape) = true then none else _ : DragDrop.State lim) = drop
  rw [lone_skips (cfg.during token) (s := {s with activation := s.activation.tick lim now,transfer := drop}) (by exact lone)]
  simp only [Bool.false_eq_true,↓reduceIte]
  unfold physical
  rw [down,alone]
  simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]
  obtain ⟨moved,say⟩ := goes (s := {s with
    activation := s.activation.tick lim now,transfer := drop,editor := s.editor.map Editor.endLocal}) tabs token
  have back := moved.after (c := s) ⟨rfl,rfl,rfl,by
    rw [Option.map_map]
    refine congrArg (Option.map · _) (funext fun ed => ?_)
    simp only [Function.comp_apply,Editor.tag,ed.endLocal_text,ed.endLocal_stale,ed.endLocal_owner]
    rw [show ed.endLocal.input.secret = ed.input.secret by unfold Editor.endLocal; split <;> rfl]⟩
  exact ⟨⟨back.root,rfl,back.behind,back.editor⟩,fun m mem => say m (by simpa [Output.messages,Route.plain] using mem)⟩

end

end LeanGtk.Route
