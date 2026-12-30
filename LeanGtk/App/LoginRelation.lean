import LeanGtk.App.LoginObserver
import LeanGtk.App.Login
import LeanGtk.Event.SecretShape

/-! # Two runs of the sign-in program with different passwords (Plan.md §4.9 X-6, §4.11 C-5, review/PLAN.md §4b)

`Login.Related` says when two window machines differ in the characters of the password alone, and
`Login.Input.Related` which inputs may differ. docs/login-observer.md has both in words.

**The machine.** A value of the runtime has the password in few places: the model, the private text of the
password field in every view that is kept (`Handlers.secretInput`), the editor with its undo history, and
messages that wait. `veil` covers the private text of a view with bullets. The machines are related if they are
equal after that, if the editors have one outline (`Editor.Alike`), and if waiting messages differ in the
password alone. Each part has a field `rest`: everything that is not named above it is **equal**. So a new
field of the runtime is compared from the day it is there.

**The inputs.** They may differ only where the password field has the keyboard, and this is read from the
machine (`typing`). What is assumed is about the inputs and the reference editor, never about an output:

* an insertion gives equal shapes (`Shape.insert`), and so does a deletion (`Shape.delete`). This is what the
  observer learns from an edit: **the number of characters after it**;
* a key of a dead-key sequence takes the same kind of step (`DecisionAlike`);
* unfinished text of an input method is taken in both runs or in neither;
* a pasted text is above the limit of the clipboard in both runs or in neither;
* a key that types the password is not the one that still holds a button down;
* a message that the host itself brings is no edit of the password that suits one editor alone (`Fits`).

No running code uses this module.
-/

namespace LeanGtk

/-! ## Views -/

/-- The number of characters with which a password field opens for this text, or `none` if it gets no editor. -/
def opened (lim : Limits) (text : String) : Option Nat :=
  (TextBuffer.ofString lim (Field.singleLine text)).toOption.map (·.length)

/-- The private text of a view without its characters: one bullet for each. -/
def veiled (lim : Limits) (text : String) : String :=
  match opened lim text with
  | some n => String.ofList (List.replicate n '•')
  | none => "refused"

variable {μ : Type} {lim : Limits}

/-- The handlers with bullets for the private text. -/
def Handlers.veil (lim : Limits) (h : Handlers μ) : Handlers μ :=
  {h with secretInput := h.secretInput.map fun text _ => veiled lim (text ())}

/-- Bullets for the private text of a view and of all views in it. -/
def Node.veil (lim : Limits) (n : Node μ) : Node μ :=
  {n with handlers := n.handlers.veil lim,children := n.children.attach.map fun c => Node.veil lim c.val}
termination_by sizeOf n
decreasing_by
  have h := Array.sizeOf_lt_of_mem c.property
  cases n
  simp at h ⊢
  omega

/-- The same for a view with its identity. -/
def Retained.veil (lim : Limits) (r : Retained μ) : Retained μ :=
  {r with handlers := r.handlers.veil lim,children := r.children.attach.map fun c => Retained.veil lim c.val}
termination_by sizeOf r
decreasing_by
  have h := Array.sizeOf_lt_of_mem c.property
  cases r
  simp at h ⊢
  omega

/-- The same for a view with its place. -/
def LaidOut.veil (t : LaidOut μ lim) : LaidOut μ lim :=
  {t with source := t.source.veil lim,children := t.children.attach.map fun c => LaidOut.veil c.val}
termination_by sizeOf t
decreasing_by
  have h := Array.sizeOf_lt_of_mem c.property
  cases t
  simp at h ⊢
  omega

/-- The same for a view with those around it. -/
def HitTarget.veil (t : HitTarget μ lim) : HitTarget μ lim := ⟨t.node.veil,t.ancestors.map LaidOut.veil⟩

/-- The same for a view that gets events. -/
def Grab.Recipient.veil (r : Grab.Recipient μ lim) : Grab.Recipient μ lim := {r with target := r.target.veil}

theorem LaidOut.veil_eq (t : LaidOut μ lim) :
    t.veil = {t with source := t.source.veil lim,children := t.children.map LaidOut.veil} := by
  rw [LaidOut.veil]
  simp

theorem Retained.veil_eq (r : Retained μ) :
    r.veil lim = {r with handlers := r.handlers.veil lim,children := r.children.map (Retained.veil lim)} := by
  rw [Retained.veil]
  simp

@[simp] theorem Retained.veil_id (r : Retained μ) : (r.veil lim).id = r.id := by rw [Retained.veil_eq]
@[simp] theorem Retained.veil_props (r : Retained μ) : (r.veil lim).props = r.props := by rw [Retained.veil_eq]
@[simp] theorem Retained.veil_handlers (r : Retained μ) : (r.veil lim).handlers = r.handlers.veil lim := by
  rw [Retained.veil_eq]
@[simp] theorem LaidOut.veil_source (t : LaidOut μ lim) : t.veil.source = t.source.veil lim := by
  rw [LaidOut.veil_eq]
@[simp] theorem LaidOut.veil_id (t : LaidOut μ lim) : t.veil.id = t.id := by simp [LaidOut.id]
@[simp] theorem HitTarget.veil_id (t : HitTarget μ lim) : t.veil.id = t.id := LaidOut.veil_id _
@[simp] theorem HitTarget.veil_handlers (t : HitTarget μ lim) : t.veil.handlers = t.handlers.veil lim := by
  simp [HitTarget.handlers,HitTarget.veil]

/-! `veil` is `cover` (`Tree/Cover.lean`) with bullets. So all lemmas about `cover` are lemmas about it. -/

theorem Handlers.veil_cover (h : Handlers μ) : h.veil lim = h.cover (veiled lim) := rfl

theorem Node.veil_cover (n : Node μ) : n.veil lim = n.cover (veiled lim) := by
  rw [Node.veil,Node.cover]
  congr 1
  exact Array.map_congr_left fun c _ => Node.veil_cover c.val
termination_by sizeOf n
decreasing_by
  have h := Array.sizeOf_lt_of_mem c.property
  cases n
  simp at h ⊢
  omega

theorem Retained.veil_cover (r : Retained μ) : r.veil lim = r.cover (veiled lim) := by
  rw [Retained.veil,Retained.cover]
  congr 1
  exact Array.map_congr_left fun c _ => Retained.veil_cover c.val
termination_by sizeOf r
decreasing_by
  have h := Array.sizeOf_lt_of_mem c.property
  cases r
  simp at h ⊢
  omega

theorem LaidOut.veil_cover (t : LaidOut μ lim) : t.veil = t.cover (veiled lim) := by
  rw [LaidOut.veil,LaidOut.cover,Retained.veil_cover]
  congr 1
  exact Array.map_congr_left fun c _ => LaidOut.veil_cover c.val
termination_by sizeOf t
decreasing_by
  have h := Array.sizeOf_lt_of_mem c.property
  cases t
  simp at h ⊢
  omega

theorem HitTarget.veil_cover (t : HitTarget μ lim) : t.veil = t.cover (veiled lim) := by
  simp only [HitTarget.veil,HitTarget.cover,LaidOut.veil_cover]
  congr 1
  exact List.map_congr_left fun a _ => LaidOut.veil_cover a

/-- The views of a covered tree are the covered views, from front to back. -/
theorem HitTarget.frontToBack_veil (t : LaidOut μ lim) :
    HitTarget.frontToBack t.veil = (HitTarget.frontToBack t).map HitTarget.veil := by
  rw [LaidOut.veil_cover,HitTarget.frontToBack_cover]
  exact List.map_congr_left fun t _ => (HitTarget.veil_cover t).symm

theorem HitTarget.soundPath_veil (t : HitTarget μ lim) :
    EventDispatch.soundPath t.veil = EventDispatch.soundPath t := by
  rw [HitTarget.veil_cover,EventDispatch.soundPath_cover]

/-! ## Editors and routes -/

/-- Two lists of equal length with related entries. -/
def Pairs {α β : Type} (r : α → β → Prop) (xs : List α) (ys : List β) : Prop :=
  xs.length = ys.length ∧ ∀ (i : Nat) x y, xs[i]? = some x → ys[i]? = some y → r x y

theorem Pairs.refl {α : Type} {r : α → α → Prop} (h : ∀ x, r x x) (xs : List α) : Pairs r xs xs :=
  ⟨rfl,fun i x y a b => by cases a.symm.trans b; exact h x⟩

private theorem rel_refl {α : Type} {r : α → α → Prop} (h : ∀ x, r x x) : ∀ x, Option.Rel r x x
  | none => .none
  | some x => .some (h x)

namespace Route

/-- Two editors of the same field. An ordinary editor is the same in both runs. Editors of a secret have one
outline, and a dead-key sequence is open in both or in neither. -/
structure Editor.Alike (a b : Editor lim) : Prop where
  owner : a.owner = b.owner
  hidden : a.input.secret = b.input.secret
  /-- Both were made from an old view, or neither. -/
  stale : a.stale = b.stale
  plain : a.input.secret = false → a = b
  secret : a.input.secret = true → TextInput.Alike a.input b.input ∧ (a.compose == .idle) = (b.compose == .idle)

theorem Editor.Alike.refl (a : Editor lim) : a.Alike a := ⟨rfl,rfl,rfl,fun _ => rfl,fun h => ⟨.refl h,rfl⟩⟩

variable {α : Type}

/-- The parts of a route that hold views or the editor, taken out. Everything else stays. -/
def State.bare (s : State μ lim α) : State μ lim α :=
  {s with root := none,session := Lifecycle.empty,editor := none,grab := none,pinch := none,hover := none,
          contest := none,shapeless := false,shapeless_ok := by simp}

/-- Two routes that differ in the characters of a secret alone. -/
structure State.Alike (a b : State μ lim α) : Prop where
  root : a.root.map LaidOut.veil = b.root.map LaidOut.veil
  ids : a.session.current.ids = b.session.current.ids
  callbacks : ∀ i : NodeId,
    a.session.current.callbacks[i]?.map (Handlers.veil lim) = b.session.current.callbacks[i]?.map (Handlers.veil lim)
  frame : a.session.frame = b.session.frame
  births : a.session.births = b.session.births
  editor : Option.Rel Editor.Alike a.editor b.editor
  grab : a.grab.map (fun h => {h with recipient := h.recipient.veil}) =
    b.grab.map (fun h => {h with recipient := h.recipient.veil})
  pinch : a.pinch.map (fun h => {h with recipient := h.recipient.veil}) =
    b.pinch.map (fun h => {h with recipient := h.recipient.veil})
  hover : a.hover.map Grab.Recipient.veil = b.hover.map Grab.Recipient.veil
  contest : a.contest.map (fun h => {h with recipient := h.recipient.veil}) =
    b.contest.map (fun h => {h with recipient := h.recipient.veil})
  shapeless : a.shapeless = b.shapeless
  rest : a.bare = b.bare

theorem State.Alike.refl (s : State μ lim α) : s.Alike s :=
  ⟨rfl,rfl,fun _ => rfl,rfl,rfl,rel_refl Editor.Alike.refl _,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The editor of the password field that has the keyboard, or `none` if no password field has it. A field counts if its
editor is one for a secret. So if this is `none`, the text with the keyboard is public, and equal in alike routes. -/
def State.secretField (s : State μ lim α) : Option (Editor lim) :=
  s.liveField.bind fun f =>
    match f.text with
    | .line ed => if ed.input.secret then some ed else none
    | .area _ => none

/-- The text for this request would go into the field with the keyboard now. -/
def State.awaits (s : State μ lim α) (ticket : Nat) : Bool :=
  match s.pasting,s.liveField with
  | some p,some f => p.ticket == ticket && f.owner == p.owner && !f.text.composing
  | _,_ => false

/-- What agrees between the fields with the keyboard of two alike routes. -/
structure LiveAlike (f g : LiveField μ lim) : Prop where
  target : f.target.veil = g.target.veil
  owner : f.owner = g.owner
  text : (∃ a b, f.text = .line a ∧ g.text = .line b ∧ a.Alike b) ∨ ∃ e, f.text = .area e ∧ g.text = .area e

private theorem focused_veil (s : State μ lim α) : (focused s).map HitTarget.veil =
    s.focus.bind fun id => (s.root.map LaidOut.veil).bind fun root =>
      (HitTarget.frontToBack root).find? fun t => t.id == id && EventDispatch.soundPath t := by
  unfold focused
  cases s.focus with
  | none => rfl
  | some id =>
    cases s.root with
    | none => rfl
    | some root =>
      simp only [bind,Option.bind_some,Option.map_some,HitTarget.frontToBack_veil,List.find?_map]
      congr 2
      funext t
      simp [HitTarget.soundPath_veil]

/-- The views with the keyboard differ in the private text alone. -/
theorem focused_alike {a b : State μ lim α} (same : a.Alike b) :
    (focused a).map HitTarget.veil = (focused b).map HitTarget.veil := by
  have focus : a.bare.focus = b.bare.focus := congrArg (fun s : State μ lim α => s.focus) same.rest
  change a.focus = b.focus at focus
  rw [focused_veil,focused_veil,focus,same.root]

/-- The two sessions differ in handlers alone. -/
theorem State.Alike.session {a b : State μ lim α} (same : a.Alike b) : a.session.Same b.session :=
  ⟨same.ids,same.frame,same.births⟩

theorem live_alike {a b : State μ lim α} (same : a.Alike b) :
    Option.Rel LiveAlike a.liveField b.liveField := by
  have rest {β : Type} (f : State μ lim α → β) : f a.bare = f b.bare := congrArg f same.rest
  have many : a.multiline = b.multiline := rest (·.multiline)
  have owner := same.session.owner
  have views := focused_alike same
  unfold State.liveField
  cases x : focused a <;> cases y : focused b <;> simp only [x,y,Option.map_some,Option.map_none] at views
  · exact .none
  · cases views
  · cases views
  rename_i t u
  have views := Option.some.inj views
  have id : t.id = u.id := by rw [← HitTarget.veil_id t,views,HitTarget.veil_id]
  simp only [bind,Option.bind_some]
  rw [id,owner,many]
  cases Lifecycle.owner? b.session u.id with
  | none => exact .none
  | some o =>
    simp only [Option.bind_some]
    cases b.multiline.lookup o with
    | some e => exact .some ⟨views,rfl,.inr ⟨e,rfl,rfl⟩⟩
    | none =>
      have ed := same.editor
      cases p : a.editor <;> cases q : b.editor <;> rw [p,q] at ed <;> cases ed
      · exact .none
      · rename_i e f h
        exact .some ⟨views,rfl,.inl ⟨e,f,rfl,rfl,h⟩⟩

/-- **Alike routes agree on who gets the keys**, that is whether a password field has the keyboard, and their
editors are alike. -/
theorem State.Alike.secretField {a b : State μ lim α} (same : a.Alike b) :
    Option.Rel Editor.Alike a.secretField b.secretField := by
  have live := live_alike same
  unfold State.secretField
  cases x : a.liveField <;> cases y : b.liveField <;> rw [x,y] at live <;> cases live
  · exact .none
  rename_i f g h
  simp only [Option.bind_some]
  rcases h.text with ⟨p,q,l,r,alike⟩ | ⟨e,l,r⟩
  · rw [l,r]
    simp only [alike.hidden]
    split
    · exact .some alike
    · exact .none
  · rw [l,r]; exact .none

/-- Alike routes agree on whether the answer to a paste is still wanted. -/
theorem State.Alike.awaits {a b : State μ lim α} (same : a.Alike b) (ticket : Nat) :
    a.awaits ticket = b.awaits ticket := by
  have live := live_alike same
  have pasting : a.pasting = b.pasting := congrArg (fun s => s.pasting) same.rest
  unfold State.awaits
  rw [pasting]
  cases b.pasting with
  | none => rfl
  | some p =>
    cases x : a.liveField <;> cases y : b.liveField <;> rw [x,y] at live <;> cases live
    rename_i f g h
    have composing : f.text.composing = g.text.composing := by
      rcases h.text with ⟨e,k,l,r,alike⟩ | ⟨e,l,r⟩
      · rw [l,r]
        cases hidden : e.input.secret with
        | false => rw [alike.plain hidden]
        | true =>
          obtain ⟨text,idle⟩ := alike.secret hidden
          simp only [FieldText.composing,text.composing,bne,idle]
      · rw [l,r]
    simp only [h.owner,composing]

/-! ## Events for a password field

`a` and `b` are the editors of the field in the two runs. -/

/-- Two texts that may take each other's place. The equation about `Shape.insert` is an **assumption about
the reference editor**. It says that the observer sees the same number of characters after both. -/
inductive TextAlike (a b : TextInput lim) : TextEvent → TextEvent → Prop where
  /-- Finished text: equal shapes after it, or refused in both. -/
  | commit {s t : String} (shape : Shape.insert a.buffer s = Shape.insert b.buffer t) :
      TextAlike a b (.commit s) (.commit t)
  /-- Unfinished text is not shown. It has to be taken in both or in neither. -/
  | preedit {s t : String} (i j : Nat) (taken : TextInput.takes lim s = TextInput.takes lim t) :
      TextAlike a b (.preedit s i) (.preedit t j)
  | cancel : TextAlike a b .cancel .cancel
  /-- A field for a secret ignores this event. -/
  | replace (s t s' t' : String) : TextAlike a b (.replace s t) (.replace s' t')

/-- The text events of a dead-key step. -/
def texts (x : Compose.Batch) : List TextEvent := x.events.filterMap fun | .text e => some e | _ => none

/-- Two dead-key steps of one kind: the sequence goes on in both or in neither, and what they do to the text
is alike. So `´` with `a` may stand for `` ` `` with `e`, but not for a pair that has no table entry. -/
structure StepAlike (a b : TextInput lim) (x y : Compose.Batch) : Prop where
  idle : (x.state == .idle) = (y.state == .idle)
  texts : Pairs (TextAlike a b) (texts x) (texts y)

/-- The key types a character and does nothing else: a character or Space, without Control, Alt or Meta. -/
def types (k : KeyEvent) : Bool :=
  !k.modifiers.control && !k.modifiers.alt && !k.modifiers.meta &&
    match k.logical with | .character _ | .space => true | _ => false

/-- No view waits for the release of this key. A view does so for the Enter or Space that pressed it. -/
def State.free (s : State μ lim α) (k : KeyEvent) : Prop := ∀ i, s.keyboard ≠ some (i,k.physical)

/-- The same key, or two keys that type a character. The character, the key itself and Shift may differ. Press
or release, repeat and the part in a dead-key sequence may not. -/
structure KeyAlike (s t : State μ lim α) (k l : KeyEvent) : Prop where
  down : k.down = l.down
  again : k.repeat = l.repeat
  part : k.composition = l.composition
  other : k = l ∨ types k = true ∧ types l = true ∧ s.free k ∧ t.free l

/-- What a key press does to the text of the field is alike in both runs. The equations about `Shape.delete`
are an **assumption about the reference editor**, as in `TextAlike`. Movements, selection, undo and redo need
none. -/
structure PressAlike (a b : Editor lim) (k l : KeyEvent) : Prop where
  dead : k.composition ≠ .plain → StepAlike a.input b.input (a.composition k) (b.composition l)
  backward : k.composition = .plain → k.logical = .backspace → k.modifiers.alt = false →
    a.endLocal.input.composition = none →
    Shape.delete a.input.buffer .deleteBackward = Shape.delete b.input.buffer .deleteBackward
  forward : k.composition = .plain → k.logical = .delete → k.modifiers.alt = false →
    a.endLocal.input.composition = none →
    Shape.delete a.input.buffer .deleteForward = Shape.delete b.input.buffer .deleteForward

/-- What the field makes of a finished text: one line. -/
def lined : TextEvent → TextEvent
  | .commit s => .commit (Field.singleLine s)
  | e => e

/-- Two events for the window. Only the last three may differ, and the last two only while the password field
has the keyboard. -/
inductive EventAlike (s t : State μ lim α) : RawEvent → RawEvent → Prop where
  /-- The same event. If the field has the keyboard, it is no key and no text. -/
  | same (e : RawEvent) (elsewhere : s.secretField = none ∨ ∀ x, e ≠ .text x ∧ ∀ k, e ≠ .key k) : EventAlike s t e e
  /-- Two releases of keys that no view waits for. The focus may have moved since the press. -/
  | release {k l : KeyEvent} (key : KeyAlike s t k l) (up : k.down = false) : EventAlike s t (.key k) (.key l)
  /-- Two presses for the field. -/
  | press {k l : KeyEvent} {a b : Editor lim} (left : s.secretField = some a) (right : t.secretField = some b)
      (key : KeyAlike s t k l) (does : PressAlike a b k l) : EventAlike s t (.key k) (.key l)
  /-- Two texts for the field. -/
  | text {x y : TextEvent} {a b : Editor lim} (left : s.secretField = some a) (right : t.secretField = some b)
      (does : TextAlike a.input b.input (lined x) (lined y)) : EventAlike s t (.text x) (.text y)

/-- Two answers to a paste. If the password field takes them, both are above the limit of the clipboard or
neither is, and they give equal shapes. If another field takes them, they are equal. If nobody wants them any
more, they may be anything. -/
structure PasteAlike (s t : State μ lim α) (ticket : Nat) (x y : String) : Prop where
  secret : s.awaits ticket = true → ∀ a b, s.secretField = some a → t.secretField = some b →
    decide (x.utf8ByteSize ≤ lim.clipboard) = decide (y.utf8ByteSize ≤ lim.clipboard) ∧
      Shape.insert a.input.buffer (Field.singleLine x) = Shape.insert b.input.buffer (Field.singleLine y)
  other : s.awaits ticket = true → s.secretField = none → x = y

theorem TextAlike.refl (a : TextInput lim) : ∀ e, TextAlike a a e e
  | .commit _ => .commit rfl
  | .preedit _ i => .preedit i i rfl
  | .cancel => .cancel
  | .replace s t => .replace s t s t

/-- Every event is related to itself in two equal states. -/
theorem EventAlike.refl (s : State μ lim α) (e : RawEvent) : EventAlike s s e e := by
  cases field : s.secretField with
  | none => exact .same e (.inl field)
  | some a =>
    cases e with
    | text x => exact .text field field (.refl _ _)
    | key k =>
      exact .press field field ⟨rfl,rfl,rfl,.inl rfl⟩
        ⟨fun _ => ⟨rfl,.refl (TextAlike.refl _) _⟩,fun _ _ _ _ => rfl,fun _ _ _ _ => rfl⟩
    | _ => exact .same _ (.inr fun x => ⟨by simp,by simp⟩)

theorem PasteAlike.refl (s : State μ lim α) (ticket : Nat) (x : String) : PasteAlike s s ticket x x :=
  ⟨fun _ a b l r => by cases l.symm.trans r; exact ⟨rfl,rfl⟩,fun _ _ => rfl⟩

end Route

/-! ## The program -/

namespace Login

/-- What the password field shows for this secret: the bullets, and the text with bullets for every character
from which the field makes its editor. -/
def Secret.shown (lim : Limits) (s : Secret) : Node Unit := (s.field "" fun _ => ()).one.veil lim

/-- Two secrets that look the same in the password field. -/
def Secret.Alike (lim : Limits) (a b : Secret) : Prop := a.shown lim = b.shown lim

/-- Two messages that differ in the characters of the password alone. -/
inductive Msg.Alike (lim : Limits) : Msg → Msg → Prop where
  | typed (field : Nat) {a b : Secret} (same : a.Alike lim b) : Alike lim (.typed field a) (.typed field b)
  | same (msg : Msg) : Alike lim msg msg

/-- Two waiting messages. -/
structure Waiting (lim : Limits) (a b : Host.Pending Msg) : Prop where
  message : a.message.Alike lim b.message
  owner : a.owner = b.owner
  animation : a.animation = b.animation

theorem Waiting.refl (a : Host.Pending Msg) : Waiting lim a a := ⟨.same _,rfl,rfl⟩

/-- A machine of the sign-in program. -/
abbrev Machine (lim : Limits) := Windows.Machine Model Msg Empty Unit lim

/-- An input of the sign-in program. -/
abbrev Input := Windows.Input Msg Unit

/-- Two hosts that differ in the characters of the password alone. -/
structure HostAlike (a b : Host.State Msg lim) : Prop where
  route : a.route.Alike b.route
  queue : Pairs (Waiting lim) a.queue.items.toList b.queue.items.toList
  rest : {a with route := .initial {},queue := {}} = {b with route := .initial {},queue := {}}

theorem HostAlike.refl (a : Host.State Msg lim) : HostAlike a a := ⟨.refl _,.refl Waiting.refl _,rfl⟩

/-- Two windows that differ in the characters of the password alone. So their pictures, their titles and all
that is kept for the next picture are **equal**. -/
structure WindowAlike (a b : Windows.WindowState Msg lim) : Prop where
  host : HostAlike a.host b.host
  tree : a.tree.map (Retained.veil lim) = b.tree.map (Retained.veil lim)
  rest : {a with host := {},tree := none} = {b with host := {},tree := none}

theorem WindowAlike.refl (a : Windows.WindowState Msg lim) : WindowAlike a a := ⟨.refl _,rfl,rfl⟩

/-- No view at all. -/
def Blank : View Msg := ⟨fun acc => (⟨⟩,acc)⟩

/-- Two declared windows that differ in the characters of the password alone. -/
structure DeclaredAlike (lim : Limits) (a b : WindowSpec Msg) : Prop where
  content : a.content.nodes.map (Node.veil lim) = b.content.nodes.map (Node.veil lim)
  rest : {a with content := Blank} = {b with content := Blank}

/-- An input that waits for its turn. Only messages, the answer to a paste and an event may differ. An event waits only until the
turn that has accepted it takes it, and never from one turn to the next (`Windows.History.afterStage_calm`). -/
inductive TodoAlike (s t : Option (Windows.WindowState Msg lim)) : HostInput Msg Unit → HostInput Msg Unit → Prop where
  /-- Everything else is the same. An event or a paste stands here only if its window is not open. -/
  | same (h : HostInput Msg Unit) (other : s.isSome → (∀ e, h ≠ .native e) ∧ ∀ t x, h ≠ .pasted t x) : TodoAlike s t h h
  | retry {xs ys : List (Host.Pending Msg)} (messages : Pairs (Waiting lim) xs ys) : TodoAlike s t (.retry xs) (.retry ys)
  | native {e f : RawEvent} {a b : Windows.WindowState Msg lim} (left : s = some a) (right : t = some b)
      (event : Route.EventAlike a.host.route b.host.route e f) : TodoAlike s t (.native e) (.native f)
  | pasted (ticket : Nat) {x y : String} {a b : Windows.WindowState Msg lim} (left : s = some a) (right : t = some b)
      (paste : Route.PasteAlike a.host.route b.host.route ticket x y) : TodoAlike s t (.pasted ticket x) (.pasted ticket y)

/-- An input that is no event and no paste. -/
theorem TodoAlike.easy {s t : Option (Windows.WindowState Msg lim)} (h : HostInput Msg Unit)
    (event : ∀ e, h ≠ .native e := by simp) (paste : ∀ t x, h ≠ .pasted t x := by simp) : TodoAlike s t h h :=
  .same h fun _ => ⟨event,paste⟩

theorem TodoAlike.refl (s : Option (Windows.WindowState Msg lim)) (h : HostInput Msg Unit) : TodoAlike s s h h := by
  cases s with
  | none => exact .same h fun no => nomatch no
  | some v =>
    cases h with
    | native e => exact .native rfl rfl (.refl _ e)
    | pasted ticket x => exact .pasted ticket rfl rfl (.refl _ ticket x)
    | _ => exact .same _ fun _ => ⟨by simp,by simp⟩

/-- The model after these messages, by the step of the program. The check counts as refused. It is not known here, and
the answer makes no difference: the secret is empty after an attempt, and the old field is gone. -/
def after (m : Model) (waiting : List (Host.Pending Msg)) : Model :=
  waiting.foldl (fun m p => step (fun _ => .refused) p.message m) m

/-- The secret that the program will have when all messages of this window and of the unfinished input have
arrived. An edit of a field that has gone counts for nothing, as in the program. -/
def latest (m : Machine lim) (w : Windows.WindowState Msg lim) : Secret :=
  (after m.state.model (w.host.queue.items.toList ++ m.todo.flatMap (·.2.unread))).secret

/-- The field for this secret would have this text. If so, the editor stays when the window is drawn again. -/
def Secret.holds (s : Secret) (text : String) : Bool :=
  s.release (fun t => if Field.singleLine t = text then .accepted else .refused) == .accepted

/-- The text of the editor is the one that the program has or is about to get. There is no answer for an editor that was made
from an old view (`Route.Editor.stale`): the next new view makes it again, whatever its text is. -/
def settled (m : Machine lim) (w : Windows.WindowState Msg lim) : Option Bool :=
  (w.host.route.editor.filter (!·.stale)).map fun ed => (latest m w).holds ed.input.buffer.text

/-- A message does the same to the public part, whatever the secrets are. -/
theorem step_shown {u v : Msg} (same : u.Alike lim v) {a b : Model} (shown : a.shown = b.shown) (answer : Outcome) :
    (step (fun _ => answer) u a).shown = (step (fun _ => answer) v b).shown := by
  obtain ⟨p,s⟩ := a
  obtain ⟨q,t⟩ := b
  cases shown
  cases same with
  | typed => simp only [step]; split <;> rfl
  | same =>
    cases u with
    | typed => simp only [step]; split <;> rfl
    | submit => simp only [step]; cases p.phase <;> rfl
    | act => rfl

/-- The same for all that waits. -/
theorem after_shown {xs ys : List (Host.Pending Msg)} (same : Pairs (Waiting lim) xs ys) {a b : Model}
    (shown : a.shown = b.shown) : (after a xs).shown = (after b ys).shown := by
  induction xs generalizing a b ys with
  | nil => cases ys with
    | nil => exact shown
    | cons => exact absurd same.1 (by simp)
  | cons x xs ih => cases ys with
    | nil => exact absurd same.1 (by simp)
    | cons y ys =>
      exact ih (ys := ys) ⟨by simpa using same.1,fun i p q l r => same.2 (i+1) p q (by simpa using l) (by simpa using r)⟩
        (step_shown (same.2 0 x y rfl rfl).message shown .refused)

/-- One text is empty if the other is. -/
theorem _root_.LeanGtk.Route.Editor.Alike.empty {a b : Route.Editor lim} (same : a.Alike b) :
    Secret.empty.holds a.input.buffer.text = Secret.empty.holds b.input.buffer.text := by
  cases hidden : a.input.secret with
  | false => rw [same.plain hidden]
  | true =>
    have count : a.input.buffer.length = b.input.buffer.length :=
      congrArg (fun o => o.current.count) (same.secret hidden).1.outline
    have blank (t : TextBuffer lim) : t.text = "" ↔ t.length = 0 := by
      have parts := Grapheme.partition t.text
      rw [← t.segmented] at parts
      constructor
      · intro e
        rw [e] at parts
        rw [TextBuffer.length,← Array.length_toList]
        cases gs : t.clusters.toList with
        | nil => rfl
        | cons g rest =>
          rw [gs,String.join_cons] at parts
          exact absurd (String.append_eq_empty_iff.mp parts.1).1 (parts.2 g (Array.mem_toList_iff.mp (gs ▸ .head _)))
      · intro e
        rw [← parts.1,Array.eq_empty_of_size_eq_zero e]
        rfl
    have holds (t : TextBuffer lim) : Secret.empty.holds t.text = decide (t.text = "") := by
      have none : Field.singleLine "" = "" := Lined.empty.singleLine
      change ((if Field.singleLine "" = t.text then Outcome.accepted else .refused) == .accepted) = _
      rw [none]
      by_cases e : t.text = ""
      · rw [e]; rfl
      · rw [ite_eq_right (Ne.symm e),decide_eq_false e]; rfl
    rw [holds,holds]
    exact decide_eq_decide.mpr ((blank _).trans (count ▸ (blank _).symm))

/-- The machine without the parts that can hold the password, and with this declaration. -/
def bare (declared : WindowSet Msg) (m : Machine lim) : Machine lim :=
  {m with todo := [],state := {m.state with
    model := {},declared,windows := ∅,global := {}}}

/-- **Two machines that differ in the characters of the password alone.** `rest` says that everything is equal
which no other field names: the limits, the clock, the numbers of actions, open requests and so on. -/
structure Related (m n : Machine lim) : Prop where
  shown : m.state.model.shown = n.state.model.shown
  secret : m.state.model.secret.Alike lim n.state.model.secret
  declared : Pairs (DeclaredAlike lim) m.state.declared.windows n.state.declared.windows
  global : HostAlike m.state.global n.state.global
  /-- The same windows are open. -/
  windows : ∀ o : WindowRoster.Owner, Option.Rel WindowAlike m.state.windows[o]? n.state.windows[o]?
  size : m.state.windows.size = n.state.windows.size
  todo : Pairs (fun x y => x.1 = y.1 ∧ TodoAlike m.state.windows[x.1]? n.state.windows[y.1]? x.2 y.2) m.todo n.todo
  /-- An editor that is up to date in one run is so in the other. Else the next picture would keep one with
  its caret and make a new one for the other. For an editor made from an old view neither run has an answer. -/
  settled : ∀ (o : WindowRoster.Owner) v w, m.state.windows[o]? = some v → n.state.windows[o]? = some w →
    settled m v = settled n w
  rest : ∀ declared, bare declared m = bare declared n

/-- Every machine is related to itself. -/
theorem Related.refl (m : Machine lim) : Related m m where
  shown := rfl
  secret := rfl
  declared := .refl (fun _ => ⟨rfl,rfl⟩) _
  global := .refl _
  windows _ := rel_refl WindowAlike.refl _
  size := rfl
  todo := .refl (fun _ => ⟨rfl,.refl _ _⟩) _
  settled _ v w a b := by cases a.symm.trans b; rfl
  rest _ := rfl

/-- The editor of the password field, if this window is open and the field has the keyboard. -/
def typing (m : Machine lim) (o : WindowRoster.Owner) : Option (Route.Editor lim) :=
  m.state.windows[o]?.bind (·.host.route.secretField)

/-- **Related machines agree on whether the password is being typed.** So the relation on inputs, which asks for
it, can ask either of them. -/
theorem Related.typing {m n : Machine lim} (same : Related m n) (o : WindowRoster.Owner) :
    Option.Rel Route.Editor.Alike (typing m o) (typing n o) := by
  have w := same.windows o
  unfold Login.typing
  cases x : m.state.windows[o]? <;> cases y : n.state.windows[o]? <;> rw [x,y] at w <;> cases w
  · exact .none
  · rename_i h
    exact h.host.route.secretField

/-- A message from outside has the same effect on both editors. This is an assumption about the message, and only an
edit of the password needs it: the secret in it is the text of both editors or of neither. Else the next picture
would keep the editor with its caret in one run and make a new one in the other, although both runs got the same
message. An editor that was made from an old view is made again in any case and asks for nothing. The program has no task, no
effect and no drop, so its host has no such message to give. -/
def Fits (m n : Machine lim) (msg : Msg) : Prop :=
  ∀ field s, msg = .typed field s → ∀ (o : WindowRoster.Owner) v w,
    m.state.windows[o]? = some v → n.state.windows[o]? = some w →
      (v.host.route.editor.filter (!·.stale)).map (fun ed => s.holds ed.input.buffer.text) =
        (w.host.route.editor.filter (!·.stale)).map fun ed => s.holds ed.input.buffer.text

theorem Fits.refl (m : Machine lim) (msg : Msg) : Fits m m msg :=
  fun _ _ _ _ v w a b => by cases a.symm.trans b; rfl

/-- Every message that is no edit of the password fits. -/
theorem Fits.other (m n : Machine lim) {msg : Msg} (other : ∀ field s, msg ≠ .typed field s) : Fits m n msg :=
  fun field s eq => absurd eq (other field s)

/-- The messages for the program that this input brings with it. -/
def Input.brings : Input → List Msg
  | .service _ msg | .taskDone _ _ msg => [msg]
  | _ => []

/-- **The inputs that two runs may get.** The place, the order and the kind are always equal. The content may
differ only in `native`, by `Route.EventAlike`, and in `pasted`, by `Route.PasteAlike`. -/
inductive Input.Related (m n : Machine lim) : Input → Input → Prop where
  | native (o : WindowRoster.Owner) {e f : RawEvent} {v w : Windows.WindowState Msg lim}
      (left : m.state.windows[o]? = some v) (right : n.state.windows[o]? = some w)
      (event : Route.EventAlike v.host.route w.host.route e f) : Input.Related m n (.native o e) (.native o f)
  | pasted (o : WindowRoster.Owner) (ticket : Nat) {x y : String} {v w : Windows.WindowState Msg lim}
      (left : m.state.windows[o]? = some v) (right : n.state.windows[o]? = some w)
      (paste : Route.PasteAlike v.host.route w.host.route ticket x y) :
      Input.Related m n (.pasted o ticket x) (.pasted o ticket y)
  /-- Everything else is the same input, also an event for a window that is not open. A message that it brings
  must fit. -/
  | same (i : Input) (other : ∀ o, m.state.windows[o]?.isSome → (∀ e, i ≠ .native o e) ∧ ∀ t x, i ≠ .pasted o t x)
      (fits : ∀ msg ∈ i.brings, Fits m n msg) : Input.Related m n i i

/-- Two machines are not needed for a run to be possible: every input is related to itself. -/
theorem Input.Related.refl (m : Machine lim) (i : Input) : Input.Related m m i i := by
  cases i with
  | native o e =>
    cases w : m.state.windows[o]? with
    | some v => exact .native o w w (.refl _ _)
    | none => exact .same _ (fun p h => ⟨fun f eq => by cases eq; simp [w] at h,by simp⟩) fun _ _ => .refl _ _
  | pasted o t x =>
    cases w : m.state.windows[o]? with
    | some v => exact .pasted o t w w (.refl _ _ _)
    | none => exact .same _ (fun p h => ⟨by simp,fun u y eq => by cases eq; simp [w] at h⟩) fun _ _ => .refl _ _
  | _ => exact .same _ (fun _ _ => ⟨by simp,by simp⟩) fun _ _ => .refl _ _

/-- The number of the paste whose answer the host owes. -/
def ticket (m : Machine lim) : Option Nat := m.clipboard.bind (·.2.request.ticket?)

/-- The messages for the program that this action of the host puts into the machine. -/
def brought (m : Machine lim) : Windows.History.Change Msg lim → List Msg
  | .clipboard _ msg => msg.toList
  | .drop o files => ((m.fileDrop o files).toList.flatMap fun next => next.todo.flatMap (·.2.unread)).map (·.message)
  | _ => []

/-- **What the host may do between two turns**, in both runs. Only the text of a paste may differ. A message that
comes with it must fit. -/
inductive Change.Related (m n : Machine lim) :
    Windows.History.Change Msg lim → Windows.History.Change Msg lim → Prop where
  | paste (o : WindowRoster.Owner) {x y : String} {v w : Windows.WindowState Msg lim}
      (left : m.state.windows[o]? = some v) (right : n.state.windows[o]? = some w)
      (paste : ∀ t, ticket m = some t → Route.PasteAlike v.host.route w.host.route t x y) :
      Change.Related m n (.paste o (some x)) (.paste o (some y))
  | same (c : Windows.History.Change Msg lim)
      (other : ∀ o, m.state.windows[o]?.isSome → ∀ x, c ≠ .paste o (some x))
      (fits : ∀ msg ∈ brought m c, Fits m n msg) : Change.Related m n c c

theorem Change.Related.refl (m : Machine lim) (c : Windows.History.Change Msg lim) : Change.Related m m c c := by
  cases c with
  | paste o text =>
    cases text with
    | none => exact .same _ (fun _ _ => by simp) fun _ _ => .refl _ _
    | some x =>
      cases w : m.state.windows[o]? with
      | some v => exact .paste o w w fun _ _ => .refl _ _ _
      | none => exact .same _ (fun p h y eq => by cases eq; simp [w] at h) fun _ _ => .refl _ _
  | _ => exact .same _ (fun _ _ => by simp) fun _ _ => .refl _ _

/-! ## The answers of the check -/

/-- What the check says while the program takes these messages, in their order: one answer for each attempt of
somebody who is signed out. -/
def answers (check : String → Outcome) (m : Model) (msgs : List Msg) : List Outcome :=
  (msgs.foldl (fun (state : Model × List Outcome) msg => (step check msg state.1,
    match msg,state.1.shown.phase with
    | .submit,.signedOut => state.2 ++ [state.1.secret.release check]
    | _,_ => state.2)) (m,[])).2

private theorem answers_from (check : String → Outcome) (msgs : List Msg) (m : Model) (before : List Outcome) :
    msgs.foldl (fun (state : Model × List Outcome) msg => (step check msg state.1,
      match msg,state.1.shown.phase with
      | .submit,.signedOut => state.2 ++ [state.1.secret.release check]
      | _,_ => state.2)) (m,before) =
    (msgs.foldl (fun m msg => step check msg m) m,before ++ answers check m msgs) := by
  induction msgs generalizing m before with
  | nil => simp [answers]
  | cons x xs ih =>
    rw [answers,List.foldl_cons,List.foldl_cons,List.foldl_cons,ih,ih]
    cases x <;> cases m.shown.phase <;> simp

/-- The answers to one message and then to the others. -/
theorem answers_cons (check : String → Outcome) (m : Model) (x : Msg) (xs : List Msg) :
    answers check m (x :: xs) = (match x,m.shown.phase with
      | .submit,.signedOut => [m.secret.release check]
      | _,_ => []) ++ answers check (step check x m) xs := by
  rw [answers,List.foldl_cons,answers_from]
  cases x <;> cases m.shown.phase <;> rfl

/-- One message of two runs with two checks, if both checks give the same answer now. -/
theorem step_alike (c d : String → Outcome) {x y : Msg} {a b : Model} (msg : x.Alike lim y)
    (shown : a.shown = b.shown)
    (answer : x = .submit → a.shown.phase = .signedOut → a.secret.release c = b.secret.release d) :
    (step c x a).shown = (step d y b).shown := by
  cases msg with
  | typed field same => simp only [step,shown]; split <;> first | rfl | exact shown
  | same =>
    cases x with
    | typed field s => simp only [step,shown]; split <;> first | rfl | exact shown
    | submit =>
      simp only [step]
      rw [← shown]
      cases phase : a.shown.phase with
      | signedOut => simp only [answer rfl phase]
      | signedIn => rfl
    | act action => simp only [step,shown]

/-- Two runs of the program with alike messages and equal answers show the same. -/
theorem steps_alike (c d : String → Outcome) (xs ys : List Msg) (a b : Model)
    (msgs : Pairs (Msg.Alike lim) xs ys) (shown : a.shown = b.shown) (answer : answers c a xs = answers d b ys) :
    (xs.foldl (fun m msg => step c msg m) a).shown = (ys.foldl (fun m msg => step d msg m) b).shown := by
  induction xs generalizing ys a b with
  | nil =>
    cases ys with
    | nil => exact shown
    | cons y ys => simp [Pairs] at msgs
  | cons x xs ih =>
    cases ys with
    | nil => simp [Pairs] at msgs
    | cons y ys =>
      have head : x.Alike lim y := msgs.2 0 x y rfl rfl
      have tail : Pairs (Msg.Alike lim) xs ys :=
        ⟨by simpa using msgs.1,fun i u v p q => msgs.2 (i+1) u v (by simpa using p) (by simpa using q)⟩
      rw [answers_cons,answers_cons,← shown] at answer
      rw [List.foldl_cons,List.foldl_cons]
      cases head with
      | typed field same =>
        exact ih ys _ _ tail (step_alike c d (.typed field same) shown (by simp)) (by simpa using answer)
      | same =>
        cases x with
        | submit =>
          cases phase : a.shown.phase with
          | signedOut =>
            simp only [phase,List.singleton_append,List.cons.injEq] at answer
            exact ih ys _ _ tail (step_alike (lim := lim) c d (.same _) shown fun _ _ => answer.1) answer.2
          | signedIn =>
            simp only [phase,List.nil_append] at answer
            exact ih ys _ _ tail (step_alike (lim := lim) c d (.same _) shown (by simp [phase])) answer
        | _ => exact ih ys _ _ tail (step_alike (lim := lim) c d (.same _) shown (by simp)) (by simpa using answer)

/-! ## The start -/

/-- Two starts with two checks give the same machine. -/
theorem launch_same (account : String) (c d : String → Outcome) (profile : Option Windows.Restricted.Profile)
    (cfg : Runtime.Config Msg lim) (mode : Runtime.Mode Msg) (serialize : Bool) :
    Windows.History.launch profile (program account c) cfg mode serialize =
      Windows.History.launch profile (program account d) cfg mode serialize := by
  cases profile <;> rfl

/-! ## Passwords of plain characters -/

/-- For a text of plain characters the assumptions of `Route.TextAlike` and `Route.PressAlike` hold. -/
theorem plain_alike {a b : TextInput lim} {s t : String} (left : Plain a.buffer.text) (right : Plain b.buffer.text)
    (shape : Shape.of a.buffer = Shape.of b.buffer) (new : Plain s) (new' : Plain t)
    (long : s.toList.length = t.toList.length)
    (room : lim.secretLength * lim.secretCharacterBytes ≤ lim.paragraphBytes) (char : 4 ≤ lim.secretCharacterBytes) :
    Route.TextAlike a b (Route.lined (.commit s)) (Route.lined (.commit t)) ∧
      Shape.delete a.buffer .deleteBackward = Shape.delete b.buffer .deleteBackward ∧
      Shape.delete a.buffer .deleteForward = Shape.delete b.buffer .deleteForward := by
  have caret : a.buffer.caret = b.buffer.caret := congrArg Shape.caret shape
  have anchor : a.buffer.anchor = b.buffer.anchor := congrArg Shape.anchor shape
  have count : a.buffer.length = b.buffer.length := congrArg Shape.count shape
  refine ⟨.commit ?_,?_,?_⟩
  · rw [new.singleLine,new'.singleLine,(Shape.insert_plain left new room char).1,
      (Shape.insert_plain right new' room char).1,shape,caret,anchor,long]
  · rw [(Shape.delete_plain left).1,(Shape.delete_plain right).1,shape,caret,anchor]
  · rw [(Shape.delete_plain left).2.1,(Shape.delete_plain right).2.1,shape,caret,anchor,count]

end Login
end LeanGtk
