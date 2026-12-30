import LeanGtk.Event.EditorInput
import LeanGtk.Event.Scroll
import LeanGtk.Tree.Scroll
import LeanGtk.Tree.ControlState
import LeanGtk.App.Sub
import LeanGtk.Event.Focus
import LeanGtk.Event.Grab
import LeanGtk.Event.Magnify
import LeanGtk.Event.Pointing
import LeanGtk.Event.DragDrop
import LeanGtk.Event.FileDrop
import LeanGtk.Event.Gesture.Arena
import LeanGtk.Event.TextInput
import LeanGtk.Event.Lined
import LeanGtk.Event.SecretInput
import LeanGtk.Event.Compose
import LeanGtk.Event.Shortcut
import LeanGtk.Text.Caret
import LeanGtk.Widgets.TextField

/-! # Routing one window's input (Plan.md §3.3, §4.6, §4.7 V-2, §4.11 C-1)

The last presented tree stays fixed throughout a batch. Its handlers produce
ordered messages. Installation of the next presentation advances lifetimes,
repairs grabs, focus and composition, and resamples the pointer. A caller may
supply an observation state for protected actions without coupling it to the
model. Only the validator's output is routed or recorded as activation.

The router owns the text of the field that has the keyboard, so it answers Control or Command with C, X
and V itself (`answer`, Plan.md §4.11 C-1, X-6). It cannot reach the clipboard. It puts a request in
`Output.clips`. The host gives a write to the gate of `Cmd.clipboardWrite`. The text for a paste comes
back later, with the ticket of its request, through `pasted`.
-/

namespace LeanGtk.Route

open Gesture

variable {μ α : Type} {lim : Limits}

/-- Policies of the current snapshot. Protected targets fail closed unless
the press gate approves their actual position and lifetime. -/
structure Config (μ : Type) (lim : Limits) (α : Type := Unit) where
  subscriptions : List (Sub μ) := []
  shortcuts : Shortcut.Table μ := Shortcut.build []
  handler : EventDispatch.Handler μ lim := EventDispatch.controls
  accept : Retained μ → Bool := HitTarget.defaultAccept
  focusable : Retained μ → Bool := Focus.defaultFocusable
  recognizers : HitTarget μ lim → List Arena.Recognizer := fun _ => []
  onGesture : HitTarget μ lim → Arena.Delivery → Option μ := fun _ _ => none
  secure : NodeId → Bool := NodeId.secureDefault
  observe : α → Grab.Context μ lim → Instant → Option Point → α := fun a _ _ _ => a
  permit : α → Grab.Context μ lim → Instant → HitTarget μ lim → Point → Bool :=
    fun _ _ _ _ _ => false
  /-- Whether nothing lies over this protected view in a tree that is presented while it is held. -/
  clear : LaidOut μ lim → NodeId → Bool := fun _ _ => true
  /-- What `MenuCommands.Command.activated` needs of the commands of `shortcuts`. Whoever replaces
  `shortcuts` replaces it too; `MenuCommands.Table.install` does both. -/
  activated : ChosenCommands μ := {}
  /-- While one event is handled: the token that the ledger issued for it, and `activated` of the commands in force. A press on
  a protected view keeps its command from here. `during` sets both. -/
  token : Option UserActivation := none
  table : CommandRef → Option (UserActivation → μ) := fun _ => none
  /-- The answer of the focused view to a key that neither text input nor a shortcut took. -/
  keyReply : HitTarget μ lim → KeyEvent → Option (EventDispatch.Reply μ) := EventDispatch.widgetReply

/-! ## Commands that take the token of the user's action (Plan.md §4.11 C-1, §4.6 H-7)

`Activation.State.observe` issues at most one token for an event. While the router handles that event,
and no other, `Config.during` puts the message `activated token` in the place of the ordinary message
of a command. An event without a token (a key repeat, a release made up by the validator) changes
nothing, and timers and accessibility actions never come here. -/

/-- The message of a chosen command: with the token if there is one and the command wants it. -/
def chosen (token : Option UserActivation) (activated : Option (UserActivation → μ)) (message : μ) : μ :=
  match token, activated with
  | some t, some f => f t
  | _, _ => message

/-- Only the messages change. Chords, scopes, `enabled` and `allowRepeat` stay. -/
def tellKeys (token : Option UserActivation) :
    List (Shortcut.Binding μ) → List (Option (UserActivation → μ)) → List (Shortcut.Binding μ)
  | b :: bs, f :: fs => {b with message := chosen token f b.message} :: tellKeys token bs fs
  | bs, _ => bs

-- An application can have as many shortcuts as it likes, and `tellKeys` uses stack for each one.
private def tellKeysGo (token : Option UserActivation) :
    List (Shortcut.Binding μ) → List (Option (UserActivation → μ)) → List (Shortcut.Binding μ) →
      List (Shortcut.Binding μ)
  | b :: bs, f :: fs, rev => tellKeysGo token bs fs ({b with message := chosen token f b.message} :: rev)
  | bs, _, rev => rev.reverseAux bs

private def tellKeysLoop (token : Option UserActivation) (bs : List (Shortcut.Binding μ))
    (fs : List (Option (UserActivation → μ))) : List (Shortcut.Binding μ) := tellKeysGo token bs fs []

@[csimp] private theorem tellKeys_eq_loop : @tellKeys = @tellKeysLoop := by
  funext μ token bs fs
  have go : ∀ (bs : List (Shortcut.Binding μ)) fs rev,
      tellKeysGo token bs fs rev = rev.reverseAux (tellKeys token bs fs) := by
    intro bs fs
    induction bs, fs using tellKeys.induct with
    | case1 b bs f fs ih => intro rev; rw [tellKeysGo,ih,tellKeys]; rfl
    | case2 bs fs no =>
      intro rev
      rw [tellKeysGo.eq_2 _ _ _ _ no,tellKeys.eq_2 _ _ _ no]
  exact (go bs fs []).symm

/-- `Command.activated` of the command at this place of the table. -/
def _root_.LeanGtk.ChosenCommands.find (a : ChosenCommands μ) (ref : CommandRef) :
    Option (UserActivation → μ) :=
  match a.rows[ref.index]? with
  | some (own,f) => if own = ref then f else none
  | none => none

/-- The view with the message for this token in its tap handler. A view without a tap handler, such as
the row of a disabled command, stays as it is. -/
def tellRow (token : Option UserActivation) (a : ChosenCommands μ) (n : LaidOut μ lim) : LaidOut μ lim :=
  match n.source.props.command with
  | none => n
  | some ref =>
    {n with source := {n.source with handlers := {n.source.handlers with
      onTap := n.source.handlers.onTap.map (chosen token (a.find ref))}}}

/-- The commands in force: those of the first `Sub.commands`, else those of the configuration. -/
def Config.commands (cfg : Config μ lim α) : CommandSet μ :=
  (cfg.subscriptions.findSome? fun | .commands set => some set | _ => none).getD
    ⟨cfg.shortcuts,cfg.activated⟩

/-- The policies while one event is handled. `token` is what the ledger issued for this event. The
subscriptions are left out, because the router tells the observers separately. -/
def Config.during (cfg : Config μ lim α) (token : Option UserActivation) : Config μ lim α :=
  let set := cfg.commands
  { cfg with
    subscriptions := []
    shortcuts := match token with
      | none => set.shortcuts
      | some _ => {set.shortcuts with bindings := tellKeys token set.shortcuts.bindings set.activated.keys}
    activated := {}
    token := token
    table := fun ref => token.bind fun _ => set.activated.find ref
    handler := match token with
      | none => cfg.handler
      | some _ => fun target signal slot =>
        cfg.handler target signal {slot with node := tellRow token set.activated slot.node}
    keyReply := match token with
      | none => cfg.keyReply
      | some _ => fun t k => cfg.keyReply {t with node := tellRow token set.activated t.node} k }

/-- History and pre-edit belong to one live field. -/
structure Editor (lim : Limits) where
  owner : Lifecycle.Owner
  input : TextInput lim
  compose : Compose.State := .idle
  /-- The view on the screen was out of date when this editor was made (`State.behind`), so it began with the text of that
  view. If it is one for a secret, the next new view makes it again without a comparison, whatever was typed since. A
  comparison would show whether the old text, the typed text and the new one are the same (docs/login-observer.md, L7). An
  ordinary editor is compared as always. -/
  stale : Bool := false

/-- Give up a local Compose sequence, with its unfinished text. Unfinished text of an input method stays. -/
def Editor.endLocal (ed : Editor lim) : Editor lim :=
  if ed.compose == .idle then ed else {ed with compose := .idle,input := ed.input.cancel}

/-- Match the translator's reservation against the current editor lifetime.
A continuation without its own live prefix cannot become either a printable
key or a new prefix. An external IME retains its preedit until it yields. -/
def Editor.composition (ed : Editor lim) (k : KeyEvent) : Compose.Batch :=
  match k.composition with
  | .plain => ⟨ed.compose,[]⟩
  | .start =>
    if ed.compose == .idle && ed.input.composition.isSome then ⟨.idle,[]⟩
    else Compose.State.idle.feed (fun _ => none) (.key k)
  | .continuation =>
    if ed.compose == .idle then ⟨.idle,[]⟩
    else ed.compose.feed (fun _ => none) (.key k)

/-- A reserved completion changes exactly the current editor by exactly
one commit. Its history and limit-error behavior are the ordinary ones. -/
theorem Editor.commit_once (ed : Editor lim) (k : KeyEvent) (text : String)
    (live : ed.compose ≠ .idle) (tag : k.composition = .continuation)
    (done : ed.compose.decideKey k = .commit text) :
    (ed.composition k).apply ed.input = ed.input.step (.commit text) := by
  simp only [composition,tag,beq_iff_eq,live,↓reduceIte]
  exact ed.compose.commit_edit _ k text done _

/-- A declarative drag is the final contender, after any host registrations.
Keep its origin and lifetime stable across changes of layout and callback. -/
structure DragSlot where
  slot : Nat
  owner : Lifecycle.Owner
  origin : Point

/-- A paste that waits for the text of the clipboard. -/
structure Pasting where
  /-- The number of the request. -/
  ticket : Nat
  /-- The field that asked for it. -/
  owner : Lifecycle.Owner
  deriving DecidableEq, Repr

/-- One competing recognizer set for the current target lifetime. -/
structure Contest (μ : Type) (lim : Limits) where
  recipient : Grab.Recipient μ lim
  arena : Arena.State
  drag : Option DragSlot := none

/-- The editors of the multi-line fields of one window (Plan.md §4.5 S-4). -/
structure Editors (lim : Limits) where
  private mk ::
  /-- Each editor with the view that it belongs to, the last one that was mounted or changed first. -/
  entries : List (Lifecycle.Owner × EditorInput.State lim)
  /-- A view has at most one. -/
  distinct : (entries.map Prod.fst).Nodup
  /-- There are at most as many as an accepted view has nodes. -/
  few : entries.length ≤ lim.nodes

namespace Editors

/-- No editor. -/
def empty : Editors lim := ⟨[],List.nodup_nil,Nat.zero_le _⟩

/-- Whether there is no editor. -/
def isEmpty (m : Editors lim) : Bool := m.entries.isEmpty

/-- The editor of this view. -/
def lookup (owner : Lifecycle.Owner) (m : Editors lim) : Option (EditorInput.State lim) :=
  m.entries.lookup owner

/-- Nothing is found in no editors. -/
@[simp] theorem lookup_empty (owner : Lifecycle.Owner) : (empty : Editors lim).lookup owner = none := rfl

/-- Change each editor, or forget it. -/
def filterMap (f : Lifecycle.Owner → EditorInput.State lim → Option (EditorInput.State lim))
    (m : Editors lim) : Editors lim where
  entries := m.entries.filterMap fun (o,ed) => (f o ed).map (o,·)
  distinct := by
    have := m.distinct
    generalize m.entries = xs at this
    induction xs with
    | nil => exact List.nodup_nil
    | cons x xs ih =>
      obtain ⟨o,ed⟩ := x
      simp only [List.map_cons,List.nodup_cons] at this
      simp only [List.filterMap_cons]
      cases f o ed with
      | none => exact ih this.2
      | some _ =>
        simp only [Option.map_some,List.map_cons,List.nodup_cons]
        refine ⟨fun mem => this.1 ?_,ih this.2⟩
        simp only [List.mem_map,List.mem_filterMap,Option.map_eq_some_iff] at mem ⊢
        obtain ⟨_,⟨a,got,_,_,rfl⟩,rfl⟩ := mem
        exact ⟨a,got,rfl⟩
  few := Nat.le_trans (List.length_filterMap_le ..) m.few

private theorem front_distinct (m : Editors lim) (owner : Lifecycle.Owner) (ed : EditorInput.State lim) :
    (((owner,ed) :: m.entries.eraseP (·.1 == owner)).map Prod.fst).Nodup := by
  simp only [List.map_cons,List.nodup_cons]
  refine ⟨?_,List.Sublist.nodup (List.eraseP_sublist.map _) m.distinct⟩
  have := m.distinct
  generalize m.entries = xs at this
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.nodup_cons] at this
    by_cases same : x.1 = owner
    · subst same
      simpa [List.eraseP_cons] using this.1
    · simp only [List.eraseP_cons,beq_eq_false_iff_ne.mpr same,Bool.false_eq_true,↓reduceIte,List.map_cons,List.mem_cons,not_or]
      exact ⟨Ne.symm same,ih this.2⟩

/-- Put this editor first, in the place of the one that the view had. Over the limit the last one goes. No
accepted view has so many, see `set_whole`. -/
def set (owner : Lifecycle.Owner) (ed : EditorInput.State lim) (m : Editors lim) : Editors lim where
  entries := ((owner,ed) :: m.entries.eraseP (·.1 == owner)).take lim.nodes
  distinct := by
    rw [List.map_take]
    exact List.Sublist.nodup (List.take_sublist ..) (m.front_distinct owner ed)
  few := List.length_take_le ..

/-- S-4. As long as all of them belong to the views of an accepted tree, none goes. -/
theorem set_whole (m : Editors lim) (owner : Lifecycle.Owner) (ed : EditorInput.State lim)
    (views : List Lifecycle.Owner) (here : ∀ o ∈ owner :: m.entries.map Prod.fst, o ∈ views)
    (fits : views.length ≤ lim.nodes) :
    (m.set owner ed).entries = (owner,ed) :: m.entries.eraseP (·.1 == owner) := by
  refine List.take_of_length_le (Nat.le_trans ?_ fits)
  rw [← List.length_map (f := Prod.fst)]
  refine List.Nodup.length_le_of_subset (m.front_distinct owner ed) fun o mem => here o ?_
  simp only [List.map_cons,List.mem_cons] at mem ⊢
  exact mem.imp_right fun mem => (List.eraseP_sublist.map _).subset mem

/-- A view that has an editor has the new one afterwards. -/
theorem lookup_set (m : Editors lim) (owner : Lifecycle.Owner) (ed : EditorInput.State lim)
    (has : (m.lookup owner).isSome) : (m.set owner ed).lookup owner = some ed := by
  have some_ : 0 < lim.nodes := by
    refine Nat.lt_of_lt_of_le ?_ m.few
    cases eq : m.entries with
    | nil => simp [lookup,eq] at has
    | cons => simp
  obtain ⟨n,eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt some_)
  simp [set,lookup,eq]

end Editors

/-- Pure routing state. A window starts with no presented nodes or activation. -/
structure State (μ : Type) (lim : Limits) (α : Type := Unit) where
  gate : α
  root : Option (LaidOut μ lim) := none
  session : Lifecycle.Session μ := Lifecycle.empty
  stream : Validator.State := {}
  activation : Activation.State := .initial
  scope : Focus.Scope := .ofEntries []
  focus : Focus.State := none
  /-- The key that actually activated the focused widget, until release or blur. -/
  keyboard : Option (NodeId × UInt32) := none
  /-- Deferred until the current input is consumed by the runtime. -/
  scrollTo : Option (NodeId × Len) := none
  barDrag : Option Lifecycle.Owner := none
  editor : Option (Editor lim) := none
  /-- The program has said something that the view on the screen does not show, because the newer view could not be made. -/
  behind : Bool := false
  grab : Grab.State μ lim := none
  /-- The view that follows the open pinch gesture. Only `began`, an end, a new presentation, a new
  scale and the loss of the input change it. -/
  pinch : Magnify.State μ lim := none
  approved : Option Lifecycle.Owner := none
  /-- When the press began that `approved` is about. It has no meaning without one. -/
  approvedAt : Instant := 0
  /-- `MenuCommands.Command.activated` of the command that this press chooses. The release gets its message from here, with its
  own token. The rest of what the press kept is in `Grab.Recipient.press`, and both go together. -/
  approvedCommand : Option (UserActivation → μ) := none
  pointer : Option Point := none
  hover : Option (Grab.Recipient μ lim) := none
  hoverArena : Option Arena.State := none
  contest : Option (Contest μ lim) := none
  transfer : DragDrop.State lim := none
  /-- Escape and leave discard the payload but still consume this press. -/
  dragClaim : Option Grab.Token := none
  /-- Exactly the visited multiline owners still present in this window.
  Blurring an editor closes its typing group but preserves its history. -/
  multiline : Editors lim := .empty
  /-- The paste that waits for its text. A new one takes its place, so an answer that never comes is in
  nobody's way. -/
  pasting : Option Pasting := none
  /-- The ticket of the next paste. -/
  tickets : Nat := 0
  /-- It is known that no view of the presented tree names a pointer shape. Each presentation finds
  this out once, so that a moving pointer need not look for a shape. `false` is always correct. -/
  shapeless : Bool := false
  shapeless_ok : shapeless = true → ∀ r, root = some r → Pointing.anywhere r = false := by simp

/-- Initial state for a caller-supplied protected-action monitor. -/
def State.initial (gate : α) : State μ lim α := { gate }

/-- Initial state without a protected-action monitor. -/
def State.empty : State μ lim := .initial ()

/-- What a text field with the keyboard asks of the clipboard. -/
inductive Clip where
  /-- Put this text there. The token is the one that was issued for the key press. -/
  | write (token : UserActivation) (text : String)
  /-- Read the text there and give it back to `pasted` with this ticket. -/
  | read (ticket : Nat)
  deriving DecidableEq, Repr

/-- Validation results, messages and recoverable edit errors in delivery order. -/
structure Output (μ : Type) (lim : Limits) (α : Type := Unit) where
  state : State μ lim α
  emissions : List (μ × Option Animation) := []
  errors : List Error := []
  events : List Event := []
  /-- What the field with the keyboard asks of the clipboard, in order. Empty for every event but a
  press of Control or Command with C, X or V. -/
  clips : List Clip := []

/-- Plain application messages, for consumers that do not drive animation. -/
def Output.messages (o : Output μ lim α) : List μ := o.emissions.map Prod.fst

/-- Messages without an animation. -/
def plain (xs : List μ) : List (μ × Option Animation) := xs.map (·,none)

/-- Current target resolution, also suitable for lifetime-sensitive host policies. -/
def context (cfg : Config μ lim α) (s : State μ lim α) : Option (Grab.Context μ lim) :=
  s.root.map fun root => { root, session := s.session, accept := cfg.accept }

/-- The shape that the presented tree gives the pointer now. While a button is held, the view that
holds the grab decides at the last place of the pointer, also outside its frame, and after it the
views around it. Otherwise the front view under the pointer decides, and after it the views around
it. It is the arrow where nobody has an answer, outside the window and before the first view. -/
def shape (input : Retained μ → Bool) (s : State μ lim α) : PointerShape :=
  match s.grab with
  | some h => (Pointing.held h.recipient.target (s.pointer.getD s.stream.last)).getD .arrow
  | none =>
    match s.root, s.pointer with
    | some root, some p =>
      if s.stream.inside then (Pointing.over input root p).getD .arrow else .arrow
    | _, _ => .arrow

/-- `shape` without a hit test in a tree that names no shape. -/
def shapeFast (input : Retained μ → Bool) (s : State μ lim α) : PointerShape :=
  if s.shapeless && s.grab.isNone then .arrow else shape input s

/-- The recorded fact about the tree only saves the hit test. -/
theorem shapeFast_eq (input : Retained μ → Bool) (s : State μ lim α) :
    shapeFast input s = shape input s := by
  unfold shapeFast
  split
  · rename_i h
    simp only [Bool.and_eq_true,Option.isNone_iff_eq_none] at h
    unfold shape
    rw [h.2]
    dsimp only
    split
    · rename_i root p shown _
      rw [Pointing.over_silent input root p (s.shapeless_ok h.1 root shown)]
      split <;> rfl
    · rfl
  · rfl

/-- Compiled code outside this module uses the version that skips the hit test. -/
@[csimp] theorem shape_eq_shapeFast : @shape = @shapeFast := by
  funext μ α lim input s
  exact (shapeFast_eq input s).symm

/-- The view that holds the grab belongs to the presented tree, so nothing asks a view of an older
one. Every operation of this module keeps this. -/
def State.Anchored (s : State μ lim α) : Prop :=
  ∀ h, s.grab = some h → ∃ root, s.root = some root ∧
    HitTarget.Route root h.recipient.target.node h.recipient.target.ancestors

/-- If neither the tree nor, by `State.Anchored`, the owner of the grab names a shape, it is the
arrow. -/
theorem shape_silent (input : Retained μ → Bool) (s : State μ lim α) (anchored : s.Anchored)
    (none : ∀ root, s.root = some root → Pointing.anywhere root = false) : shape input s = .arrow := by
  unfold shape
  split
  · rename_i h held
    obtain ⟨root,shown,route⟩ := anchored h held
    rw [Pointing.held_silent route _ (none root shown)]
    rfl
  · split
    · rename_i root p shown _
      rw [Pointing.over_silent input root p (none root shown)]
      split <;> rfl
    · rfl

/-- Install an admitted drag once. The internal transfer owns this press
instead of the gesture arena, even after it is cancelled. -/
def State.arm (s : State μ lim α) (pending : DragDrop.State lim) : State μ lim α :=
  {s with transfer := pending <|> s.transfer
          dragClaim := pending.map DragDrop.Pending.source <|> s.dragClaim
          contest := if pending.isSome then none else s.contest
          barDrag := if pending.isSome then none else s.barDrag}

/-- Resolve a callback only at the exact current owner. Drop registrations
are independent of ordinary tap eligibility. A protected target or ancestor
cannot be activated by releasing a press that began elsewhere.

The owner's own registration counts first, then that of the nearest view around it. So a drop on a label
goes to the area that the label is in. A view that lies over the area without being inside it still
blocks it. -/
private def dropRegistration {β : Type} (cfg : Config μ lim α) (ctx : Grab.Context μ lim)
    (registered : Handlers μ → Option β) (owner : Lifecycle.Owner) : Option β := do
  guard (Lifecycle.owner? ctx.session owner.id == some owner)
  let t ← (HitTarget.frontToBack ctx.root).find? (·.id == owner.id)
  guard (!cfg.secure t.id && !t.ancestors.any (fun a => cfg.secure a.id))
  registered t.handlers <|> t.ancestors.findSome? (registered ·.source.handlers)

/-- Resolve the latest text callback of an unprotected target. -/
def dropHandler (cfg : Config μ lim α) (ctx : Grab.Context μ lim)
    (owner : Lifecycle.Owner) : Option (TextDrop → μ) :=
  dropRegistration cfg ctx (·.onDrop) owner

/-- Snapshot used for file negotiation. Obtain a fresh one on each transition.
The geometry and handlers come from the same installed presentation. -/
structure FileTargets (μ : Type) (lim : Limits) where
  private mk ::
  tree : Grab.Context μ lim
  handler : Lifecycle.Owner → Option (DroppedFiles → μ)

/-- Use the registered file handler, independent of tap and text handlers. -/
def fileTargets (cfg : Config μ lim α) (s : State μ lim α) : Option (FileTargets μ lim) := do
  let ctx ← context cfg s
  return ⟨ctx,dropRegistration cfg ctx (·.onFileDrop)⟩

/-- Negotiation reveals registration only. The handler never runs on hover. -/
def FileTargets.accepts (f : FileTargets μ lim) : DragDrop.Accept :=
  fun owner format => format == .files && (f.handler owner).isSome

/-- Resolve a completed list against current geometry and generation, even
if the platform already checked both at the time of release. -/
def FileTargets.deliver (f : FileTargets μ lim) (d : FileDrop.Drop lim) : Option μ :=
  if FileDrop.targetAt f.tree f.accepts d.position == some d.target then
    (f.handler d.target).map fun h => h ⟨d.target.id,d.position,d.payload.files⟩
  else none

/-- Each delivered message comes from the current foremost owner accepting
files and uses precisely the validated list. -/
theorem FileTargets.deliver_some (f : FileTargets μ lim) (d : FileDrop.Drop lim) (msg : μ)
    (success : f.deliver d = some msg) :
    DragDrop.front f.tree d.position = some d.target ∧ f.accepts d.target .files = true ∧
      ∃ handler, f.handler d.target = some handler ∧
        msg = handler ⟨d.target.id,d.position,d.payload.files⟩ := by
  unfold deliver at success
  split at success
  · rename_i hit
    obtain ⟨front,accepted⟩ := DragDrop.targetAt_some _ _ _ _ _ (eq_of_beq hit)
    obtain ⟨k,hk,rfl⟩ := Option.map_eq_some_iff.mp success
    exact ⟨front,accepted,k,hk,rfl⟩
  · contradiction

/-- The negotiation phase sees only the format and owner. -/
def acceptsDrop (cfg : Config μ lim α) (ctx : Grab.Context μ lim) : DragDrop.Accept :=
  fun owner format => format == .text && (dropHandler cfg ctx owner).isSome

/-- Read the currently focused route from the actual presentation. -/
def focused (s : State μ lim α) : Option (HitTarget μ lim) := do
  let id ← s.focus
  let root ← s.root
  (HitTarget.frontToBack root).find? (fun t => t.id == id && EventDispatch.soundPath t)

/-- The place in the text of a field under a point of the window. -/
def cursor (t : HitTarget μ lim) (input : TextInput lim) (p : Point) : Option Nat := do
  let para ← t.node.paragraph
  let b := input.buffer
  return Field.hit para t.node.frame t.node.textOrigin (some (b.anchor,b.caret)) p

/-- A drag of the pointer moves the caret of the field of one line that was pressed. -/
def dragSelection (s : State μ lim α) (r : Grab.Recipient μ lim) (p : Point) :
    State μ lim α := Id.run do
  let some ed := s.editor | return s
  if ed.owner != r.owner then return s
  let some i := cursor r.target ed.input p | return s
  let b := ed.input.buffer
  let history := {ed.input.history with current := b.select b.anchor i}
  return {s with editor := some {ed with input := {history, secret := ed.input.secret},compose := .idle}}

/-- The editor for the view with the keyboard: the one that is there, if it belongs to this view and is of the same kind,
or a new one with the text of the view. `checkModel` asks that the text is that of the view, too, and that no editor of a
secret was made from an old view. -/
def syncEditor (s : State μ lim α) (checkModel : Bool)
    (point : Option Point) : Result (Option (Editor lim)) := do
  let some t := focused s | return none
  if t.node.source.kind != .textField then return none
  let some owner := Lifecycle.owner? s.session t.id | return none
  let privateText := t.node.source.handlers.secretInput
  let secret := privateText.isSome || t.node.source.props.accessibilityRole == some .secureField
  let text := Field.singleLine ((privateText.map (· ())).getD t.node.source.props.text)
  let current := s.editor.filter fun ed =>
    ed.owner == owner && ed.input.secret == secret && (!checkModel || !(secret && ed.stale) && ed.input.buffer.text == text)
  let stale := (current.map Editor.stale).getD s.behind
  let input ← match current with
    | some ed => pure ed.input
    | none =>
      match TextBuffer.ofString lim text with
      | .ok b => pure {TextInput.start b with secret}
      | .error e => throw (if secret then .secretRefused else e)
  let some i := point.bind (cursor t input)
    | return some {owner,input,compose := (current.map Editor.compose).getD .idle,stale}
  let history := { input.history with current := input.buffer.select i i }
  return some {owner,input := { history, secret },stale}

/-- The small, callback-free part of the controller needed by the painter. -/
def visual (ed : EditorInput.State lim) : EditorVisual :=
  ⟨ed.buffer.text,ed.buffer.anchor,ed.buffer.caret,ed.edits.position.affinity,
   ed.scroll,ed.preedit.map (fun p => (p.text,p.cursor))⟩

/-- The layout of a field of several lines that takes text. -/
def layoutOf (t : HitTarget μ lim) : Option (EditorLayout lim) := do
  guard t.handlers.onChange.isSome
  let control ← t.node.source.props.editor
  control.layout lim

/-- Obtain selection geometry under the same handler and limits checks used
for mounting an editor. -/
def editorBinding (t : HitTarget μ lim) : Option (EditorBinding lim) := do
  guard t.handlers.onChange.isSome
  let control ← t.node.source.props.editor
  (control.route lim).val

/-- The routed selector and base are exactly those from the original lookup. -/
theorem editorBinding_eq (t : HitTarget μ lim) :
    editorBinding t = (layoutOf t).map EditorBinding.ofLayout := by
  unfold editorBinding layoutOf
  simp only [EditorControl.route_eq]
  cases t.handlers.onChange.isSome <;> cases t.node.source.props.editor <;> rfl

/-- A new editor of several lines. -/
def mount (e : EditorLayout lim) : EditorInput.State lim :=
  let b := e.buffer
  let edits := (EditCommands.State.start b).select ⟨b.anchor,b.caret,e.affinity,none⟩
  {edits,scroll := e.scroll}

/-- Revalidate the exact generation and text on publication. A stale owner
is never reattached by matching only its path or its document contents. `checkModel` asks that the text is that of the
view, too. `placed` fits the scroll position to the view, if its text is that of the editor. -/
def syncMultiline (s : State μ lim α) (checkModel : Bool) (placed : Bool := checkModel) : Editors lim := Id.run do
  let some root := s.root | return .empty
  if s.multiline.isEmpty && s.focus.isNone then return .empty
  let targets := HitTarget.frontToBack root
  let entries := s.multiline.filterMap fun owner ed => do
    guard (Lifecycle.owner? s.session owner.id == some owner)
    let t ← targets.find? (·.id == owner.id)
    let binding ← editorBinding t
    guard (!checkModel || ed.buffer.text == binding.base.buffer.text)
    let ed := if s.focus == some owner.id then ed else ed.reset
    if !placed then return ed
    if !checkModel && ed.buffer.text != binding.base.buffer.text then return ed
    let shown := binding.reflow (some (visual ed)) t.node.box.size
    let scroll := match t.node.source.props.editor.bind (·.bidi) with
      | none => shown.scroll
      | some dir =>
        match BidiLayout.ofEditor {shown with scroll := ed.scroll} dir with
        | .ok b => b.scroll
        | .error _ => ed.scroll
    return {ed with scroll}
  let some id := s.focus | return entries
  let some owner := Lifecycle.owner? s.session id | return entries
  if (entries.lookup owner).isSome then return entries
  let some t := targets.find? (·.id == id) | return entries
  let some e := layoutOf t | return entries
  return entries.set owner (mount e)

/-- Current multiline history for the focused owner alone. -/
def activeEditor (s : State μ lim α) : Option (EditorInput.State lim) := do
  let id ← s.focus
  let owner ← Lifecycle.owner? s.session id
  s.multiline.lookup owner

/-- Give the focus to this view, if it may have it, and make the editor for it. `placed` says that the views have new
places (`syncMultiline`). -/
def focusAt (s : State μ lim α) (choice : Focus.State) (checkModel : Bool)
    (p : Option Point := none) (placed : Bool := checkModel) : Output μ lim α :=
  let owner := s.scope.repair choice
  let held := s.keyboard.filter fun pair => owner == some pair.1
  let next := { s with focus := owner, keyboard := held }
  let next := {next with multiline := syncMultiline next checkModel placed}
  match syncEditor next checkModel p with
  | .ok editor => { state := { next with editor } }
  | .error err => { state := { next with editor := none }, errors := [err] }

/-- Resolve a command focus request. An invalid request leaves the old focus intact. -/
def requestFocus (_cfg : Config μ lim α) (s : State μ lim α) (id : NodeId) :
    Output μ lim α := focusAt s (s.scope.request id <|> s.focus) false

/-- Frame and appearance notifications are supplied by the host, separately
from native input. Periodic entries go to the timer scheduler. -/
def frames (subs : List (Sub μ)) (info : FrameInfo) : List μ :=
  subs.filterMap fun | .frames f => some (f info) | _ => none

/-- Notify appearance observers in declaration order. -/
def appearance (subs : List (Sub μ)) (a : Appearance) : List μ :=
  subs.filterMap fun | .appearance f => some (f a) | _ => none

/-- What the scale observers of a window are told, in declaration order. -/
def scale (subs : List (Sub μ)) (value : Scale) : List μ :=
  subs.filterMap fun | .scale f => some (f value) | _ => none

/-- Whether anybody hears the scale of the window. -/
def hearsScale (subs : List (Sub μ)) : Bool := subs.any fun
  | .scale _ => true
  | _ => false

/-- What the observers of full screen are told, in declaration order. -/
def fullScreen (subs : List (Sub μ)) (on : Bool) : List μ :=
  subs.filterMap fun | .fullScreen f => some (f on) | _ => none

/-- Each periodic subscription carries its declaration index for scheduler replacement. -/
def periodic (subs : List (Sub μ)) : List (Nat × Duration × μ) :=
  subs.zipIdx.filterMap fun
    | (.every interval msg, i) => some (i,interval,msg)
    | _ => none

/-- Passive observations are independent of which widget consumes a key. -/
def subscribed (subs : List (Sub μ)) (e : Event) (token : Option UserActivation) : List μ :=
  if e.synthetic then [] else
  subs.filterMap fun
    | .activated f => token.map (f e)
    | .rawKeys f => match e.raw with | .key k => some (f k) | _ => none
    | .windowEvents f => match e.raw with | .window w => some (f w) | _ => none
    | _ => none

/-- The new text of the editor. For a secret the act decides whether the program hears of it and which
limits hold (`Event/SecretInput.lean`). -/
def changed (cfg : Config μ lim α) (s : State μ lim α) (act : TextInput.Act)
    (result : Result (TextInput lim)) : Output μ lim α :=
  match s.editor.elim result (·.input.guarded act result), s.editor, focused s with
  | .error e, _, _ => { state := s, errors := [e] }
  | .ok input, some ed, some t =>
    let emissions := if ed.input.buffer.text == input.buffer.text && !ed.input.tells act then [] else
      EventDispatch.emissions (EventDispatch.run t (.changed input.buffer.text) cfg.handler)
    { state := { s with editor := some { ed with input } }, emissions }
  | _, _, _ => { state := s }

/-- An event for the field of several lines that has the keyboard. The first result reports consumption to the ordinary
shortcut arbiter. No input to a different target may update a captured document. -/
def multilineInput (cfg : Config μ lim α) (s : State μ lim α)
    (e : Event) (recipient : Option Lifecycle.Owner := none) :
    Bool × Output μ lim α := Id.run do
  let skip : Bool × Output μ lim α := (false,{state := s})
  if s.multiline.isEmpty then return skip
  let some t := focused s | return skip
  let some owner := Lifecycle.owner? s.session t.id | return skip
  if recipient.any (· != owner) then return skip
  let some ed := s.multiline.lookup owner | return skip
  let some binding := editorBinding t | return skip
  let size := t.node.box.size
  let layout := binding.reflow (some (visual ed)) size
  let bidi := t.node.source.props.editor.bind (·.bidi)
  match ed.handle layout s.activation.now t.node.origin size e bidi with
  | .error err => return (true,{state := s,errors := [err]})
  | .ok (next,consumed) =>
    let entries := s.multiline.set owner next
    let emissions := match ed.change? next with
      | none => []
      | some value => EventDispatch.emissions (EventDispatch.run t (.changed value) cfg.handler)
    return (consumed,{state := {s with multiline := entries},emissions})

/-- What a key does to the text of a field of one line, or `none` if it is not for the text. A secret is
one word for the keys that go from word to word, and one line for the up and down arrows. The caret would
otherwise stop at the words of the secret, and everybody sees the caret (docs/login-observer.md). -/
def editKey (input : TextInput lim) (k : KeyEvent) : Option (Result (TextInput lim)) :=
  let m := k.modifiers
  let command := m.control || m.meta
  let b := input.buffer
  if !k.down || m.alt then none
  else if input.composition.isSome then
    if k.logical == .escape then some (.ok input.cancel) else some (.ok input)
  else match k.logical with
    | .character c =>
      if !command then none
      else if c.toLower == 'a' then some (input.edit .selectAll)
      else if c.toLower == 'z' then
        some (.ok { secret := input.secret, history := if m.shift then input.history.redo else input.history.undo })
      else if c.toLower == 'y' then some (.ok { secret := input.secret, history := input.history.redo })
      else none
    | .backspace => some (input.edit .deleteBackward)
    | .delete => some (input.edit .deleteForward)
    | .left => if command && input.secret then some (input.edit (.select (if m.shift then b.anchor else 0) 0))
      else some (input.edit (.move (if command then .word else .cluster) .backward m.shift))
    | .right => if command && input.secret then
        some (input.edit (.select (if m.shift then b.anchor else b.length) b.length))
      else some (input.edit (.move (if command then .word else .cluster) .forward m.shift))
    | .up => if input.secret then some (input.edit (.select (if m.shift then b.anchor else 0) 0))
      else some (input.edit (.move .line .backward m.shift))
    | .down => if input.secret then
        some (input.edit (.select (if m.shift then b.anchor else b.length) b.length))
      else some (input.edit (.move .line .forward m.shift))
    | .home => some (input.edit (.select (if m.shift then b.anchor else 0) 0))
    | .end => some (input.edit (.select (if m.shift then b.anchor else b.length) b.length))
    | _ => none

/-- What the key means for the editor of a secret, if `editKey` takes it. -/
def keyAct (input : TextInput lim) (k : KeyEvent) : TextInput.Act :=
  if input.composition.isSome then .move
  else match k.logical with
    | .character c => if c.toLower == 'a' then .move else .rewrite
    | .backspace | .delete => .rewrite
    | _ => .move

/-- Search active shortcut scopes from the focused control out to its window. -/
def scopes (target : Option (HitTarget μ lim)) : List Shortcut.Scope :=
  match target with
  | none => [.window]
  | some t => ((t.node :: t.ancestors).map fun a => .subtree a.id) ++ [.window]

/-- The key moves the focus. -/
def tab (s : State μ lim α) (k : KeyEvent) : Bool :=
  k.down && k.logical == .tab && (!k.modifiers.control || (activeEditor s).isSome) &&
    !k.modifiers.alt && !k.modifiers.meta

/-- Nearest scrollable ancestor gets the first opportunity. A saturated
viewport can pass the remaining motion to an enclosing viewport. -/
def scroll (s : State μ lim α) (target : HitTarget μ lim)
    (change : Scroll.State → Option Scroll.State) : State μ lim α := Id.run do
  for t in target.node :: target.ancestors do
    if t.source.kind == .scrollView && !t.style.disabled then
      let current := t.box.scrollState
      let old := match s.scrollTo with
        | some (id,pos) => if id == t.id then current.axis.atOffset pos else current
        | none => current
      if let some moved := change old then
        if moved.offset != old.offset then
          return {s with scrollTo := some (t.id,moved.offset)}
  return s

/-- A key that is no part of a dead-key sequence: first the text, then the shortcuts, then the view, then scrolling. -/
def keys (cfg : Config μ lim α) (s : State μ lim α) (k : KeyEvent) : Output μ lim α :=
  let s := if k.down then s else
    {s with keyboard := s.keyboard.filter fun pair => pair.2 != k.physical}
  let t := focused s
  let edit := s.editor.bind fun ed => editKey ed.input k
  let text : Shortcut.Handler μ := fun _ => edit.map (fun _ => none)
  -- Force the widget at most once, only if earlier consumers declined.
  let reply : Thunk (Option (EventDispatch.Reply μ)) := ⟨fun _ => do
    let n ← t
    guard (!cfg.secure n.id)
    cfg.keyReply n k⟩
  let widget : Shortcut.Handler μ := fun key =>
    if tab s key then some none else reply.get.map (·.message)
  match Shortcut.route cfg.shortcuts (scopes t) text widget k with
  | none =>
    match t with
    | some n =>
      -- Space is text in a field, whether secret or not. Its text event comes on its own.
      if k.logical == .space && (s.editor.isSome || (activeEditor s).isSome) then {state := s}
      else {state := scroll s n (Scroll.key · k)}
    | none => {state := s}
  | some d =>
    match d.consumer with
    | .text => match edit with
      | some result => changed cfg s (s.editor.elim .move (keyAct ·.input k)) result
      | none => { state := s }
    | .widget =>
      if tab s k then
        let next := if k.modifiers.shift then s.scope.tabPrev s.focus else s.scope.tabNext s.focus
        focusAt s next false
      else
        let held := if k.down && (k.logical == .enter || k.logical == .space) then
            s.focus.map (·, k.physical)
          else s.keyboard
        { state := {s with keyboard := held}, emissions := (reply.get.bind (·.emission)).toList }
    | .shortcut _ => { state := s, emissions := plain d.message.toList }

/-- One step of the recognizers for hovering, with what they tell the program. -/
def hoverStep (cfg : Config μ lim α) (r : Grab.Recipient μ lim)
    (arena : Arena.State) (time : Instant) (point : Point) (action : PointerAction)
    (synthetic : Bool) : Arena.State × List μ :=
  let event := Event.mk (.pointer { action, position := point }) synthetic
  let (next,out) := Arena.step arena (.event time event)
  (next,(out.bind (cfg.onGesture r.target)).toList)

/-- The pointer is over this view now, or over none. Both the old and the new view hear of it. -/
def hover (cfg : Config μ lim α) (s : State μ lim α)
    (next : Option (Grab.Recipient μ lim)) (move synthetic : Bool := false)
    (sample : Option Point := none) : Output μ lim α :=
  let changes := Grab.hoverChange s.hover next
  let messages := changes.flatMap fun d => EventDispatch.emissions (d.calls cfg.handler)
  let point := (sample <|> s.pointer).getD s.stream.last
  let time := s.activation.now
  if changes.isEmpty then
    match next, s.hoverArena with
    | some r, some a =>
      if move then
        let (arena,ms) := hoverStep cfg r a time point .move synthetic
        { state := { s with hover := next, hoverArena := some arena }, emissions := plain ms }
      else { state := { s with hover := next } }
    | _, _ => { state := { s with hover := next } }
  else
    let leave := match s.hover, s.hoverArena with
      | some r, some a => (hoverStep cfg r a time point .leave synthetic).2
      | _, _ => []
    let (arena,enter) := match next with
      | none => (none,[])
      | some r =>
        let specs := cfg.recognizers r.target
        if specs.contains .hover then
          let (a,ms) := hoverStep cfg r (Arena.start specs) time point .enter false
          (some a,ms)
        else (none,[])
    { state := { s with hover := next, hoverArena := arena }
      emissions := messages ++ plain (leave ++ enter) }

/-- The parts of the router that are joined here have no `clips`. Only `answer` makes them. -/
def merge (a b : Output μ lim α) : Output μ lim α :=
  { state := b.state, emissions := a.emissions ++ b.emissions, errors := a.errors ++ b.errors
    events := a.events ++ b.events }

/-- The pointer is at this place now, or gone. `move` says that it moved, `synthetic` that the host made the event. -/
def track (cfg : Config μ lim α) (s : State μ lim α)
    (point : Option Point) (move synthetic : Bool := false)
    (sample : Option Point := none) : Output μ lim α :=
  match context cfg s with
  | none => hover cfg { s with pointer := point } none
  | some ctx =>
    let gate := cfg.observe s.gate ctx s.activation.now point
    let next := point.bind (Grab.hoverAt ctx s.grab)
    hover cfg { s with pointer := point, gate } next move synthetic sample

/-- This view may get a gesture: it needs no protection, or its press was approved. -/
def authorized (cfg : Config μ lim α) (s : State μ lim α)
    (r : Grab.Recipient μ lim) : Bool :=
  !r.target.ancestors.any (fun a => cfg.secure a.id) &&
    (!cfg.secure r.target.id || s.approved == some r.owner)

/-- Whether the holder keeps the pointer when this tree is presented. -/
def stays (cfg : Config μ lim α) (s : State μ lim α) (root : LaidOut μ lim)
    (r : Grab.Recipient μ lim) : Bool :=
  authorized cfg s r && (!cfg.secure r.target.id ||
    cfg.clear root r.target.id && r.press.all (·.words == r.target.node.words))

/-- The deepest accepted declaration wins. Never switch to a different
ancestor or a new birth during repair, even at an identical address. -/
def declared (cfg : Config μ lim α) (s : State μ lim α) (t : HitTarget μ lim) :
    Option (Lifecycle.Owner × DragGesture μ) := do
  let n ← (t.node :: t.ancestors).find? fun n =>
    n.source.handlers.drag.isSome && cfg.accept n.source
  return (← Lifecycle.owner? s.session n.id, ← n.source.handlers.drag)

/-- What a recognized gesture tells the program. A drag that a view declares goes to that view, everything else to the host's
setting. -/
def dragMessage (cfg : Config μ lim α) (s : State μ lim α)
    (c : Contest μ lim) (i : Arena.Input) (d : Arena.Delivery) : Option μ := do
  let some drag := c.drag | cfg.onGesture c.recipient.target d
  if d.slot != drag.slot then return ← cfg.onGesture c.recipient.target d
  guard (authorized cfg s c.recipient)
  let (owner,g) ← declared cfg s c.recipient.target
  guard (owner == drag.owner)
  let .event _ ⟨.pointer p,false⟩ := i | none
  let offset := p.position - drag.origin
  match d.signal with
  | .drag _ (.changed _) => some (g.changed offset)
  | .drag _ (.ended _) => g.ended.map (· offset)
  | _ => none

/-- One input for the running recognizers. -/
def advance (cfg : Config μ lim α) (s : State μ lim α) (input : Arena.Input) :
    Output μ lim α :=
  match s.contest with
  | none => { state := s }
  | some c =>
    let (arena,out) := Arena.step c.arena input
    let messages := (out.bind (dragMessage cfg s c input)).toList
    { state := { s with contest := some { c with arena } }, emissions := plain messages }

/-- End the running recognizers. -/
def cancelContest (cfg : Config μ lim α) (s : State μ lim α) : Output μ lim α :=
  let out := advance cfg s .cancel
  { out with state := { out.state with contest := none } }

/-- The recognizers wait for the second press of a double tap. -/
def awaitingSecond : Arena.State → Bool
  | .racing ms => ms.any fun
    | .press _ (.between _) => true
    | _ => false
  | _ => false

/-- On the second press of a possible double tap, keep the host's running
machines and replace only the previous press's finished drag contender. -/
def attachDrag (cfg : Config μ lim α) (s : State μ lim α)
    (origin : Option Point) (c : Contest μ lim) : Contest μ lim := Id.run do
  let .racing ms := c.arena | return c
  let custom := match c.drag with
    | none => ms
    | some drag => ms.take drag.slot
  let base := {c with arena := .racing custom, drag := none}
  let some point := origin | return base
  let some (owner,g) := declared cfg s c.recipient.target | return base
  let contender := Arena.Machine.drag g.minimumDistance.units.toNat {}
  return {c with arena := .racing (custom ++ [contender]),drag := some ⟨custom.length,owner,point⟩}

/-- Start the recognizers of a view that was pressed, or go on with those of its first press. -/
def beginContest (cfg : Config μ lim α) (s : State μ lim α)
    (r : Grab.Recipient μ lim) (origin : Option Point) : Output μ lim α :=
  match s.contest with
  | some c =>
    if r.owner == c.recipient.owner && awaitingSecond c.arena then
      let next := attachDrag cfg s origin { c with recipient := r }
      { state := { s with contest := some next } }
    else start (cancelContest cfg s)
  | none => start { state := s }
where
  start (o : Output μ lim α) :=
    let custom := cfg.recognizers r.target
    let next := attachDrag cfg s origin ⟨r,Arena.start custom,none⟩
    if custom.isEmpty && next.drag.isNone then o else
      { o with state := { o.state with contest := some next } }

/-- Removing the modifier withdraws a pending bid. A recognized drag stays
claimed so releasing after cancellation cannot accidentally click. -/
def repairDrag (cfg : Config μ lim α) (s : State μ lim α)
    (c : Contest μ lim) : Contest μ lim := Id.run do
  let some drag := c.drag | return c
  if (declared cfg s c.recipient.target).map Prod.fst == some drag.owner then return c
  let arena := match c.arena with
    | .racing ms => Arena.State.racing (ms.take drag.slot)
    | .owned slot m =>
      if slot == drag.slot then .done (some slot) .cancelled else .owned slot m
    | a => a
  return {c with arena,drag := none}

/-- The recognizers go on with the view of the new tree. They end if it is gone, and also if it is protected and shows other
texts now. So a gesture that is still open after the release tells the program nothing about a button that has changed. -/
def refreshContest (cfg : Config μ lim α) (ctx : Grab.Context μ lim)
    (s : State μ lim α) : Output μ lim α :=
  match s.contest with
  | none => { state := s }
  | some c =>
    match Grab.refresh ctx c.recipient with
    | none => cancelContest cfg s
    | some r =>
      if cfg.secure r.target.id && r.target.node.words != c.recipient.target.node.words then cancelContest cfg s
      else { state := { s with contest := some (repairDrag cfg s { c with recipient := r }) } }

/-- The place of a press. -/
def buttonPoint (d : Grab.Delivery μ lim) : Option Point :=
  match d.signal with
  | .down _ p => some p.position
  | _ => none

/-- Do not let a child activate a protected ancestor by bubbling. The gate
must approve the actual target at the time of the physical press. -/
def allowed (cfg : Config μ lim α) (ctx : Grab.Context μ lim) (s : State μ lim α)
    (t : HitTarget μ lim) (p : Point) : Bool :=
  !t.ancestors.any (fun a => cfg.secure a.id) &&
    (!cfg.secure t.id || cfg.permit s.gate ctx s.activation.now t p)

/-- What a release on a view with this press sends: the message of the press. If the press chose a command that wants the
token of the user's action, this is its message for the token of the release. -/
def _root_.LeanGtk.Grab.Press.said (p : Grab.Press μ) (command : Option (UserActivation → μ)) (token : Option UserActivation) :
    List μ := (p.tap.map fun x => chosen token command x.1).toList

/-- The view with the message of the press in its tap handler, and none in the views around it. -/
def pinned (p : Grab.Press μ) (command : Option (UserActivation → μ)) (token : Option UserActivation) (t : HitTarget μ lim) :
    HitTarget μ lim where
  node := {t.node with source := {t.node.source with
    handlers := {t.node.source.handlers with onTap := p.tap.map fun x => chosen token command x.1}
    props := {t.node.source.props with command := none,tapAnimation := p.tap.bind (·.2)}}}
  ancestors := t.ancestors.map fun n => {n with source := {n.source with handlers := {n.source.handlers with onTap := none}}}

/-- A cover of the private texts of a view changes none of this. -/
theorem pinned_cover (g : String → String) (p : Grab.Press μ) (command : Option (UserActivation → μ))
    (token : Option UserActivation) (t : HitTarget μ lim) :
    pinned p command token (t.cover g) = (pinned p command token t).cover g := by
  simp only [pinned,HitTarget.cover,LaidOut.cover_eq,Retained.cover_eq,Handlers.cover,List.map_map]
  congr 1
  exact List.map_congr_left fun n _ => by simp only [Function.comp,LaidOut.cover_eq,Retained.cover_eq,Handlers.cover]

/-- The grab after an approved press on this view: a protected holder keeps what the view shows and says now. -/
def takes (cfg : Config μ lim α) (r : Grab.Recipient μ lim) (stamp : Option UInt32) (g : Grab.State μ lim) : Grab.State μ lim :=
  if cfg.secure r.target.id then Grab.keep g (.of r.target stamp) else g

/-- That does not change who holds the pointer. -/
theorem token_takes (cfg : Config μ lim α) (r : Grab.Recipient μ lim) (stamp : Option UInt32) (g : Grab.State μ lim) :
    Grab.token (takes cfg r stamp g) = Grab.token g := by
  unfold takes; split <;> first | exact Grab.token_keep .. | rfl

/-- What an approved press keeps of the command that it chose, if the view is protected. -/
def Config.vow (cfg : Config μ lim α) (r : Grab.Recipient μ lim) : Option (UserActivation → μ) :=
  if cfg.secure r.target.id then (Grab.commandOf r.target).bind cfg.table else none

/-- The handlers that one delivery runs. A release of a protected view finds the message that the view had at the press.
Everything else is told to the view of now. `command` is `State.approvedCommand` before the release. -/
def calls (cfg : Config μ lim α) (command : Option (UserActivation → μ)) (d : Grab.Delivery μ lim) : List (EventDispatch.Call μ lim) :=
  match d.signal,d.recipient.press with
  | .up _ _ _,some p => EventDispatch.run (pinned p command cfg.token d.recipient.target) d.signal cfg.handler
  | _,_ => d.calls cfg.handler

/-- Tell a view of what happened to it. A field of several lines also moves its caret. -/
def notify (cfg : Config μ lim α) (s : State μ lim α)
    (d : Grab.Delivery μ lim) (command : Option (UserActivation → μ) := none) :
    Output μ lim α :=
  let out : Output μ lim α :=
    { state := s, emissions := EventDispatch.emissions (calls cfg command d) }
  if d.recipient.target.node.source.props.editor.isNone then out else
    let owner := d.recipient.owner
    match d.signal with
    | .cancel 1 =>
      let entries := s.multiline.filterMap fun o ed => some (if o == owner then ed.reset else ed)
      {out with state.multiline := entries}
    | .down 1 p | .up 1 p _ => merge out (multilineInput cfg s ⟨.pointer p,false⟩ (some owner)).2
    | .input (⟨.pointer p,false⟩) =>
      if p.action == .move && s.dragClaim.isNone && s.grab.any (·.button == 1) then
        merge out (multilineInput cfg s ⟨.pointer p,false⟩ (some owner)).2
      else out
    | _ => out

/-- What the router does with one delivery of the grab: the recognizers, the focus, the scroll bar, the messages. `command` is
`State.approvedCommand` before the event. -/
def delivery (cfg : Config μ lim α) (ctx : Grab.Context μ lim) (s : State μ lim α) (d : Grab.Delivery μ lim)
    (command : Option (UserActivation → μ) := none) : Output μ lim α :=
  let r := d.recipient
  let now := s.activation.now
  match d.signal with
  | .cancel _ =>
    let a := cancelContest cfg { s with approved := none, approvedCommand := none, barDrag := none, transfer := none, dragClaim := none }
    merge a (notify cfg a.state d)
  | .down b sample =>
    if !allowed cfg ctx s r.target sample.position then
      cancelContest cfg { s with approved := none, approvedCommand := none, grab := none }
    else
      let approved := if cfg.secure r.target.id then some r.owner else none
      let approvedCommand := cfg.vow r
      let next := { s with approved, approvedAt := now, approvedCommand
                           grab := takes cfg r sample.gestureTimeMs s.grab }
      let next := Id.run do
        if b == ctx.primary && r.target.node.source.kind == .scrollView then
          let t := r.target.node
          let rtl := (t.env.read .layoutDirection).toOption == some .rtl
          if let some pos := Scroll.barHit t.box t.origin sample.position rtl then
            return {next with scrollTo := some (t.id,pos), barDrag := some r.owner}
        return next
      let f := if b == ctx.primary then focusAt next (some r.target.id) false (buttonPoint d)
        else { state := next }
      let a := beginContest cfg f.state r (if b == ctx.primary then some sample.position else none)
      let g := advance cfg a.state (.event now ⟨.pointer sample,false⟩)
      merge f (merge a (merge g (notify cfg g.state d)))
  | .up b sample tap =>
    let a := advance cfg s (.event now ⟨.pointer sample,false⟩)
    let claimed := s.dragClaim.isSome || a.state.contest.any fun c =>
      c.arena.winner.isSome || awaitingSecond c.arena
    let keep := a.state.contest.filter fun c => awaitingSecond c.arena
    let next := { a.state with contest := keep, approved := none, approvedCommand := none, barDrag := none,
                               transfer := none, dragClaim := none }
    merge a (notify cfg next ⟨r,.up b sample (tap && !claimed)⟩ command)
  | .input e =>
    let a := advance cfg s (.event now e)
    let out := merge a (notify cfg a.state d)
    if let ⟨.scroll sample, false⟩ := e then
      if out.emissions.isEmpty then
        {out with state := scroll out.state r.target (fun old => some (Scroll.wheel old sample))}
      else out
    else if let ⟨.pointer p, false⟩ := e then
      if p.action == .move && s.dragClaim.isNone && s.grab.any (fun h => h.button == ctx.primary) &&
          !cfg.secure r.target.id then
        let out := if out.state.barDrag == some r.owner then
            let t := r.target.node
            {out with state.scrollTo := some (t.id, Scroll.barDrag t.box t.origin p.position)}
          else out
        let m := EventDispatch.adjustPoint r.target.node p.position
        {out with state := dragSelection out.state r p.position, emissions := out.emissions ++ m.emission.toList}
      else out
    else out
  | _ => notify cfg s d

/-- All deliveries of one step of the grab, in order. -/
def dispatch (cfg : Config μ lim α) (ctx : Grab.Context μ lim)
    (s : State μ lim α) {start : Option Grab.Token} (batch : Grab.Batch μ lim start) :
    Output μ lim α :=
  batch.deliveries.foldl (fun out d => merge out (delivery cfg ctx out.state d s.approvedCommand))
    { state := { s with grab := batch.state } }

/-- A pointer or scroll event. -/
def pointer (cfg : Config μ lim α) (s : State μ lim α) (e : Event) :
    Output μ lim α :=
  let point := match e.raw with
    | .pointer p => if p.action == .leave then none else some p.position
    | .scroll p => some p.position
    | _ => none
  let move := match e.raw with | .pointer p => p.action == .move | _ => false
  let sample := match e.raw with | .pointer p => some p.position | _ => none
  let a := track cfg s point move e.synthetic sample
  match context cfg a.state with
  | none => a
  | some ctx =>
    let routed := Grab.step ctx a.state.grab s.activation.now e
    let clear := match e.raw with
      | .pointer { action := .down b, .. } =>
        b == ctx.primary && s.grab.isNone && routed.deliveries.isEmpty
      | _ => false
    let out := if clear then focusAt a.state none false else dispatch cfg ctx a.state routed
    let final := hover cfg out.state (point.bind (Grab.hoverAt ctx out.state.grab))
    merge a (merge out final)

/-- The view that a pinch beginning at `p` would go to. While a mouse button is held the press owns
the pointer, also for a drag of text, and nobody gets a gesture that begins then. -/
def magnifyTarget (cfg : Config μ lim α) (s : State μ lim α) (p : Point) :
    Option (Grab.Recipient μ lim) :=
  if s.grab.isSome then none else (context cfg s).bind (Magnify.pick · p)

/-- A pinch changes nothing but its own field: no focus, no hover, no scroll position. -/
def magnify (cfg : Config μ lim α) (s : State μ lim α) (e : MagnifyEvent) :
    Output μ lim α :=
  let (pinch,told) := Magnify.step (magnifyTarget cfg s) s.pinch e
  { state := {s with pinch}, emissions := plain (Magnify.messages told) }

/-- Tell the view that follows a pinch that no more events come. -/
def endPinch (s : State μ lim α) : Output μ lim α :=
  { state := {s with pinch := none}, emissions := plain (Magnify.messages (Magnify.finish s.pinch)) }

/-- The window lost the input: every grab, gesture and focus ends. -/
def lose (cfg : Config μ lim α) (s : State μ lim α) : Output μ lim α :=
  let cancelled := match context cfg s with
    | none => { state := s }
    | some ctx => dispatch cfg ctx s (Grab.finish s.grab)
  let a := cancelContest cfg cancelled.state
  let b := track cfg { a.state with
    grab := none, barDrag := none, approved := none, approvedCommand := none, focus := none,
    keyboard := none, editor := none, multiline := a.state.multiline.filterMap fun _ ed => some ed.reset } none false true
  merge cancelled (merge a b)

/-- The same, and the view that follows a pinch is told first. -/
def reset (cfg : Config μ lim α) (s : State μ lim α) : Output μ lim α :=
  let told := endPinch s
  merge told (lose cfg told.state)

/-- Keep the final physical event and its commit in one dispatch. Raw-key
observers still participate in the same message queue and retry policy. -/
def physical (cfg : Config μ lim α) (s : State μ lim α) (k : KeyEvent) :
    Output μ lim α :=
  if !k.down then keys cfg s k
  else if k.composition == .plain then
    keys cfg {s with editor := s.editor.map Editor.endLocal} k
  else match s.editor with
  | none => {state := s}
  | some ed =>
    let batch := ed.composition k
    let current := if batch.state == .idle then ed.endLocal else ed
    let next := {s with editor := some {current with compose := batch.state}}
    changed cfg next (TextInput.batchAct batch.events) (batch.apply ed.input)

/-- One event, after drops and the clipboard keys of a field. -/
def routeEvent (cfg : Config μ lim α) (s : State μ lim α) (e : Event) :
    Output μ lim α :=
  if e.raw.resets then reset cfg s
  else match e.raw with
    | .pointer _ | .scroll _ => pointer cfg s e
    | .magnify m => magnify cfg s m
    | .key k =>
      if e.synthetic then {state := s} else
        let (consumed,out) := multilineInput cfg s e
        if consumed then out else physical cfg out.state k
    | .text text =>
      if e.synthetic then {state := s}
      else if (activeEditor s).isSome then (multilineInput cfg s e).2
      else match s.editor with
      | none => { state := s }
      | some ed =>
        let event := match text with
          | .commit value => TextEvent.commit (Field.singleLine value)
          | .replace old new => .replace old (Field.singleLine new)
          | other => other
        -- A replacement that comes during local Compose changes nothing, so Compose goes on.
        if text.replaces && ed.compose != .idle then {state := s}
        else changed cfg {s with editor := some ed.endLocal} event.act (ed.input.step event)
    | .window _ => { state := s }

/-- Resolve a completed internal drop against the same presentation used
for negotiation. The payload enters a callback only after a physical release. -/
def transferEvent (cfg : Config μ lim α) (ctx : Grab.Context μ lim) (s : State μ lim α)
    (e : Event) : DragDrop.State lim × Option μ :=
  let (transfer,completed) := DragDrop.step ctx (acceptsDrop cfg ctx) s.grab s.transfer e
  (transfer, completed.bind fun d =>
    (dropHandler cfg ctx d.target).map fun handler =>
      handler ⟨d.source.id,d.target.id,d.position,d.payload.text⟩)

/-- Every message from this adapter consumes one C-4 completion. Its exact
current handler receives the checked text, position and both identities. -/
theorem transferEvent_delivered (cfg : Config μ lim α) (ctx : Grab.Context μ lim)
    (s : State μ lim α) (e : Event) (msg : μ) (h : (transferEvent cfg ctx s e).2 = some msg) :
    (transferEvent cfg ctx s e).1 = none ∧
      ∃ (d : DragDrop.Drop lim) (handler : TextDrop → μ),
        (DragDrop.step ctx (acceptsDrop cfg ctx) s.grab s.transfer e).2 = some d ∧
        dropHandler cfg ctx d.target = some handler ∧
        handler ⟨d.source.id,d.target.id,d.position,d.payload.text⟩ = msg := by
  unfold transferEvent at h ⊢
  dsimp only at h ⊢
  obtain ⟨d,hd,hm⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨handler,hh,eq⟩ := Option.map_eq_some_iff.mp hm
  exact ⟨(DragDrop.completed _ _ _ _ _ _ hd).1,d,handler,hd,hh,eq⟩

/-- One event with the drop that is under way. The grab before the event is checked before dispatch consumes a
terminal release. The destination needs no tap handler and need not be an ordinary control. -/
def receive (cfg : Config μ lim α) (s : State μ lim α) (e : Event) :
    Output μ lim α := Id.run do
  if s.transfer.isNone then return routeEvent cfg s e
  let some ctx := context cfg s | return routeEvent cfg {s with transfer := none} e
  let (transfer,message) := transferEvent cfg ctx s e
  let out := routeEvent cfg {s with transfer} e
  return {out with emissions := plain message.toList ++ out.emissions}

/-! ## Copy, cut and paste in the field that has the keyboard (Plan.md §4.11 C-1, X-6, §4.6 H-10)

`State.editor` and `State.multiline` hold the text of the live fields, so a program cannot see their
selection. These keys therefore belong to the field, before any shortcut of the program. -/

/-- The text of a live field: of one line, or of several. -/
inductive FieldText (lim : Limits) where
  /-- `TextField` and `SecureField`. -/
  | line (editor : Editor lim)
  /-- `TextEditor.editable`. -/
  | area (editor : EditorInput.State lim)

namespace FieldText

/-- Committed text and selection. -/
def buffer : FieldText lim → TextBuffer lim
  | .line ed => ed.input.buffer
  | .area ed => ed.buffer

/-- The selected text. -/
def selected : FieldText lim → String
  | .line ed => ed.input.buffer.selected
  | .area ed => ed.selected

/-- Nothing is selected. -/
def collapsed (f : FieldText lim) : Bool := f.buffer.anchor == f.buffer.caret

/-- A Compose sequence of this field is unfinished. -/
def dead : FieldText lim → Bool
  | .line ed => ed.compose != .idle
  | .area ed => ed.compose != .idle

/-- There is unfinished text, of an input method or of a Compose sequence. -/
def composing : FieldText lim → Bool
  | .line ed => ed.input.composition.isSome || ed.compose != .idle
  | .area ed => ed.preedit.isSome || ed.compose != .idle

/-- Give up a Compose sequence, as every other plain key does. The translator of the backend has
already done so. Text of an input method stays. -/
def endLocal : FieldText lim → FieldText lim
  | .line ed => .line ed.endLocal
  | .area ed => if ed.compose == .idle then .area ed else .area ed.reset

/-- Delete the selection by one edit, which is one undo step. -/
def cut : FieldText lim → Result (FieldText lim)
  | .line ed => (ed.input.edit (.insert "")).map fun input => .line {ed with input}
  | .area ed => (ed.command (.edit (.insert ""))).map .area

/-- What a paste inserts: everything, or one line for a field of one line. -/
def fit (f : FieldText lim) (text : String) : String :=
  match f with
  | .line _ => Field.singleLine text
  | .area _ => text

/-- Put a text in the place of the selection by one edit, which is one undo step. A text that does not
fit changes nothing. -/
def paste (f : FieldText lim) (text : String) : Result (FieldText lim) :=
  match f with
  | .line ed => (TextField.insert ed.input text).map fun input => .line {ed with input}
  | .area ed => (ed.command (.edit (.insert text))).map .area

/-- The field edits a secret. An editor of several lines never does. -/
def secret : FieldText lim → Bool
  | .line ed => ed.input.secret
  | .area _ => false

/-- What a field for a secret makes of the result of a paste: its two public limits hold, and it has one
error (`TextInput.guarded`). -/
def guarded (f : FieldText lim) (result : Result (FieldText lim)) : Result (FieldText lim) :=
  if f.secret then
    match result with
    | .error _ => .error .secretRefused
    | .ok next => if TextInput.short lim next.buffer.clusters then .ok next else .error .secretRefused
  else result

/-- The new text is within the limits that this field has beside those of every text. Only a field for a
secret has such limits. -/
def accepts (f : FieldText lim) (next : TextBuffer lim) : Bool :=
  !f.secret || TextInput.short lim next.clusters

/-- The text and the selection after one undo. -/
def undone : FieldText lim → TextBuffer lim
  | .line ed => ed.input.history.undo.current
  | .area ed => ed.edits.history.undo.current.buffer

end FieldText

/-- A live field with the view that shows it. -/
structure LiveField (μ : Type) (lim : Limits) where
  /-- The view in the presented tree. -/
  target : HitTarget μ lim
  /-- Its lifetime. -/
  owner : Lifecycle.Owner
  /-- Its text. -/
  text : FieldText lim

/-- The view shows a secret: it is a `SecureField`, or it has that role. -/
def concealed (t : HitTarget μ lim) : Bool :=
  t.handlers.secretInput.isSome || t.node.source.props.accessibilityRole == some .secureField

/-- The text of the field never leaves it. -/
def LiveField.secret (f : LiveField μ lim) : Bool :=
  concealed f.target || match f.text with
    | .line ed => ed.input.secret
    | .area _ => false

/-- The field that has the keyboard. A view without editable text gives `none`. -/
def State.liveField (s : State μ lim α) : Option (LiveField μ lim) := do
  let target ← focused s
  let owner ← Lifecycle.owner? s.session target.id
  match s.multiline.lookup owner with
  | some ed => return ⟨target,owner,.area ed⟩
  | none => return ⟨target,owner,.line (← s.editor)⟩

/-- The state with another text in this field. -/
def State.setField (s : State μ lim α) (owner : Lifecycle.Owner) : FieldText lim → State μ lim α
  | .line ed => {s with editor := some ed}
  | .area ed => {s with multiline := s.multiline.set owner ed}

/-- The state after this field has asked for a paste. The request before it is forgotten. -/
def State.ask (s : State μ lim α) (owner : Lifecycle.Owner) : State μ lim α :=
  {s with pasting := some ⟨s.tickets,owner⟩, tickets := s.tickets+1}

/-- The clipboard keys of a field. A key of a Compose sequence is none: it belongs to the sequence. -/
def fieldChord (k : KeyEvent) : Option TextField.Action :=
  if k.composition == .plain then TextField.shortcut k else none

/-- What the field does with one of its keys, `held` if the key repeats. Every case consumes the key. -/
def fieldAnswer (cfg : Config μ lim α) (token : Option UserActivation) (held : Bool) (s : State μ lim α)
    (f : LiveField μ lim) (action : TextField.Action) : Output μ lim α :=
  if f.text.composing then
    {state := if f.text.dead then s.setField f.owner f.text.endLocal else s}
  -- A secret field may take text from the clipboard, and a paste needs no selection.
  -- A held key waits for the open paste. Else it would replace each request before the answer comes.
  else if action = .paste then
    if held && s.pasting.isSome then {state := s} else
    {state := s.ask f.owner, clips := [.read s.tickets]}
  else if f.secret || f.text.collapsed then {state := s}
  else match action,token with
    | .copy,some token => {state := s, clips := [.write token f.text.selected]}
    | .cut,some token =>
      match f.text.cut with
      | .error err => {state := s, errors := [err]}
      | .ok next =>
        let emissions := if f.text.buffer.text == next.buffer.text then [] else
          EventDispatch.emissions (EventDispatch.run f.target (.changed next.buffer.text) cfg.handler)
        {state := s.setField f.owner next, emissions, clips := [.write token f.text.selected]}
    | _,_ => {state := s}

/-- The text of the clipboard comes for a paste. It is inserted only if its request is the open one, the
field that asked still has the keyboard and no composition is open. In every other case nothing but
`State.pasting` changes. The text is from outside: more than `Limits.clipboard` is refused, and so is a
text that does not fit into the field. A field for a secret has limits of its own, one error for all reasons, and
its program hears of the paste also if the text is the same (`Event/SecretInput.lean`). -/
def pasted (cfg : Config μ lim α) (s : State μ lim α) (ticket : Nat) (text : String) : Output μ lim α :=
  match s.pasting with
  | none => {state := s}
  | some p =>
    if p.ticket != ticket then {state := s} else
    let s := {s with pasting := none}
    match s.liveField with
    | none => {state := s}
    | some f =>
      if f.owner != p.owner || f.text.composing then {state := s} else
      match f.text.guarded (do lim.check .clipboard text.utf8ByteSize; f.text.paste text) with
      | .error err => {state := s, errors := [err]}
      | .ok next =>
        let emissions := if f.text.buffer.text == next.buffer.text && !f.text.secret then [] else
          EventDispatch.emissions (EventDispatch.run f.target (.changed next.buffer.text) cfg.handler)
        {state := s.setField f.owner next, emissions}

/-- The answer of the field with the keyboard, or `none` if this event is not for it. -/
def fieldKey (cfg : Config μ lim α) (token : Option UserActivation) (s : State μ lim α)
    (e : Event) : Option (Output μ lim α) :=
  match e.raw with
  | .key k =>
    if e.synthetic then none else
    match fieldChord k with
    | none => none
    | some action => s.liveField.map fun f => fieldAnswer cfg token k.repeat s f action
  | _ => none

/-- One event with its token. The field with the keyboard comes before everything else. -/
def answer (cfg : Config μ lim α) (token : Option UserActivation) (s : State μ lim α)
    (e : Event) : Output μ lim α :=
  match fieldKey cfg token s e with
  | some out => out
  | none => receive cfg s e

/-- Either the event is a clipboard key of a live field, or it goes the ordinary way. -/
theorem answer_cases (cfg : Config μ lim α) (token : Option UserActivation) (s : State μ lim α)
    (e : Event) : answer cfg token s e = receive cfg s e ∨
      ∃ k action f, e = ⟨.key k,false⟩ ∧ fieldChord k = some action ∧ s.liveField = some f ∧
        answer cfg token s e = fieldAnswer cfg token k.repeat s f action := by
  obtain ⟨raw,y⟩ := e
  cases raw with
  | key k =>
    cases y with
    | true => exact .inl rfl
    | false =>
      cases chord : fieldChord k with
      | none => exact .inl (by simp [answer,fieldKey,chord])
      | some action =>
        cases live : s.liveField with
        | none => exact .inl (by simp [answer,fieldKey,chord,live])
        | some f => exact .inr ⟨k,action,f,rfl,chord,rfl,by simp [answer,fieldKey,chord,live]⟩
  | _ => exact .inl rfl

private theorem answer_other (cfg : Config μ lim α) (token : Option UserActivation) (s : State μ lim α)
    (e : Event) (h : ∀ k, e = ⟨.key k,false⟩ → fieldChord k = none ∨ s.liveField = none) :
    answer cfg token s e = receive cfg s e := by
  rcases answer_cases cfg token s e with eq | ⟨k,action,f,rfl,chord,live,_⟩
  · exact eq
  · rcases h k rfl with no | no
    · rw [no] at chord; cases chord
    · rw [no] at live; cases live

/-- One event, added to the output so far. Lists are in reverse. Widget and gesture messages precede passive observers
of the same event. Observer order is the subscription declaration order. -/
def deliver (cfg : Config μ lim α) (acc : Output μ lim α) (e : Event) :
    Output μ lim α :=
  let (activation,token) := acc.state.activation.observe e
  let out := answer (cfg.during token) token acc.state e
  let observed := plain (subscribed cfg.subscriptions e token)
  { state := { out.state with activation, session := acc.state.session }
    emissions := observed.reverseAux (out.emissions.reverseAux acc.emissions)
    errors := out.errors.reverseAux acc.errors
    clips := out.clips.reverseAux acc.clips }

/-- Validate the whole stream before routing in order against one presentation.
Issue activation only for accepted gestures and retain edits between samples. -/
def batch (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) (raw : List RawEvent) :
    Output μ lim α :=
  let b := Validator.run lim s.stream raw
  let start := { s with activation := s.activation.tick lim now }
  let out := b.events.foldl (deliver cfg) { state := start }
  { state := { out.state with stream := b.state }
    events := b.events
    emissions := out.emissions.reverse
    errors := out.errors.reverse
    clips := out.clips.reverse }

/-- A pointing device disappeared independently of keyboard focus. Only
regenerate the validator's cancellation releases and leave from this
stream. The caller cannot supply a transition or a new activation. -/
def cancelPointer (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) :
    Output μ lim α :=
  let repairs := Validator.repairs lim s.stream
  let start := {s with activation := s.activation.tick lim now}
  let out := repairs.foldl (deliver cfg) {state := start}
  { state := {out.state with stream := {s.stream with held := [],inside := false,pinch := none}}
    events := repairs
    emissions := out.emissions.reverse
    errors := out.errors.reverse }

/-- Single native input, including any repairs emitted before a reset. -/
def native (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) (raw : RawEvent) :
    Output μ lim α := batch cfg s now [raw]

private def wake : Arena.Machine → Option Instant
  | .press c (.held stroke _) =>
    if c.kind == .longPress then some (stroke.start.time + c.threshold) else none
  | .press c (.between first) => some (first.last.time + c.doubleInterval + 1)
  | _ => none

/-- When a gesture of the contest needs a sample of the clock. -/
private def gestureDeadline (s : State μ lim α) : Option Instant := do
  let c ← s.contest
  match c.arena with
  | .done .. => none
  | .owned _ m => wake m
  | .racing ms => (ms.filterMap wake).min?

/-- When the press on a protected view that is held now becomes too long. -/
def holdDeadline (s : State μ lim α) : Option Instant :=
  if s.approved.isSome && s.grab.isSome then some (s.approvedAt + lim.secureHold) else none

/-- A sleeping window needs a wake-up for a pending long press or double-tap gap, and for the end of a
press on a protected view. -/
def deadline (s : State μ lim α) : Option Instant :=
  ((gestureDeadline s).toList ++ (holdDeadline s).toList).min?

/-- The press on a protected view that is held now has lasted `Limits.secureHold` or longer. -/
def State.overdue (s : State μ lim α) : Bool := (holdDeadline s).any (· ≤ s.activation.now)

/-- What the holder is told if its press on a protected view has lasted too long: one cancellation. -/
def expired (cfg : Config μ lim α) (s : State μ lim α) : Output μ lim α :=
  if s.overdue then
    let out : Output μ lim α := match context cfg s with
      | none => {state := s}
      | some ctx => dispatch cfg ctx s (Grab.finish s.grab)
    {out with state := {out.state with grab := none, approved := none, approvedCommand := none}}
  else {state := s}

/-- A monotone host clock sample can recognize a held press without pointer motion. It also ends a press on
a protected view that is too long. A host reads its clock before it hands over an event, so such a press is
over before its release is routed. -/
def clock (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) : Output μ lim α :=
  let activation := s.activation.tick lim now
  let late := expired cfg { s with activation }
  let out := merge late (advance cfg late.state (.tick activation.now))
  if out.state.grab.isNone && !out.state.contest.any (awaitingSecond ·.arena) then
    { out with state := { out.state with contest := none } }
  else out

/-- Cancel interactions whose origins were sampled in the old coordinate
system. Keep focus, editing and the validator's button ledger. A later
physical release closes that ledger without completing a pre-change tap. The
view that follows a pinch is told `cancelled`, and nobody gets the rest.
Reproject the stationary pointer for the immediately following presentation. -/
def rescale (cfg : Config μ lim α) (s : State μ lim α) (ratio : Rat) : Output μ lim α :=
  let told := endPinch s
  let s := told.state
  let cancelled := match context cfg s with
    | none => {state := s}
    | some ctx => dispatch cfg ctx s (Grab.finish s.grab)
  let result := merge told (merge cancelled (cancelContest cfg cancelled.state))
  let edge := fun x : Len =>
    let n := Len.ofRat (x.toRat * ratio)
    let side := (lim.side : Int)*64
    Len.mk (max (-side) (min side n.units))
  let point := fun p : Point => (⟨edge p.x,edge p.y⟩ : Point)
  {result with state := {result.state with
    grab := none, barDrag := none, approved := none, approvedCommand := none, transfer := none, dragClaim := none,
    contest := none, pointer := s.pointer.map point
    stream := {s.stream with last := point s.stream.last,pinch := s.stream.pinch.map point},
    session := s.session, activation := s.activation}}

/-- Install a snapshot. The lifetime session advances exactly once. Lost grabs and pinches
are cancelled against their old routes before lifecycle messages are enqueued.

`fresh` says that the program has made this view after the last message. Then an editor whose text is not that of its
view is made anew. Otherwise the program has said nothing new about the text, and each editor keeps its text, its caret
and its history. The view may then hold a text that is long out of date. A comparison with it would show what was typed
(docs/login-observer.md, L6). A new view also makes each editor of a secret again that was made from an old one
(`Editor.stale`). -/
def present (cfg : Config μ lim α) (s : State μ lim α) (now : Instant)
    (root : LaidOut μ lim) (fresh : Bool := true) : Output μ lim α :=
  let (session,events) := Lifecycle.step s.session (some root.source)
  let scope := Focus.Scope.ofTree root cfg.focusable
  let activation := s.activation.tick lim now
  let ctx : Grab.Context μ lim := { root, session, accept := cfg.accept }
  let shapeless := !Pointing.anywhere root
  have shapeless_ok : shapeless = true → ∀ r, some root = some r → Pointing.anywhere r = false := by
    intro h r eq
    cases eq
    simpa [shapeless] using h
  let next := { s with
    root := some root, shapeless, shapeless_ok, session, scope, activation, scrollTo := none }
  let (pinch,told) := Magnify.repair ctx s.pinch
  let repaired := Grab.repair ctx s.grab
  let lost := repaired.state.any fun h => !stays cfg s root h.recipient
  let result := if lost then Grab.finish s.grab else repaired
  let a := dispatch cfg ctx next result
  let b := refreshContest cfg ctx a.state
  let c := track cfg b.state s.pointer
  let f := focusAt { c.state with scope,behind := c.state.behind && !fresh } s.focus fresh none true
  let out := merge a (merge b (merge c f))
  { out with
    state := { out.state with session, activation, scope, root := some root, shapeless, shapeless_ok, grab := result.state, pinch
                              transfer := DragDrop.repair ctx result.state out.state.transfer
                              dragClaim := out.state.dragClaim.filter (fun token => Grab.token result.state == some token) }
    emissions := plain (Magnify.messages told) ++ out.emissions ++ plain (events.filterMap (·.message)) }

variable {fresh : Bool}

/-- Cancel transient state, close every lifetime and emit departure handlers. -/
def close (cfg : Config μ lim α) (s : State μ lim α) : Output μ lim α :=
  let out := reset cfg s
  let (session,events) := Lifecycle.step s.session none
  { out with state := { State.initial out.state.gate with session, activation := s.activation, behind := s.behind }
             emissions := out.emissions ++ plain (events.filterMap (·.message)) }


/-- Take the view away and leave the window open. As at the end of a window, everything that is held is cancelled, every
lifetime ends and the departing views send their messages. What the input side knows about the keys and buttons that are down
stays, so a release that comes later is no error, and it acts on nothing. The number of the next paste stays too, so a late text
finds no field. The next view starts like the first one of a window. -/
def withdraw (cfg : Config μ lim α) (s : State μ lim α) : Output μ lim α :=
  let out := close cfg s
  {out with state := {out.state with stream := s.stream,tickets := s.tickets,behind := true}}

-- A direct, ordered specification for a single already validated event.
private def appendEvent (cfg : Config μ lim α) (acc : Output μ lim α) (e : Event) :
    Output μ lim α :=
  let (activation,token) := acc.state.activation.observe e
  let out := answer (cfg.during token) token acc.state e
  { state := { out.state with activation, session := acc.state.session }
    emissions := acc.emissions ++ out.emissions ++ plain (subscribed cfg.subscriptions e token)
    errors := acc.errors ++ out.errors
    clips := acc.clips ++ out.clips }

private def ordered (o : Output μ lim α) : Output μ lim α :=
  { state := o.state, emissions := o.emissions.reverse, errors := o.errors.reverse, clips := o.clips.reverse }

/-- Reference trace. Append each event's handler messages and then its passive
observations before proceeding to the next validated event. -/
def reference (cfg : Config μ lim α) (s : State μ lim α) (now : Instant)
    (raw : List RawEvent) : Output μ lim α :=
  let b := Validator.run lim s.stream raw
  let start := { s with activation := s.activation.tick lim now }
  let out := b.events.foldl (appendEvent cfg) { state := start }
  { out with state := { out.state with stream := b.state }, events := b.events }

/-- Reverse accumulation preserves all output channels and message order. -/
theorem batch_eq (cfg : Config μ lim α) (s : State μ lim α) (now : Instant)
    (raw : List RawEvent) : batch cfg s now raw = reference cfg s now raw := by
  have aux (es : List Event) (acc : Output μ lim α) :
      ordered (es.foldl (deliver cfg) acc) = es.foldl (appendEvent cfg) (ordered acc) := by
    induction es generalizing acc with
    | nil => rfl
    | cons e es ih =>
      rw [List.foldl_cons,List.foldl_cons,ih]
      have one : ordered (deliver cfg acc e) = appendEvent cfg (ordered acc) e := by
        have rev {β : Type} (xs ys : List β) :
            (xs.reverseAux ys).reverse = ys.reverse ++ xs := by
          rw [List.reverseAux_eq_append,List.reverse_append]
          exact congrArg (ys.reverse ++ ·) (List.reverse_reverse xs)
        simp only [ordered,deliver,appendEvent,rev]
      rw [one]
  let b := Validator.run lim s.stream raw
  let start : Output μ lim α := { state := { s with activation := s.activation.tick lim now } }
  exact congrArg (fun o : Output μ lim α =>
    { o with state := { o.state with stream := b.state }, events := b.events }) (aux b.events start)

/-- Only validated events are observed. No input mutates the presentation's task lifetimes. -/
theorem batch_state (cfg : Config μ lim α) (s : State μ lim α) (now : Instant)
    (raw : List RawEvent) :
    let out := batch cfg s now raw
    Validator.Valid lim s.stream out.events out.state.stream ∧
    out.state.session = s.session ∧
    out.state.activation = out.events.foldl (fun a e => (a.observe e).1)
      (s.activation.tick lim now) := by
  have aux (es : List Event) (acc : Output μ lim α) :
      let out := es.foldl (deliver cfg) acc
      out.state.session = acc.state.session ∧ out.state.activation =
        es.foldl (fun a e => (a.observe e).1) acc.state.activation := by
    induction es generalizing acc with
    | nil => exact ⟨rfl,rfl⟩
    | cons e es ih => exact ih (deliver cfg acc e)
  exact ⟨Validator.run_valid lim s.stream raw,
    aux (Validator.run lim s.stream raw).events
      { state := { s with activation := s.activation.tick lim now } }⟩

/-- Cancellation observes the validator's repairs in order and resets its
stream, with the same initial tick as an ordinary pointer batch. -/
theorem cancelPointer_state (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) :
    let out := cancelPointer cfg s now
    Validator.Valid lim s.stream out.events out.state.stream ∧
    out.state.session = s.session ∧
    out.state.activation = out.events.foldl (fun a e => (a.observe e).1)
      (s.activation.tick lim now) := by
  have aux (es : List Event) (acc : Output μ lim α) :
      let out := es.foldl (deliver cfg) acc
      out.state.session = acc.state.session ∧ out.state.activation =
        es.foldl (fun a e => (a.observe e).1) acc.state.activation := by
    induction es generalizing acc with
    | nil => exact ⟨rfl,rfl⟩
    | cons e es ih => exact ih (deliver cfg acc e)
  exact ⟨Validator.repairs_valid lim s.stream,
    aux (Validator.repairs lim s.stream)
      { state := { s with activation := s.activation.tick lim now } }⟩

/-- A focus request cannot replace the installed presentation. -/
theorem requestFocus_root (cfg : Config μ lim α) (s : State μ lim α) (id : NodeId) :
    (requestFocus cfg s id).state.root = s.root := by
  simp only [requestFocus,focusAt]
  split <;> rfl

/-- A requested focus change only uses the installed scope and session. -/
theorem requestFocus_registration (cfg : Config μ lim α) (s : State μ lim α) (id : NodeId) :
    (requestFocus cfg s id).state.scope = s.scope ∧
    (requestFocus cfg s id).state.session = s.session := by
  simp only [requestFocus,focusAt]
  split <;> exact ⟨rfl,rfl⟩

/-- Command focus and editor synchronization do not supply any gesture. -/
theorem requestFocus_activation (cfg : Config μ lim α) (s : State μ lim α) (id : NodeId) :
    (requestFocus cfg s id).state.activation = s.activation := by
  simp only [requestFocus,focusAt]
  split <;> rfl

/-- Installation revalidates the owner of keyboard input in the new focus scope. -/
theorem present_focus (cfg : Config μ lim α) (s : State μ lim α) (now : Instant)
    (root : LaidOut μ lim) :
    (present cfg s now root fresh).state.focus = (Focus.Scope.ofTree root cfg.focusable).repair s.focus := by
  have aux (st : State μ lim α) : (focusAt st s.focus fresh none true).state.focus = st.scope.repair s.focus := by
    dsimp only [focusAt]
    split <;> rfl
  unfold present
  dsimp only [merge]
  rw [aux]

/-- What a new view sends does not depend on whether the program has made it after the last message. -/
theorem present_emissions (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) (root : LaidOut μ lim) :
    (present cfg s now root fresh).emissions = (present cfg s now root).emissions := by
  have none (st : State μ lim α) (m : Bool) : (focusAt st s.focus m none true).emissions = [] := by
    dsimp only [focusAt]
    split <;> rfl
  simp only [present,merge,none]

/-- Installation cannot keep an expired, hidden or disabled pointer owner. -/
theorem present_lost (cfg : Config μ lim α) (s : State μ lim α) (now : Instant)
    (root : LaidOut μ lim)
    (h : (Grab.repair
      { root, session := (Lifecycle.step s.session (some root.source)).1, accept := cfg.accept }
      s.grab).state = none) :
    (present cfg s now root fresh).state.grab = none := by
  simp only [present,h,Option.any_none,Bool.false_eq_true,↓reduceIte]

/-- If a protected press survives routing then its gate accepted the actual
point and no ancestor can receive a protected action via bubbling. -/
theorem allowed_press (cfg : Config μ lim α) (ctx : Grab.Context μ lim) (s : State μ lim α)
    (t : HitTarget μ lim) (p : Point) (h : allowed cfg ctx s t p) :
    (∀ a ∈ t.ancestors, cfg.secure a.id = false) ∧
    (cfg.secure t.id → cfg.permit s.gate ctx s.activation.now t p = true) := by
  simp [allowed] at h
  exact ⟨h.1, by grind⟩

/-- The post-commit grab retains the refreshed route unless the current
protected-action policy revoked permission. -/
theorem present_keeps (cfg : Config μ lim α) (s : State μ lim α) (now : Instant)
    (root : LaidOut μ lim) (held : Grab.Held μ lim)
    (h : (Grab.repair
      { root, session := (Lifecycle.step s.session (some root.source)).1, accept := cfg.accept }
      s.grab).state = some held)
    (ha : ∀ a ∈ held.recipient.target.ancestors, cfg.secure a.id = false)
    (hp : cfg.secure held.recipient.target.id → s.approved = some held.recipient.owner ∧
      cfg.clear root held.recipient.target.id = true ∧
        ∀ p, held.recipient.press = some p → held.recipient.target.node.words = p.words) :
    (present cfg s now root fresh).state.grab = some held := by
  have ok : stays cfg s root held.recipient = true := by
    simp only [stays,authorized,Bool.and_eq_true,Bool.not_eq_true',List.any_eq_false,Bool.not_eq_true,
      Bool.or_eq_true,beq_iff_eq]
    by_cases own : cfg.secure held.recipient.target.id = true
    · obtain ⟨mine,over,words⟩ := hp own
      refine ⟨⟨ha,.inr mine⟩,.inr ⟨over,?_⟩⟩
      cases kept : held.recipient.press with
      | none => rfl
      | some p => simpa using (words p kept).symm
    · exact ⟨⟨ha,.inl (by simpa using own)⟩,.inl (by simpa using own)⟩
  simp only [present,h,Option.any_some,ok,Bool.not_true,Bool.false_eq_true,↓reduceIte]

/-- What the router remembers of the press on a protected view: whose it is, when it began, and its command. -/
def State.oath (s : State μ lim α) : Option Lifecycle.Owner × Instant × Option (UserActivation → μ) :=
  (s.approved,s.approvedAt,s.approvedCommand)

-- What the stages after the hit test leave alone: the grab, the pointer position and the approved press.
private def Same (a b : State μ lim α) : Prop :=
  a.grab = b.grab ∧ a.pointer = b.pointer ∧ a.oath = b.oath

-- What a protected press kept of its command. Only the text of a release depends on it.
variable {cmd : Option (UserActivation → μ)}

private theorem focusAt_same (s : State μ lim α) (f : Focus.State) (m : Bool) (p : Option Point) (k : Bool) :
    Same (focusAt s f m p k).state s := by
  dsimp only [focusAt]
  split <;> exact ⟨rfl,rfl,rfl⟩

private theorem advance_same (cfg : Config μ lim α) (s : State μ lim α) (i : Arena.Input) :
    Same (advance cfg s i).state s := by
  unfold advance
  split <;> exact ⟨rfl,rfl,rfl⟩

private theorem cancel_same (cfg : Config μ lim α) (s : State μ lim α) :
    Same (cancelContest cfg s).state s := advance_same cfg s .cancel

private theorem begin_same (cfg : Config μ lim α) (s : State μ lim α)
    (r : Grab.Recipient μ lim) (p : Option Point) :
    Same (beginContest cfg s r p).state s := by
  have start (o : Output μ lim α) : Same (beginContest.start cfg s r p o).state o.state := by
    unfold beginContest.start
    dsimp only
    split <;> exact ⟨rfl,rfl,rfl⟩
  unfold beginContest
  split
  · split
    · exact ⟨rfl,rfl,rfl⟩
    · have a := start (cancelContest cfg s)
      have b := cancel_same cfg s
      exact ⟨a.1.trans b.1,a.2.1.trans b.2.1,a.2.2.trans b.2.2⟩
  · exact start _

private theorem multiline_same (cfg : Config μ lim α) (s : State μ lim α) (e : Event)
    (o : Option Lifecycle.Owner) : Same (multilineInput cfg s e o).2.state s := by
  simp only [multilineInput,Id.run,pure]
  repeat' split
  all_goals exact ⟨rfl,rfl,rfl⟩

private theorem notify_same (cfg : Config μ lim α) (s : State μ lim α)
    (d : Grab.Delivery μ lim) :
    Same (notify cfg s d cmd).state s := by
  unfold notify
  dsimp only
  repeat' split
  all_goals first
    | exact ⟨rfl,rfl,rfl⟩
    | exact multiline_same ..

private theorem hover_state (cfg : Config μ lim α) (s : State μ lim α)
    (n : Option (Grab.Recipient μ lim)) (m y : Bool) (p : Option Point) :
    ∃ h a, (hover cfg s n m y p).state = {s with hover := h,hoverArena := a} := by
  unfold hover
  dsimp only
  repeat' split
  all_goals exact ⟨_,_,rfl⟩

private theorem hover_grab (cfg : Config μ lim α) (s : State μ lim α)
    (n : Option (Grab.Recipient μ lim)) (m y : Bool) (p : Option Point) :
    (hover cfg s n m y p).state.grab = s.grab := by
  obtain ⟨_,_,h⟩ := hover_state cfg s n m y p
  rw [h]

private theorem delivery_down (cfg : Config μ lim α) (ctx : Grab.Context μ lim)
    (s : State μ lim α) (r : Grab.Recipient μ lim) (b : UInt8) (p : PointerEvent) :
    (delivery cfg ctx s ⟨r,.down b p⟩ cmd).state.grab =
      if allowed cfg ctx s r.target p.position then takes cfg r p.gestureTimeMs s.grab else none := by
  unfold delivery
  dsimp only
  cases allowed cfg ctx s r.target p.position
  · exact (cancel_same cfg _).1
  · simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte,merge]
    rw [(notify_same ..).1,(advance_same ..).1,(begin_same ..).1]
    split
    · rw [(focusAt_same ..).1]
      simp only [Id.run,pure]
      repeat' split
      all_goals rfl
    · simp only [Id.run,pure]
      repeat' split
      all_goals rfl

private theorem dispatch_down (cfg : Config μ lim α) (ctx : Grab.Context μ lim)
    (s : State μ lim α) (r : Grab.Recipient μ lim) (b : UInt8) (p : PointerEvent)
    {start : Option Grab.Token} (batch : Grab.Batch μ lim start)
    (one : batch.deliveries = [⟨r,.down b p⟩]) :
    (dispatch cfg ctx s batch).state.grab =
      if allowed cfg ctx s r.target p.position then takes cfg r p.gestureTimeMs batch.state else none := by
  simp only [dispatch,one,List.foldl_cons,List.foldl_nil,merge]
  exact delivery_down ..

private theorem press_routed (cfg : Config μ lim α) (s : State μ lim α) (root : LaidOut μ lim)
    (q : PointerEvent) (b : UInt8) (r : Grab.Recipient μ lim)
    (shown : s.root = some root) (free : s.grab = none) (down : q.action = .down b) :
    let ctx : Grab.Context μ lim := {root,session := s.session,accept := cfg.accept}
    let seen := {s with gate := cfg.observe s.gate ctx s.activation.now (some q.position)}
    Grab.pick ctx q.position = some r →
    Grab.token (pointer cfg s ⟨.pointer q,false⟩).state.grab =
      if allowed cfg ctx seen r.target q.position then some ⟨r.owner,b⟩ else none := by
  rcases q with ⟨_,at',mods,stamp⟩
  cases down
  intro ctx seen hit
  have start : ∀ g : Grab.State μ lim, g = none →
      let out := Grab.step ctx g s.activation.now ⟨.pointer ⟨.down b,at',mods,stamp⟩,false⟩
      Grab.token out.state = some ⟨r.owner,b⟩ ∧
        out.deliveries = [⟨r,.down b ⟨.down b,at',mods,stamp⟩⟩] := by
    rintro _ rfl
    exact Grab.starts ctx s.activation.now b at' mods stamp r hit
  obtain ⟨held,sent⟩ := start s.grab free
  have here : context cfg s = some ctx := by simp [context,shown,ctx]
  obtain ⟨h,a,tracked⟩ : ∃ h a, (track cfg s (some at') false false (some at')).state =
      {seen with pointer := some at',hover := h,hoverArena := a} := by
    simp only [track,here]
    exact hover_state ..
  unfold pointer
  dsimp only
  generalize same : track cfg s _ _ _ _ = o
  replace tracked : o.state = _ := (congrArg Output.state same.symm).trans tracked
  obtain ⟨_,_,_,_⟩ := o
  cases tracked
  have there : context cfg
      {seen with pointer := some at',hover := h,hoverArena := a} = some ctx := here
  simp only [there,merge]
  rw [hover_grab,ite_eq_right (by
    change ¬((_ && _ && (Grab.step ctx s.grab s.activation.now _).deliveries.isEmpty) = true)
    rw [sent]
    simp)]
  refine (congrArg Grab.token (dispatch_down cfg ctx _ r b _ _ sent)).trans ?_
  change Grab.token (if allowed cfg ctx seen r.target at' then _ else _) = _
  split
  · exact (token_takes ..).trans held
  · rfl

/-- A press needs no earlier enter or move. Nothing is assumed about the crossing state or
the last known pointer position. The foremost target under the press gets it, unless the
protected-action policy refuses exactly this target at exactly this position. -/
theorem native_press (cfg : Config μ lim α) (s : State μ lim α) (now : Instant)
    (root : LaidOut μ lim) (p q : PointerEvent) (b : UInt8) (r : Grab.Recipient μ lim)
    (shown : s.root = some root) (free : s.grab = none) (still : s.transfer = none)
    (down : p.action = .down b) (up : b ∉ s.stream.held)
    (clamped : RawEvent.clamp lim (.pointer p) = .pointer q) :
    let ctx : Grab.Context μ lim := {root,session := s.session,accept := cfg.accept}
    let activation := s.activation.tick lim now
    let seen := {s with activation, gate := cfg.observe s.gate ctx activation.now (some q.position)}
    Grab.pick ctx q.position = some r →
    Grab.token (native cfg s now (.pointer p)).state.grab =
      if allowed cfg ctx seen r.target q.position then some ⟨r.owner,b⟩ else none := by
  intro ctx activation seen hit
  have action : q.action = .down b := by
    simp only [RawEvent.clamp,RawEvent.pointer.injEq] at clamped
    rw [← clamped]
    exact down
  have ok : s.stream.Allows (.pointer q) := by
    simp only [Validator.State.Allows,action]
    exact up
  have events : (Validator.run lim s.stream [.pointer p]).events = [⟨.pointer q,false⟩] := by
    change ((Validator.step lim s.stream (.pointer p)).events.reverseAux []).reverse = _
    simp [Validator.step,clamped,RawEvent.resets,ok]
  have reach : (native cfg s now (.pointer p)).state.grab =
      (pointer (cfg.during (activation.observe ⟨.pointer q,false⟩).2) {s with activation}
        ⟨.pointer q,false⟩).state.grab := by
    simp [native,batch,events,deliver,answer,fieldKey,receive,still,routeEvent,RawEvent.resets,activation]
  rw [reach]
  exact press_routed (cfg.during _) {s with activation} root q b r shown free action hit

private theorem forIn_keeps {β γ : Type} (P : γ → Prop) (f : β → γ → Id (ForInStep γ))
    (keep : ∀ a b, P b → P (f a b).value) (xs : List β) (b : γ) (h : P b) :
    P (forIn xs b f : Id γ) := by
  induction xs generalizing b with
  | nil => exact h
  | cons x xs ih =>
    have k := keep x b h
    simp only [List.forIn_cons,bind]
    cases e : f x b with
    | done c => rw [e] at k; exact k
    | yield c => rw [e] at k; exact ih c k

private theorem scroll_same (s : State μ lim α) (t : HitTarget μ lim)
    (f : Scroll.State → Option Scroll.State) : (scroll s t f).pointer = s.pointer := by
  simp only [scroll,Id.run,bind,pure]
  generalize t.node :: t.ancestors = xs
  split
  · rename_i r e
    refine forIn_keeps (fun r : Option (State μ lim α) × Unit =>
      ∀ x ∈ r.1, x.pointer = s.pointer) _ ?_ xs (none,()) (by simp) r e
    intro t b h
    repeat' split
    all_goals first
      | exact h
      | (intro x hx; cases hx; rfl)
      | (intro x hx; cases hx)
  · rfl

private theorem dragSelection_same (s : State μ lim α) (r : Grab.Recipient μ lim) (p : Point) :
    (dragSelection s r p).pointer = s.pointer := by
  simp only [dragSelection,Id.run,pure]
  repeat' split
  all_goals rfl

-- No reaction to a routed event moves the recorded pointer.
private theorem delivery_pointer (cfg : Config μ lim α) (ctx : Grab.Context μ lim)
    (s : State μ lim α) (d : Grab.Delivery μ lim) :
    (delivery cfg ctx s d cmd).state.pointer = s.pointer := by
  unfold delivery
  dsimp only
  split
  · simp only [merge]
    rw [(notify_same ..).2.1,(cancel_same ..).2.1]
  · split
    · exact (cancel_same ..).2.1
    · simp only [merge]
      rw [(notify_same ..).2.1,(advance_same ..).2.1,(begin_same ..).2.1]
      split
      · rw [(focusAt_same ..).2.1]
        simp only [Id.run,pure]
        repeat' split
        all_goals rfl
      · simp only [Id.run,pure]
        repeat' split
        all_goals rfl
  · simp only [merge]
    rw [(notify_same ..).2.1]
    exact (advance_same ..).2.1
  · have same : ∀ e, (merge (advance cfg s (.event s.activation.now e))
        (notify cfg (advance cfg s (.event s.activation.now e)).state d)).state.pointer = s.pointer := by
      intro e
      simp only [merge]
      rw [(notify_same ..).2.1,(advance_same ..).2.1]
    repeat' split
    all_goals first
      | exact same _
      | exact (scroll_same ..).trans (same _)
      | exact (dragSelection_same ..).trans (same _)
  · exact (notify_same ..).2.1

private theorem dispatch_pointer (cfg : Config μ lim α) (ctx : Grab.Context μ lim)
    (s : State μ lim α) {start : Option Grab.Token} (batch : Grab.Batch μ lim start) :
    (dispatch cfg ctx s batch).state.pointer = s.pointer := by
  unfold dispatch
  suffices ∀ (ds : List (Grab.Delivery μ lim)) (o : Output μ lim α),
      (ds.foldl (fun out d => merge out (delivery cfg ctx out.state d s.approvedCommand)) o).state.pointer =
        o.state.pointer from this _ _
  intro ds
  induction ds with
  | nil => exact fun _ => rfl
  | cons d ds ih => exact fun o => (ih _).trans (delivery_pointer ..)

private theorem hover_pointer (cfg : Config μ lim α) (s : State μ lim α)
    (n : Option (Grab.Recipient μ lim)) (m y : Bool) (p : Option Point) :
    (hover cfg s n m y p).state.pointer = s.pointer := by
  obtain ⟨_,_,h⟩ := hover_state cfg s n m y p
  rw [h]

private theorem track_pointer (cfg : Config μ lim α) (s : State μ lim α) (at' : Option Point)
    (m y : Bool) (p : Option Point) : (track cfg s at' m y p).state.pointer = at' := by
  unfold track
  split <;> exact hover_pointer ..

private theorem pointer_at (cfg : Config μ lim α) (s : State μ lim α) (q : PointerEvent)
    (here : q.action ≠ .leave) :
    (pointer cfg s ⟨.pointer q,false⟩).state.pointer = some q.position := by
  unfold pointer
  dsimp only
  have stay : (q.action == .leave) = false := by simpa using here
  simp only [stay,Bool.false_eq_true,↓reduceIte]
  split
  · exact track_pointer ..
  · simp only [merge]
    rw [hover_pointer]
    have either (c : Prop) [Decidable c] (a b : Output μ lim α) (v : Option Point)
        (l : a.state.pointer = v) (r : b.state.pointer = v) :
        (if c then a else b).state.pointer = v := by split <;> assumption
    exact either _ _ _ _ ((focusAt_same ..).2.1.trans (track_pointer ..))
      ((dispatch_pointer ..).trans (track_pointer ..))

/-- A genuine move sets the pointer. Whenever the validator accepts it, with the pointer inside
or a button held, the recorded position is that of the sample, whatever the handlers, a grab, a
drag or the protected-action policy do with it. -/
theorem native_move (cfg : Config μ lim α) (s : State μ lim α) (now : Instant)
    (p q : PointerEvent) (move : p.action = .move) (moving : s.stream.moving)
    (clamped : RawEvent.clamp lim (.pointer p) = .pointer q) :
    (native cfg s now (.pointer p)).state.pointer = some q.position := by
  have action : q.action = .move := by
    simp only [RawEvent.clamp,RawEvent.pointer.injEq] at clamped
    rw [← clamped]
    exact move
  have ok : s.stream.Allows (.pointer q) := by
    simp only [Validator.State.Allows,action]
    exact moving
  have events : (Validator.run lim s.stream [.pointer p]).events = [⟨.pointer q,false⟩] := by
    change ((Validator.step lim s.stream (.pointer p)).events.reverseAux []).reverse = _
    simp [Validator.step,clamped,RawEvent.resets,ok]
  have routed (cfg : Config μ lim α) (t : State μ lim α) :
      (receive cfg t ⟨.pointer q,false⟩).state.pointer = some q.position := by
    have at' (t : State μ lim α) :
        (routeEvent cfg t ⟨.pointer q,false⟩).state.pointer = some q.position := by
      simp only [routeEvent,RawEvent.resets,Bool.false_eq_true,↓reduceIte]
      exact pointer_at cfg t q (by simp [action])
    simp only [receive,Id.run,pure]
    repeat' split
    all_goals exact at' _
  simp only [native,batch,events,List.foldl_cons,List.foldl_nil,deliver]
  exact routed (cfg.during _) _

/-! ## The end of a press (Plan.md §4.6 H-4)

A control is drawn pressed only from `State.grab` or `State.keyboard`
(`ControlInput.ofRoute`). These theorems say which inputs end each of them. -/

private theorem advance_keyboard (cfg : Config μ lim α) (s : State μ lim α) (i : Arena.Input) :
    (advance cfg s i).state.keyboard = s.keyboard := by
  unfold advance
  split <;> rfl

private theorem multiline_keyboard (cfg : Config μ lim α) (s : State μ lim α) (e : Event) :
    (multilineInput cfg s e).2.state.keyboard = s.keyboard := by
  simp only [multilineInput,Id.run,pure]
  repeat' split
  all_goals rfl

private theorem scroll_kept (s : State μ lim α) (t : HitTarget μ lim)
    (f : Scroll.State → Option Scroll.State) :
    (scroll s t f).grab = s.grab ∧ (scroll s t f).keyboard = s.keyboard := by
  simp only [scroll,Id.run,bind,pure]
  generalize t.node :: t.ancestors = xs
  split
  · rename_i r e
    refine forIn_keeps (fun r : Option (State μ lim α) × Unit =>
      ∀ x ∈ r.1, x.grab = s.grab ∧ x.keyboard = s.keyboard) _ ?_ xs (none,()) (by simp) r e
    intro t b h
    repeat' split
    all_goals first
      | exact h
      | (intro x hx; cases hx; exact ⟨rfl,rfl⟩)
      | (intro x hx; cases hx)
  · exact ⟨rfl,rfl⟩

-- A release or a cancellation never installs a new grab.
private theorem delivery_ended (cfg : Config μ lim α) (ctx : Grab.Context μ lim)
    (s : State μ lim α) (d : Grab.Delivery μ lim)
    (ended : (∃ b, d.signal = .cancel b) ∨ ∃ b p tap, d.signal = .up b p tap) :
    (delivery cfg ctx s d cmd).state.grab = s.grab := by
  obtain ⟨r,sig⟩ := d
  rcases ended with ⟨b,rfl⟩ | ⟨b,p,tap,rfl⟩ <;> simp only [delivery,merge]
  · rw [(notify_same ..).1,(cancel_same ..).1]
  · rw [(notify_same ..).1]
    exact (advance_same ..).1

private theorem dispatch_ended (cfg : Config μ lim α) (ctx : Grab.Context μ lim)
    (s : State μ lim α) {start : Option Grab.Token} (batch : Grab.Batch μ lim start)
    (ended : ∀ d ∈ batch.deliveries,
      (∃ b, d.signal = .cancel b) ∨ ∃ b p tap, d.signal = .up b p tap) :
    (dispatch cfg ctx s batch).state.grab = batch.state := by
  unfold dispatch
  suffices ∀ (ds : List (Grab.Delivery μ lim)) (o : Output μ lim α),
      (∀ d ∈ ds, (∃ b, d.signal = .cancel b) ∨ ∃ b p tap, d.signal = .up b p tap) →
      (ds.foldl (fun out d => merge out (delivery cfg ctx out.state d s.approvedCommand)) o).state.grab =
        o.state.grab from this _ _ ended
  intro ds
  induction ds with
  | nil => exact fun _ _ => rfl
  | cons d ds ih =>
    intro o h
    exact (ih _ fun x hx => h x (List.mem_cons_of_mem _ hx)).trans
      (delivery_ended cfg ctx _ d (h d List.mem_cons_self))

private theorem release_routed (cfg : Config μ lim α) (s : State μ lim α) (root : LaidOut μ lim)
    (q : PointerEvent) (h : Grab.Held μ lim) (shown : s.root = some root)
    (held : s.grab = some h) (up : q.action = .up h.button) :
    (pointer cfg s ⟨.pointer q,false⟩).state.grab = none := by
  rcases q with ⟨_,at',mods,stamp⟩
  cases up
  let ctx : Grab.Context μ lim := {root,session := s.session,accept := cfg.accept}
  have over : ∀ g : Grab.State μ lim, g = some h →
      let out := Grab.step ctx g s.activation.now ⟨.pointer ⟨.up h.button,at',mods,stamp⟩,false⟩
      out.state = none ∧ ∀ d ∈ out.deliveries,
        (∃ b, d.signal = .cancel b) ∨ ∃ b p tap, d.signal = .up b p tap := by
    rintro _ rfl
    exact Grab.release_ends ctx h s.activation.now at' mods stamp
  obtain ⟨free,ended⟩ := over s.grab held
  have here : context cfg s = some ctx := by simp [context,shown,ctx]
  obtain ⟨n,a,tracked⟩ : ∃ n a, (track cfg s (some at') false false (some at')).state =
      {s with gate := cfg.observe s.gate ctx s.activation.now (some at'),
              pointer := some at',hover := n,hoverArena := a} := by
    simp only [track,here]
    exact hover_state ..
  unfold pointer
  dsimp only
  generalize same : track cfg s _ _ _ _ = o
  replace tracked : o.state = _ := (congrArg Output.state same.symm).trans tracked
  obtain ⟨_,_,_,_⟩ := o
  cases tracked
  have there : context cfg
      {s with gate := cfg.observe s.gate ctx s.activation.now (some at'),
              pointer := some at',hover := n,hoverArena := a} = some ctx := here
  simp only [there,merge]
  rw [hover_grab,ite_eq_right (by simp)]
  exact (dispatch_ended cfg ctx _ _ ended).trans free

/-- Letting go of the button that holds a control ends the grab, wherever the pointer is and
whatever happened to the control meanwhile. -/
theorem native_release (cfg : Config μ lim α) (s : State μ lim α) (now : Instant)
    (root : LaidOut μ lim) (p : PointerEvent) (h : Grab.Held μ lim)
    (shown : s.root = some root) (held : s.grab = some h)
    (up : p.action = .up h.button) (down : h.button ∈ s.stream.held) :
    (native cfg s now (.pointer p)).state.grab = none := by
  obtain ⟨q,clamped⟩ : ∃ q, RawEvent.clamp lim (.pointer p) = .pointer q := ⟨_,rfl⟩
  have action : q.action = .up h.button := by
    simp only [RawEvent.clamp,RawEvent.pointer.injEq] at clamped
    rw [← clamped]
    exact up
  have ok : s.stream.Allows (.pointer q) := by
    simp only [Validator.State.Allows,action]
    exact down
  have events : (Validator.run lim s.stream [.pointer p]).events = [⟨.pointer q,false⟩] := by
    change ((Validator.step lim s.stream (.pointer p)).events.reverseAux []).reverse = _
    simp [Validator.step,clamped,RawEvent.resets,ok]
  have routed (cfg : Config μ lim α) (t : State μ lim α) (r : t.root = some root) (g : t.grab = some h) :
      (receive cfg t ⟨.pointer q,false⟩).state.grab = none := by
    have at' (t : State μ lim α) (r : t.root = some root) (g : t.grab = some h) :
        (routeEvent cfg t ⟨.pointer q,false⟩).state.grab = none := by
      simp only [routeEvent,RawEvent.resets,Bool.false_eq_true,↓reduceIte]
      exact release_routed cfg t root q h r g action
    simp only [receive,Id.run,pure]
    repeat' split
    all_goals exact at' _ r g
  simp only [native,batch,events,List.foldl_cons,List.foldl_nil,deliver]
  exact routed (cfg.during _) _ shown held

private theorem reset_ends (cfg : Config μ lim α) (s : State μ lim α) :
    (reset cfg s).state.grab = none ∧ (reset cfg s).state.keyboard = none ∧
      (reset cfg s).state.focus = none := by
  simp only [reset,lose,merge]
  generalize (cancelContest cfg _).state = t
  have kept (u : State μ lim α) (p : Option Point) (m y : Bool) :
      let out := (track cfg u p m y).state
      out.grab = u.grab ∧ out.keyboard = u.keyboard ∧ out.focus = u.focus := by
    have hovered (v : State μ lim α) (n : Option (Grab.Recipient μ lim)) (a b : Bool)
        (q : Option Point) :
        let out := (hover cfg v n a b q).state
        out.grab = v.grab ∧ out.keyboard = v.keyboard ∧ out.focus = v.focus := by
      obtain ⟨_,_,h⟩ := hover_state cfg v n a b q
      dsimp only
      rw [h]
      exact ⟨rfl,rfl,rfl⟩
    unfold track
    split <;> exact hovered ..
  exact kept _ none false true

/-- Losing the keyboard focus or the input stream ends every press of the window. -/
theorem native_reset (cfg : Config μ lim α) (s : State μ lim α) (now : Instant)
    (raw : RawEvent) (lost : raw.resets = true) :
    let out := (native cfg s now raw).state
    out.grab = none ∧ out.keyboard = none ∧ out.focus = none := by
  have same : (raw.clamp lim).resets = true := by
    unfold RawEvent.resets at lost
    split at lost <;> first | rfl | cases lost
  have events : (Validator.run lim s.stream [raw]).events =
      Validator.repairs lim s.stream ++ [⟨raw.clamp lim,false⟩] := by
    change ((Validator.step lim s.stream raw).events.reverseAux []).reverse = _
    simp [Validator.step,same]
  have routed (cfg : Config μ lim α) (t : State μ lim α) :
      let out := (receive cfg t ⟨raw.clamp lim,false⟩).state
      out.grab = none ∧ out.keyboard = none ∧ out.focus = none := by
    have at' (t : State μ lim α) :
        let out := (routeEvent cfg t ⟨raw.clamp lim,false⟩).state
        out.grab = none ∧ out.keyboard = none ∧ out.focus = none := by
      simp only [routeEvent,same,↓reduceIte]
      exact reset_ends cfg t
    simp only [receive,Id.run,pure]
    repeat' split
    all_goals exact at' _
  have key (k : KeyEvent) : (⟨raw.clamp lim,false⟩ : Event) ≠ ⟨.key k,false⟩ := by
    intro eq
    rw [show raw.clamp lim = .key k from congrArg Event.raw eq] at same
    cases same
  simp only [native,batch,events,List.foldl_append,List.foldl_cons,List.foldl_nil,deliver]
  rw [answer_other _ _ _ _ fun k eq => absurd eq (key k)]
  exact routed (cfg.during _) _

private theorem keys_released (cfg : Config μ lim α) (s : State μ lim α) (k : KeyEvent)
    (up : k.down = false) :
    ∀ x ∈ (keys cfg s k).state.keyboard, x.2 ≠ k.physical := by
  have clear : ∀ x ∈ s.keyboard.filter (fun pair => pair.2 != k.physical), x.2 ≠ k.physical := by
    intro x hx
    simpa using (Option.mem_filter_iff.mp hx).2
  have noTab (t : State μ lim α) : tab t k = false := by simp [tab,up]
  unfold keys
  simp only [up,Bool.false_eq_true,↓reduceIte,noTab,Bool.false_and]
  repeat' split
  all_goals first
    | exact clear
    | (rw [(scroll_kept ..).2]; exact clear)
    | (unfold changed; repeat' split
       all_goals exact clear)

/-- Releasing a key ends every press which that key started. -/
theorem native_keyup (cfg : Config μ lim α) (s : State μ lim α) (now : Instant)
    (k : KeyEvent) (up : k.down = false) :
    ∀ x ∈ (native cfg s now (.key k)).state.keyboard, x.2 ≠ k.physical := by
  have events : (Validator.run lim s.stream [.key k]).events = [⟨.key k,false⟩] := by
    change ((Validator.step lim s.stream (.key k)).events.reverseAux []).reverse = _
    simp [Validator.step,RawEvent.clamp,RawEvent.resets,Validator.State.Allows]
  have pass (cfg : Config μ lim α) (t : State μ lim α) : (multilineInput cfg t ⟨.key k,false⟩).1 = false := by
    have quiet (ed : EditorInput.State lim) (l : EditorLayout lim) (n : Nat) (o : Point)
        (z : Size) (d : Option Bidi.Direction) :
        ed.handle l n o z ⟨.key k,false⟩ d = .ok (ed,false) := by
      simp [EditorInput.State.handle,EditorInput.State.key,RawEvent.resets,up,pure,Except.pure]
    simp only [multilineInput,Id.run,pure,quiet]
    repeat' split
    all_goals rfl
  have routed (cfg : Config μ lim α) (t : State μ lim α) :
      ∀ x ∈ (receive cfg t ⟨.key k,false⟩).state.keyboard, x.2 ≠ k.physical := by
    have at' (t : State μ lim α) :
        ∀ x ∈ (routeEvent cfg t ⟨.key k,false⟩).state.keyboard, x.2 ≠ k.physical := by
      simp only [routeEvent,RawEvent.resets,Bool.false_eq_true,↓reduceIte,pass,physical,up,
        Bool.not_false]
      exact keys_released cfg _ k up
    simp only [receive,Id.run,pure]
    repeat' split
    all_goals exact at' _
  simp only [native,batch,events,List.foldl_cons,List.foldl_nil,deliver]
  rw [answer_other _ _ _ _ fun x eq => .inl (by
    cases eq
    simp [fieldChord,TextField.shortcut,up,guard,failure])]
  exact routed (cfg.during _) _

-- The deliveries of a lost pointing device: button releases and one departure.
private def Ending (d : Grab.Delivery μ lim) : Prop :=
  (∃ b, d.signal = .cancel b) ∨ (∃ p, d.signal = .chord p) ∨
    ∃ p : PointerEvent, d.signal = .input ⟨.pointer p,true⟩

private def Kept (a b : State μ lim α) : Prop := a.grab = b.grab ∧ a.root = b.root

private theorem Kept.trans {a b c : State μ lim α} (x : Kept a b) (y : Kept b c) : Kept a c :=
  ⟨x.1.trans y.1,x.2.trans y.2⟩

private theorem delivery_kept (cfg : Config μ lim α) (ctx : Grab.Context μ lim)
    (s : State μ lim α) (d : Grab.Delivery μ lim) (ending : Ending d) :
    Kept (delivery cfg ctx s d cmd).state s := by
  have adv (t : State μ lim α) (i : Arena.Input) : Kept (advance cfg t i).state t := by
    unfold advance
    split <;> exact ⟨rfl,rfl⟩
  have multi (t : State μ lim α) (e : Event) (o : Option Lifecycle.Owner) :
      Kept (multilineInput cfg t e o).2.state t := by
    simp only [multilineInput,Id.run,pure]
    repeat' split
    all_goals exact ⟨rfl,rfl⟩
  have note (t : State μ lim α) (d : Grab.Delivery μ lim) {c} : Kept (notify cfg t d c).state t := by
    unfold notify
    dsimp only
    repeat' split
    all_goals first
      | exact ⟨rfl,rfl⟩
      | exact multi ..
  obtain ⟨r,sig⟩ := d
  rcases ending with ⟨b,rfl⟩ | ⟨p,rfl⟩ | ⟨p,rfl⟩ <;> simp only [delivery,merge]
  · exact (note ..).trans (adv _ .cancel)
  · exact note ..
  · exact (note ..).trans (adv ..)

private theorem dispatch_kept (cfg : Config μ lim α) (ctx : Grab.Context μ lim)
    (s : State μ lim α) {start : Option Grab.Token} (batch : Grab.Batch μ lim start)
    (ending : ∀ d ∈ batch.deliveries, Ending d) :
    Kept (dispatch cfg ctx s batch).state {s with grab := batch.state} := by
  unfold dispatch
  suffices ∀ (ds : List (Grab.Delivery μ lim)) (o : Output μ lim α), (∀ d ∈ ds, Ending d) →
      Kept (ds.foldl (fun out d => merge out (delivery cfg ctx out.state d s.approvedCommand)) o).state o.state from
    this _ _ ending
  intro ds
  induction ds with
  | nil => exact fun _ _ => ⟨rfl,rfl⟩
  | cons d ds ih =>
    intro o h
    exact (ih _ fun x hx => h x (List.mem_cons_of_mem _ hx)).trans
      (delivery_kept cfg ctx _ d (h d List.mem_cons_self))

-- The grab after a repair is the one that the grab machine leaves.
private theorem repair_routed (cfg : Config μ lim α) (s : State μ lim α) (root : LaidOut μ lim)
    (last : Point) (a : PointerAction) (shown : s.root = some root)
    (kind : (∃ b, a = .up b) ∨ a = .leave) :
    let e := Validator.repair lim last a
    let ctx : Grab.Context μ lim := {root,session := s.session,accept := cfg.accept}
    let out := (receive cfg s e).state
    out.root = some root ∧ out.grab = (Grab.step ctx s.grab s.activation.now e).state := by
  intro e ctx
  obtain ⟨q,eq,action⟩ : ∃ q : PointerEvent, e = ⟨.pointer q,true⟩ ∧ q.action = a := ⟨_,rfl,rfl⟩
  have at' (t : State μ lim α) (r : t.root = some root) (g : t.grab = s.grab)
      (n : t.activation = s.activation) (l : t.session = s.session) :
      let out := (routeEvent cfg t e).state
      out.root = some root ∧ out.grab = (Grab.step ctx s.grab s.activation.now e).state := by
    have here : context cfg t = some ctx := by simp [context,r,l,ctx]
    rw [eq]
    simp only [routeEvent,RawEvent.resets,Bool.false_eq_true,↓reduceIte]
    unfold pointer
    dsimp only
    generalize same : track cfg t _ _ _ _ = o
    obtain ⟨x,y,w,z,tracked⟩ : ∃ x y w z,
        o.state = {t with gate := x,pointer := y,hover := w,hoverArena := z} := by
      rw [← same]
      simp only [track,here]
      obtain ⟨_,_,h⟩ := hover_state cfg _ _ _ _ _
      exact ⟨_,_,_,_,h⟩
    obtain ⟨_,_,_,_⟩ := o
    cases tracked
    have there : context cfg {t with gate := x,pointer := y,hover := w,hoverArena := z} =
      some ctx := here
    simp only [there,merge]
    have noDown : ∀ b, q.action ≠ .down b := by
      intro b h
      rw [action] at h
      rcases kind with ⟨_,rfl⟩ | rfl <;> cases h
    have keep := dispatch_kept cfg ctx {t with gate := x,pointer := y,hover := w,hoverArena := z}
      (Grab.step ctx t.grab s.activation.now ⟨.pointer q,true⟩)
      (Grab.repair_deliveries ctx t.grab s.activation.now q (by rw [action]; exact kind))
    have hovered (v : State μ lim α) (i : Option (Grab.Recipient μ lim)) :
        Kept (hover cfg v i).state v := by
      obtain ⟨_,_,h⟩ := hover_state cfg v i false false none
      rw [h]
      exact ⟨rfl,rfl⟩
    rw [ite_eq_right]
    · rw [← n] at keep ⊢
      exact ⟨(hovered _ _).2.trans (keep.2.trans r),
        (hovered _ _).1.trans (keep.1.trans (by rw [g]))⟩
    · split
      · rename_i c
        cases c
        exact absurd rfl (noDown _)
      · simp
  simp only [receive,Id.run,pure]
  repeat' split
  all_goals exact at' _ shown rfl rfl rfl

-- An event of a pinch reaches only the pinch, also during a drag of text.
private theorem receive_magnify (cfg : Config μ lim α) (s : State μ lim α) (m : MagnifyEvent)
    (y : Bool) : ∃ t, receive cfg s ⟨.magnify m,y⟩ = magnify cfg {s with transfer := t} m := by
  have route (t : State μ lim α) : routeEvent cfg t ⟨.magnify m,y⟩ = magnify cfg t m := by
    simp [routeEvent,RawEvent.resets]
  have quiet (ctx : Grab.Context μ lim) : (transferEvent cfg ctx s ⟨.magnify m,y⟩).2 = none := by
    simp only [transferEvent,DragDrop.step]
    repeat' split
    all_goals first
      | rfl
      | simp_all
  simp only [receive,Id.run,pure,route]
  split
  · exact ⟨s.transfer,rfl⟩
  · split
    · rename_i ctx _
      refine ⟨(transferEvent cfg ctx s ⟨.magnify m,y⟩).1,?_⟩
      rw [quiet]
      rfl
    · exact ⟨none,rfl⟩

/-- When the pointing device disappears, a press that it holds ends with it. -/
theorem cancelPointer_ends (cfg : Config μ lim α) (s : State μ lim α) (now : Instant)
    (root : LaidOut μ lim) (shown : s.root = some root)
    (held : ∀ h, s.grab = some h → h.button ∈ s.stream.held) :
    (cancelPointer cfg s now).state.grab = none := by
  have over (bs : List UInt8) : ∀ o : Output μ lim α, o.state.root = some root →
      (∀ h, o.state.grab = some h → h.button ∈ bs) →
      let out := ((bs.map fun b => Validator.repair lim s.stream.last (.up b)).foldl
        (deliver cfg) o).state
      out.root = some root ∧ out.grab = none := by
    induction bs with
    | nil =>
      intro o r h
      refine ⟨r,?_⟩
      cases g : o.state.grab with
      | none => exact g
      | some x => exact absurd (h x g) (by simp)
    | cons b bs ih =>
      intro o r h
      have one := repair_routed (cfg.during
        (o.state.activation.observe (Validator.repair lim s.stream.last (.up b))).2)
        o.state root s.stream.last (.up b) r (.inl ⟨b,rfl⟩)
      refine ih _ one.1 fun x hx => ?_
      obtain ⟨y,hy,same,other⟩ := Grab.repair_up _ _ _ _ _ _ _ (one.2.symm.trans hx)
      exact (List.mem_cons.mp (same ▸ h y hy)).resolve_left other
  have first (o : Output μ lim α) :
      let out := ((Validator.cancelPinch lim s.stream).foldl (deliver cfg) o).state
      out.root = o.state.root ∧ out.grab = o.state.grab := by
    unfold Validator.cancelPinch
    cases s.stream.pinch with
    | none => exact ⟨rfl,rfl⟩
    | some p =>
      obtain ⟨t,eq⟩ := receive_magnify (cfg.during (o.state.activation.observe ⟨.magnify _,true⟩).2) o.state _ true
      simp only [Option.toList_some,List.map_cons,List.map_nil,List.foldl_cons,List.foldl_nil,
        deliver,RawEvent.clamp]
      rw [answer_other _ _ _ _ (by simp),eq]
      exact ⟨rfl,rfl⟩
  simp only [cancelPointer,Validator.repairs,List.foldl_append]
  have start := first {state := {s with activation := s.activation.tick lim now}}
  obtain ⟨r,g⟩ := over s.stream.held _ (start.1.trans shown)
    fun h eq => held h (start.2.symm.trans eq)
  split
  · simp only [List.foldl_cons,List.foldl_nil]
    have one := repair_routed (cfg.during none) _ root s.stream.last .leave r (.inr rfl)
    refine one.2.trans ?_
    rw [g]
    exact Grab.repair_leave ..
  · exact g

/-! ## An editor needs the keyboard (Plan.md §4.6 H-5, H-10, review/PLAN.md §4b.seat) -/

/-- **Each editor has its view.** An editor of one line is there only while a view of the kind of a text field has the
keyboard, and this view is alive. Editors of several lines are there only while the presented tree has a view for one.
`focusAt` makes the editors for the views and takes them away otherwise, and every operation of this module keeps this. -/
def State.Seated (s : State μ lim α) : Prop :=
  (s.editor.isSome = true → ∃ t, focused s = some t ∧ t.node.source.kind = .textField ∧
    (Lifecycle.owner? s.session t.id).isSome = true) ∧
  (s.multiline.isEmpty = false → ∃ r, s.root = some r ∧ ∃ t ∈ HitTarget.frontToBack r, (editorBinding t).isSome = true)

private theorem syncEditor_seat {s : State μ lim α} {m : Bool} {p : Option Point} {ed : Editor lim}
    (ok : syncEditor s m p = .ok (some ed)) : ∃ t, focused s = some t ∧ t.node.source.kind = .textField ∧
      (Lifecycle.owner? s.session t.id).isSome = true := by
  unfold syncEditor at ok
  cases found : focused s with
  | none => rw [found] at ok; cases ok
  | some t =>
    rw [found] at ok
    dsimp only at ok
    split at ok
    · cases ok
    rename_i kind
    cases owner : Lifecycle.owner? s.session t.id with
    | none => rw [owner] at ok; cases ok
    | some o => exact ⟨t,rfl,by simpa using kind,by rw [owner]; rfl⟩

private theorem Editors.filterMap_nonempty {f : Lifecycle.Owner → EditorInput.State lim → Option (EditorInput.State lim)}
    {m : Editors lim} (some_ : (m.filterMap f).isEmpty = false) : ∃ o ed, (f o ed).isSome = true ∧ m.isEmpty = false := by
  simp only [Editors.isEmpty,Editors.filterMap,List.isEmpty_eq_false_iff_exists_mem,List.mem_filterMap,
    Option.map_eq_some_iff] at some_ ⊢
  obtain ⟨_,⟨o,ed⟩,mem,x,eq,_⟩ := some_
  exact ⟨o,ed,by rw [eq]; rfl,_,mem⟩

/-- An editor that is found is one. -/
theorem Editors.lookup_nonempty {m : Editors lim} {o : Lifecycle.Owner} {ed : EditorInput.State lim}
    (found : m.lookup o = some ed) : m.isEmpty = false := by
  cases eq : m.entries with
  | nil => simp [Editors.lookup,eq] at found
  | cons => simp [Editors.isEmpty,eq]

private theorem syncMultiline_seat (s : State μ lim α) (m k : Bool) (some_ : (syncMultiline s m k).isEmpty = false) :
    ∃ r, s.root = some r ∧ ∃ t ∈ HitTarget.frontToBack r, (editorBinding t).isSome = true := by
  simp only [syncMultiline,Id.run,pure] at some_
  cases tree : s.root with
  | none => simp [tree,Editors.isEmpty,Editors.empty] at some_
  | some r =>
    refine ⟨r,rfl,?_⟩
    simp only [tree] at some_
    split at some_
    · simp [Editors.isEmpty,Editors.empty] at some_
    have old {f : Lifecycle.Owner → EditorInput.State lim → Option (EditorInput.State lim)} {m : Editors lim}
        (each : ∀ o ed, (f o ed).isSome = true → ∃ t ∈ HitTarget.frontToBack r, (editorBinding t).isSome = true)
        (some_ : (m.filterMap f).isEmpty = false) :
        ∃ t ∈ HitTarget.frontToBack r, (editorBinding t).isSome = true := by
      obtain ⟨o,ed,has,_⟩ := Editors.filterMap_nonempty some_
      exact each o ed has
    have view : ∀ (o : Lifecycle.Owner) (ed : EditorInput.State lim) (g : HitTarget μ lim → EditorBinding lim →
        Option (EditorInput.State lim)), (do
          guard (Lifecycle.owner? s.session o.id == some o)
          let t ← (HitTarget.frontToBack r).find? fun t : HitTarget μ lim => t.id == o.id
          let binding ← editorBinding t
          g t binding).isSome = true → ∃ t ∈ HitTarget.frontToBack r, (editorBinding t).isSome = true := by
      intro o ed g has
      obtain ⟨x,has⟩ := Option.isSome_iff_exists.mp has
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at has
      obtain ⟨_,_,t,found,b,binding,_⟩ := has
      exact ⟨t,List.mem_of_find?_eq_some found,by rw [binding]; rfl⟩
    repeat' split at some_
    all_goals first
      | exact old (fun o ed has => view o ed _ has) some_
      | (have found := ‹List.find? _ _ = some _›
         have layout := ‹layoutOf _ = some _›
         exact ⟨_,List.mem_of_find?_eq_some found,by rw [editorBinding_eq,layout]; rfl⟩)

/-- After a choice of the focus the editors belong to their views, whatever was there before. -/
private theorem focusAt_seated (s : State μ lim α) (f : Focus.State) (m : Bool) (p : Option Point) (k : Bool) :
    (focusAt s f m p k).state.Seated := by
  dsimp only [focusAt]
  split
  · rename_i editor ok
    refine ⟨fun there => ?_,syncMultiline_seat _ m k⟩
    obtain ⟨ed,rfl⟩ := Option.isSome_iff_exists.mp there
    have seat := syncEditor_seat ok
    exact seat
  · exact ⟨fun no => (nomatch no),syncMultiline_seat _ m k⟩

/-- The place of an editor of one line: a text field that is alive. -/
def State.Place (s : State μ lim α) (o : Lifecycle.Owner) : Prop :=
  o.id.kind = .textField ∧ Lifecycle.owner? s.session o.id = some o

/-- **What an answer to an input does to the mark of the editor.** Whether the view is out of date stays. An editor keeps its
mark, whatever is typed, and a new one gets it if the view is out of date. A new one is for a text field that is alive. -/
def State.Marks (a b : State μ lim α) : Prop :=
  a.behind = b.behind ∧ ∀ ed, a.editor = some ed →
    (∃ old, b.editor = some old ∧ old.owner = ed.owner ∧ old.stale = ed.stale) ∨ ed.stale = b.behind ∧ b.Place ed.owner

/-- Nothing happened. -/
theorem State.Marks.refl (s : State μ lim α) : s.Marks s := ⟨rfl,fun ed here => .inl ⟨ed,here,rfl,rfl⟩⟩

/-- One after the other. -/
theorem State.Marks.trans {a b c : State μ lim α} (x : a.Marks b) (y : b.Marks c) (same : b.session = c.session) : a.Marks c := by
  refine ⟨x.1.trans y.1,fun ed here => ?_⟩
  rcases x.2 ed here with ⟨old,there,owner,stale⟩ | new
  · rcases y.2 old there with ⟨first,at_,owner',stale'⟩ | new
    · exact .inl ⟨first,at_,owner'.trans owner,stale'.trans stale⟩
    · exact .inr ⟨stale.symm.trans new.1,owner ▸ new.2⟩
  · exact .inr ⟨new.1.trans y.1,by have := new.2; unfold State.Place at this ⊢; rwa [← same]⟩

/-- The same over a turn without a new view. The router may learn in it that the view is out of date, but it does not forget it.
An editor keeps its mark, and a new one gets it if the view was out of date before. -/
def State.Tags (a b : State μ lim α) : Prop :=
  (b.behind = true → a.behind = true) ∧ ∀ ed, a.editor = some ed →
    (∃ old, b.editor = some old ∧ old.owner = ed.owner ∧ old.stale = ed.stale) ∨ ed.stale = b.behind

/-- The same is true over a longer time. -/
theorem State.Marks.tags {a b : State μ lim α} (h : a.Marks b) : a.Tags b := ⟨fun old => h.1.trans old,fun ed here => (h.2 ed here).imp_right (·.1)⟩

/-- A turn begins with its input. -/
theorem State.Tags.after {a b c : State μ lim α} (x : a.Tags b) (y : b.Marks c) : a.Tags c := by
  refine ⟨fun old => x.1 (y.1.trans old),fun ed here => ?_⟩
  rcases x.2 ed here with ⟨old,there,owner,stale⟩ | new
  · rcases y.2 old there with ⟨first,at_,owner',stale'⟩ | new
    · exact .inl ⟨first,at_,owner'.trans owner,stale'.trans stale⟩
    · exact .inr (stale.symm.trans new.1)
  · exact .inr (new.trans y.1)

/-- A change of the focus marks a new editor if the view is out of date, and no other. -/
theorem focusAt_marks (s : State μ lim α) (f : Focus.State) (m : Bool) (p : Option Point) (k : Bool) :
    (focusAt s f m p k).state.Marks s := by
  dsimp only [focusAt]
  split
  · rename_i e ok
    refine ⟨rfl,fun ed here => ?_⟩
    cases here
    unfold syncEditor at ok
    simp only [bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
    split at ok <;> try cases ok
    rename_i t _
    split at ok <;> try cases ok
    rename_i kind
    split at ok <;> try cases ok
    rename_i o life
    have place : s.Place o := by
      have mine : o.id = t.id := by
        have life := life
        unfold Lifecycle.owner? at life
        split at life
        · exact congrArg (·.id) (Option.some.inj life).symm
        · cases life
      exact ⟨by rw [mine]; exact (by simpa using kind : t.node.source.kind = .textField),by rw [mine]; exact life⟩
    revert ok
    generalize kept : Option.filter _ _ = current
    cases current with
    | some old =>
      obtain ⟨there,same⟩ := Option.filter_eq_some_iff.mp kept
      simp only [Bool.and_eq_true,beq_iff_eq] at same
      dsimp only
      intro ok
      split at ok <;> cases ok <;> exact .inl ⟨old,there,same.1.1,rfl⟩
    | none =>
      dsimp only
      intro ok
      repeat' split at ok
      all_goals try contradiction
      all_goals cases ok; exact .inr ⟨rfl,place⟩
  · exact ⟨rfl,fun _ no => nomatch no⟩

private theorem Except.map_ok {β γ : Type} {x : Result β} {f : β → γ} {z : γ} (ok : x.map f = .ok z) :
    ∃ y, x = .ok y ∧ f y = z := by
  cases x with
  | error => cases ok
  | ok y => cases ok; exact ⟨y,rfl,rfl⟩

/-- What is typed keeps the owner and the mark. -/
@[simp] theorem Editor.endLocal_owner (ed : Editor lim) : ed.endLocal.owner = ed.owner := by
  unfold Editor.endLocal; split <;> rfl

@[simp] theorem Editor.endLocal_stale (ed : Editor lim) : ed.endLocal.stale = ed.stale := by
  unfold Editor.endLocal; split <;> rfl

/-- The view and the mark of the editor of one line. -/
private def FieldText.tag : FieldText lim → Option (Lifecycle.Owner × Bool)
  | .line ed => some (ed.owner,ed.stale)
  | .area _ => none

private theorem FieldText.endLocal_tag (f : FieldText lim) : f.endLocal.tag = f.tag := by
  cases f with
  | line ed => simp [FieldText.endLocal,FieldText.tag]
  | area => unfold FieldText.endLocal; dsimp only; try split
            all_goals rfl

private theorem FieldText.cut_tag {f g : FieldText lim} (ok : f.cut = .ok g) : g.tag = f.tag := by
  cases f <;> obtain ⟨_,_,rfl⟩ := Except.map_ok ok <;> rfl

private theorem FieldText.paste_tag {f g : FieldText lim} {c : Result Unit} {text : String}
    (ok : f.guarded (do c; f.paste text) = .ok g) : g.tag = f.tag := by
  have ok : f.paste text = .ok g := by
    cases c with
    | error e => unfold FieldText.guarded at ok; split at ok <;> cases ok
    | ok =>
      change f.guarded (f.paste text) = _ at ok
      unfold FieldText.guarded at ok
      split at ok
      · split at ok <;> try contradiction
        split at ok <;> cases ok
        assumption
      · exact ok
  cases f <;> obtain ⟨_,_,rfl⟩ := Except.map_ok ok <;> rfl

-- The text of a live field is that of the editor of the same kind.
private theorem State.liveField_editor {s : State μ lim α} {f : LiveField μ lim} (live : s.liveField = some f) :
    match f.text.tag with
    | some (o,stale) => ∃ ed, s.editor = some ed ∧ ed.owner = o ∧ ed.stale = stale
    | none => s.multiline.isEmpty = false := by
  unfold State.liveField at live
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at live
  obtain ⟨t,view,o,owner,live⟩ := live
  split at live
  · rename_i ed found
    cases live
    exact Editors.lookup_nonempty found
  · obtain ⟨ed,here,eq⟩ := Option.bind_eq_some_iff.mp live
    cases eq
    exact ⟨ed,here,rfl,rfl⟩

/-! ## The owner of a grab stays in the presented tree (Plan.md §4.6 H-4, §4.7 V-5) -/

-- A reaction to an event keeps the tree and the view that follows a pinch. It can end a grab, but not
-- hand it to another view.
private def Tame (a b : State μ lim α) : Prop :=
  a.root = b.root ∧ (∀ g, a.grab = some g → ∃ h, b.grab = some h ∧ g.recipient.target = h.recipient.target) ∧ a.pinch = b.pinch ∧
    a.stream = b.stream ∧ a.session = b.session ∧ (b.Seated → a.Seated) ∧ a.Marks b

private theorem Tame.rfl {a : State μ lim α} : Tame a a :=
  ⟨Eq.refl _,fun g held => ⟨g,held,Eq.refl _⟩,Eq.refl _,Eq.refl _,Eq.refl _,id,.refl _⟩

private theorem Tame.seated {a b : State μ lim α} (h : Tame a b) : b.Seated → a.Seated := h.2.2.2.2.2.1

-- Only the editor is new, and there was one before.
private theorem Tame.edit {s : State μ lim α} {e : Option (Editor lim)}
    (old : ∀ ed, e = some ed → ∃ ed', s.editor = some ed' ∧ ed'.owner = ed.owner ∧ ed'.stale = ed.stale) :
    Tame {s with editor := e} s :=
  ⟨Eq.refl _,fun g held => ⟨g,held,Eq.refl _⟩,Eq.refl _,Eq.refl _,Eq.refl _,fun seated => ⟨fun there => by
    obtain ⟨ed,here⟩ := Option.isSome_iff_exists.mp there
    obtain ⟨_,some_,_⟩ := old ed here
    exact seated.1 (by rw [some_]; rfl),seated.2⟩,Eq.refl _,fun ed here => .inl (old ed here)⟩

-- Only the editors of several lines are new, and there was one before.
private theorem Tame.many {s : State μ lim α} {m : Editors lim} (old : m.isEmpty = false → s.multiline.isEmpty = false) :
    Tame {s with multiline := m} s :=
  ⟨Eq.refl _,fun g held => ⟨g,held,Eq.refl _⟩,Eq.refl _,Eq.refl _,Eq.refl _,fun seated => ⟨seated.1,fun some_ => seated.2 (old some_)⟩,.refl _⟩

private theorem Tame.type {s : State μ lim α} {old new : Editor lim} (here : s.editor = some old)
    (owner : old.owner = new.owner) (stale : old.stale = new.stale) : Tame {s with editor := some new} s :=
  .edit fun ed eq => by cases eq; exact ⟨old,here,owner,stale⟩

private theorem Tame.trans {a b c : State μ lim α} (x : Tame a b) (y : Tame b c) : Tame a c :=
  ⟨x.1.trans y.1,fun g held => let ⟨_,h,e⟩ := x.2.1 g held; let ⟨k,h',e'⟩ := y.2.1 _ h; ⟨k,h',e.trans e'⟩,
    x.2.2.1.trans y.2.2.1,x.2.2.2.1.trans y.2.2.2.1,x.2.2.2.2.1.trans y.2.2.2.2.1,x.2.2.2.2.2.1 ∘ y.2.2.2.2.2.1,
    x.2.2.2.2.2.2.trans y.2.2.2.2.2.2 y.2.2.2.2.1⟩

private theorem Tame.pinch {a b : State μ lim α} (x : Tame a b) : a.pinch = b.pinch := x.2.2.1

private theorem Tame.anchored {a b : State μ lim α} (x : Tame a b) (h : b.Anchored) : a.Anchored := by
  intro g held
  obtain ⟨k,was,same⟩ := x.2.1 g held
  rw [x.1,same]
  exact h k was

-- Nothing is held after a reaction if nothing was held before it.
private theorem Tame.free {a b : State μ lim α} (x : Tame a b) (h : b.grab = none) : a.grab = none := by
  cases held : a.grab with
  | none => rfl
  | some g => obtain ⟨_,was,_⟩ := x.2.1 g held; cases h.symm.trans was

private theorem Tame.takes {cfg : Config μ lim α} {r : Grab.Recipient μ lim} {stamp : Option UInt32} {g : Grab.State μ lim} {k : Grab.Held μ lim}
    (held : takes cfg r stamp g = some k) : ∃ h, g = some h ∧ k.recipient.target = h.recipient.target := by
  unfold Route.takes at held
  split at held
  · obtain ⟨h,was,rfl⟩ := Option.map_eq_some_iff.mp held; exact ⟨h,was,Eq.refl _⟩
  · exact ⟨k,held,Eq.refl _⟩

private theorem focusAt_tame (s : State μ lim α) (f : Focus.State) (m : Bool) (p : Option Point) (k : Bool) :
    Tame (focusAt s f m p k).state s := by
  have seated := focusAt_seated s f m p k
  have marks := focusAt_marks s f m p k
  dsimp only [focusAt] at seated marks ⊢
  split <;> rename_i eq <;> rw [eq] at seated marks <;>
    exact ⟨rfl,fun g held => ⟨g,held,rfl⟩,rfl,rfl,rfl,fun _ => seated,marks⟩

private theorem advance_tame (cfg : Config μ lim α) (s : State μ lim α) (i : Arena.Input) :
    Tame (advance cfg s i).state s := by
  unfold advance
  split <;> exact .rfl

private theorem cancel_tame (cfg : Config μ lim α) (s : State μ lim α) :
    Tame (cancelContest cfg s).state s := advance_tame cfg s .cancel

private theorem begin_tame (cfg : Config μ lim α) (s : State μ lim α)
    (r : Grab.Recipient μ lim) (p : Option Point) : Tame (beginContest cfg s r p).state s := by
  have start (o : Output μ lim α) (h : Tame o.state s) :
      Tame (beginContest.start cfg s r p o).state s := by
    unfold beginContest.start
    dsimp only
    split <;> exact h
  unfold beginContest
  split
  · split
    · exact .rfl
    · exact start _ (cancel_tame cfg s)
  · exact start _ .rfl

private theorem multiline_tame (cfg : Config μ lim α) (s : State μ lim α) (e : Event)
    (r : Option Lifecycle.Owner) : Tame (multilineInput cfg s e r).2.state s := by
  simp only [multilineInput,Id.run,pure]
  repeat' split
  all_goals first
    | exact .rfl
    | exact .many fun _ => Editors.lookup_nonempty (by assumption)

private theorem notify_tame (cfg : Config μ lim α) (s : State μ lim α)
    (d : Grab.Delivery μ lim) :
    Tame (notify cfg s d cmd).state s := by
  unfold notify
  dsimp only
  repeat' split
  all_goals first
    | exact .rfl
    | exact multiline_tame ..
    | exact .many fun some_ => (Editors.filterMap_nonempty some_).elim fun _ h => h.elim fun _ h => h.2

private theorem hover_tame (cfg : Config μ lim α) (s : State μ lim α)
    (n : Option (Grab.Recipient μ lim)) (m y : Bool) (p : Option Point) :
    Tame (hover cfg s n m y p).state s := by
  obtain ⟨_,_,h⟩ := hover_state cfg s n m y p
  rw [h]
  exact .rfl

private theorem track_tame (cfg : Config μ lim α) (s : State μ lim α) (at' : Option Point)
    (m y : Bool) (p : Option Point) : Tame (track cfg s at' m y p).state s := by
  unfold track
  split
  · exact (hover_tame ..).trans .rfl
  · exact (hover_tame ..).trans .rfl

private theorem scroll_tame (s : State μ lim α) (t : HitTarget μ lim)
    (f : Scroll.State → Option Scroll.State) : Tame (scroll s t f) s := by
  simp only [scroll,Id.run,bind,pure]
  generalize t.node :: t.ancestors = xs
  split
  · rename_i r e
    refine forIn_keeps (fun r : Option (State μ lim α) × Unit => ∀ x ∈ r.1, Tame x s) _ ?_ xs
      (none,()) (by simp) r e
    intro t b h
    repeat' split
    all_goals first
      | exact h
      | (intro x hx; cases hx; exact .rfl)
      | (intro x hx; cases hx)
  · exact .rfl

private theorem dragSelection_tame (s : State μ lim α) (r : Grab.Recipient μ lim) (p : Point) :
    Tame (dragSelection s r p) s := by
  simp only [dragSelection,Id.run,pure]
  repeat' split
  all_goals first
    | exact .rfl
    | exact .type (by assumption) (by rfl) (by rfl)

private theorem delivery_tame (cfg : Config μ lim α) (ctx : Grab.Context μ lim)
    (s : State μ lim α) (d : Grab.Delivery μ lim) : Tame (delivery cfg ctx s d cmd).state s := by
  unfold delivery
  dsimp only
  split
  · simp only [merge]
    refine (notify_tame ..).trans ((cancel_tame ..).trans ?_)
    exact ⟨rfl,fun g h => ⟨g,h,rfl⟩,rfl,rfl,rfl,id,.refl _⟩
  · split
    · exact (cancel_tame ..).trans ⟨rfl,fun _ h => absurd h (Option.some_ne_none _).symm,rfl,rfl,rfl,id,.refl _⟩
    · simp only [merge]
      refine (notify_tame ..).trans ((advance_tame ..).trans ((begin_tame ..).trans ?_))
      split
      · refine (focusAt_tame ..).trans ?_
        simp only [Id.run,pure]
        repeat' split
        all_goals exact ⟨rfl,fun _ h => Tame.takes h,rfl,rfl,rfl,id,.refl _⟩
      · simp only [Id.run,pure]
        repeat' split
        all_goals exact ⟨rfl,fun _ h => Tame.takes h,rfl,rfl,rfl,id,.refl _⟩
  · rename_i p _ _
    simp only [merge]
    refine (notify_tame ..).trans (Tame.trans ?_ (advance_tame cfg s (.event s.activation.now ⟨.pointer p,false⟩)))
    exact ⟨rfl,fun g h => ⟨g,h,rfl⟩,rfl,rfl,rfl,id,.refl _⟩
  · have same : ∀ e, Tame (merge (advance cfg s (.event s.activation.now e))
        (notify cfg (advance cfg s (.event s.activation.now e)).state d)).state s := by
      intro e
      simp only [merge]
      exact (notify_tame ..).trans (advance_tame ..)
    repeat' split
    all_goals first
      | exact same _
      | exact (scroll_tame ..).trans (same _)
      | exact (dragSelection_tame ..).trans (same _)
  · exact notify_tame ..

private theorem dispatch_tame (cfg : Config μ lim α) (ctx : Grab.Context μ lim)
    (s : State μ lim α) {start : Option Grab.Token} (batch : Grab.Batch μ lim start) :
    Tame (dispatch cfg ctx s batch).state {s with grab := batch.state} := by
  unfold dispatch
  suffices ∀ (ds : List (Grab.Delivery μ lim)) (o : Output μ lim α),
      Tame (ds.foldl (fun out d => merge out (delivery cfg ctx out.state d s.approvedCommand)) o).state o.state from
    this _ _
  intro ds
  induction ds with
  | nil => exact fun _ => .rfl
  | cons d ds ih => exact fun o => (ih _).trans (delivery_tame ..)

private theorem context_root {cfg : Config μ lim α} {s : State μ lim α} {ctx : Grab.Context μ lim}
    (h : context cfg s = some ctx) : s.root = some ctx.root := by
  obtain ⟨root,shown,eq⟩ := Option.map_eq_some_iff.mp h
  cases eq
  exact shown

private theorem pointer_anchored (cfg : Config μ lim α) (s : State μ lim α) (e : Event)
    (h : s.Anchored) : (pointer cfg s e).state.Anchored := by
  unfold pointer
  dsimp only
  have start := (track_tame cfg s
    (match e.raw with
      | .pointer p => if p.action == .leave then none else some p.position
      | .scroll p => some p.position
      | _ => none)
    (match e.raw with | .pointer p => p.action == .move | _ => false) e.synthetic
    (match e.raw with | .pointer p => some p.position | _ => none)).anchored h
  split
  · exact start
  · rename_i ctx here
    simp only [merge]
    refine (hover_tame ..).anchored ?_
    have either (c : Prop) [Decidable c] (a b : Output μ lim α) (l : a.state.Anchored)
        (r : b.state.Anchored) : (if c then a else b).state.Anchored := by split <;> assumption
    refine either _ _ _ ((focusAt_tame ..).anchored start)
      ((dispatch_tame ..).anchored fun g held => ⟨ctx.root,context_root here,?_⟩)
    exact HitTarget.route_mem (Grab.step_target _ _ _ _ g held)

private theorem reset_anchored (cfg : Config μ lim α) (s : State μ lim α) :
    (reset cfg s).state.Anchored := by
  unfold reset lose
  simp only [merge]
  refine (track_tame ..).anchored fun _ held => ?_
  cases held

private theorem changed_tame (cfg : Config μ lim α) (s : State μ lim α)
    (a : TextInput.Act) (r : Result (TextInput lim)) : Tame (changed cfg s a r).state s := by
  unfold changed
  split
  · exact .rfl
  · rename_i here _
    exact .type here rfl rfl
  · exact .rfl

private theorem keys_tame (cfg : Config μ lim α) (s : State μ lim α) (k : KeyEvent) :
    Tame (keys cfg s k).state s := by
  unfold keys
  have same : Tame (if k.down then s else
      {s with keyboard := s.keyboard.filter fun pair => pair.2 != k.physical}) s := by
    split <;> exact .rfl
  generalize (if k.down then s else
    {s with keyboard := s.keyboard.filter fun pair => pair.2 != k.physical}) = t at *
  dsimp only
  refine Tame.trans ?_ same
  repeat' split
  all_goals first
    | exact .rfl
    | exact scroll_tame ..
    | exact changed_tame ..
    | exact focusAt_tame ..

private theorem physical_tame (cfg : Config μ lim α) (s : State μ lim α) (k : KeyEvent) :
    Tame (physical cfg s k).state s := by
  unfold physical
  repeat' split
  all_goals first
    | exact .rfl
    | exact keys_tame ..
    | exact (keys_tame ..).trans (.edit fun ed eq => by
        obtain ⟨old,here,rfl⟩ := Option.map_eq_some_iff.mp eq
        exact ⟨old,here,old.endLocal_owner.symm,old.endLocal_stale.symm⟩)
    | exact (changed_tame ..).trans (.type (by assumption) (by dsimp only; split <;> simp) (by dsimp only; split <;> simp))

private theorem routeEvent_anchored (cfg : Config μ lim α) (s : State μ lim α) (e : Event)
    (h : s.Anchored) : (routeEvent cfg s e).state.Anchored := by
  unfold routeEvent
  split
  · exact reset_anchored cfg s
  split
  · exact pointer_anchored cfg s e h
  · exact pointer_anchored cfg s e h
  · exact h
  · split
    · exact h
    · have multi := multiline_tame cfg s e none
      dsimp only
      split
      · exact multi.anchored h
      · exact (physical_tame ..).anchored (multi.anchored h)
  · repeat' split
    all_goals first
      | exact h
      | exact (multiline_tame ..).anchored h
      | exact ((changed_tame ..).trans (.type (by assumption) (by simp) (by simp))).anchored h
  · exact h

private theorem setField_tame {s : State μ lim α} {f : LiveField μ lim} (live : s.liveField = some f)
    (text : FieldText lim) (same : text.tag = f.text.tag) : Tame (s.setField f.owner text) s := by
  have editor := State.liveField_editor live
  rw [← same] at editor
  cases text with
  | line =>
    obtain ⟨old,here,owner,stale⟩ := editor
    exact .type here owner stale
  | area => exact .many fun _ => editor

private theorem fieldAnswer_tame (cfg : Config μ lim α) (token : Option UserActivation) (held : Bool)
    (s : State μ lim α) (f : LiveField μ lim) (action : TextField.Action) (live : s.liveField = some f) :
    Tame (fieldAnswer cfg token held s f action).state s := by
  have set := setField_tame live
  unfold fieldAnswer
  repeat' split
  all_goals first
    | exact .rfl
    | exact set _ f.text.endLocal_tag
    | exact set _ (FieldText.cut_tag (by assumption))

private theorem deliver_anchored (cfg : Config μ lim α) (es : List Event) (o : Output μ lim α)
    (h : o.state.Anchored) : (es.foldl (deliver cfg) o).state.Anchored := by
  induction es generalizing o with
  | nil => exact h
  | cons e es ih =>
    refine ih _ ?_
    have one : (answer (cfg.during (o.state.activation.observe e).2) (o.state.activation.observe e).2
        o.state e).state.Anchored := by
      rcases answer_cases (cfg.during (o.state.activation.observe e).2) (o.state.activation.observe e).2
        o.state e with eq | ⟨_,_,_,_,_,live,eq⟩
      · rw [eq]
        simp only [receive,Id.run,pure]
        repeat' split
        all_goals exact routeEvent_anchored _ _ e h
      · rw [eq]
        exact (fieldAnswer_tame _ _ _ _ _ _ live).anchored h
    exact one

/-- Input keeps the owner of the grab in the presented tree. -/
theorem native_anchored (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) (raw : RawEvent)
    (h : s.Anchored) : (native cfg s now raw).state.Anchored :=
  deliver_anchored cfg _ {state := {s with activation := s.activation.tick lim now}} h

/-- The same for a batch of native events. -/
theorem batch_anchored (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) (raw : List RawEvent)
    (h : s.Anchored) : (batch cfg s now raw).state.Anchored :=
  deliver_anchored cfg _ {state := {s with activation := s.activation.tick lim now}} h

/-- The same for the loss of a pointing device. -/
theorem cancelPointer_anchored (cfg : Config μ lim α) (s : State μ lim α) (now : Instant)
    (h : s.Anchored) : (cancelPointer cfg s now).state.Anchored :=
  deliver_anchored cfg _ {state := {s with activation := s.activation.tick lim now}} h

private theorem expired_tame (cfg : Config μ lim α) (s : State μ lim α) :
    Tame (expired cfg s).state s := by
  unfold expired
  split
  · have one : Tame (match context cfg s with
        | none => ({state := s} : Output μ lim α)
        | some ctx => dispatch cfg ctx s (Grab.finish s.grab)).state s := by
      split
      · exact .rfl
      · rename_i ctx _
        have h := dispatch_tame cfg ctx s (Grab.finish s.grab)
        refine ⟨h.1,fun g held => ?_,h.2.2⟩
        have none := h.free (show (Grab.finish s.grab).state = none by cases s.grab <;> rfl)
        rw [none] at held
        cases held
    exact ⟨one.1,fun _ h => absurd h (Option.some_ne_none _).symm,one.2.2⟩
  · exact .rfl

private theorem clock_tame (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) :
    Tame (clock cfg s now).state {s with activation := s.activation.tick lim now} := by
  have one := (advance_tame cfg (expired cfg {s with activation := s.activation.tick lim now}).state
    (.tick (s.activation.tick lim now).now)).trans (expired_tame ..)
  unfold clock
  dsimp only [merge]
  split <;> exact one

/-- The same for the passing of time. -/
theorem clock_anchored (cfg : Config μ lim α) (s : State μ lim α) (now : Instant)
    (h : s.Anchored) : (clock cfg s now).state.Anchored :=
  (clock_tame cfg s now).anchored h

/-- The same for a requested change of the focus. -/
theorem requestFocus_anchored (cfg : Config μ lim α) (s : State μ lim α) (id : NodeId)
    (h : s.Anchored) : (requestFocus cfg s id).state.Anchored := (focusAt_tame ..).anchored h

/-- A change of the scale ends every grab. -/
theorem rescale_anchored (cfg : Config μ lim α) (s : State μ lim α) (ratio : Rat) :
    (rescale cfg s ratio).state.Anchored := fun _ held => by cases held

/-- Nothing is left of the grab or of the tree of a closed window. -/
theorem close_anchored (cfg : Config μ lim α) (s : State μ lim α) :
    (close cfg s).state.Anchored := fun _ held => by cases held

/-- After a presentation the tree is the new one and the owner of a grab is a view of it, whatever
was there before. So no shape comes from an older tree. -/
theorem present_anchored (cfg : Config μ lim α) (s : State μ lim α) (now : Instant)
    (root : LaidOut μ lim) :
    (present cfg s now root fresh).state.root = some root ∧ (present cfg s now root fresh).state.Anchored := by
  refine ⟨rfl,fun g held => ⟨root,rfl,?_⟩⟩
  simp only [present,merge] at held
  split at held
  · cases hs : s.grab <;> rw [hs] at held <;> cases held
  · exact HitTarget.route_mem (Grab.repair_target _ _ g held)

/-! ## The view that follows a pinch (Plan.md §4.6 H-3, H-4; issue #45) -/

/-- What one operation does for the view that follows a pinch: it is told `ds`, in this order and
among other messages, and these continue its history. -/
def Follows (s : State μ lim α) (out : Output μ lim α) : Prop :=
  ∃ ds : List (Magnify.Delivery μ lim), Magnify.Told (Magnify.owner s.pinch) ds (Magnify.owner out.state.pinch) ∧
    (Magnify.messages ds).Sublist out.messages

/-- A view follows a pinch only while the validator has it open. Every operation keeps this. -/
def State.Followed (s : State μ lim α) : Prop :=
  s.pinch.isSome = true → s.stream.pinch.isSome = true

private theorem Follows.same {s : State μ lim α} {out : Output μ lim α}
    (h : out.state.pinch = s.pinch) : Follows s out := ⟨[],by rw [h]; exact .nil _,List.nil_sublist _⟩

private theorem plain_messages (xs : List μ) : (plain xs).map Prod.fst = xs := by
  simp [plain,Function.comp_def]

private theorem lose_pinch (cfg : Config μ lim α) (s : State μ lim α) :
    (lose cfg s).state.pinch = s.pinch := by
  unfold lose
  simp only [merge]
  refine (track_tame ..).pinch.trans ((cancel_tame ..).pinch.trans ?_)
  split
  · exact .refl _
  · exact (dispatch_tame ..).pinch

private theorem reset_follows (cfg : Config μ lim α) (s : State μ lim α) :
    (reset cfg s).state.pinch = none ∧ Follows s (reset cfg s) := by
  have none : (reset cfg s).state.pinch = none := lose_pinch ..
  refine ⟨none,Magnify.finish s.pinch,?_,?_⟩
  · rw [none]
    exact Magnify.finish_told _
  · simp only [Output.messages,reset,merge,endPinch,List.map_append,plain_messages]
    exact List.sublist_append_left ..

private theorem pointer_pinch (cfg : Config μ lim α) (s : State μ lim α) (e : Event) :
    (pointer cfg s e).state.pinch = s.pinch := by
  unfold pointer
  dsimp only
  split
  · exact (track_tame ..).pinch
  · simp only [merge]
    refine (hover_tame ..).pinch.trans ?_
    have either (c : Prop) [Decidable c] (a b : Output μ lim α) (l : a.state.pinch = s.pinch)
        (r : b.state.pinch = s.pinch) : (if c then a else b).state.pinch = s.pinch := by
      split <;> assumption
    exact either _ _ _ ((focusAt_tame ..).pinch.trans (track_tame ..).pinch)
      ((dispatch_tame ..).pinch.trans (track_tame ..).pinch)

private theorem routeEvent_pinch (cfg : Config μ lim α) (s : State μ lim α) (e : Event)
    (live : e.raw.resets = false) (other : ∀ m, e.raw ≠ .magnify m) :
    (routeEvent cfg s e).state.pinch = s.pinch := by
  unfold routeEvent
  rw [live]
  simp only [Bool.false_eq_true,↓reduceIte]
  split
  · exact pointer_pinch cfg s e
  · exact pointer_pinch cfg s e
  · exact absurd (by assumption) (other _)
  · split
    · rfl
    · have multi := (multiline_tame cfg s e none).pinch
      split
      · exact multi
      · refine Eq.trans ?_ multi
        unfold physical
        repeat' split
        all_goals first
          | rfl
          | exact (keys_tame ..).pinch
          | exact (changed_tame ..).pinch
  · repeat' split
    all_goals first
      | rfl
      | exact (multiline_tame ..).pinch
      | exact (changed_tame ..).pinch
  · rfl

private theorem magnify_follows (cfg : Config μ lim α) (s : State μ lim α) (m : MagnifyEvent) :
    Follows s (magnify cfg s m) := by
  refine ⟨_,Magnify.step_told (magnifyTarget cfg s) s.pinch m,?_⟩
  simp only [Output.messages,magnify,plain_messages]
  exact List.Sublist.refl _

private theorem routeEvent_follows (cfg : Config μ lim α) (s : State μ lim α) (e : Event) :
    Follows s (routeEvent cfg s e) := by
  cases lost : e.raw.resets with
  | true => simpa only [routeEvent,lost,↓reduceIte] using (reset_follows cfg s).2
  | false =>
    by_cases other : ∀ m, e.raw ≠ .magnify m
    · exact .same (routeEvent_pinch cfg s e lost other)
    · obtain ⟨raw,y⟩ := e
      cases raw with
      | magnify m => simpa [routeEvent,RawEvent.resets] using magnify_follows cfg s m
      | _ => exact absurd (by simp) other

private theorem receive_same (cfg : Config μ lim α) (s : State μ lim α) (e : Event) :
    ∃ t ms, (receive cfg s e).state = (routeEvent cfg {s with transfer := t} e).state ∧
      (receive cfg s e).emissions = ms ++ (routeEvent cfg {s with transfer := t} e).emissions := by
  simp only [receive,Id.run,pure]
  split
  · exact ⟨s.transfer,[],rfl,rfl⟩
  · split
    · exact ⟨_,_,rfl,rfl⟩
    · exact ⟨none,[],rfl,rfl⟩

private theorem receive_follows (cfg : Config μ lim α) (s : State μ lim α) (e : Event) :
    Follows s (receive cfg s e) := by
  obtain ⟨t,ms,state,emitted⟩ := receive_same cfg s e
  obtain ⟨ds,told,sub⟩ := routeEvent_follows cfg {s with transfer := t} e
  refine ⟨ds,by rw [state]; exact told,?_⟩
  simp only [Output.messages,emitted,List.map_append] at sub ⊢
  exact sub.trans (List.sublist_append_right ..)

-- After one event a view follows only what the validator still has open.
private theorem receive_open (cfg : Config μ lim α) (s : State μ lim α) (e : Event)
    (v : Validator.State) (h : s.pinch.isSome = true → v.pinch.isSome = true) :
    (receive cfg s e).state.pinch.isSome = true → (v.advance e).pinch.isSome = true := by
  obtain ⟨raw,y⟩ := e
  cases raw with
  | magnify m =>
    obtain ⟨t,eq⟩ := receive_magnify cfg s m y
    rw [eq]
    intro some
    have going := Magnify.step_open _ _ m some
    simp [Validator.State.advance,going]
  | pointer p =>
    obtain ⟨t,_,state,_⟩ := receive_same cfg s ⟨.pointer p,y⟩
    rw [state,routeEvent_pinch _ _ _ rfl (by simp)]
    intro some
    have := h some
    obtain ⟨a,_,_,_⟩ := p
    cases a <;> cases y <;> exact this
  | window w =>
    obtain ⟨t,_,state,_⟩ := receive_same cfg s ⟨.window w,y⟩
    rw [state]
    cases lost : (RawEvent.window w).resets with
    | true =>
      simp only [routeEvent,lost,↓reduceIte,(reset_follows ..).1]
      exact nofun
    | false =>
      rw [routeEvent_pinch _ _ _ lost (by simp)]
      exact h
  | _ =>
    obtain ⟨t,_,state,_⟩ := receive_same cfg s _
    rw [state,routeEvent_pinch _ _ _ rfl (by simp)]
    exact h

private theorem answer_follows (cfg : Config μ lim α) (token : Option UserActivation) (s : State μ lim α)
    (e : Event) : Follows s (answer cfg token s e) := by
  rcases answer_cases cfg token s e with eq | ⟨_,_,_,_,_,live,eq⟩
  · rw [eq]; exact receive_follows cfg s e
  · rw [eq]; exact .same (fieldAnswer_tame _ _ _ _ _ _ live).pinch

private theorem answer_open (cfg : Config μ lim α) (token : Option UserActivation) (s : State μ lim α)
    (e : Event) (v : Validator.State) (h : s.pinch.isSome = true → v.pinch.isSome = true) :
    (answer cfg token s e).state.pinch.isSome = true → (v.advance e).pinch.isSome = true := by
  rcases answer_cases cfg token s e with eq | ⟨_,_,_,rfl,_,live,eq⟩
  · rw [eq]; exact receive_open cfg s e v h
  · rw [eq,(fieldAnswer_tame _ _ _ _ _ _ live).pinch]; exact h

private theorem deliver_follows (cfg : Config μ lim α) (es : List Event) (o : Output μ lim α) :
    let out := es.foldl (deliver cfg) o
    ∃ (ds : List (Magnify.Delivery μ lim)) (new : List (μ × Option Animation)),
      Magnify.Told (Magnify.owner o.state.pinch) ds (Magnify.owner out.state.pinch) ∧
      out.emissions = new.reverse ++ o.emissions ∧ (Magnify.messages ds).Sublist (new.map Prod.fst) := by
  induction es generalizing o with
  | nil => exact ⟨[],[],.nil _,rfl,List.nil_sublist _⟩
  | cons e es ih =>
    obtain ⟨ds,told,sub⟩ :=
      answer_follows (cfg.during (o.state.activation.observe e).2) (o.state.activation.observe e).2 o.state e
    obtain ⟨rest,new,after,eq,more⟩ := ih (deliver cfg o e)
    refine ⟨ds ++ rest,(answer (cfg.during (o.state.activation.observe e).2) (o.state.activation.observe e).2
      o.state e).emissions ++
      plain (subscribed cfg.subscriptions e (o.state.activation.observe e).2) ++ new,
      told.append after,?_,?_⟩
    · rw [List.foldl_cons,eq]
      simp [deliver,List.reverseAux_eq]
    · simp only [Magnify.messages,List.filterMap_append,List.map_append]
      exact (sub.trans (List.sublist_append_left ..)).append more

private theorem deliver_open (cfg : Config μ lim α) (es : List Event) (o : Output μ lim α)
    (v : Validator.State) (h : o.state.pinch.isSome = true → v.pinch.isSome = true) :
    (es.foldl (deliver cfg) o).state.pinch.isSome = true →
      (es.foldl Validator.State.advance v).pinch.isSome = true := by
  induction es generalizing o v with
  | nil => exact h
  | cons e es ih => exact ih _ _ (answer_open (cfg.during _) _ o.state e v h)

/-- Input continues the history of the view that follows a pinch, whatever else it does. -/
theorem batch_follows (cfg : Config μ lim α) (s : State μ lim α) (now : Instant)
    (raw : List RawEvent) : Follows s (batch cfg s now raw) := by
  obtain ⟨ds,new,told,eq,sub⟩ := deliver_follows cfg (Validator.run lim s.stream raw).events
    {state := {s with activation := s.activation.tick lim now}}
  refine ⟨ds,told,?_⟩
  simpa [Output.messages,batch,eq] using sub

/-- After any input a view follows a pinch only if the stream has it open. -/
theorem batch_followed (cfg : Config μ lim α) (s : State μ lim α) (now : Instant)
    (raw : List RawEvent) (h : s.Followed) : (batch cfg s now raw).state.Followed := by
  have open' := deliver_open cfg (Validator.run lim s.stream raw).events
    {state := {s with activation := s.activation.tick lim now}} s.stream h
  rw [(Validator.run_valid lim s.stream raw).state] at open'
  exact open'

/-- The loss of a pointing device ends the gesture, and the view is told. -/
theorem cancelPointer_follows (cfg : Config μ lim α) (s : State μ lim α) (now : Instant)
    (h : s.Followed) : (cancelPointer cfg s now).state.pinch = none ∧
      Follows s (cancelPointer cfg s now) := by
  constructor
  · have open' := deliver_open cfg (Validator.repairs lim s.stream)
      {state := {s with activation := s.activation.tick lim now}} s.stream h
    rw [(Validator.repairs_valid lim s.stream).state] at open'
    exact Option.not_isSome_iff_eq_none.mp fun some => by cases open' some
  · obtain ⟨ds,new,told,eq,sub⟩ := deliver_follows cfg (Validator.repairs lim s.stream)
      {state := {s with activation := s.activation.tick lim now}}
    refine ⟨ds,told,?_⟩
    simpa [Output.messages,cancelPointer,eq] using sub

/-- A new presentation keeps the view that follows a pinch, or tells it that the gesture is over. -/
theorem present_follows (cfg : Config μ lim α) (s : State μ lim α) (now : Instant)
    (root : LaidOut μ lim) :
    let ctx : Grab.Context μ lim :=
      {root,session := (Lifecycle.step s.session (some root.source)).1,accept := cfg.accept}
    (present cfg s now root fresh).state.pinch = (Magnify.repair ctx s.pinch).1 ∧
      (present cfg s now root fresh).state.stream = s.stream ∧ Follows s (present cfg s now root fresh) := by
  refine ⟨rfl,?_,_,Magnify.repair_told _ s.pinch,?_⟩
  · have shown (t : State μ lim α) (p : Option Point) (f : Focus.State) (sc : Focus.Scope) (b : Bool) :
        (focusAt {(track cfg t p).state with scope := sc,behind := b} f fresh none true).state.stream = t.stream :=
      (focusAt_tame ..).2.2.2.1.trans (track_tame cfg t p false false none).2.2.2.1
    have fresh (t : State μ lim α) (ctx : Grab.Context μ lim) :
        (refreshContest cfg ctx t).state.stream = t.stream := by
      unfold refreshContest
      split
      · rfl
      · repeat' split
        · exact (cancel_tame ..).2.2.2.1
        · exact (cancel_tame ..).2.2.2.1
        · rfl
    exact (shown ..).trans ((fresh ..).trans (dispatch_tame ..).2.2.2.1)
  · simp only [Output.messages,present,List.map_append,plain_messages]
    exact (List.sublist_append_left ..).trans (List.sublist_append_left ..)

/-- A change of the scale and the end of the window break the gesture off, and the view is told. -/
theorem ended_follows (cfg : Config μ lim α) (s : State μ lim α) (ratio : Rat) :
    ((rescale cfg s ratio).state.pinch = none ∧ Follows s (rescale cfg s ratio)) ∧
      (close cfg s).state.pinch = none ∧ Follows s (close cfg s) := by
  refine ⟨?_,rfl,?_⟩
  · have none : (rescale cfg s ratio).state.pinch = none := by
      simp only [rescale,merge]
      refine (cancel_tame ..).pinch.trans ?_
      split
      · rfl
      · exact (dispatch_tame ..).pinch
    refine ⟨none,Magnify.finish s.pinch,by rw [none]; exact Magnify.finish_told _,?_⟩
    simp only [Output.messages,rescale,merge,endPinch,List.map_append,plain_messages]
    exact List.sublist_append_left ..
  · obtain ⟨ds,told,sub⟩ := (reset_follows cfg s).2
    rw [(reset_follows cfg s).1] at told
    refine ⟨ds,told,?_⟩
    simp only [Output.messages,close,List.map_append] at sub ⊢
    exact sub.trans (List.sublist_append_left ..)

/-- Time and a request for the focus have nothing to do with a pinch. -/
theorem idle_pinch (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) (id : NodeId) :
    (clock cfg s now).state.pinch = s.pinch ∧ (requestFocus cfg s id).state.pinch = s.pinch := by
  constructor
  · exact (clock_tame cfg s now).pinch
  · exact (focusAt_tame ..).pinch

private theorem magnify_events (lim : Limits) (v : Validator.State) (m : MagnifyEvent) :
    ∀ e ∈ (Validator.run lim v [.magnify m]).events, ∃ x, e.raw = .magnify x := by
  intro e mem
  change e ∈ ((Validator.step lim v (.magnify m)).events.reverseAux []).reverse at mem
  obtain ⟨x,clamped⟩ : ∃ x, RawEvent.clamp lim (.magnify m) = .magnify x := ⟨_,rfl⟩
  simp only [List.reverseAux_eq,List.append_nil,List.reverse_reverse,Validator.step,clamped,
    RawEvent.resets,Bool.false_eq_true,↓reduceIte] at mem
  by_cases ok : v.Allows (.magnify x)
  · simp only [ok,↓reduceIte] at mem
    exact ⟨_,by rw [List.mem_singleton.mp mem]⟩
  · simp only [ok,↓reduceIte,Validator.State.refuse,Validator.cancelPinch] at mem
    split at mem
    · rcases List.mem_append.mp mem with mem | mem
      · obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
        exact ⟨_,rfl⟩
      · exact ⟨_,by rw [List.mem_singleton.mp mem]⟩
    · cases mem

/-- An event of a pinch does only this: the machine of `Event/Magnify.lean` runs on the validated
events, and its messages are the only ones. The mouse button, the hovered view, the focus, the scroll
position and the pointer stay as they are, and nothing counts as a user action. -/
theorem native_magnify (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) (m : MagnifyEvent) :
    let out := native cfg s now (.magnify m)
    let r := Magnify.run (magnifyTarget cfg s) s.pinch (out.events.filterMap Event.magnify?)
    out.state.pinch = r.1 ∧ out.messages = Magnify.messages r.2 ∧ out.errors = [] ∧
      out.state.root = s.root ∧ out.state.session = s.session ∧ out.state.grab = s.grab ∧
      out.state.hover = s.hover ∧ out.state.pointer = s.pointer ∧ out.state.focus = s.focus ∧
      out.state.scrollTo = s.scrollTo ∧ out.state.activation = s.activation.tick lim now := by
  have go (es : List Event) (all : ∀ e ∈ es, ∃ x, e.raw = .magnify x) : ∀ o : Output μ lim α,
      o.state.root = s.root → o.state.session = s.session → o.state.grab = s.grab →
      let out := es.foldl (deliver cfg) o
      let r := Magnify.run (magnifyTarget cfg s) o.state.pinch (es.filterMap Event.magnify?)
      out.state.pinch = r.1 ∧ out.emissions = (plain (Magnify.messages r.2)).reverse ++ o.emissions ∧
        out.errors = o.errors ∧ out.state.root = s.root ∧ out.state.session = s.session ∧
        out.state.grab = s.grab ∧ out.state.hover = o.state.hover ∧
        out.state.pointer = o.state.pointer ∧ out.state.focus = o.state.focus ∧
        out.state.scrollTo = o.state.scrollTo ∧ out.state.activation = o.state.activation := by
    induction es with
    | nil => intro o a b c; exact ⟨rfl,rfl,rfl,a,b,c,rfl,rfl,rfl,rfl,rfl⟩
    | cons e es ih =>
      intro o a b c
      obtain ⟨raw,y⟩ := e
      obtain ⟨x,eq⟩ := all _ List.mem_cons_self
      cases eq
      obtain ⟨t,eq⟩ := receive_magnify (cfg.during (o.state.activation.observe ⟨.magnify x,y⟩).2) o.state x y
      have target : magnifyTarget (cfg.during (o.state.activation.observe ⟨.magnify x,y⟩).2)
          {o.state with transfer := t} = magnifyTarget cfg s := by
        funext p
        simp only [magnifyTarget,context,Config.during,a,b,c]
      have mute : subscribed cfg.subscriptions ⟨.magnify x,y⟩
          (o.state.activation.observe ⟨.magnify x,y⟩).2 = [] := by
        have : (o.state.activation.observe ⟨.magnify x,y⟩).2 = none := by
          simp [Activation.State.observe,Activation.genuine]
        rw [this]
        unfold subscribed
        split
        · rfl
        · refine List.filterMap_eq_nil_iff.mpr fun sub _ => ?_
          cases sub <;> rfl
      have ledger : (o.state.activation.observe ⟨.magnify x,y⟩).1 = o.state.activation := by
        simp [Activation.State.observe,Activation.genuine]
      have one : deliver cfg o ⟨.magnify x,y⟩ =
          { state := {o.state with transfer := t
                                   pinch := (Magnify.step (magnifyTarget cfg s) o.state.pinch x).1}
            emissions := (plain (Magnify.messages
              (Magnify.step (magnifyTarget cfg s) o.state.pinch x).2)).reverse ++ o.emissions
            errors := o.errors, clips := o.clips } := by
        simp only [deliver,answer_other _ _ _ _ (show ∀ k, (⟨.magnify x,y⟩ : Event) = ⟨.key k,false⟩ → _ by simp),eq,mute,ledger,magnify,target,List.reverseAux_eq]
        rfl
      obtain ⟨h1,h2,h3,h⟩ := ih (fun e mem => all e (List.mem_cons_of_mem _ mem))
        (deliver cfg o ⟨.magnify x,y⟩) (by rw [one]; exact a) (by rw [one]; exact b)
        (by rw [one]; exact c)
      rw [one] at h1 h2 h3 h
      rw [List.foldl_cons,one]
      refine ⟨h1,h2.trans ?_,h3,h⟩
      simp [Magnify.run,Event.magnify?,Magnify.messages,plain]
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩ :=
    go _ (magnify_events lim s.stream m) {state := {s with activation := s.activation.tick lim now}}
      rfl rfl rfl
  refine ⟨h1,?_,?_,h4,h5,h6,h7,h8,h9,h10,h11⟩
  · simp only [Output.messages,native,batch,h2,List.append_nil,List.reverse_reverse,plain_messages]
  · simp only [native,batch,h3,List.reverse_nil]

/-! ## The token of a chosen command (Plan.md §4.11 C-1, §4.6 H-7) -/

-- With no text field in the way, a key goes to the shortcuts and the focused view.
private theorem key_received (cfg : Config μ lim α) (t : State μ lim α) (k : KeyEvent)
    (still : t.transfer = none) (typed : t.multiline = .empty) (field : t.editor = none)
    (down : k.down = true) (plain' : k.composition = .plain) :
    receive cfg t ⟨.key k,false⟩ = keys cfg t k := by
  have multi : multilineInput cfg t ⟨.key k,false⟩ = (false,{state := t}) := by
    simp [multilineInput,typed,Editors.empty,Editors.isEmpty,Id.run,pure]
  have same : ({t with editor := t.editor.map Editor.endLocal} : State μ lim α) = t := by
    cases t
    cases field
    rfl
  have at' : routeEvent cfg t ⟨.key k,false⟩ = keys cfg t k := by
    simp only [routeEvent,RawEvent.resets,Bool.false_eq_true,↓reduceIte]
    rw [multi]
    simp only [Bool.false_eq_true,↓reduceIte,physical,down,Bool.not_true,plain',beq_self_eq_true]
    exact congrArg (keys cfg · k) same
  simp only [receive,still,Option.isNone_none,↓reduceIte,Id.run,pure]
  exact at'

-- A valid key event reaches the router alone and is told to the observers after it.
private theorem native_key (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) (k : KeyEvent)
    (still : s.transfer = none) (typed : s.multiline = .empty) (field : s.editor = none)
    (down : k.down = true) (plain' : k.composition = .plain) :
    let e : Event := ⟨.key k,false⟩
    let ledger := s.activation.tick lim now
    let token := (ledger.observe e).2
    let r := keys (cfg.during token) {s with activation := ledger} k
    let out := native cfg s now (.key k)
    out.messages = r.messages ++ subscribed cfg.subscriptions e token ∧
      out.state.activation = (ledger.observe e).1 := by
  intro e ledger token r out
  have events : (Validator.run lim s.stream [.key k]).events = [⟨.key k,false⟩] := by
    change ((Validator.step lim s.stream (.key k)).events.reverseAux []).reverse = _
    simp [Validator.step,RawEvent.clamp,RawEvent.resets,Validator.State.Allows]
  have routed : answer (cfg.during token) token {s with activation := ledger} ⟨.key k,false⟩ = r :=
    (answer_other _ _ _ _ fun _ _ => .inr (by
      unfold State.liveField
      simp only [typed,field,Editors.lookup_empty]
      cases focused _ with
      | none => rfl
      | some t => cases h : Lifecycle.owner? s.session t.id <;> simp)).trans
        (key_received _ _ k still typed field down plain')
  have all : out = {
      state := {r.state with activation := (ledger.observe e).1,session := s.session,
                             stream := (Validator.run lim s.stream [.key k]).state}
      events := (Validator.run lim s.stream [.key k]).events
      emissions := ((plain (subscribed cfg.subscriptions e token)).reverseAux
        (r.emissions.reverseAux [])).reverse
      errors := (r.errors.reverseAux []).reverse
      clips := (r.clips.reverseAux []).reverse } := by
    simp only [out,native,batch]
    rw [show ∀ o : Output μ lim α, (Validator.run lim s.stream [.key k]).events.foldl (deliver cfg) o =
      deliver cfg o ⟨.key k,false⟩ from fun o => by rw [events]; rfl]
    exact congrArg (fun o : Output μ lim α => ({
      state := {o.state with activation := (ledger.observe e).1,session := s.session,
                             stream := (Validator.run lim s.stream [.key k]).state}
      events := (Validator.run lim s.stream [.key k]).events
      emissions := ((plain (subscribed cfg.subscriptions e token)).reverseAux
        (o.emissions.reverseAux [])).reverse
      errors := (o.errors.reverseAux []).reverse
      clips := (o.clips.reverseAux []).reverse } : Output μ lim α)) routed
  rw [all]
  refine ⟨?_,rfl⟩
  simp [Output.messages,plain,List.reverseAux_eq,Function.comp_def]

private theorem keys_shortcut (cfg : Config μ lim α) (t : State μ lim α) (k : KeyEvent)
    (field : t.editor = none) (down : k.down = true) (b : Shortcut.Binding μ)
    (won : Shortcut.resolve cfg.shortcuts (scopes (focused t)) k = some b) :
    (keys cfg t k).messages = [b.message] := by
  unfold keys
  simp only [down,↓reduceIte,field,Option.bind_none,Option.map_none,Shortcut.route,won]
  rfl

private theorem keys_widget (cfg : Config μ lim α) (t : State μ lim α) (k : KeyEvent)
    (field : t.editor = none) (down : k.down = true) (press : k.logical = .enter ∨ k.logical = .space)
    (n : HitTarget μ lim) (here : focused t = some n) (ordinary : cfg.secure n.id = false)
    (lost : Shortcut.resolve cfg.shortcuts (scopes (some n)) k = none) (m : μ) (a : Option Animation)
    (reply : cfg.keyReply n k = some ⟨some m,true,a⟩) : (keys cfg t k).messages = [m] := by
  have noTab : tab t k = false := by rcases press with p | p <;> simp [tab,p]
  unfold keys
  simp [down,field,Shortcut.route,here,lost,noTab,Thunk.get,ordinary,reply,Output.messages,
    EventDispatch.Reply.emission,guard]

/-- The message that a tap on this view sends for a token, if its handler has the message `m`. -/
def Config.told (cfg : Config μ lim α) (token : Option UserActivation) (t : HitTarget μ lim) (m : μ) : μ :=
  chosen token (t.node.source.props.command.bind cfg.commands.activated.find) m

-- What the handlers of an event see in place of the view.
private theorem tellRow_seen (cfg : Config μ lim α) (token : UserActivation) (t : HitTarget μ lim) (m : μ)
    (tap : t.handlers.onTap = some m) :
    let n := tellRow (some token) cfg.commands.activated t.node
    n.id = t.node.id ∧ n.source.handlers.onTap = some (cfg.told (some token) t m) ∧
      n.source.props.tapAnimation = t.node.source.props.tapAnimation := by
  have tap : t.node.source.handlers.onTap = some m := tap
  dsimp only
  unfold tellRow Config.told
  split
  · rename_i no
    exact ⟨rfl,by simp [no,tap,chosen],rfl⟩
  · rename_i ref eq
    exact ⟨rfl,by simp [eq,tap],rfl⟩

private theorem during_reply (cfg : Config μ lim α) (token : Option UserActivation) (t : HitTarget μ lim)
    (k : KeyEvent) (ok : EventDispatch.soundPath t) (default : cfg.keyReply = EventDispatch.widgetReply)
    (down : k.down = true) (first : k.repeat = false)
    (bare : k.modifiers.shift = false ∧ k.modifiers.control = false ∧ k.modifiers.alt = false ∧
      k.modifiers.meta = false)
    (press : k.logical = .enter ∨ k.logical = .space) (m : μ) (tap : t.handlers.onTap = some m) :
    (cfg.during token).keyReply t k =
      some ⟨some (cfg.told token t m),true,t.node.source.props.tapAnimation⟩ := by
  have go (n : LaidOut μ lim) (x : μ) (id : n.id = t.node.id) (tap : n.source.handlers.onTap = some x) :
      EventDispatch.widgetReply {t with node := n} k =
        some ⟨some x,true,n.source.props.tapAnimation⟩ := by
    refine (EventDispatch.target_emission {t with node := n} (.input ⟨.key k,false⟩) _ _ ?_ ?_).2
    · simpa [EventDispatch.soundPath,EventDispatch.plan,HitTarget.path,EventDispatch.Slot.key,id,
        Function.comp_def] using ok
    · rcases press with p | p <;> simp [EventDispatch.controls,HitTarget.id,down,first,bare,p,tap]
  cases token with
  | none =>
    simp only [Config.during,default]
    exact go t.node m rfl tap
  | some x =>
    obtain ⟨id,told,anim⟩ := tellRow_seen cfg x t m tap
    simp only [Config.during,default]
    rw [go _ _ id told,anim]

/-- What a tap on the target sends in the pointer path: one message, for the token of the event. -/
theorem during_tap (cfg : Config μ lim α) (token : Option UserActivation) (t : HitTarget μ lim)
    (ok : EventDispatch.soundPath t) (default : cfg.handler = EventDispatch.controls) (b : UInt8)
    (p : PointerEvent) (m : μ) (tap : t.handlers.onTap = some m) :
    EventDispatch.emissions (EventDispatch.run t (.up b p true) (cfg.during token).handler) =
      [(cfg.told token t m,t.node.source.props.tapAnimation)] := by
  cases token with
  | none =>
    simp only [Config.during,default]
    exact (EventDispatch.target_emission t _ m _ ok
      (by simp [EventDispatch.controls,show t.node.source.handlers.onTap = some m from tap])).1
  | some x =>
    obtain ⟨_,told,anim⟩ := tellRow_seen cfg x t m tap
    refine (EventDispatch.handler_emission t _ _ _ _ ok (fun _ => ?_) ?_).1
    · simp [Config.during,default,EventDispatch.controls]
    · simp [Config.during,default,EventDispatch.controls,told,anim]

/-- A key press outside a text field that a shortcut takes. Its message comes from the table for the
token of this very event, and then the observers hear the event. -/
theorem native_shortcut (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) (k : KeyEvent)
    (still : s.transfer = none) (typed : s.multiline = .empty) (field : s.editor = none)
    (down : k.down = true) (plain' : k.composition = .plain) (b : Shortcut.Binding μ) :
    let e : Event := ⟨.key k,false⟩
    let ledger := s.activation.tick lim now
    let token := (ledger.observe e).2
    let out := native cfg s now (.key k)
    Shortcut.resolve (cfg.during token).shortcuts (scopes (focused s)) k = some b →
      out.messages = b.message :: subscribed cfg.subscriptions e token ∧
      out.state.activation = (ledger.observe e).1 := by
  intro e ledger token out won
  obtain ⟨sent,kept⟩ := native_key cfg s now k still typed field down plain'
  refine ⟨sent.trans ?_,kept⟩
  exact congrArg (· ++ subscribed cfg.subscriptions e token)
    (keys_shortcut (cfg.during token) {s with activation := ledger} k field down b won)

/-- Enter or Space on the focused view, if no shortcut takes the key. The tap handler answers, with the
message for the token of this very event if the view stands for a command. -/
theorem native_widget (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) (k : KeyEvent)
    (still : s.transfer = none) (typed : s.multiline = .empty) (field : s.editor = none)
    (down : k.down = true) (plain' : k.composition = .plain) (first : k.repeat = false)
    (bare : k.modifiers.shift = false ∧ k.modifiers.control = false ∧ k.modifiers.alt = false ∧
      k.modifiers.meta = false)
    (press : k.logical = .enter ∨ k.logical = .space)
    (t : HitTarget μ lim) (here : focused s = some t) (ordinary : cfg.secure t.id = false)
    (default : cfg.keyReply = EventDispatch.widgetReply) (m : μ) (tap : t.handlers.onTap = some m) :
    let e : Event := ⟨.key k,false⟩
    let ledger := s.activation.tick lim now
    let token := (ledger.observe e).2
    let out := native cfg s now (.key k)
    Shortcut.resolve (cfg.during token).shortcuts (scopes (some t)) k = none →
      out.messages = cfg.told token t m :: subscribed cfg.subscriptions e token ∧
      out.state.activation = (ledger.observe e).1 := by
  intro e ledger token out lost
  obtain ⟨sent,kept⟩ := native_key cfg s now k still typed field down plain'
  refine ⟨sent.trans ?_,kept⟩
  have ok : EventDispatch.soundPath t = true := by
    simp only [focused,bind,Option.bind_eq_some_iff] at here
    obtain ⟨_,_,_,_,found⟩ := here
    have := List.find?_some found
    simp only [Bool.and_eq_true] at this
    exact this.2
  rw [keys_widget (cfg.during token) {s with activation := ledger} k field down press t here ordinary
    lost _ _ (during_reply cfg token t k ok default down first bare press m tap)]
  rfl

private theorem delivery_tap (cfg : Config μ lim α) (ctx : Grab.Context μ lim) (s : State μ lim α)
    (r : Grab.Recipient μ lim) (b : UInt8) (p : PointerEvent) (free : s.contest = none)
    (unclaimed : s.dragClaim = none) (x : μ × Option Animation)
    (sent : EventDispatch.emissions (calls cfg cmd ⟨r,.up b p true⟩) = [x]) :
    x ∈ (delivery cfg ctx s ⟨r,.up b p true⟩ cmd).emissions := by
  have still (i : Arena.Input) : advance cfg s i = {state := s} := by simp [advance,free]
  have told (t : State μ lim α) : x ∈ (notify cfg t ⟨r,.up b p true⟩ cmd).emissions := by
    unfold notify
    simp only [sent]
    split
    · exact List.mem_singleton_self _
    · split
      all_goals first
        | (rename_i other; cases other; done)
        | simp [merge]
  simp only [delivery,still,free,unclaimed,Option.isSome_none,Option.any_none,Bool.or_self,Bool.not_false,
    Bool.and_true,Option.filter_none,merge]
  exact List.mem_append_right _ (told _)

/-- **What the click of a protected view sends**: the message that it had at the press, for the token of the release. -/
theorem calls_pressed (cfg : Config μ lim α) (token : Option UserActivation) (command : Option (UserActivation → μ))
    (r : Grab.Recipient μ lim) (g : Grab.Press μ) (held : r.press = some g)
    (default : cfg.handler = EventDispatch.controls) (b : UInt8) (p : PointerEvent) (tap : Bool) :
    EventDispatch.emissions (calls (cfg.during token) command ⟨r,.up b p tap⟩) =
      if tap && EventDispatch.soundPath r.target then (g.tap.map fun x => (chosen token command x.1,x.2)).toList else [] := by
  have sound : EventDispatch.soundPath (pinned g command token r.target) = EventDispatch.soundPath r.target := by
    simp [EventDispatch.soundPath,EventDispatch.plan,HitTarget.path,EventDispatch.Slot.key,pinned,LaidOut.id,
      Function.comp_def,List.map_reverse]
  have here : calls (cfg.during token) command ⟨r,.up b p tap⟩ =
      EventDispatch.run (pinned g command token r.target) (.up b p tap) (cfg.during token).handler := by
    unfold calls; rw [held]; rfl
  -- The wrapper of the event changes no view without a command, and the views around have no handler of a tap.
  have seen (slot : EventDispatch.Slot μ lim) (own : slot.node ∈ (pinned g command token r.target).node ::
      (pinned g command token r.target).ancestors) : (cfg.during token).handler (pinned g command token r.target).id
        (.up b p tap) slot = EventDispatch.controls (pinned g command token r.target).id (.up b p tap) slot := by
    cases token with
    | none => simp [Config.during,default]
    | some x =>
      simp only [Config.during,default]
      rcases List.mem_cons.mp own with eq | around
      · have same : tellRow (some x) cfg.commands.activated slot.node = slot.node := by
          unfold tellRow; rw [eq]; rfl
        rw [same]
      · obtain ⟨n,_,eq⟩ := List.mem_map.mp around
        have quiet : (tellRow (some x) cfg.commands.activated slot.node).source.handlers.onTap = none := by
          unfold tellRow; split <;> simp [← eq]
        have none' : slot.node.source.handlers.onTap = none := by rw [← eq]
        have anim : (tellRow (some x) cfg.commands.activated slot.node).source.props = slot.node.source.props := by
          unfold tellRow; split <;> rfl
        cases tap <;> simp [EventDispatch.controls,quiet,none',anim]
  have silent (none' : tap = false ∨ g.tap = none) : EventDispatch.emissions (EventDispatch.run (pinned g command token r.target)
      (.up b p tap) (cfg.during token).handler) = [] := by
    refine List.filterMap_eq_nil_iff.mpr fun c mem => ?_
    obtain ⟨own,eq⟩ := EventDispatch.run_from mem
    rw [eq,seen _ own]
    rcases none' with rfl | none'
    · simp [EventDispatch.controls,EventDispatch.Reply.emission]
    · have nothing : c.slot.node.source.handlers.onTap = none := by
        rcases List.mem_cons.mp own with eq | around
        · simp [eq,pinned,none']
        · obtain ⟨n,_,eq⟩ := List.mem_map.mp around; rw [← eq]
      cases tap <;> cases phase : c.slot.phase <;> simp [EventDispatch.controls,EventDispatch.Reply.emission,nothing,phase]
  rw [here]
  cases ok : EventDispatch.soundPath r.target with
  | false => simp [EventDispatch.run,sound,ok,EventDispatch.emissions]
  | true =>
    cases tap with
    | false => exact silent (.inl rfl)
    | true =>
      cases said : g.tap with
      | none => exact silent (.inr said)
      | some x =>
        refine (EventDispatch.handler_emission _ _ _ (chosen token command x.1) x.2 (by rw [sound]; exact ok) (fun n => ?_) ?_).1
        · cases token <;> simp [Config.during,default,EventDispatch.controls]
        · rw [seen _ (.head _)]
          simp [EventDispatch.controls,pinned,said]

-- `native_tap` for the holder of an approved press too. `sent` says what its handlers answer.
private theorem native_tapped (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) (root : LaidOut μ lim)
    (p q : PointerEvent) (r : Grab.Recipient μ lim) (b : UInt8)
    (shown : s.root = some root) (still : s.transfer = none) (free : s.contest = none)
    (unclaimed : s.dragClaim = none) (up : p.action = .up b) (held : b ∈ s.stream.held)
    (clamped : RawEvent.clamp lim (.pointer p) = .pointer q)
    (x : μ × Option Animation) (answers : EventDispatch.emissions (calls (cfg.during
      ((s.activation.tick lim now).observe ⟨.pointer q,false⟩).2) s.approvedCommand ⟨r,.up b q true⟩) = [x]) :
    let ctx : Grab.Context μ lim := {root,session := s.session,accept := cfg.accept}
    let e : Event := ⟨.pointer q,false⟩
    let ledger := s.activation.tick lim now
    let out := native cfg s now (.pointer p)
    (Grab.step ctx s.grab ledger.now e).deliveries = [⟨r,.up b q true⟩] →
      x.1 ∈ out.messages ∧ out.state.activation = (ledger.observe e).1 := by
  intro ctx e ledger out given
  let token := (ledger.observe e).2
  have action : q.action = .up b := by
    simp only [RawEvent.clamp,RawEvent.pointer.injEq] at clamped
    rw [← clamped]
    exact up
  have allows : s.stream.Allows (.pointer q) := by
    simp only [Validator.State.Allows,action]
    exact held
  have events : (Validator.run lim s.stream [.pointer p]).events = [⟨.pointer q,false⟩] := by
    change ((Validator.step lim s.stream (.pointer p)).events.reverseAux []).reverse = _
    simp [Validator.step,clamped,RawEvent.resets,allows]
  have routed : x ∈
      (receive (cfg.during token) {s with activation := ledger} e).emissions := by
    have at' (t : State μ lim α) (hr : t.root = some root) (hg : t.grab = s.grab)
        (hs : t.session = s.session) (ha : t.activation = ledger) (hc : t.contest = none)
        (hd : t.dragClaim = none)
        (hv : t.approvedCommand = s.approvedCommand) : x ∈
          (pointer (cfg.during token) t e).emissions := by
      have here : context (cfg.during token) t = some ctx := by simp [context,hr,hs,ctx,Config.during]
      unfold pointer
      dsimp only [e]
      generalize same : track (cfg.during token) t _ _ _ _ = o
      obtain ⟨g,y,w,z,tracked⟩ : ∃ g y w z,
          o.state = {t with gate := g,pointer := y,hover := w,hoverArena := z} := by
        rw [← same]
        simp only [track,here]
        obtain ⟨_,_,h⟩ := hover_state (cfg.during token) _ _ _ _ _
        exact ⟨_,_,_,_,h⟩
      obtain ⟨_,_,_,_⟩ := o
      cases tracked
      have there : context (cfg.during token)
        {t with gate := g,pointer := y,hover := w,hoverArena := z} = some ctx := here
      simp only [there,merge]
      rw [ite_eq_right (by
        split
        · rename_i c
          cases c
          cases action
        · simp)]
      refine List.mem_append_right _ (List.mem_append_left _ ?_)
      have deliveries : (Grab.step ctx t.grab t.activation.now ⟨.pointer q,false⟩).deliveries =
          [⟨r,.up b q true⟩] := by rw [hg,ha]; exact given
      simp only [dispatch,deliveries,List.foldl_cons,List.foldl_nil,merge,List.nil_append]
      exact delivery_tap _ ctx _ r b q (by exact hc) (by exact hd) _
        (by rw [hv]; exact answers)
    simp only [receive,still,Option.isNone_none,↓reduceIte,Id.run,pure,routeEvent,e,RawEvent.resets,
      Bool.false_eq_true]
    exact at' _ shown rfl rfl rfl free unclaimed rfl
  have sent : out.emissions = (receive (cfg.during token) {s with activation := ledger} e).emissions ++
      plain (subscribed cfg.subscriptions e token) := by
    simp only [out,native,batch]
    rw [show ∀ o : Output μ lim α, (Validator.run lim s.stream [.pointer p]).events.foldl (deliver cfg) o =
      deliver cfg o ⟨.pointer q,false⟩ from fun o => by rw [events]; rfl]
    simp only [deliver,List.reverseAux_eq,List.append_nil,List.reverse_append,List.reverse_reverse]
    rfl
  refine ⟨?_,?_⟩
  · unfold Output.messages
    rw [sent]
    exact List.mem_map.mpr ⟨_,List.mem_append_left _ routed,rfl⟩
  · have := (batch_state cfg s now [.pointer p]).2.2
    simp only [batch,events,List.foldl_cons,List.foldl_nil] at this
    simp only [out,native,batch]
    rw [show ∀ o : Output μ lim α, (Validator.run lim s.stream [.pointer p]).events.foldl (deliver cfg) o =
      deliver cfg o ⟨.pointer q,false⟩ from fun o => by rw [events]; rfl]
    rfl

/-- The release of the button on the view that the press chose, if nothing was kept from the press (the view is not
protected). If the grab machine reports a tap, and no drag and no gesture recognizer has claimed the press, the tap handler
answers with the message for the token of this very release. -/
theorem native_tap (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) (root : LaidOut μ lim)
    (p q : PointerEvent) (r : Grab.Recipient μ lim) (b : UInt8)
    (shown : s.root = some root) (still : s.transfer = none) (free : s.contest = none)
    (unclaimed : s.dragClaim = none) (up : p.action = .up b) (held : b ∈ s.stream.held)
    (clamped : RawEvent.clamp lim (.pointer p) = .pointer q)
    (ok : EventDispatch.soundPath r.target) (default : cfg.handler = EventDispatch.controls) (m : μ)
    (tap : r.target.handlers.onTap = some m) (plainly : r.press = none) :
    let ctx : Grab.Context μ lim := {root,session := s.session,accept := cfg.accept}
    let e : Event := ⟨.pointer q,false⟩
    let ledger := s.activation.tick lim now
    let token := (ledger.observe e).2
    let out := native cfg s now (.pointer p)
    (Grab.step ctx s.grab ledger.now e).deliveries = [⟨r,.up b q true⟩] →
      cfg.told token r.target m ∈ out.messages ∧ out.state.activation = (ledger.observe e).1 :=
  native_tapped cfg s now root p q r b shown still free unclaimed up held clamped _ (by
    have same (c : Config μ lim α) f : calls c f ⟨r,.up b q true⟩ = EventDispatch.run r.target (.up b q true) c.handler := by
      unfold calls; rw [plainly]; rfl
    rw [same]
    exact during_tap cfg _ r.target ok default b q m tap)

/-- The configuration without `Command.activated`: every command has its ordinary message only. -/
def Config.plain (cfg : Config μ lim α) : Config μ lim α :=
  { cfg with
    activated := {}
    subscriptions := cfg.subscriptions.map fun
      | .commands set => .commands {set with activated := {}}
      | sub => sub }

private theorem plain_commands (cfg : Config μ lim α) :
    cfg.plain.commands = {cfg.commands with activated := {}} := by
  unfold Config.commands Config.plain
  simp only
  induction cfg.subscriptions with
  | nil => rfl
  | cons sub subs ih =>
    cases sub
    case commands => rfl
    all_goals simpa only [List.map_cons,List.findSome?_cons] using ih

private theorem plain_subscribed (cfg : Config μ lim α) (e : Event) (token : Option UserActivation) :
    subscribed cfg.plain.subscriptions e token = subscribed cfg.subscriptions e token := by
  unfold subscribed Config.plain
  split
  · rfl
  · simp only [List.filterMap_map]
    refine congrArg (List.filterMap · cfg.subscriptions) (funext fun sub => ?_)
    cases sub <;> rfl

private theorem during_none (cfg : Config μ lim α) : cfg.during none = cfg.plain.during none := by
  unfold Config.during
  rw [plain_commands]
  rfl

-- No command of the set takes a token.
private def Silent (a : ChosenCommands μ) : Prop := (∀ f ∈ a.keys, f = none) ∧ ∀ ref, a.find ref = none

private theorem tellKeys_silent (x : UserActivation) (bs : List (Shortcut.Binding μ)) :
    ∀ fs : List (Option (UserActivation → μ)), (∀ f ∈ fs, f = none) → tellKeys (some x) bs fs = bs := by
  induction bs with
  | nil => intro fs _; cases fs <;> rfl
  | cons b bs ih =>
    intro fs h
    cases fs with
    | nil => rfl
    | cons f fs =>
      rw [tellKeys,h f List.mem_cons_self,ih fs fun f m => h f (List.mem_cons_of_mem _ m)]
      rfl

private theorem tellRow_silent (x : UserActivation) (a : ChosenCommands μ) (h : ∀ ref, a.find ref = none) :
    (tellRow (some x) a : LaidOut μ lim → LaidOut μ lim) = tellRow (some x) {} := by
  funext n
  unfold tellRow
  split
  · rfl
  · rw [h]
    rfl

private theorem during_silent (cfg : Config μ lim α) (h : Silent cfg.commands.activated)
    (token : Option UserActivation) : cfg.during token = cfg.plain.during token := by
  cases token with
  | none => exact during_none cfg
  | some x =>
    unfold Config.during
    rw [plain_commands]
    dsimp only
    rw [tellKeys_silent x _ _ h.1,tellKeys_silent x _ [] (by simp),tellRow_silent x _ h.2]
    simp only [h.2]
    rfl

private theorem deliver_plain (cfg : Config μ lim α) (o : Output μ lim α) (e : Event)
    (h : Activation.genuine e = false ∨ Silent cfg.commands.activated) :
    deliver cfg o e = deliver cfg.plain o e := by
  have same : cfg.during (o.state.activation.observe e).2 =
      cfg.plain.during (o.state.activation.observe e).2 := by
    rcases h with h | h
    · rw [show (o.state.activation.observe e).2 = none by simp [Activation.State.observe,h]]
      exact during_none cfg
    · exact during_silent cfg h _
  have body (c : Config μ lim α) : deliver c o e =
      (fun (r : Output μ lim α) (told : List μ) => ({
        state := {r.state with activation := (o.state.activation.observe e).1,session := o.state.session}
        emissions := (plain told).reverseAux (r.emissions.reverseAux o.emissions)
        errors := r.errors.reverseAux o.errors
        clips := r.clips.reverseAux o.clips } : Output μ lim α))
      (answer (c.during (o.state.activation.observe e).2) (o.state.activation.observe e).2 o.state e)
      (subscribed c.subscriptions e (o.state.activation.observe e).2) := rfl
  rw [body,body,← same,plain_subscribed]

private theorem folded_plain (cfg : Config μ lim α) (es : List Event)
    (h : (∀ e ∈ es, Activation.genuine e = false) ∨ Silent cfg.commands.activated) :
    ∀ o, es.foldl (deliver cfg) o = es.foldl (deliver cfg.plain) o := by
  induction es with
  | nil => intro o; rw [List.foldl_nil,List.foldl_nil]
  | cons e es ih =>
    intro o
    rw [List.foldl_cons,List.foldl_cons,deliver_plain cfg o e (h.imp_left fun h => h e List.mem_cons_self),
      ih (h.imp_left fun h x m => h x (List.mem_cons_of_mem _ m))]

private def finished (b : Validator.Batch) (o : Output μ lim α) : Output μ lim α :=
  { state := {o.state with stream := b.state}, events := b.events
    emissions := o.emissions.reverse, errors := o.errors.reverse, clips := o.clips.reverse }

private theorem batch_body (c : Config μ lim α) (s : State μ lim α) (now : Instant) (raw : List RawEvent) :
    batch c s now raw = finished (Validator.run lim s.stream raw)
      ((Validator.run lim s.stream raw).events.foldl (deliver c)
        {state := {s with activation := s.activation.tick lim now}}) := by
  unfold batch finished
  rfl

private theorem batch_events (c : Config μ lim α) (s : State μ lim α) (now : Instant) (raw : List RawEvent) :
    (batch c s now raw).events = (Validator.run lim s.stream raw).events := by
  rw [batch_body]
  rfl

/-- `Command.activated` changes nothing in a batch if no event has a token, or no command has it. -/
theorem batch_plain (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) (raw : List RawEvent)
    (quiet : (∀ e ∈ (batch cfg s now raw).events, Activation.genuine e = false) ∨
      (∀ f ∈ cfg.commands.activated.keys, f = none) ∧ ∀ ref, cfg.commands.activated.find ref = none) :
    batch cfg s now raw = batch cfg.plain s now raw := by
  rw [batch_events] at quiet
  rw [batch_body,batch_body,folded_plain cfg _ quiet]

/-! ## Copy, cut and paste: what the clipboard keys do, and that nothing else changed

The statements are in `Spec/Security/FieldClipboard.lean`. -/

private theorem plain_mem (raw : RawEvent) (s : Validator.State) (e : Event)
    (h : e ∈ (Validator.run lim s [raw]).events) (k : KeyEvent) (key : e.raw = .key k) : raw = .key k := by
  change e ∈ ((Validator.step lim s raw).events.reverseAux []).reverse at h
  simp only [List.reverseAux_eq,List.append_nil,List.reverse_reverse] at h
  have clamped (same : raw.clamp lim = .key k) : raw = .key k := by
    unfold RawEvent.clamp at same
    split at same <;> first | exact same | cases same
  have pinch : ∀ x ∈ Validator.cancelPinch lim s, x.raw ≠ .key k := by
    intro x hx
    simp only [Validator.cancelPinch,List.mem_map] at hx
    obtain ⟨_,_,rfl⟩ := hx
    simp [RawEvent.clamp]
  have repaired : ∀ x ∈ Validator.repairs lim s, x.raw ≠ .key k := by
    intro x hx
    simp only [Validator.repairs,List.mem_append,List.mem_map] at hx
    rcases hx with (hx | ⟨_,_,rfl⟩) | hx
    · exact pinch x hx
    · simp [Validator.repair,RawEvent.clamp]
    · split at hx
      · cases List.mem_singleton.mp hx
        simp [Validator.repair,RawEvent.clamp]
      · cases hx
  have either (xs : List Event) (all : ∀ x ∈ xs, x.raw ≠ .key k)
      (mem : e ∈ xs ++ [⟨raw.clamp lim,false⟩]) : raw = .key k := by
    rcases List.mem_append.mp mem with m | m
    · exact absurd key (all e m)
    · cases List.mem_singleton.mp m
      exact clamped key
  unfold Validator.step at h
  dsimp only at h
  split at h
  · exact either _ repaired h
  · split at h
    · exact either [] (by simp) h
    · unfold Validator.State.refuse at h
      split at h
      · split at h
        · exact either _ pinch h
        · cases h
      · cases h

-- Nothing but `answer` asks for the clipboard.
private theorem receive_clips (cfg : Config μ lim α) (s : State μ lim α) (e : Event) :
    (receive cfg s e).clips = [] := by
  have hovered (s : State μ lim α) n m y p : (hover cfg s n m y p).clips = [] := by
    unfold hover
    dsimp only
    repeat' split
    all_goals rfl
  have multi (s : State μ lim α) (e : Event) r : (multilineInput cfg s e r).2.clips = [] := by
    simp only [multilineInput,Id.run,pure]
    repeat' split
    all_goals rfl
  have change (s : State μ lim α) a r : (changed cfg s a r).clips = [] := by
    unfold changed
    split <;> rfl
  have focus (s : State μ lim α) f m p k : (focusAt s f m p k).clips = [] := by
    dsimp only [focusAt]
    split <;> rfl
  have key (s : State μ lim α) k : (keys cfg s k).clips = [] := by
    unfold keys
    dsimp only
    repeat' split
    all_goals first
      | rfl
      | exact change ..
      | exact focus ..
  have at' (s : State μ lim α) : (routeEvent cfg s e).clips = [] := by
    unfold routeEvent
    split
    · rfl
    split
    · unfold pointer
      dsimp only
      split
      · unfold track
        split <;> exact hovered ..
      · rfl
    · unfold pointer
      dsimp only
      split
      · unfold track
        split <;> exact hovered ..
      · rfl
    · rfl
    · split
      · rfl
      · dsimp only
        split
        · exact multi ..
        · unfold physical
          repeat' split
          all_goals first
            | rfl
            | exact key ..
            | exact change ..
    · repeat' split
      all_goals first
        | rfl
        | exact multi ..
        | exact change ..
    · rfl
  simp only [receive,Id.run,pure]
  repeat' split
  all_goals exact at' _

private def appendOrdinary (cfg : Config μ lim α) (acc : Output μ lim α) (e : Event) : Output μ lim α :=
  let (activation,token) := acc.state.activation.observe e
  let out := receive (cfg.during token) acc.state e
  { state := { out.state with activation, session := acc.state.session }
    emissions := acc.emissions ++ out.emissions ++ plain (subscribed cfg.subscriptions e token)
    errors := acc.errors ++ out.errors }

/-- The router without the clipboard keys of a live field: these keys go to the shortcuts of the
program like any others. It is the reference for `batch_ordinary`. No running code uses it. -/
def ordinary (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) (raw : List RawEvent) :
    Output μ lim α :=
  let b := Validator.run lim s.stream raw
  let out := b.events.foldl (appendOrdinary cfg) { state := { s with activation := s.activation.tick lim now } }
  { state := { out.state with stream := b.state }
    emissions := out.emissions, errors := out.errors, events := b.events }

private theorem append_ordinary (cfg : Config μ lim α) (o : Output μ lim α) (e : Event) (empty : o.clips = [])
    (h : ∀ k, e = ⟨.key k,false⟩ → fieldChord k = none ∨ o.state.liveField = none) :
    appendEvent cfg o e = appendOrdinary cfg o e := by
  have live (token : Option UserActivation) := answer_other (cfg.during token) token o.state e h
  unfold appendEvent appendOrdinary
  dsimp only
  rw [live,receive_clips,empty]
  rfl

/-- Without a clipboard key among its events, a batch is what it is without this feature. -/
theorem batch_ordinary (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) (raw : List RawEvent)
    (h : ∀ e ∈ (batch cfg s now raw).events, ∀ k, e = ⟨.key k,false⟩ → fieldChord k = none) :
    batch cfg s now raw = ordinary cfg s now raw := by
  rw [batch_events] at h
  rw [batch_eq]
  have aux (es : List Event) (h : ∀ e ∈ es, ∀ k, e = ⟨.key k,false⟩ → fieldChord k = none) :
      ∀ o : Output μ lim α, o.clips = [] →
        es.foldl (appendEvent cfg) o = es.foldl (appendOrdinary cfg) o ∧
        (es.foldl (appendOrdinary cfg) o).clips = [] := by
    induction es with
    | nil => exact fun _ empty => ⟨rfl,empty⟩
    | cons e es ih =>
      intro o empty
      rw [List.foldl_cons,List.foldl_cons,append_ordinary cfg o e empty fun k eq =>
        .inl (h e List.mem_cons_self k eq)]
      exact ih (fun x m => h x (List.mem_cons_of_mem _ m)) _ rfl
  obtain ⟨same,empty⟩ := aux _ h {state := {s with activation := s.activation.tick lim now}} rfl
  unfold reference ordinary
  dsimp only
  rw [same,empty]

private theorem key_events (s : Validator.State) (k : KeyEvent) :
    (Validator.run lim s [.key k]).events = [⟨.key k,false⟩] := by
  change ((Validator.step lim s (.key k)).events.reverseAux []).reverse = _
  simp [Validator.step,RawEvent.clamp,RawEvent.resets,Validator.State.Allows]

-- One key press is one step.
private def oneKey (s : State μ lim α) (k : KeyEvent) (o : Output μ lim α) : Output μ lim α :=
  { state := { o.state with stream := (Validator.run lim s.stream [.key k]).state }
    emissions := o.emissions, errors := o.errors, events := [⟨.key k,false⟩], clips := o.clips }

private theorem native_close (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) (k : KeyEvent) :
    native cfg s now (.key k) = oneKey s k (appendEvent cfg
      {state := {s with activation := s.activation.tick lim now}} ⟨.key k,false⟩) := by
  unfold native
  rw [batch_eq]
  unfold reference oneKey
  simp only [key_events,List.foldl_cons,List.foldl_nil]

private theorem ordinary_close (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) (k : KeyEvent) :
    ordinary cfg s now [.key k] = oneKey s k (appendOrdinary cfg
      {state := {s with activation := s.activation.tick lim now}} ⟨.key k,false⟩) := by
  unfold ordinary oneKey
  simp only [key_events,List.foldl_cons,List.foldl_nil]
  rfl

/-- One native input that is no clipboard key, or that comes while no field has the keyboard, does
what it does without this feature. -/
theorem native_ordinary (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) (raw : RawEvent)
    (h : ∀ k, raw = .key k → fieldChord k = none ∨ s.liveField = none) :
    native cfg s now raw = ordinary cfg s now [raw] := by
  by_cases key : ∃ k, raw = .key k
  · obtain ⟨k,rfl⟩ := key
    rw [native_close,ordinary_close,append_ordinary cfg _ _ rfl fun x eq => by
      rw [← show k = x from RawEvent.key.inj (congrArg Event.raw eq)]
      exact h k rfl]
  · refine batch_ordinary cfg s now [raw] fun e mem k eq => ?_
    rw [batch_events] at mem
    exact absurd ⟨k,plain_mem raw s.stream e mem k (by rw [eq])⟩ key

/-- What a key press leaves behind if only the passive observers hear it. -/
def unheard (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) (k : KeyEvent) : Output μ lim α :=
  let e : Event := ⟨.key k,false⟩
  let ledger := (s.activation.tick lim now).observe e
  { state := {s with activation := ledger.1, stream := (Validator.run lim s.stream [.key k]).state}
    emissions := (subscribed cfg.subscriptions e ledger.2).map (·,none)
    events := [e] }

private theorem native_field (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) (k : KeyEvent)
    (action : TextField.Action) (f : LiveField μ lim) (chord : fieldChord k = some action)
    (live : s.liveField = some f) :
    let ledger := (s.activation.tick lim now).observe ⟨.key k,false⟩
    let r := fieldAnswer (cfg.during ledger.2) ledger.2 k.repeat {s with activation := s.activation.tick lim now} f action
    let u := unheard cfg s now k
    native cfg s now (.key k) = {u with
      state := {r.state with activation := u.state.activation, session := s.session, stream := u.state.stream}
      emissions := r.emissions ++ u.emissions, errors := r.errors, clips := r.clips} := by
  intro ledger r u
  have one : answer (cfg.during ledger.2) ledger.2 {s with activation := s.activation.tick lim now}
      ⟨.key k,false⟩ = r := by
    have live' : State.liveField {s with activation := s.activation.tick lim now} = some f := live
    simp only [answer,fieldKey,chord,live',Bool.false_eq_true,↓reduceIte,Option.map_some]
    rfl
  rw [native_close]
  have step : appendEvent cfg {state := {s with activation := s.activation.tick lim now}} ⟨.key k,false⟩ =
      { state := {r.state with activation := ledger.1, session := s.session}
        emissions := [] ++ r.emissions ++ plain (subscribed cfg.subscriptions ⟨.key k,false⟩ ledger.2)
        errors := [] ++ r.errors, clips := [] ++ r.clips } :=
    congrArg (fun o : Output μ lim α => ({
      state := {o.state with activation := ledger.1, session := s.session}
      emissions := [] ++ o.emissions ++ plain (subscribed cfg.subscriptions ⟨.key k,false⟩ ledger.2)
      errors := [] ++ o.errors, clips := [] ++ o.clips } : Output μ lim α)) one
  rw [step]
  simp only [List.nil_append,oneKey]
  rfl

private theorem chord_genuine {k : KeyEvent} {action : TextField.Action} (chord : fieldChord k = some action)
    (write : action ≠ .paste) : Activation.genuine ⟨.key k,false⟩ = true := by
  unfold fieldChord at chord
  split at chord
  · cases down : k.down <;> cases rep : k.repeat <;>
      simp only [TextField.shortcut,down,rep,guard,failure,Activation.genuine] at chord ⊢ <;> try rfl
    all_goals simp only [bind,Option.bind] at chord
    all_goals repeat' split at chord
    all_goals simp_all
  · cases chord

/-- The keys for copy and cut belong to a press. Only the key for a paste may repeat. -/
theorem fieldChord_held {k : KeyEvent} {action : TextField.Action} (chord : fieldChord k = some action)
    (held : k.repeat = true) : action = .paste := by
  by_cases write : action = .paste
  · exact write
  · have := chord_genuine chord write
    simp [Activation.genuine,held] at this

/-- The key for copy or cut has a token, and the ledger accepts it from then on. -/
theorem fieldChord_token {k : KeyEvent} {action : TextField.Action} (chord : fieldChord k = some action)
    (write : action ≠ .paste)
    (ledger : Activation.State) :
    ∃ token, (ledger.observe ⟨.key k,false⟩).2 = some token ∧
      (ledger.observe ⟨.key k,false⟩).1.accepts lim token = true := by
  obtain ⟨_,token,issued,_,ok⟩ := ledger.minted lim ⟨.key k,false⟩ (chord_genuine chord write)
  exact ⟨token,issued,ok⟩

/-- The keys for copy and cut do nothing if the field is secret or nothing is selected. -/
theorem native_field_idle (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) (k : KeyEvent)
    (action : TextField.Action) (f : LiveField μ lim) (chord : fieldChord k = some action)
    (live : s.liveField = some f) (settled : f.text.composing = false)
    (other : action ≠ .paste) (idle : f.secret = true ∨ f.text.collapsed = true) :
    native cfg s now (.key k) = unheard cfg s now k := by
  rw [native_field cfg s now k action f chord live]
  have same (token : Option UserActivation) (t : State μ lim α) :
      fieldAnswer (cfg.during token) token k.repeat t f action = {state := t} := by
    unfold fieldAnswer
    simp only [settled,other,Bool.false_eq_true,↓reduceIte]
    split
    · rfl
    · rename_i no
      rcases idle with h | h <;> simp [h] at no
  rw [same]
  rfl

/-- Both fields have one line, or both have several. -/
def alike : FieldText lim → FieldText lim → Prop
  | .line _,.line _ | .area _,.area _ => True
  | _,_ => False

/-- The field after another text of the same kind was put into it. -/
theorem setField_live (s : State μ lim α) (f : LiveField μ lim) (live : s.liveField = some f)
    (g : FieldText lim) (kind : alike f.text g) : (s.setField f.owner g).liveField = some {f with text := g} := by
  have here (ed : FieldText lim) : focused (s.setField f.owner ed) = focused s ∧
      (s.setField f.owner ed).session = s.session := by cases ed <;> exact ⟨rfl,rfl⟩
  unfold State.liveField at live ⊢
  rw [(here g).1,(here g).2]
  cases at' : focused s with
  | none => rw [at'] at live; cases live
  | some t =>
    rw [at'] at live
    simp only [bind,Option.bind_some] at live ⊢
    cases own : Lifecycle.owner? s.session t.id with
    | none => rw [own] at live; cases live
    | some o =>
      rw [own] at live
      simp only [Option.bind_some] at live ⊢
      cases found : s.multiline.lookup o with
      | some ed =>
        rw [found] at live
        cases live
        cases g with
        | line _ => cases kind
        | area next => simp only [State.setField,Editors.lookup_set _ _ _ (by rw [found]; rfl)]; rfl
      | none =>
        rw [found] at live
        cases editing : s.editor with
        | none => rw [editing] at live; cases live
        | some ed =>
          rw [editing] at live
          cases live
          cases g with
          | area _ => cases kind
          | line next => simp only [State.setField,found]; rfl

/-- During a composition a clipboard key asks for nothing, sends nothing to the program and leaves the
committed text and the selection alone. It also leaves the text of an input method alone. A Compose
sequence ends, as with every other plain key. -/
theorem native_field_composing (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) (k : KeyEvent)
    (action : TextField.Action) (f : LiveField μ lim) (chord : fieldChord k = some action)
    (live : s.liveField = some f) (busy : f.text.composing = true) :
    let out := native cfg s now (.key k)
    out.clips = [] ∧ out.errors = [] ∧ out.emissions = (unheard cfg s now k).emissions ∧
      (f.text.dead = false → out = unheard cfg s now k) ∧
      ∃ g, out.state.liveField = some g ∧ g.owner = f.owner ∧ g.text.buffer = f.text.buffer := by
  intro out
  have shown := native_field cfg s now k action f chord live
  dsimp only [fieldAnswer] at shown
  simp only [busy,↓reduceIte] at shown
  change out = _ at shown
  rw [shown]
  refine ⟨rfl,rfl,rfl,?_,?_⟩
  · intro quiet
    simp only [quiet,Bool.false_eq_true,↓reduceIte]
    rfl
  · split
    · have kept := setField_live s f live f.text.endLocal (by
        cases f.text with
        | line ed => trivial
        | area ed =>
          by_cases h : (ed.compose == .idle) = true
          · simp only [FieldText.endLocal,h,↓reduceIte,alike]
          · simp only [FieldText.endLocal,h,Bool.false_eq_true,↓reduceIte,alike])
      refine ⟨{f with text := f.text.endLocal},Eq.trans ?_ kept,rfl,?_⟩
      · cases f.text.endLocal <;> rfl
      · cases f.text with
        | line ed =>
          simp only [FieldText.endLocal,FieldText.buffer,Editor.endLocal]
          split <;> rfl
        | area ed =>
          simp only [FieldText.endLocal]
          split <;> rfl
    · exact ⟨f,live,rfl,rfl⟩

/-- Copy asks once for exactly the selected text, with the token of the key press, and changes
nothing. -/
theorem native_field_copy (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) (k : KeyEvent)
    (f : LiveField μ lim) (chord : fieldChord k = some .copy)
    (live : s.liveField = some f) (settled : f.text.composing = false)
    (open' : f.secret = false) (chosen : f.text.collapsed = false) :
    ∃ token, ((s.activation.tick lim now).observe ⟨.key k,false⟩).2 = some token ∧
      native cfg s now (.key k) = {unheard cfg s now k with clips := [.write token f.text.selected]} := by
  obtain ⟨token,issued,_⟩ := fieldChord_token (lim := lim) chord (by decide) (s.activation.tick lim now)
  refine ⟨token,issued,?_⟩
  rw [native_field cfg s now k .copy f chord live,issued]
  simp only [fieldAnswer,settled,open',chosen,Bool.or_self,Bool.false_eq_true,reduceCtorEq,↓reduceIte]
  rfl

private theorem slice_split (b : TextBuffer lim) (i j k : Nat) (h : i ≤ j) (h' : j ≤ k) :
    b.slice i k = b.slice i j ++ b.slice j k := by
  simp only [TextBuffer.slice, ← String.join_append, ← Array.toList_append]
  rw [Array.extract_append_extract]
  congr 3 <;> omega

private theorem slice_some (b : TextBuffer lim) (i j : Nat) (h : i < j) (h' : j ≤ b.length) :
    b.slice i j ≠ "" := by
  have here : i < b.clusters.size := Nat.lt_of_lt_of_le h h'
  have solid : b.clusters[i] ≠ "" :=
    (Grapheme.partition b.text).2 _ (b.segmented ▸ Array.getElem_mem here)
  have first : b.slice i (i+1) = b.clusters[i] := by
    unfold TextBuffer.slice
    rw [show b.clusters.extract i (i+1) = #[b.clusters[i]] from by
      apply Array.ext
      · simp; omega
      · intro n a c
        have : n = 0 := by simpa using c
        subst this
        simp]
    simp
  rw [slice_split b i (i+1) j (Nat.le_succ i) h,first]
  intro eq
  exact solid (String.append_eq_empty_iff.mp eq).1

-- Deleting the selection cannot fail: the result is a part of a text that fits.
private theorem cut_ok (b : TextBuffer lim) (some : b.anchor ≠ b.caret) :
    ∃ next, b.apply (.insert "") = .ok next ∧ next.anchor = next.caret ∧
      next.text = b.slice 0 b.start ++ b.slice b.stop b.length ∧ next.text ≠ b.text := by
  obtain ⟨g,shape⟩ : ∃ g : TextBuffer lim → Nat, b.apply (.insert "") = (do
      lim.check .paragraphBytes ((b.slice 0 b.start).utf8ByteSize + "".utf8ByteSize +
        (b.slice b.stop b.length).utf8ByteSize)
      let next ← TextBuffer.ofString lim (b.slice 0 b.start ++ "" ++ b.slice b.stop b.length)
      return next.select (g next) (g next)) := ⟨_,rfl⟩
  obtain ⟨_,_,_,_,_,last⟩ := b.valid
  have between : b.start < b.stop := by simp only [TextBuffer.start,TextBuffer.stop]; omega
  have whole : b.text = b.slice 0 b.start ++ (b.slice b.start b.stop ++ b.slice b.stop b.length) := by
    rw [← slice_split b _ _ _ (Nat.le_of_lt between) last,
      ← slice_split b _ _ _ (Nat.zero_le _) (Nat.le_trans (Nat.le_of_lt between) last)]
    simp [TextBuffer.slice,TextBuffer.length,b.segmented,(Grapheme.partition b.text).1]
  have taken : 0 < (b.slice b.start b.stop).utf8ByteSize := by
    have := slice_some b _ _ between last
    exact Nat.pos_of_ne_zero fun zero => this (String.utf8ByteSize_eq_zero_iff.mp zero)
  have size : b.text.utf8ByteSize = (b.slice 0 b.start).utf8ByteSize +
      ((b.slice b.start b.stop).utf8ByteSize + (b.slice b.stop b.length).utf8ByteSize) := by
    conv => lhs; rw [whole]
    simp only [String.utf8ByteSize_append]
  have fits := b.bytes_le
  have none : "".utf8ByteSize = 0 := rfl
  have small : (b.slice 0 b.start ++ "" ++ b.slice b.stop b.length).utf8ByteSize ≤ lim.paragraphBytes := by
    simp only [String.utf8ByteSize_append]
    omega
  have checked : lim.check .paragraphBytes ((b.slice 0 b.start).utf8ByteSize + "".utf8ByteSize +
      (b.slice b.stop b.length).utf8ByteSize) = .ok () := by
    rw [Limits.check_eq_ok_iff]
    simp only [String.utf8ByteSize_append] at small
    exact small
  rw [shape,checked]
  simp only [TextBuffer.ofString,small,↓reduceDIte,bind,Except.bind,pure,Except.pure]
  refine ⟨_,rfl,rfl,by simp [TextBuffer.select],?_⟩
  intro same
  have := congrArg String.utf8ByteSize same
  simp only [TextBuffer.select,String.utf8ByteSize_append] at this
  omega

private theorem text_cut (f : FieldText lim) (chosen : f.collapsed = false) :
    ∃ next, f.cut = .ok next ∧
      next.buffer.text = f.buffer.slice 0 f.buffer.start ++ f.buffer.slice f.buffer.stop f.buffer.length ∧
      next.buffer.text ≠ f.buffer.text ∧ next.collapsed = true ∧
      (0 < lim.undo → next.undone = f.buffer) ∧
      alike f next := by
  obtain ⟨b,done,flat,text,differs⟩ := cut_ok f.buffer (by simpa [FieldText.collapsed] using chosen)
  cases f with
  | line ed =>
    have done' : ed.input.history.current.apply (.insert "") = .ok b := done
    have here : (ed.input.history.record b).current = b := by
      unfold EditHistory.record
      split <;> rfl
    refine ⟨.line {ed with input := {history := ed.input.history.record b, secret := ed.input.secret}},
      by simp [FieldText.cut,TextInput.edit,EditHistory.apply,done',Except.map],?_⟩
    simp only [FieldText.collapsed,FieldText.buffer,TextInput.buffer,FieldText.undone,here]
    refine ⟨text,differs,by simp [flat],fun room => ?_,trivial⟩
    exact EditHistory.undo_apply (e := .insert "") room (by simp [EditHistory.apply,done',Except.map])
  | area ed =>
    have run : (EditCommands.Change.insert "").run ed.edits.buffer = .ok b := done
    cases applied : ed.edits.apply (.edit (.insert "")) with
    | error err => simp [EditCommands.State.apply,run,Except.map] at applied
    | ok edits =>
      obtain ⟨same,after⟩ := ed.edits.edit_ok _ _ applied
      rw [run] at same
      cases same
      have moved : ed.edits.changed edits.buffer = true := by
        have : edits.buffer.text ≠ ed.edits.buffer.text := differs
        simp [EditCommands.State.changed,this]
      rw [ite_eq_left moved] at after
      exact ⟨.area {edits,scroll := ed.scroll},by simp [FieldText.cut,EditorInput.State.command,applied,Except.map],
        text,differs,by
          simp only [FieldText.collapsed,FieldText.buffer,EditorInput.State.buffer,beq_iff_eq]
          exact flat,
        fun room => congrArg EditCommands.Snapshot.buffer (after room),trivial⟩

/-- Cut asks for the write that copy would ask for and deletes the selection by one edit, which one undo
takes back. The program is told the new text once. -/
theorem native_field_cut (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) (k : KeyEvent)
    (f : LiveField μ lim) (chord : fieldChord k = some .cut)
    (live : s.liveField = some f) (settled : f.text.composing = false)
    (open' : f.secret = false) (chosen : f.text.collapsed = false) :
    let out := native cfg s now (.key k)
    let old := f.text.buffer
    ∃ token next, ((s.activation.tick lim now).observe ⟨.key k,false⟩).2 = some token ∧
      out.clips = [.write token f.text.selected] ∧ out.errors = [] ∧
      out.state.liveField = some {f with text := next} ∧
      next.buffer.text = old.slice 0 old.start ++ old.slice old.stop old.length ∧
      next.collapsed = true ∧ (0 < lim.undo → next.undone = old) ∧
      out.emissions = EventDispatch.emissions
        (EventDispatch.run f.target (.changed next.buffer.text) (cfg.during (some token)).handler) ++
        (unheard cfg s now k).emissions := by
  intro out old
  obtain ⟨token,issued,_⟩ := fieldChord_token (lim := lim) chord (by decide) (s.activation.tick lim now)
  obtain ⟨next,done,text,differs,after,undo,kind⟩ := text_cut f.text chosen
  have shown := native_field cfg s now k .cut f chord live
  dsimp only at shown
  rw [issued] at shown
  have differs : (f.text.buffer.text == next.buffer.text) = false := by simpa using fun h => differs h.symm
  simp only [fieldAnswer,settled,open',chosen,Bool.or_self,Bool.false_eq_true,reduceCtorEq,↓reduceIte,done,differs] at shown
  change out = _ at shown
  refine ⟨token,next,issued,by rw [shown],by rw [shown],?_,text,after,undo,by rw [shown]⟩
  rw [shown]
  refine Eq.trans ?_ (setField_live s f live next kind)
  cases next <;> rfl

/-- Select precisely the live, nonsecret field whose cut would remove text.
Held keys, composition and collapsed selections keep their normal handling. -/
def cutTarget? (s : State μ lim α) (k : KeyEvent) : Option (LiveField μ lim) :=
  if fieldChord k = some .cut then
    s.liveField.filter fun f => !f.text.composing && !f.secret && !f.text.collapsed
  else none

/-- A denied cut still validates the key, issues its activation and notifies
passive observers. Stage the original write for the usual ordered refusal.
Never apply the local edit or dispatch a change to the field handler. -/
def refusedCut (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) (k : KeyEvent)
    (f : LiveField μ lim) (_hit : cutTarget? s k = some f) : Output μ lim α :=
  let ledger := (s.activation.tick lim now).observe ⟨.key k,false⟩
  {unheard cfg s now k with clips := ledger.2.toList.map (.write · f.text.selected)}

/-- The refused branch preserves the live selection and only emits passive
subscriptions. Its queued work is exactly what the ordinary cut requested. -/
theorem refusedCut_spec (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) (k : KeyEvent)
    (f : LiveField μ lim) (hit : cutTarget? s k = some f) :
    let out := refusedCut cfg s now k f hit
    let original := native cfg s now (.key k)
    out.state.liveField = some f ∧ out.emissions = (unheard cfg s now k).emissions ∧
    out.events = original.events ∧ out.state.activation = original.state.activation ∧
    out.clips = original.clips := by
  have test := hit
  unfold cutTarget? at test
  split at test <;> try contradiction
  rename_i chord
  obtain ⟨live,ok⟩ := Option.filter_eq_some_iff.mp test
  simp only [Bool.and_eq_true,Bool.not_eq_true'] at ok
  obtain ⟨⟨settled,open'⟩,chosen⟩ := ok
  obtain ⟨token,_,issued,clips,_⟩ := native_field_cut cfg s now k f chord live settled open' chosen
  have eq := native_field cfg s now k .cut f chord live
  refine ⟨live,rfl,by rw [eq]; rfl,by rw [eq]; rfl,?_⟩
  simp only [refusedCut,issued,clips]
  rfl

/-- The key for a paste asks once for the text of the clipboard, in every field and also without a
selection. Nothing but the open request changes. A held key does so whenever no paste is open. -/
theorem native_field_paste (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) (k : KeyEvent)
    (f : LiveField μ lim) (chord : fieldChord k = some .paste)
    (live : s.liveField = some f) (settled : f.text.composing = false)
    (ready : k.repeat = false ∨ s.pasting = none) :
    native cfg s now (.key k) = {unheard cfg s now k with
      state := (unheard cfg s now k).state.ask f.owner, clips := [.read s.tickets]} := by
  rw [native_field cfg s now k .paste f chord live]
  have free : (k.repeat && s.pasting.isSome) = false := by rcases ready with h | h <;> simp [h]
  simp only [fieldAnswer,settled,free,Bool.false_eq_true,↓reduceIte]
  rfl

/-- While a paste is open, a held key changes nothing, so the open one still gets its answer. -/
theorem native_field_held (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) (k : KeyEvent)
    (action : TextField.Action) (f : LiveField μ lim) (chord : fieldChord k = some action)
    (live : s.liveField = some f) (settled : f.text.composing = false)
    (held : k.repeat = true) (waits : s.pasting.isSome = true) :
    native cfg s now (.key k) = unheard cfg s now k := by
  cases fieldChord_held chord held
  rw [native_field cfg s now k .paste f chord live]
  simp only [fieldAnswer,settled,held,waits,Bool.and_self,Bool.false_eq_true,↓reduceIte]
  rfl

-- What the key for a paste can ask for, held or not.
private theorem native_paste_clips (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) (k : KeyEvent)
    (f : LiveField μ lim) (chord : fieldChord k = some .paste)
    (live : s.liveField = some f) (settled : f.text.composing = false) :
    ∀ c ∈ (native cfg s now (.key k)).clips, c = .read s.tickets := by
  by_cases ready : k.repeat = false ∨ s.pasting = none
  · rw [native_field_paste cfg s now k f chord live settled ready]
    exact fun _ m => List.mem_singleton.mp m
  · simp only [not_or,Bool.not_eq_false] at ready
    rw [native_field_held cfg s now k .paste f chord live settled ready.1
      (Option.isSome_iff_ne_none.mpr ready.2)]
    exact fun _ m => (List.not_mem_nil m).elim

/-- An insertion into a field succeeds or fails as the one into its buffer. -/
private theorem text_paste (f : FieldText lim) (text : String) :
    match f.buffer.apply (.insert (f.fit text)) with
    | .error e => f.paste text = .error e
    | .ok b => ∃ next, f.paste text = .ok next ∧ next.buffer = b ∧ alike f next ∧
        (f.composing = false → next.composing = false) ∧
        (next.buffer = f.buffer ∨ (0 < lim.undo → next.undone = f.buffer)) := by
  cases f with
  | line ed =>
    simp only [FieldText.buffer,FieldText.fit,FieldText.paste,TextField.insert,TextInput.edit,
      EditHistory.apply]
    have here : ed.input.buffer = ed.input.history.current := rfl
    rw [here]
    cases done : ed.input.history.current.apply (.insert (Field.singleLine text)) with
    | error e => simp [Except.map]
    | ok b =>
      have now : (ed.input.history.record b).current = b := by
        unfold EditHistory.record
        split <;> rfl
      refine ⟨_,rfl,now,trivial,?_,.inr fun room => ?_⟩
      · simp only [FieldText.composing,Bool.or_eq_false_iff]
        exact fun quiet => ⟨rfl,quiet.2⟩
      · exact EditHistory.undo_apply (e := .insert (Field.singleLine text)) room
          (by simp [EditHistory.apply,done,Except.map])
  | area ed =>
    simp only [FieldText.buffer,FieldText.fit,FieldText.paste,EditorInput.State.command]
    have run : (EditCommands.Change.insert text).run ed.edits.buffer = ed.buffer.apply (.insert text) := rfl
    cases done : ed.buffer.apply (.insert text) with
    | error e => simp [EditCommands.State.apply,run,done,Except.map]
    | ok b =>
      cases applied : ed.edits.apply (.edit (.insert text)) with
      | error e => simp [EditCommands.State.apply,run,done,Except.map] at applied
      | ok edits =>
        obtain ⟨same,after⟩ := ed.edits.edit_ok _ _ applied
        rw [run,done] at same
        cases same
        refine ⟨_,rfl,rfl,trivial,fun _ => rfl,?_⟩
        by_cases moved : ed.edits.changed edits.buffer = true
        · rw [ite_eq_left moved] at after
          exact .inr fun room => congrArg EditCommands.Snapshot.buffer (after room)
        · rw [ite_eq_right moved] at after
          exact .inl (show edits.history.current.buffer = ed.edits.history.current.buffer by rw [after])

/-- The state after the text for the open paste has come, whatever becomes of the text. -/
def State.answered (s : State μ lim α) : State μ lim α := {s with pasting := none}

/-- An answer that belongs to no open request changes nothing. -/
theorem pasted_other (cfg : Config μ lim α) (s : State μ lim α) (ticket : Nat) (text : String)
    (h : ∀ p, s.pasting = some p → p.ticket ≠ ticket) : pasted cfg s ticket text = {state := s} := by
  unfold pasted
  split
  · rfl
  · rename_i p open'
    rw [ite_eq_left (by simpa using h p open')]

/-- An answer for a field that has gone, that has lost the keyboard or in which a composition is open
only closes the request. -/
theorem pasted_stale (cfg : Config μ lim α) (s : State μ lim α) (ticket : Nat) (text : String)
    (p : Pasting) (open' : s.pasting = some p) (mine : p.ticket = ticket)
    (h : ∀ f, s.liveField = some f → f.owner = p.owner → f.text.composing = true) :
    pasted cfg s ticket text = {state := s.answered} := by
  have live : ({s with pasting := none} : State μ lim α).liveField = s.liveField := rfl
  unfold pasted
  simp only [open',mine,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,live]
  split
  · rfl
  · rename_i f at'
    rw [ite_eq_left (by
      by_cases own : f.owner = p.owner
      · simp [h f at' own]
      · simp [own])]
    rfl

/-- An answer that fits is one insertion into the field that asked, or nothing at all with the reason. A
field for a secret gives one reason for everything. -/
theorem pasted_live (cfg : Config μ lim α) (s : State μ lim α) (ticket : Nat) (text : String)
    (f : LiveField μ lim) (open' : s.pasting = some ⟨ticket,f.owner⟩) (live : s.liveField = some f)
    (settled : f.text.composing = false) :
    match (do lim.check .clipboard text.utf8ByteSize; f.text.buffer.apply (.insert (f.text.fit text))) with
    | .error e => pasted cfg s ticket text =
        {state := s.answered, errors := [if f.text.secret then .secretRefused else e]}
    | .ok b =>
      (f.text.accepts b = false →
        pasted cfg s ticket text = {state := s.answered, errors := [.secretRefused]}) ∧
      (f.text.accepts b = true → ∃ next,
        pasted cfg s ticket text = {
          state := s.answered.setField f.owner next
          emissions := if f.text.buffer.text == b.text && !f.text.secret then [] else
            EventDispatch.emissions (EventDispatch.run f.target (.changed b.text) cfg.handler)} ∧
        (pasted cfg s ticket text).state.liveField = some {f with text := next} ∧
        next.buffer = b ∧ next.composing = false ∧
        (next.buffer = f.text.buffer ∨ (0 < lim.undo → next.undone = f.text.buffer))) := by
  have same : s.answered.liveField = some f := live
  have start : pasted cfg s ticket text =
      match f.text.guarded (do lim.check .clipboard text.utf8ByteSize; f.text.paste text) with
      | .error err => {state := s.answered, errors := [err]}
      | .ok next => {
          state := s.answered.setField f.owner next
          emissions := if f.text.buffer.text == next.buffer.text && !f.text.secret then [] else
            EventDispatch.emissions (EventDispatch.run f.target (.changed next.buffer.text) cfg.handler)} := by
    unfold pasted
    simp only [open',bne_self_eq_false,Bool.false_eq_true,↓reduceIte]
    rw [show ({s with pasting := none} : State μ lim α).liveField = some f from live]
    simp only [bne_self_eq_false,settled,Bool.or_self,Bool.false_eq_true,↓reduceIte]
    rfl
  have bad (e : Error) : f.text.guarded (.error e : Result (FieldText lim)) =
      .error (if f.text.secret then .secretRefused else e) := by
    unfold FieldText.guarded
    split <;> rfl
  cases size : lim.check .clipboard text.utf8ByteSize with
  | error e =>
    simp only [size,bind,Except.bind,bad] at start ⊢
    exact start
  | ok _ =>
    have put := text_paste f.text text
    simp only [size,bind,Except.bind] at start ⊢
    cases done : f.text.buffer.apply (.insert (f.text.fit text)) with
    | error e =>
      rw [done] at put
      rw [show f.text.paste text = .error e from put,bad] at start
      exact start
    | ok b =>
      rw [done] at put
      obtain ⟨next,made,rfl,kind,quiet,undo⟩ := put
      rw [made] at start
      constructor
      · intro no
        simp only [FieldText.accepts,Bool.or_eq_false_iff,Bool.not_eq_false'] at no
        simpa [FieldText.guarded,no.1,no.2] using start
      · intro yes
        have ok : f.text.guarded (.ok next : Result (FieldText lim)) = .ok next := by
          unfold FieldText.guarded
          split
          · rename_i hidden
            simp only [FieldText.accepts,hidden,Bool.not_true,Bool.false_or] at yes
            simp [yes]
          · rfl
        rw [ok] at start
        refine ⟨next,start,?_,rfl,quiet settled,undo⟩
        rw [start]
        exact setField_live s.answered f same next kind

/-- One input asks to read the clipboard only if it is the key for a paste in a field without an open
composition. -/
theorem native_reads (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) (raw : RawEvent)
    (ticket : Nat) (h : .read ticket ∈ (native cfg s now raw).clips) :
    ticket = s.tickets ∧ ∃ k f, raw = .key k ∧ fieldChord k = some .paste ∧ s.liveField = some f ∧
      f.text.composing = false := by
  by_cases mine : ∀ k, raw = .key k → fieldChord k = none ∨ s.liveField = none
  · rw [native_ordinary cfg s now raw mine] at h
    exact (List.not_mem_nil h).elim
  simp only [Classical.not_forall,not_or] at mine
  obtain ⟨k,rfl,chord,live⟩ := mine
  obtain ⟨action,chord⟩ := Option.ne_none_iff_exists'.mp chord
  obtain ⟨f,live⟩ := Option.ne_none_iff_exists'.mp live
  cases busy : f.text.composing with
  | true =>
    rw [(native_field_composing cfg s now k action f chord live busy).1] at h
    exact (List.not_mem_nil h).elim
  | false =>
    by_cases paste : action = .paste
    · subst paste
      cases native_paste_clips cfg s now k f chord live busy _ h
      exact ⟨rfl,k,f,rfl,chord,live,busy⟩
    by_cases idle : f.secret = true ∨ f.text.collapsed = true
    · rw [native_field_idle cfg s now k action f chord live busy paste idle] at h
      exact (List.not_mem_nil h).elim
    simp only [not_or,Bool.not_eq_true] at idle
    cases action with
    | paste => contradiction
    | copy =>
      obtain ⟨_,_,eq⟩ := native_field_copy cfg s now k f chord live busy idle.1 idle.2
      rw [eq] at h
      cases List.mem_singleton.mp h
    | cut =>
      obtain ⟨_,_,_,eq,_⟩ := native_field_cut cfg s now k f chord live busy idle.1 idle.2
      rw [eq] at h
      cases List.mem_singleton.mp h

/-- The text of the clipboard is no action of the user, and it asks for nothing more. -/
theorem pasted_activation (cfg : Config μ lim α) (s : State μ lim α) (ticket : Nat) (text : String) :
    (pasted cfg s ticket text).state.activation = s.activation ∧ (pasted cfg s ticket text).clips = [] := by
  have set (s : State μ lim α) o (f : FieldText lim) : (s.setField o f).activation = s.activation := by
    cases f <;> rfl
  unfold pasted
  dsimp only
  repeat' split
  all_goals first
    | exact ⟨rfl,rfl⟩
    | exact ⟨set _ _ _,rfl⟩

private theorem pasted_tame (cfg : Config μ lim α) (s : State μ lim α) (ticket : Nat) (text : String) :
    Tame (pasted cfg s ticket text).state s := by
  have closed : Tame s.answered s := .rfl
  unfold pasted
  dsimp only
  split
  · exact .rfl
  split
  · exact .rfl
  split
  · exact closed
  · rename_i f live
    repeat' split
    all_goals first
      | exact closed
      | exact (setField_tame (s := s.answered) live _ (FieldText.paste_tag (by assumption))).trans closed

/-- The text of the clipboard moves no pointer, no grab and no pinch. -/
theorem pasted_anchored (cfg : Config μ lim α) (s : State μ lim α) (ticket : Nat) (text : String)
    (h : s.Anchored) : (pasted cfg s ticket text).state.Anchored := (pasted_tame ..).anchored h

/-! ## Every operation keeps the seat of an editor (Plan.md §4.6 H-5, review/PLAN.md §4b.seat) -/

/-- A pasted text comes into a field with the keyboard. -/
theorem pasted_seated (cfg : Config μ lim α) (s : State μ lim α) (ticket : Nat) (text : String)
    (h : s.Seated) : (pasted cfg s ticket text).state.Seated := (pasted_tame ..).seated h

-- The lifetimes are the same, and an editor keeps its seat and its mark.
private def Sits (a b : State μ lim α) : Prop := a.session = b.session ∧ (b.Seated → a.Seated) ∧ a.Marks b

private theorem Tame.sits {a b : State μ lim α} (h : Tame a b) : Sits a b := h.2.2.2.2

private theorem Sits.trans {a b c : State μ lim α} (x : Sits a b) (y : Sits b c) : Sits a c :=
  ⟨x.1.trans y.1,x.2.1 ∘ y.2.1,x.2.2.trans y.2.2 y.1⟩

private theorem pointer_sits (cfg : Config μ lim α) (s : State μ lim α) (e : Event) :
    Sits (pointer cfg s e).state s := by
  unfold pointer
  dsimp only
  have start := (track_tame cfg s
    (match e.raw with
      | .pointer p => if p.action == .leave then none else some p.position
      | .scroll p => some p.position
      | _ => none)
    (match e.raw with | .pointer p => p.action == .move | _ => false) e.synthetic
    (match e.raw with | .pointer p => some p.position | _ => none)).sits
  split
  · exact start
  · simp only [merge]
    refine (hover_tame ..).sits.trans ?_
    have either (c : Prop) [Decidable c] (a b : Output μ lim α) {z : State μ lim α} (l : Sits a.state z)
        (r : Sits b.state z) : Sits (if c then a else b).state z := by split <;> assumption
    refine either _ _ _ ((focusAt_tame ..).sits.trans start) (Sits.trans ?_ start)
    exact (dispatch_tame ..).sits

private theorem reset_sits (cfg : Config μ lim α) (s : State μ lim α) : Sits (reset cfg s).state s := by
  unfold reset lose
  simp only [merge]
  refine Sits.trans (track_tame ..).sits ?_
  have before : Sits (cancelContest cfg (match context cfg (endPinch s).state with
      | none => ({state := (endPinch s).state} : Output μ lim α)
      | some ctx => dispatch cfg ctx (endPinch s).state (Grab.finish (endPinch s).state.grab)).state).state s := by
    refine (cancel_tame ..).sits.trans ?_
    split
    · exact ⟨rfl,id,.refl _⟩
    · exact (dispatch_tame ..).sits
  refine ⟨before.1,fun h => ⟨fun no => (nomatch no),fun some_ => ?_⟩,before.2.2.1,fun _ no => nomatch no⟩
  exact (before.2.1 h).2 ((Editors.filterMap_nonempty some_).elim fun _ h => h.elim fun _ h => h.2)

private theorem routeEvent_sits (cfg : Config μ lim α) (s : State μ lim α) (e : Event) :
    Sits (routeEvent cfg s e).state s := by
  have same : Sits s s := ⟨rfl,id,.refl _⟩
  unfold routeEvent
  split
  · exact reset_sits cfg s
  split
  · exact pointer_sits cfg s e
  · exact pointer_sits cfg s e
  · exact same
  · split
    · exact same
    · have multi := (multiline_tame cfg s e none).sits
      dsimp only
      split
      · exact multi
      · exact (physical_tame ..).sits.trans multi
  · repeat' split
    all_goals first
      | exact same
      | exact (multiline_tame ..).sits
      | exact ((changed_tame ..).trans (.type (by assumption) (by simp) (by simp))).sits
  · exact same

private theorem deliver_sits (cfg : Config μ lim α) (es : List Event) (o : Output μ lim α) :
    (o.state.Seated → (es.foldl (deliver cfg) o).state.Seated) ∧ (es.foldl (deliver cfg) o).state.Marks o.state := by
  induction es generalizing o with
  | nil => exact ⟨id,.refl _⟩
  | cons e es ih =>
    have one : Sits (answer (cfg.during (o.state.activation.observe e).2) (o.state.activation.observe e).2
        o.state e).state o.state := by
      rcases answer_cases (cfg.during (o.state.activation.observe e).2) (o.state.activation.observe e).2
        o.state e with eq | ⟨_,_,_,_,_,live,eq⟩
      · rw [eq]
        simp only [receive,Id.run,pure]
        repeat' split
        all_goals exact routeEvent_sits _ _ e
      · rw [eq]
        exact (fieldAnswer_tame _ _ _ _ _ _ live).sits
    have rest := ih (deliver cfg o e)
    refine ⟨fun h => rest.1 ?_,rest.2.trans one.2.2 rfl⟩
    have seat := one.2.1 h
    unfold State.Seated at seat
    rw [one.1] at seat
    exact seat

private theorem deliver_seated (cfg : Config μ lim α) (es : List Event) (o : Output μ lim α)
    (h : o.state.Seated) : (es.foldl (deliver cfg) o).state.Seated := (deliver_sits cfg es o).1 h

/-! ## Every operation keeps the mark of an editor (Plan.md §4.6 H-10, §4.9 X-6, review/PLAN.md §4b.stale.focus) -/

/-- A batch of native events marks each new editor if the view is out of date, and no other. -/
theorem batch_marks (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) (raw : List RawEvent) :
    (batch cfg s now raw).state.Marks s :=
  (deliver_sits cfg _ {state := {s with activation := s.activation.tick lim now}}).2

/-- The same for one native event. -/
theorem native_marks (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) (raw : RawEvent) :
    (native cfg s now raw).state.Marks s := batch_marks cfg s now [raw]

/-- The same for the loss of a pointing device. -/
theorem cancelPointer_marks (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) :
    (cancelPointer cfg s now).state.Marks s :=
  (deliver_sits cfg _ {state := {s with activation := s.activation.tick lim now}}).2

/-- The same for a pasted text. -/
theorem pasted_marks (cfg : Config μ lim α) (s : State μ lim α) (ticket : Nat) (text : String) :
    (pasted cfg s ticket text).state.Marks s := (pasted_tame ..).2.2.2.2.2.2

/-- The same for the time. -/
theorem clock_marks (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) :
    (clock cfg s now).state.Marks s := (clock_tame cfg s now).2.2.2.2.2.2

/-- The same for a request for the focus. -/
theorem requestFocus_marks (cfg : Config μ lim α) (s : State μ lim α) (id : NodeId) :
    (requestFocus cfg s id).state.Marks s := focusAt_marks ..

/-- An editor has its seat after a batch of native events. -/
theorem batch_seated (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) (raw : List RawEvent)
    (h : s.Seated) : (batch cfg s now raw).state.Seated :=
  deliver_seated cfg _ {state := {s with activation := s.activation.tick lim now}} h

/-- The same after one native event. -/
theorem native_seated (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) (raw : RawEvent)
    (h : s.Seated) : (native cfg s now raw).state.Seated := batch_seated cfg s now [raw] h

/-- The same after the loss of a pointing device. -/
theorem cancelPointer_seated (cfg : Config μ lim α) (s : State μ lim α) (now : Instant)
    (h : s.Seated) : (cancelPointer cfg s now).state.Seated :=
  deliver_seated cfg _ {state := {s with activation := s.activation.tick lim now}} h

/-- The same after some time. -/
theorem clock_seated (cfg : Config μ lim α) (s : State μ lim α) (now : Instant)
    (h : s.Seated) : (clock cfg s now).state.Seated := (clock_tame cfg s now).seated h

/-- The same after a request for the focus, whatever was there before. -/
theorem requestFocus_seated (cfg : Config μ lim α) (s : State μ lim α) (id : NodeId) :
    (requestFocus cfg s id).state.Seated := focusAt_seated _ _ _ _ _

/-- The same after a new scale. -/
theorem rescale_seated (cfg : Config μ lim α) (s : State μ lim α) (ratio : Rat)
    (h : s.Seated) : (rescale cfg s ratio).state.Seated := by
  unfold rescale
  extract_lets told s' cancelled result edge point
  have ended : Tame cancelled.state {s' with grab := cancelled.state.grab} := by
    dsimp only [cancelled]
    split
    · exact .rfl
    · rename_i ctx _
      have t := dispatch_tame cfg ctx s' (Grab.finish s'.grab)
      exact ⟨t.1,fun g held => ⟨g,held,rfl⟩,t.2.2⟩
  have all : Tame result.state {s' with grab := cancelled.state.grab} := (cancel_tame ..).trans ended
  have life : result.state.session = s'.session := all.2.2.2.2.1
  have seat := all.seated h
  unfold State.Seated at seat
  rw [life] at seat
  exact seat

/-- A new scale changes no mark, and the view on the screen is as old as before. -/
theorem rescale_marks (cfg : Config μ lim α) (s : State μ lim α) (ratio : Rat) :
    (rescale cfg s ratio).state.Marks s := by
  unfold rescale
  extract_lets told s' cancelled result edge point
  have ended : cancelled.state.session = s'.session ∧ cancelled.state.Marks s' := by
    dsimp only [cancelled]
    split
    · exact ⟨rfl,.refl _⟩
    · exact ⟨(dispatch_tame ..).2.2.2.2.1,(dispatch_tame ..).2.2.2.2.2.2⟩
  exact ((cancel_tame ..).2.2.2.2.2.2 : result.state.Marks cancelled.state).trans ended.2 ended.1

/-- The end of a window says nothing new. -/
theorem close_behind (cfg : Config μ lim α) (s : State μ lim α) : (close cfg s).state.behind = s.behind := rfl

/-- After a view the router knows that it is out of date, if it was before and the view is not new. -/
theorem present_behind (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) (root : LaidOut μ lim) :
    (present cfg s now root fresh).state.behind = (s.behind && !fresh) := by
  have done (next : State μ lim α) (ctx : Grab.Context μ lim) (same : next.behind = s.behind) (scope : Focus.Scope)
      (result : Grab.Batch μ lim (Grab.token s.grab)) :
      let a := dispatch cfg ctx next result
      let b := refreshContest cfg ctx a.state
      let c := track cfg b.state s.pointer
      ∀ out : State μ lim α, out.behind =
          (focusAt {c.state with scope,behind := c.state.behind && !fresh} s.focus fresh none true).state.behind →
        out.behind = (s.behind && !fresh) := by
    intro a b c out last
    have one : a.state.Marks next := (dispatch_tame ..).2.2.2.2.2.2
    have two : b.state.Marks a.state := by
      dsimp only [b,refreshContest]
      repeat' split
      all_goals first
        | exact .refl _
        | exact (cancel_tame ..).2.2.2.2.2.2
    have three : c.state.Marks b.state := (track_tame ..).2.2.2.2.2.2
    exact last.trans ((focusAt_marks ..).1.trans (by dsimp only; rw [three.1,two.1,one.1,same]))
  refine done _ _ ?_ _ _ _ rfl
  rfl

/-- A closed window has no editors. -/
theorem close_seated (cfg : Config μ lim α) (s : State μ lim α) : (close cfg s).state.Seated :=
  ⟨fun no => (nomatch no),fun no => (nomatch no)⟩

/-- After a presentation each editor belongs to a view of the new tree, whatever was there before. -/
theorem present_seated (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) (root : LaidOut μ lim) :
    (present cfg s now root fresh).state.Seated := by
  let session := (Lifecycle.step s.session (some root.source)).1
  let ctx : Grab.Context μ lim := { root, session, accept := cfg.accept }
  have done (next : State μ lim α) (shown : next.root = some root) (life : next.session = session)
      (scope : Focus.Scope) (result : Grab.Batch μ lim (Grab.token s.grab)) :
      let a := dispatch cfg ctx next result
      let b := refreshContest cfg ctx a.state
      let c := track cfg b.state s.pointer
      let f := (focusAt {c.state with scope,behind := c.state.behind && !fresh} s.focus fresh none true).state
      ∀ out : State μ lim α, out.editor = f.editor → out.multiline = f.multiline → out.focus = f.focus →
        out.root = some root → out.session = session → out.Seated := by
    intro a b c f out editor many focus tree lives
    have one : Tame a.state {next with grab := result.state} := dispatch_tame ..
    have two : Tame b.state a.state := by
      dsimp only [b,refreshContest]
      repeat' split
      all_goals first
        | exact .rfl
        | exact cancel_tame ..
    have three : Tame c.state {next with grab := result.state} := (track_tame ..).trans (two.trans one)
    have four : Tame f {c.state with scope,behind := c.state.behind && !fresh} := focusAt_tame ..
    have seat := focusAt_seated {c.state with scope,behind := c.state.behind && !fresh} s.focus fresh none true
    unfold State.Seated focused at seat ⊢
    rw [show (focusAt {c.state with scope,behind := c.state.behind && !fresh} s.focus fresh none true).state.root = some root from
        four.1.trans (three.1.trans shown),
      show (focusAt {c.state with scope,behind := c.state.behind && !fresh} s.focus fresh none true).state.session = session from
        four.2.2.2.2.1.trans (three.2.2.2.2.1.trans life)] at seat
    rw [editor,many,focus,tree,lives]
    exact seat
  refine done _ ?_ ?_ _ _ _ rfl rfl rfl rfl rfl <;> rfl

/-- Finished text for a field that edits a secret. If the new text is within the public limits, the field
holds it and the program is told, whatever the old text was. Otherwise the field stays as it is, and the
only thing that comes out is one fixed error. -/
theorem native_typed (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) (value : String)
    (f : LiveField μ lim) (ed : Editor lim) (live : s.liveField = some f) (line : f.text = .line ed)
    (hidden : ed.input.secret = true) :
    let out := native cfg s now (.text (.commit value))
    let edit := ed.input.buffer.apply (.insert (Field.singleLine value))
    (∀ b, edit = .ok b → f.text.accepts b = true → out.errors = [] ∧
      (∃ next, out.state.liveField = some {f with text := next} ∧ next.buffer = b) ∧
      ∃ before after, out.emissions = before ++
        EventDispatch.emissions (EventDispatch.run f.target (.changed b.text) cfg.handler) ++ after) ∧
    ((∀ b, edit = .ok b → f.text.accepts b = false) → out.errors = [.secretRefused] ∧
      ∃ next, out.state.liveField = some {f with text := next} ∧ next.buffer = f.text.buffer) := by
  obtain ⟨target,owner,text⟩ := f
  dsimp only at line
  subst line
  -- What the router does with the text in any state with these parts.
  have here (t : State μ lim α) (at' : t.liveField = some ⟨target,owner,.line ed⟩) :
      routeEvent (cfg.during none) t ⟨.text (.commit value),false⟩ =
        changed (cfg.during none) {t with editor := some ed.endLocal} .insert
          (ed.input.step (.commit (Field.singleLine value))) := by
    unfold State.liveField at at'
    cases foc : focused t with
    | none => rw [foc] at at'; cases at'
    | some x =>
      cases own : Lifecycle.owner? t.session x.id with
      | none => simp [foc,own] at at'
      | some o =>
        cases area : t.multiline.lookup o with
        | some e => simp [foc,own,area,pure] at at'
        | none =>
          cases edit : t.editor with
          | none => simp [foc,own,area,edit] at at'
          | some e =>
            simp only [foc,own,area,edit,bind,Option.bind,pure,Option.some.injEq,LiveField.mk.injEq,
              FieldText.line.injEq] at at'
            obtain ⟨rfl,rfl,rfl⟩ := at'
            have none' : activeEditor t = none := by
              unfold focused at foc
              cases id : t.focus with
              | none => simp [id] at foc
              | some i =>
                cases root : t.root with
                | none => simp [id,root] at foc
                | some r =>
                  simp only [id,root,bind,Option.bind] at foc
                  have same := List.find?_some foc
                  simp only [Bool.and_eq_true,beq_iff_eq] at same
                  simp [activeEditor,id,← same.1,own,area]
            simp [routeEvent,RawEvent.resets,none',edit,TextEvent.replaces,TextEvent.act]
  have run (t : State μ lim α) (at' : t.liveField = some ⟨target,owner,.line ed⟩) :
      let r := routeEvent (cfg.during none) t ⟨.text (.commit value),false⟩
      r.state.session = t.session ∧
      (∀ b, ed.input.buffer.apply (.insert (Field.singleLine value)) = .ok b →
        FieldText.accepts (.line ed) b = true → r.errors = [] ∧
        (∃ next, r.state.liveField = some ⟨target,owner,next⟩ ∧ next.buffer = b) ∧
        r.emissions = EventDispatch.emissions
          (EventDispatch.run target (.changed b.text) cfg.handler)) ∧
      ((∀ b, ed.input.buffer.apply (.insert (Field.singleLine value)) = .ok b →
        FieldText.accepts (.line ed) b = false) → r.errors = [.secretRefused] ∧
        ∃ next, r.state.liveField = some ⟨target,owner,next⟩ ∧ next.buffer = ed.input.buffer) := by
    intro r
    have foc : focused t = some target := by
      unfold State.liveField at at'
      cases foc : focused t with
      | none => rw [foc] at at'; cases at'
      | some x =>
        cases own : Lifecycle.owner? t.session x.id with
        | none => simp [foc,own] at at'
        | some o =>
          cases area : t.multiline.lookup o <;> cases edit : t.editor <;>
            simp [foc,own,area,edit,pure] at at' <;> simp [at'.1]
    have put (e : Editor lim) := setField_live t _ at' (.line e) trivial
    have foc' (e : Editor lim) : focused {t with editor := some e} = some target := foc
    have secret' : ed.endLocal.input.secret = true := by
      unfold Editor.endLocal
      split <;> first | exact hidden | (simp [TextInput.cancel,hidden])
    have buffer' : ed.endLocal.input.buffer = ed.input.buffer := by
      unfold Editor.endLocal
      split <;> rfl
    have shown : r = _ := here t at'
    rw [shown]
    unfold changed
    refine ⟨by repeat' split
               all_goals rfl,?_⟩
    simp only [Option.elim_some,foc',TextInput.step,TextInput.edit,EditHistory.apply]
    have cur : ed.input.history.current = ed.input.buffer := rfl
    rw [cur]
    cases done : ed.input.buffer.apply (.insert (Field.singleLine value)) with
    | error e =>
      simp only [Except.map,TextInput.guarded,secret',↓reduceIte]
      exact ⟨fun _ no => (by cases no),fun _ => ⟨by simp,_,put _,buffer'⟩⟩
    | ok b =>
      have now' : (ed.input.history.record b).current = b := by
        unfold EditHistory.record
        split <;> rfl
      cases short : TextInput.short lim b.clusters with
      | true =>
        simp only [Except.map,TextInput.guarded,secret',↓reduceIte,TextInput.fits,TextInput.buffer,now',short,
          TextInput.tells,Bool.not_true,Bool.and_false,Bool.false_eq_true,beq_self_eq_true,Bool.true_or,
          Bool.and_self]
        refine ⟨fun b' eq _ => ?_,fun no => ?_⟩
        · cases eq
          exact ⟨by simp,⟨_,put _,now'⟩,rfl⟩
        · have := no b rfl
          simp [FieldText.accepts,short] at this
      | false =>
        simp only [Except.map,TextInput.guarded,secret',↓reduceIte,TextInput.fits,TextInput.buffer,now',short,
          Bool.not_false,beq_self_eq_true,Bool.true_or,Bool.and_self]
        refine ⟨fun b' eq yes => ?_,fun _ => ⟨by simp,_,put _,buffer'⟩⟩
        cases eq
        simp [FieldText.accepts,FieldText.secret,hidden,short] at yes
  -- A drag of the program itself comes first and changes neither the field nor the errors.
  have got (t : State μ lim α) (at' : t.liveField = some ⟨target,owner,.line ed⟩) :
      ∃ u : State μ lim α, u.session = t.session ∧ u.liveField = some ⟨target,owner,.line ed⟩ ∧ ∃ before,
        let r := routeEvent (cfg.during none) u ⟨.text (.commit value),false⟩
        receive (cfg.during none) t ⟨.text (.commit value),false⟩ = {r with emissions := before ++ r.emissions} := by
    simp only [receive,Id.run,pure]
    split
    · exact ⟨t,rfl,at',[],by simp⟩
    · split
      · rename_i ctx _
        exact ⟨{t with transfer := (transferEvent (cfg.during none) ctx t ⟨.text (.commit value),false⟩).1},
          rfl,at',_,rfl⟩
      · exact ⟨{t with transfer := none},rfl,at',[],by simp⟩
  obtain ⟨u,kept,live',before,eq⟩ := got {s with activation := s.activation.tick lim now} live
  obtain ⟨own,good,bad⟩ := run u live'
  have events : (Validator.run lim s.stream [.text (.commit value)]).events = [⟨.text (.commit value),false⟩] := by
    change ((Validator.step lim s.stream (.text (.commit value))).events.reverseAux []).reverse = _
    simp [Validator.step,RawEvent.clamp,RawEvent.resets,Validator.State.Allows]
  have quiet (a : Activation.State) : a.observe ⟨.text (.commit value),false⟩ = (a,none) := by
    simp [Activation.State.observe,Activation.genuine]
  intro out edit
  have shown : out = _ := native_ordinary cfg s now (.text (.commit value)) (fun k no => by cases no)
  simp only [ordinary,events,List.foldl_cons,List.foldl_nil,appendOrdinary,quiet,eq,List.nil_append] at shown
  have field : out.state.liveField =
      (routeEvent (cfg.during none) u ⟨.text (.commit value),false⟩).state.liveField := by
    rw [shown]
    unfold State.liveField focused
    simp only [own,kept]
  rw [field]
  constructor
  · intro b ok fine
    obtain ⟨clean,there,told⟩ := good b ok fine
    refine ⟨by rw [shown]; exact clean,there,before,plain (subscribed cfg.subscriptions ⟨.text (.commit value),false⟩ none),?_⟩
    rw [shown]
    dsimp only
    rw [told]
  · intro no
    obtain ⟨err,there⟩ := bad no
    exact ⟨by rw [shown]; exact err,there⟩

/-- A secret field never asks for a write, whatever the event is. -/
theorem native_secret (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) (raw : RawEvent)
    (h : ∀ f, s.liveField = some f → f.secret = true) :
    ∀ c ∈ (native cfg s now raw).clips, ∃ ticket, c = .read ticket := by
  by_cases mine : ∀ k, raw = .key k → fieldChord k = none ∨ s.liveField = none
  · rw [native_ordinary cfg s now raw mine]
    exact fun _ m => (List.not_mem_nil m).elim
  · simp only [Classical.not_forall,not_or] at mine
    obtain ⟨k,rfl,chord,live⟩ := mine
    obtain ⟨action,chord⟩ := Option.ne_none_iff_exists'.mp chord
    obtain ⟨f,live⟩ := Option.ne_none_iff_exists'.mp live
    cases busy : f.text.composing with
    | true =>
      rw [(native_field_composing cfg s now k action f chord live busy).1]
      exact fun _ m => (List.not_mem_nil m).elim
    | false =>
      by_cases paste : action = .paste
      · exact fun c m => ⟨_,native_paste_clips cfg s now k f (paste ▸ chord) live busy c m⟩
      · rw [native_field_idle cfg s now k action f chord live busy paste (.inl (h f live))]
        exact fun _ m => (List.not_mem_nil m).elim

/-- A live field belongs to the view with the focus. -/
theorem State.liveField_target (s : State μ lim α) (f : LiveField μ lim) (h : s.liveField = some f) :
    focused s = some f.target := by
  unfold State.liveField at h
  simp only [bind,pure] at h
  obtain ⟨t,at',h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨o,_,h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · cases h; exact at'
  · obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    cases h; exact at'

private theorem answer_clips (cfg : Config μ lim α) (token : Option UserActivation) (s : State μ lim α)
    (e : Event) (c : Clip) (h : c ∈ (answer cfg token s e).clips) :
    (∃ k action t f, e = ⟨.key k,false⟩ ∧ fieldChord k = some action ∧ action ≠ .paste ∧ token = some t ∧
      s.liveField = some f ∧ f.secret = false ∧ c = .write t f.text.selected) ∨
    ∃ k f, e = ⟨.key k,false⟩ ∧ fieldChord k = some .paste ∧ s.liveField = some f ∧
      f.text.composing = false ∧ c = .read s.tickets := by
  rcases answer_cases cfg token s e with eq | ⟨k,action,f,rfl,chord,live,eq⟩
  · rw [eq,receive_clips] at h; cases h
  · rw [eq] at h
    unfold fieldAnswer at h
    split at h
    · cases h
    rename_i settled
    split at h
    · rename_i paste
      subst paste
      split at h
      · cases h
      cases List.mem_singleton.mp h
      exact .inr ⟨k,f,rfl,chord,live,by simpa using settled,rfl⟩
    rename_i write
    split at h
    · cases h
    rename_i shown
    have open' : f.secret = false := by simp at shown; exact shown.1
    split at h
    · cases List.mem_singleton.mp h
      exact .inl ⟨k,_,_,f,rfl,chord,write,rfl,live,open',rfl⟩
    · split at h
      · cases h
      · cases List.mem_singleton.mp h
        exact .inl ⟨k,_,_,f,rfl,chord,write,rfl,live,open',rfl⟩
    · cases h

/-- Every write that a batch asks for has the token that the ledger issued for one key press of that
batch, and the ledger accepts it at that moment. -/
theorem batch_clips (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) (raw : List RawEvent)
    (token : UserActivation) (text : String) (h : .write token text ∈ (batch cfg s now raw).clips) :
    ∃ before e after, (batch cfg s now raw).events = before ++ e :: after ∧
      let ledger := before.foldl (fun l e => (l.observe e).1) (s.activation.tick lim now)
      Activation.genuine e = true ∧ (ledger.observe e).2 = some token ∧
        (ledger.observe e).1.accepts lim token = true := by
  rw [batch_events]
  rw [batch_eq] at h
  have aux (es : List Event) : ∀ o : Output μ lim α, .write token text ∈ (es.foldl (appendEvent cfg) o).clips →
      .write token text ∈ o.clips ∨ ∃ before e after, es = before ++ e :: after ∧
        let ledger := before.foldl (fun l e => (l.observe e).1) o.state.activation
        Activation.genuine e = true ∧ (ledger.observe e).2 = some token ∧
          (ledger.observe e).1.accepts lim token = true := by
    induction es with
    | nil => exact fun _ h => .inl h
    | cons e es ih =>
      intro o h
      rcases ih _ h with here | ⟨before,x,after,rfl,rest⟩
      · rcases List.mem_append.mp here with old | new
        · exact .inl old
        · rcases answer_clips _ _ _ _ _ new with ⟨k,action,t,f,rfl,chord,write,issued,_,_,eq⟩ | ⟨_,_,_,_,_,_,eq⟩
          · cases eq
            obtain ⟨t',issued',ok⟩ := fieldChord_token (lim := lim) chord write o.state.activation
            cases issued'.symm.trans issued
            exact .inr ⟨[],_,es,rfl,chord_genuine chord write,issued,ok⟩
          · cases eq
      · exact .inr ⟨e :: before,x,after,rfl,rest⟩
  rcases aux _ _ h with old | new
  · cases old
  · exact new

/-- After one native input the ledger of the router accepts the token of every write. -/
theorem native_clips (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) (raw : RawEvent)
    (token : UserActivation) (text : String) (h : .write token text ∈ (native cfg s now raw).clips) :
    (native cfg s now raw).state.activation.accepts lim token = true := by
  by_cases key : ∃ k, raw = .key k
  · obtain ⟨k,rfl⟩ := key
    rw [native_close] at h ⊢
    simp only [oneKey,appendEvent,List.nil_append] at h
    rcases answer_clips _ _ _ _ _ h with ⟨_,_,t,_,same,chord,write,issued,_,_,eq⟩ | ⟨_,_,_,_,_,_,eq⟩
    · cases eq
      obtain ⟨t',issued',ok⟩ := fieldChord_token (lim := lim) chord write (s.activation.tick lim now)
      rw [← same] at issued' ok
      cases issued'.symm.trans issued
      exact ok
    · cases eq
  · rw [native_ordinary cfg s now raw fun k eq => absurd ⟨k,eq⟩ key] at h
    cases h

/-- A secret view with the keyboard makes its field secret. -/
theorem State.concealed_secret (s : State μ lim α) (t : HitTarget μ lim) (at' : focused s = some t)
    (hidden : concealed t = true) (f : LiveField μ lim) (live : s.liveField = some f) : f.secret = true := by
  have := s.liveField_target f live
  rw [at'] at this
  cases this
  simp [LiveField.secret,hidden]

/-- A command that waits to start a drag does not change which field has the keyboard. -/
theorem State.arm_liveField (s : State μ lim α) (drag : DragDrop.State lim) :
    (s.arm drag).liveField = s.liveField := by
  unfold State.arm
  repeat' split
  all_goals rfl

/-- Focus and its notifications leave validation to actual input. -/
theorem requestFocus_stream (cfg : Config μ lim α) (s : State μ lim α) (id : NodeId) :
    (requestFocus cfg s id).state.stream = s.stream := (focusAt_tame ..).2.2.2.1

/-- A timer can settle a gesture without changing the validated stream. -/
theorem clock_stream (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) :
    (clock cfg s now).state.stream = s.stream := (clock_tame cfg s now).2.2.2.1

/-- Accepting or refusing a field reply leaves the validated stream intact. -/
theorem pasted_stream (cfg : Config μ lim α) (s : State μ lim α) (ticket : Nat) (text : String) :
    (pasted cfg s ticket text).state.stream = s.stream := by
  have set (s : State μ lim α) o (f : FieldText lim) : (s.setField o f).stream = s.stream := by
    cases f <;> rfl
  unfold pasted
  dsimp only
  repeat' split
  all_goals first | rfl | exact set _ _ _

/-- Geometry changes reproject only the retained coordinates. Held buttons
and pointer crossing state keep their existing validation history. -/
def rescaledStream (lim : Limits) (ratio : Rat) (s : Validator.State) : Validator.State :=
  let edge := fun x : Len =>
    let n := Len.ofRat (x.toRat * ratio)
    let side := (lim.side : Int)*64
    Len.mk (max (-side) (min side n.units))
  let point := fun p : Point => (⟨edge p.x,edge p.y⟩ : Point)
  {s with last := point s.last,pinch := s.pinch.map point}

/-- Exact stream projection of the scale handoff. -/
theorem rescale_stream (cfg : Config μ lim α) (s : State μ lim α) (ratio : Rat) :
    (rescale cfg s ratio).state.stream = rescaledStream lim ratio s.stream := rfl

/-! ## What replaces the presented tree (Plan.md §4.6 H-1, §4.7 V-5)

`present` installs a tree and `close` removes it. Everything else in this file keeps the tree and
the session of the last presentation, so a hit test between two frames asks the tree that is on
the screen. -/

/-- Both states present the same tree with the same registered lifetimes. -/
def Shows (a b : State μ lim α) : Prop := a.root = b.root ∧ a.session = b.session

/-- Every state presents what it presents. -/
theorem Shows.refl (a : State μ lim α) : Shows a a := ⟨rfl,rfl⟩

/-- Two steps that keep the presentation keep it together. -/
theorem Shows.trans {a b c : State μ lim α} (x : Shows a b) (y : Shows b c) : Shows a c :=
  ⟨x.1.trans y.1,x.2.trans y.2⟩

private theorem lose_root (cfg : Config μ lim α) (s : State μ lim α) :
    (lose cfg s).state.root = s.root := by
  unfold lose
  simp only [merge]
  refine (track_tame ..).1.trans ((cancel_tame ..).1.trans ?_)
  split
  · rfl
  · exact (dispatch_tame ..).1

private theorem pointer_root (cfg : Config μ lim α) (s : State μ lim α) (e : Event) :
    (pointer cfg s e).state.root = s.root := by
  unfold pointer
  dsimp only
  split
  · exact (track_tame ..).1
  · simp only [merge]
    refine (hover_tame ..).1.trans ?_
    have either (c : Prop) [Decidable c] (a b : Output μ lim α) (l : a.state.root = s.root)
        (r : b.state.root = s.root) : (if c then a else b).state.root = s.root := by
      split <;> assumption
    exact either _ _ _ ((focusAt_tame ..).1.trans (track_tame ..).1)
      ((dispatch_tame ..).1.trans (track_tame ..).1)

private theorem routeEvent_root (cfg : Config μ lim α) (s : State μ lim α) (e : Event) :
    (routeEvent cfg s e).state.root = s.root := by
  unfold routeEvent
  split
  · exact lose_root ..
  split
  · exact pointer_root ..
  · exact pointer_root ..
  · rfl
  · split
    · rfl
    · have multi := (multiline_tame cfg s e none).1
      dsimp only
      split
      · exact multi
      · refine Eq.trans ?_ multi
        unfold physical
        repeat' split
        all_goals first
          | rfl
          | exact (keys_tame ..).1
          | exact (changed_tame ..).1
  · repeat' split
    all_goals first
      | rfl
      | exact (multiline_tame ..).1
      | exact (changed_tame ..).1
  · rfl

private theorem deliver_root (cfg : Config μ lim α) (es : List Event) (o : Output μ lim α) :
    (es.foldl (deliver cfg) o).state.root = o.state.root := by
  induction es generalizing o with
  | nil => rfl
  | cons e es ih =>
    refine (ih _).trans ?_
    show (answer (cfg.during (o.state.activation.observe e).2) (o.state.activation.observe e).2
      o.state e).state.root = _
    rcases answer_cases (cfg.during (o.state.activation.observe e).2) (o.state.activation.observe e).2
      o.state e with eq | ⟨_,_,_,_,_,live,eq⟩
    · rw [eq]
      simp only [receive,Id.run,pure]
      repeat' split
      all_goals exact routeEvent_root ..
    · rw [eq]
      exact (fieldAnswer_tame _ _ _ _ _ _ live).1

/-- No input from the display replaces the tree or registers a lifetime. This covers the wheel, a
drag, typing and a loss of the input. -/
theorem batch_shows (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) (raw : List RawEvent) :
    Shows (batch cfg s now raw).state s :=
  ⟨deliver_root cfg _ {state := {s with activation := s.activation.tick lim now}},
    (batch_state cfg s now raw).2.1⟩

/-- The same for one event. -/
theorem native_shows (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) (raw : RawEvent) :
    Shows (native cfg s now raw).state s := batch_shows cfg s now [raw]

/-- The same for the loss of a pointing device. -/
theorem cancelPointer_shows (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) :
    Shows (cancelPointer cfg s now).state s :=
  ⟨deliver_root cfg _ {state := {s with activation := s.activation.tick lim now}},
    (cancelPointer_state cfg s now).2.1⟩

/-- Focus moves in the presented tree, and the monitor of protected actions does not hear of it. -/
theorem requestFocus_shows (cfg : Config μ lim α) (s : State μ lim α) (id : NodeId) :
    Shows (requestFocus cfg s id).state s ∧ (requestFocus cfg s id).state.gate = s.gate := by
  simp only [requestFocus,focusAt]
  split <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

/-- The text of the clipboard enters a field of the presented tree and nothing else. -/
theorem pasted_shows (cfg : Config μ lim α) (s : State μ lim α) (ticket : Nat) (text : String) :
    Shows (pasted cfg s ticket text).state s ∧ (pasted cfg s ticket text).state.gate = s.gate := by
  have set (s : State μ lim α) o (f : FieldText lim) :
      Shows (s.setField o f) s ∧ (s.setField o f).gate = s.gate := by
    cases f <;> exact ⟨⟨rfl,rfl⟩,rfl⟩
  unfold pasted
  dsimp only
  repeat' split
  all_goals first
    | exact ⟨⟨rfl,rfl⟩,rfl⟩
    | exact set s.answered _ _

/-- A command that waits to start a drag keeps the presented tree. -/
theorem State.arm_shows (s : State μ lim α) (drag : DragDrop.State lim) :
    Shows (s.arm drag) s ∧ (s.arm drag).gate = s.gate := ⟨⟨rfl,rfl⟩,rfl⟩

/-- A refused cut keeps the presented tree. -/
theorem refusedCut_shows (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) (k : KeyEvent)
    (f : LiveField μ lim) (hit : cutTarget? s k = some f) :
    Shows (refusedCut cfg s now k f hit).state s ∧ (refusedCut cfg s now k f hit).state.gate = s.gate :=
  ⟨⟨rfl,rfl⟩,rfl⟩

/-- A change of the scale cancels interactions with the tree but does not replace it. -/
theorem rescale_shows (cfg : Config μ lim α) (s : State μ lim α) (ratio : Rat) :
    Shows (rescale cfg s ratio).state s := by
  refine ⟨?_,rfl⟩
  simp only [rescale,merge]
  refine (cancel_tame ..).1.trans ?_
  split
  · rfl
  · exact (dispatch_tame ..).1

/-- `present` shows exactly the tree it is given, and `close` leaves none. Both advance the session
by one step. The theorems above cover the other steps of a window. -/
theorem replaced (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) (root : LaidOut μ lim) :
    ((present cfg s now root fresh).state.root = some root ∧
      (present cfg s now root fresh).state.session = (Lifecycle.step s.session (some root.source)).1) ∧
    (close cfg s).state.root = none ∧
      (close cfg s).state.session = (Lifecycle.step s.session none).1 :=
  ⟨⟨rfl,rfl⟩,rfl,rfl⟩

/-! ## What the monitor of protected actions hears (Plan.md §4.6 H-8)

`Config.observe` is called in one place, with the presented tree. These theorems say which steps call
it, with what, and that the recorded pointer moves with it. -/

-- A reaction to an event neither moves the pointer nor speaks to the monitor.
private def Calm (a b : State μ lim α) : Prop :=
  a.gate = b.gate ∧ a.pointer = b.pointer ∧ a.activation = b.activation ∧ a.session = b.session

private theorem Calm.rfl {a : State μ lim α} : Calm a a := ⟨Eq.refl _,Eq.refl _,Eq.refl _,Eq.refl _⟩

private theorem Calm.trans {a b c : State μ lim α} (x : Calm a b) (y : Calm b c) : Calm a c :=
  ⟨x.1.trans y.1,x.2.1.trans y.2.1,x.2.2.1.trans y.2.2.1,x.2.2.2.trans y.2.2.2⟩

private theorem focusAt_calm (s : State μ lim α) (f : Focus.State) (m : Bool) (p : Option Point) (k : Bool) :
    Calm (focusAt s f m p k).state s := by
  dsimp only [focusAt]
  split <;> exact .rfl

private theorem advance_calm (cfg : Config μ lim α) (s : State μ lim α) (i : Arena.Input) :
    Calm (advance cfg s i).state s := by
  unfold advance
  split <;> exact .rfl

private theorem cancel_calm (cfg : Config μ lim α) (s : State μ lim α) :
    Calm (cancelContest cfg s).state s := advance_calm cfg s .cancel

private theorem begin_calm (cfg : Config μ lim α) (s : State μ lim α)
    (r : Grab.Recipient μ lim) (p : Option Point) : Calm (beginContest cfg s r p).state s := by
  have start (o : Output μ lim α) (h : Calm o.state s) :
      Calm (beginContest.start cfg s r p o).state s := by
    unfold beginContest.start
    dsimp only
    split <;> exact h
  unfold beginContest
  split
  · split
    · exact .rfl
    · exact start _ (cancel_calm cfg s)
  · exact start _ .rfl

private theorem multiline_calm (cfg : Config μ lim α) (s : State μ lim α) (e : Event)
    (r : Option Lifecycle.Owner) : Calm (multilineInput cfg s e r).2.state s := by
  simp only [multilineInput,Id.run,pure]
  repeat' split
  all_goals exact .rfl

private theorem notify_calm (cfg : Config μ lim α) (s : State μ lim α)
    (d : Grab.Delivery μ lim) :
    Calm (notify cfg s d cmd).state s := by
  unfold notify
  dsimp only
  repeat' split
  all_goals first
    | exact .rfl
    | exact multiline_calm ..

private theorem hover_calm (cfg : Config μ lim α) (s : State μ lim α)
    (n : Option (Grab.Recipient μ lim)) (m y : Bool) (p : Option Point) :
    Calm (hover cfg s n m y p).state s := by
  obtain ⟨_,_,h⟩ := hover_state cfg s n m y p
  rw [h]
  exact .rfl

private theorem scroll_calm (s : State μ lim α) (t : HitTarget μ lim)
    (f : Scroll.State → Option Scroll.State) : Calm (scroll s t f) s := by
  simp only [scroll,Id.run,bind,pure]
  generalize t.node :: t.ancestors = xs
  split
  · rename_i r e
    refine forIn_keeps (fun r : Option (State μ lim α) × Unit => ∀ x ∈ r.1, Calm x s) _ ?_ xs
      (none,()) (by simp) r e
    intro t b h
    repeat' split
    all_goals first
      | exact h
      | (intro x hx; cases hx; exact .rfl)
      | (intro x hx; cases hx)
  · exact .rfl

private theorem dragSelection_calm (s : State μ lim α) (r : Grab.Recipient μ lim) (p : Point) :
    Calm (dragSelection s r p) s := by
  simp only [dragSelection,Id.run,pure]
  repeat' split
  all_goals exact .rfl

private theorem delivery_calm (cfg : Config μ lim α) (ctx : Grab.Context μ lim)
    (s : State μ lim α) (d : Grab.Delivery μ lim) : Calm (delivery cfg ctx s d cmd).state s := by
  unfold delivery
  dsimp only
  split
  · simp only [merge]
    exact (notify_calm ..).trans ((cancel_calm ..).trans .rfl)
  · split
    · exact (cancel_calm ..).trans .rfl
    · simp only [merge]
      refine (notify_calm ..).trans ((advance_calm ..).trans ((begin_calm ..).trans ?_))
      split
      · refine (focusAt_calm ..).trans ?_
        simp only [Id.run,pure]
        repeat' split
        all_goals exact .rfl
      · simp only [Id.run,pure]
        repeat' split
        all_goals exact .rfl
  · simp only [merge]
    exact (notify_calm ..).trans (Calm.trans .rfl (advance_calm ..))
  · have same : ∀ e, Calm (merge (advance cfg s (.event s.activation.now e))
        (notify cfg (advance cfg s (.event s.activation.now e)).state d)).state s := by
      intro e
      simp only [merge]
      exact (notify_calm ..).trans (advance_calm ..)
    repeat' split
    all_goals first
      | exact same _
      | exact (scroll_calm ..).trans (same _)
      | exact (dragSelection_calm ..).trans (same _)
  · exact notify_calm ..

private theorem dispatch_calm (cfg : Config μ lim α) (ctx : Grab.Context μ lim)
    (s : State μ lim α) {start : Option Grab.Token} (batch : Grab.Batch μ lim start) :
    Calm (dispatch cfg ctx s batch).state s := by
  unfold dispatch
  suffices ∀ (ds : List (Grab.Delivery μ lim)) (o : Output μ lim α),
      Calm (ds.foldl (fun out d => merge out (delivery cfg ctx out.state d s.approvedCommand)) o).state o.state from
    this _ _
  intro ds
  induction ds with
  | nil => exact fun _ => .rfl
  | cons d ds ih => exact fun o => (ih _).trans (delivery_calm ..)

private theorem expired_calm (cfg : Config μ lim α) (s : State μ lim α) :
    Calm (expired cfg s).state s := by
  unfold expired
  split
  · have one : Calm (match context cfg s with
        | none => ({state := s} : Output μ lim α)
        | some ctx => dispatch cfg ctx s (Grab.finish s.grab)).state s := by
      split
      · exact .rfl
      · exact dispatch_calm ..
    exact one
  · exact .rfl

private theorem clock_calm (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) :
    Calm (clock cfg s now).state {s with activation := s.activation.tick lim now} := by
  have one := (advance_calm cfg (expired cfg {s with activation := s.activation.tick lim now}).state
    (.tick (s.activation.tick lim now).now)).trans (expired_calm ..)
  unfold clock
  dsimp only [merge]
  split <;> exact one

/-- Time mints no activation, also when it ends a press. -/
theorem clock_activation (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) :
    (clock cfg s now).state.activation = s.activation.tick lim now := (clock_calm cfg s now).2.2.1

/-- Time passes over the presented tree, and it is no sample for the monitor of protected actions. -/
theorem clock_shows (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) :
    Shows (clock cfg s now).state s ∧ (clock cfg s now).state.gate = s.gate :=
  ⟨⟨(clock_tame cfg s now).1,(clock_calm cfg s now).2.2.2⟩,(clock_calm cfg s now).1⟩

private theorem changed_calm (cfg : Config μ lim α) (s : State μ lim α)
    (a : TextInput.Act) (r : Result (TextInput lim)) : Calm (changed cfg s a r).state s := by
  unfold changed
  split <;> exact .rfl

private theorem keys_calm (cfg : Config μ lim α) (s : State μ lim α) (k : KeyEvent) :
    Calm (keys cfg s k).state s := by
  unfold keys
  have same : Calm (if k.down then s else
      {s with keyboard := s.keyboard.filter fun pair => pair.2 != k.physical}) s := by
    split <;> exact .rfl
  generalize (if k.down then s else
    {s with keyboard := s.keyboard.filter fun pair => pair.2 != k.physical}) = t at *
  dsimp only
  refine Calm.trans ?_ same
  repeat' split
  all_goals first
    | exact .rfl
    | exact scroll_calm ..
    | exact changed_calm ..
    | exact focusAt_calm ..

private theorem fieldAnswer_calm (cfg : Config μ lim α) (token : Option UserActivation) (held : Bool)
    (s : State μ lim α) (f : LiveField μ lim) (action : TextField.Action) :
    Calm (fieldAnswer cfg token held s f action).state s := by
  have set (text : FieldText lim) : Calm (s.setField f.owner text) s := by cases text <;> exact .rfl
  unfold fieldAnswer
  repeat' split
  all_goals first
    | exact .rfl
    | exact set _

-- Where the pointer is does not change whose lifetimes are registered.
private theorem track_calm (cfg : Config μ lim α) (s : State μ lim α) (at' : Option Point)
    (m y : Bool) (p : Option Point) : (track cfg s at' m y p).state.activation = s.activation ∧
      (track cfg s at' m y p).state.session = s.session := by
  unfold track
  split <;> exact (hover_calm ..).2.2

/-- Where an accepted event leaves the pointer. An event that loses the input takes it out of the
window, like a departure. `none` is an event that the monitor does not hear of. -/
def placed (e : Event) : Option (Option Point) :=
  if e.raw.resets then some none else
  match e.raw with
  | .pointer p => some (if p.action == .leave then none else some p.position)
  | .scroll p => some (some p.position)
  | _ => none

/-- The monitor and the pointer after the pointer was seen at a place. Without a presented tree there
is nothing to observe, but the pointer is still recorded. -/
def seen (cfg : Config μ lim α) (ctx : Option (Grab.Context μ lim)) (now : Instant)
    (a : α × Option Point) (at' : Option Point) : α × Option Point :=
  ((ctx.map fun c => cfg.observe a.1 c now at').getD a.1,at')

/-- The same after one accepted event. -/
def heard (cfg : Config μ lim α) (ctx : Option (Grab.Context μ lim)) (now : Instant)
    (a : α × Option Point) (e : Event) : α × Option Point :=
  (placed e).elim a (seen cfg ctx now a)

/-- What the monitor and the pointer are now. -/
def State.watch (s : State μ lim α) : α × Option Point := (s.gate,s.pointer)

private theorem Calm.watch {a b : State μ lim α} (h : Calm a b) : a.watch = b.watch :=
  Prod.ext h.1 h.2.1

private theorem track_watch (cfg : Config μ lim α) (s : State μ lim α) (at' : Option Point)
    (m y : Bool) (p : Option Point) :
    (track cfg s at' m y p).state.watch = seen cfg (context cfg s) s.activation.now s.watch at' := by
  unfold track
  split
  · rename_i none
    rw [none]
    exact (hover_calm ..).watch
  · rename_i ctx here
    rw [here]
    exact (hover_calm ..).watch

private theorem lose_watch (cfg : Config μ lim α) (s : State μ lim α) :
    (lose cfg s).state.watch = seen cfg (context cfg s) s.activation.now s.watch none := by
  unfold lose
  simp only [merge]
  rw [track_watch]
  generalize same : (match context cfg s with
    | none => ({state := s} : Output μ lim α)
    | some ctx => dispatch cfg ctx s (Grab.finish s.grab)) = o
  have calm : Calm o.state s := by
    rw [← same]
    split
    · exact .rfl
    · exact dispatch_calm ..
  have root : o.state.root = s.root := by
    rw [← same]
    split
    · rfl
    · exact (dispatch_tame ..).1
  have whole := (cancel_calm cfg o.state).trans calm
  have shown := (cancel_tame cfg o.state).1.trans root
  have here : context cfg s = context cfg (cancelContest cfg o.state).state := by
    simp only [context,shown,whole.2.2.2]
  rw [here,← whole.2.2.1,← whole.watch]
  rfl

private theorem pointer_watch (cfg : Config μ lim α) (s : State μ lim α) (e : Event)
    (kind : e.raw.resets = false) (mine : (placed e).isSome) :
    (pointer cfg s e).state.watch = heard cfg (context cfg s) s.activation.now s.watch e := by
  have start (m y : Bool) (p : Option Point) (at' : Option Point) := track_watch cfg s at' m y p
  have rest (a : Output μ lim α) (at' : Option Point) (c : Grab.Context μ lim → Bool) :
      (match context cfg a.state with
        | none => a
        | some ctx =>
          let routed := Grab.step ctx a.state.grab s.activation.now e
          let out := if c ctx then focusAt a.state none false else dispatch cfg ctx a.state routed
          merge a (merge out (hover cfg out.state (at'.bind (Grab.hoverAt ctx out.state.grab))))).state.watch =
        a.state.watch := by
    split
    · rfl
    · simp only [merge]
      refine (hover_calm ..).watch.trans ?_
      split
      · exact (focusAt_calm ..).watch
      · exact (dispatch_calm ..).watch
  unfold pointer
  dsimp only
  refine (rest _ _ fun ctx => _).trans ((start ..).trans ?_)
  obtain ⟨raw,y⟩ := e
  cases raw <;> simp_all [heard,placed]

private theorem routeEvent_watch (cfg : Config μ lim α) (s : State μ lim α) (e : Event) :
    (routeEvent cfg s e).state.watch = heard cfg (context cfg s) s.activation.now s.watch e := by
  unfold routeEvent
  split
  · rename_i lost
    simp only [heard,placed,lost,↓reduceIte,Option.elim_some,reset,merge]
    exact lose_watch cfg (endPinch s).state
  rename_i kept
  have kept : e.raw.resets = false := by simpa using kept
  split
  · rename_i eq
    exact pointer_watch cfg s e kept (by simp [placed,eq,RawEvent.resets])
  · rename_i eq
    exact pointer_watch cfg s e kept (by simp [placed,eq,RawEvent.resets])
  · rename_i eq
    simp only [heard,placed,eq]
    rfl
  · rename_i eq
    simp only [heard,placed,eq]
    change _ = s.watch
    split
    · rfl
    · have multi := multiline_calm cfg s e none
      split
      · exact multi.watch
      · refine Eq.trans ?_ multi.watch
        unfold physical
        repeat' split
        all_goals first
          | rfl
          | exact (keys_calm ..).watch
          | exact (changed_calm ..).watch
  · rename_i eq
    simp only [heard,placed,eq]
    change _ = s.watch
    repeat' split
    all_goals first
      | rfl
      | exact (multiline_calm ..).watch
      | exact (changed_calm ..).watch
  · rename_i eq
    rw [eq] at kept
    simp only [heard,placed,eq,kept]
    rfl

private theorem answer_watch (cfg : Config μ lim α) (token : Option UserActivation) (s : State μ lim α)
    (e : Event) : (answer (cfg.during token) token s e).state.watch =
      heard cfg (context cfg s) s.activation.now s.watch e := by
  rcases answer_cases (cfg.during token) token s e with eq | ⟨k,_,_,rfl,_,_,eq⟩
  · rw [eq]
    simp only [receive,Id.run,pure]
    repeat' split
    all_goals exact routeEvent_watch (cfg.during token) _ e
  · rw [eq]
    exact (fieldAnswer_calm ..).watch

private theorem deliver_watch (cfg : Config μ lim α) (es : List Event) (o : Output μ lim α) :
    (es.foldl (deliver cfg) o).state.watch =
      es.foldl (heard cfg (context cfg o.state) o.state.activation.now) o.state.watch := by
  induction es generalizing o with
  | nil => rfl
  | cons e es ih =>
    rw [List.foldl_cons,ih,List.foldl_cons]
    have one : (deliver cfg o e).state.watch = _ :=
      answer_watch cfg (o.state.activation.observe e).2 o.state e
    have now : (deliver cfg o e).state.activation.now = o.state.activation.now := by
      show (o.state.activation.observe e).1.now = _
      unfold Activation.State.observe
      split <;> rfl
    have here : context cfg (deliver cfg o e).state = context cfg o.state := by
      have root : (deliver cfg o e).state.root = o.state.root := deliver_root cfg [e] o
      simp only [context,root]
      rfl
    rw [one,now,here]

/-- The monitor hears exactly the accepted events of the pointer, in order, each with the presented
tree and the time of the batch. An event that is dropped is not heard, and a repair is. -/
theorem batch_watch (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) (raw : List RawEvent) :
    (batch cfg s now raw).state.watch =
      (Validator.run lim s.stream raw).events.foldl
        (heard cfg (context cfg s) (s.activation.tick lim now).now) s.watch :=
  deliver_watch cfg _ {state := {s with activation := s.activation.tick lim now}}

/-- The whole batch is routed at one time. -/
theorem batch_now (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) (raw : List RawEvent) :
    (batch cfg s now raw).state.activation.now = (s.activation.tick lim now).now := by
  have all (es : List Event) (o : Output μ lim α) :
      (es.foldl (deliver cfg) o).state.activation.now = o.state.activation.now := by
    induction es generalizing o with
    | nil => rfl
    | cons e es ih =>
      rw [List.foldl_cons,ih]
      show (o.state.activation.observe e).1.now = _
      unfold Activation.State.observe
      split <;> rfl
  exact all _ _

/-- The same for the loss of a pointing device. -/
theorem cancelPointer_watch (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) :
    (cancelPointer cfg s now).state.watch =
      (Validator.repairs lim s.stream).foldl
        (heard cfg (context cfg s) (s.activation.tick lim now).now) s.watch :=
  deliver_watch cfg _ {state := {s with activation := s.activation.tick lim now}}

/-- A new view is one observation, of the new tree at the resting pointer. -/
theorem present_watch (cfg : Config μ lim α) (s : State μ lim α) (now : Instant)
    (root : LaidOut μ lim) :
    (present cfg s now root fresh).state.watch =
      seen cfg (some {root, session := (Lifecycle.step s.session (some root.source)).1, accept := cfg.accept})
        (s.activation.tick lim now).now s.watch s.pointer := by
  unfold present
  simp only [merge]
  refine (focusAt_calm ..).watch.trans ?_
  show (track cfg _ s.pointer).state.watch = _
  rw [track_watch]
  generalize same : refreshContest cfg _ _ = o
  have refreshed (ctx : Grab.Context μ lim) (t : State μ lim α) :
      Calm (refreshContest cfg ctx t).state t ∧ (refreshContest cfg ctx t).state.root = t.root := by
    unfold refreshContest
    repeat' split
    all_goals first
      | exact ⟨.rfl,rfl⟩
      | exact ⟨cancel_calm ..,(cancel_tame ..).1⟩
  have calm := (congrArg (fun o : Output μ lim α => o.state) same) ▸
    (refreshed _ _).1.trans (dispatch_calm ..)
  have shown := (congrArg (fun o : Output μ lim α => o.state) same) ▸
    (refreshed _ _).2.trans (dispatch_tame ..).1
  have here : context cfg o.state =
      some {root, session := (Lifecycle.step s.session (some root.source)).1, accept := cfg.accept} := by
    simp only [context,shown,calm.2.2.2,Option.map_some]
  rw [here,calm.2.2.1,calm.watch]
  rfl

/-- The end of a window is one observation without a pointer, if it presented a tree. -/
theorem close_watch (cfg : Config μ lim α) (s : State μ lim α) :
    (close cfg s).state.watch = seen cfg (context cfg s) s.activation.now s.watch none := by
  have h := congrArg Prod.fst (lose_watch cfg (endPinch s).state)
  exact Prod.ext h rfl

/-- A press that begins a grab was put to the policy of protected actions: the owner of the grab is the
front target at the place of the press, and `allowed` accepted it after the monitor had seen this very
place. Nothing is assumed about a staged drag or the place that was known before. -/
theorem native_admits (cfg : Config μ lim α) (s : State μ lim α) (now : Instant)
    (p : PointerEvent) (b : UInt8) (t : Grab.Token) (free : s.grab = none)
    (down : p.action = .down b)
    (began : Grab.token (native cfg s now (.pointer p)).state.grab = some t) :
    ∃ root q r, s.root = some root ∧ RawEvent.clamp lim (.pointer p) = .pointer q ∧
      let ctx : Grab.Context μ lim := {root,session := s.session,accept := cfg.accept}
      let activation := s.activation.tick lim now
      Grab.pick ctx q.position = some r ∧ t = ⟨r.owner,b⟩ ∧
      (Validator.run lim s.stream [.pointer p]).events = [⟨.pointer q,false⟩] ∧
      allowed cfg ctx {s with activation, gate := cfg.observe s.gate ctx activation.now (some q.position)}
        r.target q.position := by
  obtain ⟨q,clamped⟩ : ∃ q, RawEvent.clamp lim (.pointer p) = .pointer q := ⟨_,rfl⟩
  have action : q.action = .down b := by
    simp only [RawEvent.clamp,RawEvent.pointer.injEq] at clamped
    rw [← clamped]
    exact down
  have ok : s.stream.Allows (.pointer q) := by
    cases yes : decide (s.stream.Allows (.pointer q)) with
    | true => exact of_decide_eq_true yes
    | false =>
      have events : (Validator.run lim s.stream [.pointer p]).events = [] := by
        change ((Validator.step lim s.stream (.pointer p)).events.reverseAux []).reverse = _
        simp [Validator.step,clamped,RawEvent.resets,of_decide_eq_false yes,Validator.State.refuse]
      simp [native,batch,events,free,Grab.token] at began
  have events : (Validator.run lim s.stream [.pointer p]).events = [⟨.pointer q,false⟩] := by
    change ((Validator.step lim s.stream (.pointer p)).events.reverseAux []).reverse = _
    simp [Validator.step,clamped,RawEvent.resets,ok]
  let activation := s.activation.tick lim now
  let cfg' := cfg.during (activation.observe ⟨.pointer q,false⟩).2
  obtain ⟨x,reach⟩ : ∃ x, (native cfg s now (.pointer p)).state.grab =
      (pointer cfg' {s with activation,transfer := x} ⟨.pointer q,false⟩).state.grab := by
    have received : (native cfg s now (.pointer p)).state.grab =
        (receive cfg' {s with activation} ⟨.pointer q,false⟩).state.grab := by
      simp [native,batch,events,deliver,answer,fieldKey,activation,cfg']
    rw [received]
    simp only [receive,Id.run,pure]
    repeat' split
    all_goals exact ⟨_,rfl⟩
  rw [reach] at began
  -- Without a target the press begins nothing.
  have idle (h : ((context cfg' s).bind fun c => Grab.pick c q.position) = none) : False := by
    let u : State μ lim α := {s with activation,transfer := x}
    have zero (o : Output μ lim α) (h : Tame o.state u) : o.state.grab = none := h.free free
    have still : (pointer cfg' u ⟨.pointer q,false⟩).state.grab = none := by
      unfold pointer
      dsimp only
      split
      · exact zero _ (track_tame ..)
      · rename_i ctx here
        simp only [merge]
        refine (hover_tame ..).free ?_
        have either (c : Prop) [Decidable c] (a b : Output μ lim α) (l : a.state.grab = none)
            (r : b.state.grab = none) : (if c then a else b).state.grab = none := by
          split <;> assumption
        refine either _ _ _ ?_ ?_
        · exact (focusAt_tame ..).free (zero _ (track_tame ..))
        · refine (dispatch_tame ..).free ?_
          have none := zero _ (track_tame cfg' u
            (if (q.action == .leave) = true then Option.none else some q.position)
            (q.action == .move) false (some q.position))
          have same : context cfg' s = some ctx := by
            rw [← here]
            have root := (track_tame cfg' u
              (if (q.action == .leave) = true then Option.none else some q.position)
              (q.action == .move) false (some q.position)).1
            have session := (track_calm cfg' u
              (if (q.action == .leave) = true then Option.none else some q.position)
              (q.action == .move) false (some q.position)).2
            simp only [context,root,session]
            rfl
          rw [same] at h
          rcases q with ⟨_,at',mods,stamp⟩
          cases action
          dsimp only at none ⊢
          rw [none]
          exact Grab.misses ctx u.activation.now b at' mods stamp h
    rw [still] at began
    cases began
  rcases Option.eq_none_or_eq_some s.root with shown | ⟨root,shown⟩
  · exact (idle (by simp [context,shown])).elim
  let ctx : Grab.Context μ lim := {root,session := s.session,accept := cfg.accept}
  have here : context cfg' s = some ctx := by simp only [context,shown]; rfl
  rcases Option.eq_none_or_eq_some (Grab.pick ctx q.position) with hit | ⟨r,hit⟩
  · exact (idle (by rw [here]; exact hit)).elim
  have press := press_routed cfg' {s with activation,transfer := x} root q b r shown free action hit
  rw [press] at began
  split at began
  · rename_i ok
    exact ⟨root,q,r,shown,clamped,hit,(Option.some.inj began).symm,events,ok⟩
  · contradiction

/-- One coordinate of a resting pointer in the geometry of another scale. -/
def rescaledPoint (lim : Limits) (ratio : Rat) (p : Point) : Point :=
  let edge := fun x : Len =>
    let n := Len.ofRat (x.toRat * ratio)
    let side := (lim.side : Int)*64
    Len.mk (max (-side) (min side n.units))
  ⟨edge p.x,edge p.y⟩

/-- A change of the scale is no observation. It moves the recorded pointer to the new geometry. -/
theorem rescale_watch (cfg : Config μ lim α) (s : State μ lim α) (ratio : Rat) :
    (rescale cfg s ratio).state.watch = (s.gate,s.pointer.map (rescaledPoint lim ratio)) := by
  refine Prod.ext ?_ rfl
  simp only [rescale,merge]
  refine (cancel_calm ..).1.trans ?_
  split
  · rfl
  · exact (dispatch_calm ..).1

/-- Focus, time, pasted text, a staged drag and a refused cut leave the pointer where it was. That they
are no observations is part of the theorems above. -/
theorem quiet_pointer (cfg : Config μ lim α) (s : State μ lim α) :
    (∀ id, (requestFocus cfg s id).state.pointer = s.pointer) ∧
    (∀ now, (clock cfg s now).state.pointer = s.pointer) ∧
    (∀ ticket text, (pasted cfg s ticket text).state.pointer = s.pointer) ∧
    (∀ drag, (s.arm drag).pointer = s.pointer) ∧
    ∀ now k f hit, (refusedCut cfg s now k f hit).state.pointer = s.pointer := by
  refine ⟨fun id => (focusAt_calm ..).2.1,?_,?_,fun _ => rfl,fun _ _ _ _ => rfl⟩
  · exact fun now => (clock_calm cfg s now).2.1
  · intro ticket text
    have set (s : State μ lim α) o (f : FieldText lim) : (s.setField o f).pointer = s.pointer := by
      cases f <;> rfl
    unfold pasted
    dsimp only
    repeat' split
    all_goals first
      | rfl
      | exact set s.answered _ _

/-! ## What the targets of the pointer are given (Plan.md §4.6 H-4, §3.3)

`Grab.step` says which target gets an event. The router hands every such delivery on, with one exception:
a press that the policy of protected actions refuses reaches nobody and holds nothing. `sent` is the list
of the deliveries that are left. It is computed from the event and the state before it. The lists of all
steps of a window are one trace of the grammar `Grab.Paired`, whose end is the grab that the router
stores. Hover, gestures of the holder, drops and subscriptions are told besides, see `batch_speakers`. -/

/-- A delivery that is not a refused press. -/
def passes (cfg : Config μ lim α) (ctx : Grab.Context μ lim) (s : State μ lim α)
    (d : Grab.Delivery μ lim) : Bool :=
  match d.signal with
  | .down _ p => allowed cfg ctx s d.recipient.target p.position
  | _ => true

/-- What a loss of the input, a new scale or the end of the window tells the holder: one cancellation,
or nothing if nothing is held. -/
def settled (cfg : Config μ lim α) (s : State μ lim α) : List (Grab.Delivery μ lim) :=
  (context cfg s).elim [] fun _ => (Grab.finish s.grab).deliveries

/-- What one accepted event gives to the targets of the pointer. -/
def sent (cfg : Config μ lim α) (s : State μ lim α) (e : Event) : List (Grab.Delivery μ lim) :=
  if e.raw.resets then settled cfg s else
  match e.raw with
  | .pointer _ | .scroll _ => (context cfg s).elim [] fun ctx =>
    (Grab.step ctx s.grab s.activation.now e).deliveries.filter
      (passes cfg ctx {s with gate := (heard cfg (some ctx) s.activation.now s.watch e).1})
  | _ => []

/-- What several accepted events give, each with the state that the ones before it left. -/
def dealt (cfg : Config μ lim α) (s : State μ lim α) : List Event → List (Grab.Delivery μ lim)
  | [] => []
  | e :: es => sent cfg s e ++ dealt cfg (deliver cfg {state := s} e).state es

/-- What a batch of native events gives. -/
def batchSent (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) (raw : List RawEvent) :
    List (Grab.Delivery μ lim) :=
  dealt cfg {s with activation := s.activation.tick lim now} (Validator.run lim s.stream raw).events

/-- What the loss of the pointing device gives. -/
def lostSent (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) :
    List (Grab.Delivery μ lim) :=
  dealt cfg {s with activation := s.activation.tick lim now} (Validator.repairs lim s.stream)

/-- What a new view gives: nothing if the holder is still there, still approved and, if it is protected, not
covered. Else one cancellation. -/
def presentSent (cfg : Config μ lim α) (s : State μ lim α) (root : LaidOut μ lim) :
    List (Grab.Delivery μ lim) :=
  let ctx : Grab.Context μ lim :=
    {root, session := (Lifecycle.step s.session (some root.source)).1, accept := cfg.accept}
  let repaired := Grab.repair ctx s.grab
  if repaired.state.any fun h => !stays cfg s root h.recipient then (Grab.finish s.grab).deliveries
  else repaired.deliveries

private theorem dragSelection_grab (s : State μ lim α) (r : Grab.Recipient μ lim) (p : Point) :
    (dragSelection s r p).grab = s.grab := by
  simp only [dragSelection,Id.run,pure]
  repeat' split
  all_goals rfl

private theorem scroll_grab (s : State μ lim α) (t : HitTarget μ lim)
    (f : Scroll.State → Option Scroll.State) : (scroll s t f).grab = s.grab := by
  simp only [scroll,Id.run,bind,pure]
  generalize t.node :: t.ancestors = xs
  split
  · rename_i r e
    refine forIn_keeps (fun r : Option (State μ lim α) × Unit => ∀ x ∈ r.1, x.grab = s.grab) _ ?_ xs
      (none,()) (by simp) r e
    intro t b h
    repeat' split
    all_goals first
      | exact h
      | (intro x hx; cases hx; rfl)
      | (intro x hx; cases hx)
  · rfl

private theorem delivery_grab (cfg : Config μ lim α) (ctx : Grab.Context μ lim) (s : State μ lim α)
    (d : Grab.Delivery μ lim) (other : ∀ b p, d.signal ≠ .down b p) :
    (delivery cfg ctx s d cmd).state.grab = s.grab := by
  obtain ⟨r,sig⟩ := d
  cases sig with
  | down b p => exact (other b p rfl).elim
  | cancel b =>
    simp only [delivery,merge]
    exact (notify_same ..).1.trans (cancel_same ..).1
  | up b p tap =>
    simp only [delivery,merge]
    exact (notify_same ..).1.trans (advance_same ..).1
  | input e =>
    have same : (merge (advance cfg s (.event s.activation.now e))
        (notify cfg (advance cfg s (.event s.activation.now e)).state ⟨r,.input e⟩)).state.grab =
          s.grab := by
      simp only [merge]
      exact (notify_same ..).1.trans (advance_same ..).1
    unfold delivery
    dsimp only
    repeat' split
    all_goals first
      | exact same
      | exact (scroll_grab ..).trans same
      | exact (dragSelection_grab ..).trans same
  | _ => exact (notify_same ..).1

private theorem deliveries_grab (cfg : Config μ lim α) (ctx : Grab.Context μ lim)
    (ds : List (Grab.Delivery μ lim)) (o : Output μ lim α) (other : ∀ d ∈ ds, ∀ b p, d.signal ≠ .down b p) :
    let out := ds.foldl (fun out d => merge out (delivery cfg ctx out.state d cmd)) o
    out.state.grab = o.state.grab ∧ Calm out.state o.state := by
  induction ds generalizing o with
  | nil => exact ⟨rfl,.rfl⟩
  | cons d ds ih =>
    obtain ⟨a,b⟩ := ih (merge o (delivery cfg ctx o.state d cmd)) fun x mem =>
      other x (List.mem_cons_of_mem _ mem)
    exact ⟨a.trans (delivery_grab cfg ctx _ d (other d List.mem_cons_self)),b.trans (delivery_calm ..)⟩

private theorem passes_other (cfg : Config μ lim α) (ctx : Grab.Context μ lim) (s : State μ lim α)
    (d : Grab.Delivery μ lim) (other : ∀ b p, d.signal ≠ .down b p) : passes cfg ctx s d = true := by
  unfold passes
  split
  · rename_i eq; exact (other _ _ eq).elim
  · rfl

-- Nothing follows a press in one step of the grab machine.
private theorem dispatch_sent (cfg : Config μ lim α) (ctx : Grab.Context μ lim) (s t : State μ lim α)
    {start : Option Grab.Token} (batch : Grab.Batch μ lim start) (gate : t.gate = s.gate)
    (time : t.activation = s.activation)
    (shape : (∀ d ∈ batch.deliveries, ∀ b p, d.signal ≠ .down b p) ∨
      ∃ pre r b p, batch.deliveries = pre ++ [⟨r,.down b p⟩] ∧ ∀ d ∈ pre, ∀ b p, d.signal ≠ .down b p) :
    Grab.Paired start (batch.deliveries.filter (passes cfg ctx t))
      (Grab.token (dispatch cfg ctx s batch).state.grab) := by
  have paired := batch.paired
  unfold dispatch
  rcases shape with other | ⟨pre,r,b,p,eq,other⟩
  · rw [List.filter_eq_self.mpr fun d mem => passes_other cfg ctx t d (other d mem),
      (deliveries_grab cfg ctx _ _ other).1]
    exact paired
  · rw [eq] at paired
    obtain ⟨x,left,right⟩ := Grab.Paired.split _ _ paired
    have idle : x = none := by
      cases right with
      | down _ => rfl
      | observe obs _ _ => contradiction
    subst idle
    obtain ⟨kept,calm⟩ := deliveries_grab cfg ctx pre {state := {s with grab := batch.state}} other
    rw [eq,List.filter_append,List.filter_eq_self.mpr fun d mem => passes_other cfg ctx t d (other d mem),
      List.foldl_append]
    simp only [List.foldl_cons,List.foldl_nil]
    generalize pre.foldl _ _ = o at kept calm
    have same : allowed cfg ctx o.state r.target p.position = allowed cfg ctx t r.target p.position := by
      simp only [allowed,calm.1,calm.2.2.1,gate,time]
    change Grab.Paired start _ (Grab.token (delivery cfg ctx o.state _ _).state.grab)
    rw [delivery_down,same]
    cases ok : allowed cfg ctx t r.target p.position with
    | true =>
      simp only [List.filter_cons,passes,ok,↓reduceIte,List.filter_nil]
      rw [token_takes,kept]
      exact paired
    | false =>
      simp only [List.filter_cons,passes,ok,Bool.false_eq_true,↓reduceIte,List.filter_nil,List.append_nil]
      exact left

private theorem multiline_grab (cfg : Config μ lim α) (s : State μ lim α) (e : Event)
    (r : Option Lifecycle.Owner) : (multilineInput cfg s e r).2.state.grab = s.grab :=
  (multiline_same ..).1

private theorem changed_grab (cfg : Config μ lim α) (s : State μ lim α)
    (a : TextInput.Act) (r : Result (TextInput lim)) : (changed cfg s a r).state.grab = s.grab := by
  unfold changed
  split <;> rfl

private theorem physical_grab (cfg : Config μ lim α) (s : State μ lim α) (k : KeyEvent) :
    (physical cfg s k).state.grab = s.grab := by
  have keys (s : State μ lim α) : (keys cfg s k).state.grab = s.grab := by
    unfold Route.keys
    have same : (if k.down then s else
        {s with keyboard := s.keyboard.filter fun pair => pair.2 != k.physical}).grab = s.grab := by
      split <;> rfl
    generalize (if k.down then s else
      {s with keyboard := s.keyboard.filter fun pair => pair.2 != k.physical}) = t at *
    dsimp only
    refine Eq.trans ?_ same
    repeat' split
    all_goals first
      | rfl
      | exact scroll_grab ..
      | exact changed_grab ..
      | exact (focusAt_same ..).1
  unfold physical
  repeat' split
  all_goals first
    | rfl
    | exact keys _
    | exact changed_grab ..

private theorem fieldAnswer_grab (cfg : Config μ lim α) (token : Option UserActivation) (held : Bool)
    (s : State μ lim α) (f : LiveField μ lim) (action : TextField.Action) :
    (fieldAnswer cfg token held s f action).state.grab = s.grab := by
  have set (text : FieldText lim) : (s.setField f.owner text).grab = s.grab := by cases text <;> rfl
  unfold fieldAnswer
  repeat' split
  all_goals first
    | rfl
    | exact set _

private theorem track_grab (cfg : Config μ lim α) (s : State μ lim α) (at' : Option Point)
    (m y : Bool) (p : Option Point) : (track cfg s at' m y p).state.grab = s.grab := by
  unfold track
  split <;> exact hover_grab ..

private theorem track_context (cfg : Config μ lim α) (s : State μ lim α) (at' : Option Point)
    (m y : Bool) (p : Option Point) :
    context cfg (track cfg s at' m y p).state = context cfg s := by
  simp only [context,(track_tame ..).1,(track_calm ..).2]

private theorem pointer_sent (cfg : Config μ lim α) (s : State μ lim α) (e : Event)
    (calm : e.raw.resets = false) (kind : (∃ p, e.raw = .pointer p) ∨ ∃ p, e.raw = .scroll p) :
    Grab.Paired (Grab.token s.grab) (sent cfg s e) (Grab.token (pointer cfg s e).state.grab) := by
  have list : sent cfg s e = (context cfg s).elim [] fun ctx =>
      (Grab.step ctx s.grab s.activation.now e).deliveries.filter
        (passes cfg ctx {s with gate := (heard cfg (some ctx) s.activation.now s.watch e).1}) := by
    unfold sent
    rw [ite_eq_right (by simp [calm])]
    rcases kind with ⟨p,eq⟩ | ⟨p,eq⟩ <;> simp only [eq]
  rw [list]
  unfold pointer
  dsimp only
  generalize at'' : (match e.raw with
    | .pointer p => if p.action == PointerAction.leave then none else some p.position
    | .scroll p => some p.position
    | _ => none : Option Point) = place
  generalize (match e.raw with | .pointer p => p.action == PointerAction.move | _ => false : Bool) = move
  generalize (match e.raw with | .pointer p => some p.position | _ => none : Option Point) = sample
  have heard' : ∀ ctx a, heard cfg ctx s.activation.now a e = seen cfg ctx s.activation.now a place := by
    intro ctx a
    unfold heard placed
    rw [ite_eq_right (by simp [calm])]
    rcases kind with ⟨p,eq⟩ | ⟨p,eq⟩ <;> simp only [eq] at at'' ⊢ <;> rw [at''] <;> rfl
  have watch := track_watch cfg s place move e.synthetic sample
  have held := track_grab cfg s place move e.synthetic sample
  have here := track_context cfg s place move e.synthetic sample
  have time := (track_calm cfg s place move e.synthetic sample).1
  generalize track cfg s place move e.synthetic sample = a at watch held here time
  rw [here]
  cases shown : context cfg s with
  | none => simp only [Option.elim_none,held]; exact .nil _
  | some ctx =>
    simp only [Option.elim_some,merge]
    rw [hover_grab,heard']
    rw [shown] at watch
    have both (c : Bool) (clear : c = true → s.grab = none ∧
        (Grab.step ctx a.state.grab s.activation.now e).deliveries = []) :
        Grab.Paired (Grab.token s.grab) ((Grab.step ctx s.grab s.activation.now e).deliveries.filter
          (passes cfg ctx {s with gate := (seen cfg (some ctx) s.activation.now s.watch place).1}))
          (Grab.token (if c then focusAt a.state none false
            else dispatch cfg ctx a.state (Grab.step ctx a.state.grab s.activation.now e)).state.grab) := by
      cases c with
      | true =>
        have empty := clear rfl
        rw [held] at empty
        simp only [↓reduceIte,empty.2,(focusAt_same ..).1,held,empty.1]
        exact .nil _
      | false =>
        have key := dispatch_sent cfg ctx a.state
          {s with gate := (seen cfg (some ctx) s.activation.now s.watch place).1}
          (Grab.step ctx a.state.grab s.activation.now e) (congrArg Prod.fst watch).symm time.symm
          ((Grab.step_shape ctx a.state.grab s.activation.now e calm).imp id
            fun ⟨pre,r,b,p,eq,other,_⟩ => ⟨pre,r,b,p,eq,other⟩)
        exact Eq.subst (motive := fun g => Grab.Paired (Grab.token g)
          ((Grab.step ctx g s.activation.now e).deliveries.filter _) _) held key
    refine both _ fun clear => ?_
    split at clear
    · simp only [Bool.and_eq_true,Option.isNone_iff_eq_none,List.isEmpty_iff] at clear
      exact ⟨clear.1.2,clear.2⟩
    · contradiction

private theorem settled_sent (cfg : Config μ lim α) (s : State μ lim α) (h : s.Anchored) :
    Grab.Paired (Grab.token s.grab) (settled cfg s) none := by
  unfold settled
  cases held : s.grab with
  | none => cases context cfg s <;> exact .nil _
  | some x =>
    obtain ⟨root,shown,_⟩ := h x held
    simp only [context,shown,Option.map_some,Option.elim_some]
    exact .cancel (.nil _)

private theorem lose_grab (cfg : Config μ lim α) (s : State μ lim α) :
    (lose cfg s).state.grab = none := by
  unfold lose
  simp only [merge]
  exact track_grab ..

private theorem routeEvent_sent (cfg : Config μ lim α) (s : State μ lim α) (e : Event)
    (h : s.Anchored) :
    Grab.Paired (Grab.token s.grab) (sent cfg s e) (Grab.token (routeEvent cfg s e).state.grab) := by
  cases calm : e.raw.resets with
  | true =>
    unfold sent routeEvent
    rw [ite_eq_left calm,ite_eq_left calm]
    simp only [reset,merge,lose_grab]
    exact settled_sent cfg s h
  | false =>
    have quiet (none : sent cfg s e = []) (same : (routeEvent cfg s e).state.grab = s.grab) :
        Grab.Paired (Grab.token s.grab) (sent cfg s e)
          (Grab.token (routeEvent cfg s e).state.grab) := by
      rw [none,same]; exact .nil _
    obtain ⟨raw,y⟩ := e
    cases raw with
    | pointer p =>
      have := pointer_sent cfg s ⟨.pointer p,y⟩ calm (.inl ⟨p,rfl⟩)
      unfold routeEvent
      rw [ite_eq_right (by simp [calm])]
      exact this
    | scroll p =>
      have := pointer_sent cfg s ⟨.scroll p,y⟩ calm (.inr ⟨p,rfl⟩)
      unfold routeEvent
      rw [ite_eq_right (by simp [calm])]
      exact this
    | magnify m => exact quiet rfl rfl
    | window w =>
      refine quiet (by simp [sent,calm]) ?_
      unfold routeEvent
      rw [ite_eq_right (by simp [calm])]
    | key k =>
      refine quiet rfl ?_
      unfold routeEvent
      rw [ite_eq_right (by simp [calm])]
      dsimp only
      split
      · rfl
      · split
        · exact multiline_grab ..
        · exact (physical_grab ..).trans (multiline_grab ..)
    | text t =>
      refine quiet rfl ?_
      unfold routeEvent
      rw [ite_eq_right (by simp [calm])]
      dsimp only
      repeat' split
      all_goals first
        | rfl
        | exact multiline_grab ..
        | exact changed_grab ..

private theorem answer_sent (cfg : Config μ lim α) (token : Option UserActivation) (s : State μ lim α)
    (e : Event) (h : s.Anchored) :
    Grab.Paired (Grab.token s.grab) (sent cfg s e) (Grab.token (answer cfg token s e).state.grab) := by
  have moved (x : DragDrop.State lim) : Grab.Paired (Grab.token s.grab) (sent cfg s e)
      (Grab.token (routeEvent cfg {s with transfer := x} e).state.grab) :=
    routeEvent_sent cfg {s with transfer := x} e h
  rcases answer_cases cfg token s e with eq | ⟨_,_,_,rfl,_,_,eq⟩
  · rw [eq]
    simp only [receive,Id.run,pure]
    repeat' split
    all_goals first
      | exact routeEvent_sent cfg s e h
      | exact moved _
  · rw [eq,fieldAnswer_grab]
    exact .nil _

private theorem deliver_sent (cfg : Config μ lim α) (o : Output μ lim α) (e : Event)
    (h : o.state.Anchored) :
    Grab.Paired (Grab.token o.state.grab) (sent cfg o.state e)
      (Grab.token (deliver cfg o e).state.grab) :=
  answer_sent (cfg.during (o.state.activation.observe e).2) (o.state.activation.observe e).2 o.state e h

private theorem dealt_paired (cfg : Config μ lim α) (es : List Event) (o : Output μ lim α)
    (h : o.state.Anchored) :
    Grab.Paired (Grab.token o.state.grab) (dealt cfg o.state es)
      (Grab.token (es.foldl (deliver cfg) o).state.grab) := by
  induction es generalizing o with
  | nil => exact .nil _
  | cons e es ih =>
    exact (deliver_sent cfg o e h).append (ih (deliver cfg o e) (deliver_anchored cfg [e] o h))

/-- The deliveries of a batch lead from the grab before it to the grab after it. -/
theorem batch_sent (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) (raw : List RawEvent)
    (h : s.Anchored) :
    Grab.Paired (Grab.token s.grab) (batchSent cfg s now raw)
      (Grab.token (batch cfg s now raw).state.grab) :=
  dealt_paired cfg _ {state := {s with activation := s.activation.tick lim now}} h

/-- If all that one event gives is the cancellation of the holder, then nobody holds the pointer after it. -/
theorem after_cancel (cfg : Config μ lim α) (s : State μ lim α) (e : Event) (h : s.Anchored) {r : Grab.Recipient μ lim} {b : UInt8}
    (sent : sent cfg s e = [⟨r,.cancel b⟩]) : (deliver cfg {state := s} e).state.grab = none := by
  have paired := deliver_sent cfg {state := s} e h
  rw [show Route.sent cfg ({state := s} : Output μ lim α).state e = _ from sent] at paired
  generalize (deliver cfg {state := s} e).state.grab = g at paired
  generalize Grab.token ({state := s} : Output μ lim α).state.grab = start at paired
  cases paired with
  | cancel rest => cases g with | none => rfl | some _ => cases rest
  | observe obs => cases obs

/-- The same for the loss of a pointing device. -/
theorem cancelPointer_sent (cfg : Config μ lim α) (s : State μ lim α) (now : Instant)
    (h : s.Anchored) :
    Grab.Paired (Grab.token s.grab) (lostSent cfg s now)
      (Grab.token (cancelPointer cfg s now).state.grab) :=
  dealt_paired cfg _ {state := {s with activation := s.activation.tick lim now}} h

/-- The same for a new view. -/
theorem present_sent (cfg : Config μ lim α) (s : State μ lim α) (now : Instant)
    (root : LaidOut μ lim) :
    Grab.Paired (Grab.token s.grab) (presentSent cfg s root)
      (Grab.token (present cfg s now root fresh).state.grab) := by
  simp only [presentSent,present]
  split <;> exact Grab.Batch.paired _

/-- A new scale and the end of a window cancel what is held. -/
theorem ended_sent (cfg : Config μ lim α) (s : State μ lim α) (ratio : Rat) (h : s.Anchored) :
    Grab.Paired (Grab.token s.grab) (settled cfg s) none ∧
      (rescale cfg s ratio).state.grab = none ∧ (close cfg s).state.grab = none :=
  ⟨settled_sent cfg s h,rfl,rfl⟩

/-- What the passing of time gives to the targets of the pointer: one cancellation, if a press on a
protected view has now lasted `Limits.secureHold`. -/
def clockSent (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) : List (Grab.Delivery μ lim) :=
  let s := {s with activation := s.activation.tick lim now}
  if s.overdue then settled cfg s else []

/-- Time ends a press on a protected view that is too long, and leaves everything else about the hold. -/
theorem clock_hold (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) :
    let late := ({s with activation := s.activation.tick lim now} : State μ lim α).overdue
    let out := (clock cfg s now).state
    out.grab = (if late then none else s.grab) ∧
      (late = false → out.oath = s.oath) := by
  intro late out
  have one := (advance_same cfg (expired cfg {s with activation := s.activation.tick lim now}).state
    (.tick (s.activation.tick lim now).now)).1
  have keep (t : State μ lim α) (i : Arena.Input) : (advance cfg t i).state.oath = t.oath := by
    unfold advance
    split <;> rfl
  have two := keep (expired cfg {s with activation := s.activation.tick lim now}).state
    (.tick (s.activation.tick lim now).now)
  have same : out.grab = (expired cfg {s with activation := s.activation.tick lim now}).state.grab ∧
      out.oath = (expired cfg {s with activation := s.activation.tick lim now}).state.oath := by
    simp only [out]
    unfold clock
    dsimp only [merge]
    split <;> exact ⟨one,two⟩
  rw [same.1,same.2]
  unfold expired
  cases h : late with
  | true => simp [show State.overdue _ = true from h]
  | false => simp [show State.overdue _ = false from h,State.oath]

/-- The deliveries of the clock lead from the grab before it to the grab after it. -/
theorem clock_sent (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) (h : s.Anchored) :
    Grab.Paired (Grab.token s.grab) (clockSent cfg s now) (Grab.token (clock cfg s now).state.grab) := by
  rw [(clock_hold cfg s now).1]
  unfold clockSent
  dsimp only
  split
  · exact settled_sent cfg {s with activation := s.activation.tick lim now} h
  · exact .nil _

/-- Focus, pasted text, a staged drag and a refused cut leave the grab where it was, and nobody is told
anything about it. Time does the same, unless a press on a protected view has lasted too long. -/
theorem quiet_grab (cfg : Config μ lim α) (s : State μ lim α) :
    (∀ id, (requestFocus cfg s id).state.grab = s.grab) ∧
    (∀ now, clockSent cfg s now = [] ∧ (clock cfg s now).state.grab = s.grab ∨
      ({s with activation := s.activation.tick lim now} : State μ lim α).overdue = true ∧
        (clock cfg s now).state.grab = none) ∧
    (∀ ticket text, (pasted cfg s ticket text).state.grab = s.grab) ∧
    (∀ drag, (s.arm drag).grab = s.grab) ∧
    ∀ now k f hit, (refusedCut cfg s now k f hit).state.grab = s.grab := by
  refine ⟨fun id => (focusAt_same ..).1,?_,?_,fun _ => rfl,fun _ _ _ _ => rfl⟩
  · intro now
    rw [(clock_hold cfg s now).1]
    unfold clockSent
    dsimp only
    cases State.overdue _ with
    | true => exact .inr ⟨rfl,rfl⟩
    | false => exact .inl ⟨rfl,rfl⟩
  · intro ticket text
    have set (s : State μ lim α) o (f : FieldText lim) : (s.setField o f).grab = s.grab := by
      cases f <;> rfl
    unfold pasted
    dsimp only
    repeat' split
    all_goals first
      | rfl
      | exact set s.answered _ _

/-- What a press needs to reach somebody: it is a genuine press event, its target is the front one at its
own place, and `allowed` accepted this target after the monitor had seen this very place. So a press on
nothing starts nothing. -/
theorem sent_down (cfg : Config μ lim α) (s : State μ lim α) (e : Event) (d : Grab.Delivery μ lim)
    (b : UInt8) (p : PointerEvent) (mem : d ∈ sent cfg s e) (down : d.signal = .down b p) :
    e = ⟨.pointer p,false⟩ ∧ p.action = .down b ∧ ∃ ctx, context cfg s = some ctx ∧
      Grab.pick ctx p.position = some d.recipient ∧
      allowed cfg ctx {s with gate := cfg.observe s.gate ctx s.activation.now (some p.position)}
        d.recipient.target p.position := by
  unfold sent at mem
  split at mem
  · unfold settled at mem
    cases h : context cfg s <;> cases g : s.grab <;>
      simp [h,g,Grab.finish_deliveries] at mem
    rw [mem] at down
    cases down
  rename_i calm
  have calm : e.raw.resets = false := by simpa using calm
  have kind : d ∈ (context cfg s).elim [] fun ctx =>
      (Grab.step ctx s.grab s.activation.now e).deliveries.filter
        (passes cfg ctx {s with gate := (heard cfg (some ctx) s.activation.now s.watch e).1}) := by
    split at mem
    · exact mem
    · exact mem
    · simp at mem
  cases shown : context cfg s with
  | none => simp [shown] at kind
  | some ctx =>
    simp only [shown,Option.elim_some,List.mem_filter] at kind
    obtain ⟨mem,ok⟩ := kind
    rcases Grab.step_shape ctx s.grab s.activation.now e calm with none | ⟨pre,r,b',q,eq,other,rfl,act,hit,_⟩
    · exact (none d mem b p down).elim
    · rw [eq] at mem
      rcases List.mem_append.mp mem with old | new
      · exact (other d old b p down).elim
      · cases List.mem_singleton.mp new
        cases down
        refine ⟨rfl,act,ctx,rfl,hit,?_⟩
        simpa [passes,heard,placed,RawEvent.resets,act,seen,State.watch] using ok

/-- A live holder gets every accepted event of the pointer and of the wheel, wherever it is and whatever
lies there, and nobody else is given it. Its button ends the grab, and everything else keeps it. -/
theorem held_sent (cfg : Config μ lim α) (s : State μ lim α) (e : Event) (h : Grab.Held μ lim)
    (ctx : Grab.Context μ lim) (q : Grab.Recipient μ lim) (held : s.grab = some h)
    (shown : context cfg s = some ctx) (live : Grab.refresh ctx h.recipient = some q)
    (calm : e.raw.resets = false) :
    match e.raw with
    | .pointer p =>
      if p.action = .up h.button then
        if e.synthetic || q.overheld p then sent cfg s e = [⟨q,.cancel h.button⟩]
        else ∃ tap, sent cfg s e = [⟨q,.up h.button p tap⟩] ∧
          (tap = true → (Grab.pick ctx p.position).map Grab.Recipient.owner = some h.recipient.owner)
      else sent cfg s e = [⟨q,.input e⟩] ∨ sent cfg s e = [⟨q,.chord p⟩]
    | .scroll _ => sent cfg s e = [⟨q,.input e⟩]
    | _ => sent cfg s e = [] := by
  have routed := Grab.held_step ctx h s.activation.now e q live calm
  have same (ds : List (Grab.Delivery μ lim)) (t : State μ lim α)
      (eq : (Grab.step ctx (some h) s.activation.now e).deliveries = ds)
      (other : ∀ d ∈ ds, ∀ b p, d.signal ≠ .down b p) :
      (Grab.step ctx s.grab s.activation.now e).deliveries.filter (passes cfg ctx t) = ds := by
    rw [held,eq]
    exact List.filter_eq_self.mpr fun d mem => passes_other cfg ctx t d (other d mem)
  obtain ⟨raw,y⟩ := e
  dsimp only at calm routed ⊢
  unfold sent
  rw [ite_eq_right (by simp [calm])]
  cases raw with
  | pointer p =>
    simp only [shown,Option.elim_some] at routed ⊢
    split
    · rename_i up
      rw [ite_eq_left up] at routed
      obtain ⟨_,routed⟩ := routed
      split
      · rename_i syn
        rw [ite_eq_left syn] at routed
        exact same _ _ routed (by simp)
      · rename_i syn
        rw [ite_eq_right syn] at routed
        obtain ⟨tap,eq,own⟩ := routed
        exact ⟨tap,same _ _ eq (by simp),own⟩
    · rename_i up
      rw [ite_eq_right up] at routed
      exact routed.2.imp (fun eq => same _ _ eq (by simp)) (fun eq => same _ _ eq (by simp))
  | scroll p =>
    simp only [shown,Option.elim_some]
    exact same _ _ routed.2 (by simp)
  | _ => rfl

/-- A holder that is no longer in the tree gets one cancellation. Then the event is routed as if nothing
had been held. -/
theorem lost_sent (cfg : Config μ lim α) (s : State μ lim α) (e : Event) (h : Grab.Held μ lim)
    (ctx : Grab.Context μ lim) (held : s.grab = some h) (shown : context cfg s = some ctx)
    (lost : Grab.refresh ctx h.recipient = none)
    (kind : (∃ p, e.raw = .pointer p) ∨ ∃ p, e.raw = .scroll p) :
    sent cfg s e = ⟨h.recipient,.cancel h.button⟩ :: sent cfg {s with grab := none} e := by
  have calm : e.raw.resets = false := by rcases kind with ⟨p,eq⟩ | ⟨p,eq⟩ <;> rw [eq] <;> rfl
  have shown' : context cfg {s with grab := none} = some ctx := shown
  have ds : (Grab.step ctx s.grab s.activation.now e).deliveries = ⟨h.recipient,.cancel h.button⟩ ::
      (Grab.step ctx none s.activation.now e).deliveries := by
    rw [held]
    exact (Grab.lost_step ctx h _ e lost).2
  unfold sent
  rw [ite_eq_right (by simp [calm]),ite_eq_right (by simp [calm])]
  rcases kind with ⟨p,eq⟩ | ⟨p,eq⟩ <;>
    simp only [eq,shown,shown',Option.elim_some,ds,
      List.filter_cons,passes,↓reduceIte] <;> rfl

/-- The button of the holder is one of those that the validator counts as held. -/
def State.Pressed (s : State μ lim α) : Prop := ∀ h, s.grab = some h → h.button ∈ s.stream.held

-- One event moves the holder and the validator together.
private theorem sent_pressed (cfg : Config μ lim α) (s : State μ lim α) (e : Event) (v : Validator.State)
    (h : s.Anchored) (allowed : v.Allows e.raw) (now : ∀ k, Grab.token s.grab = some k → k.button ∈ v.held)
    {k : Grab.Token} (trace : Grab.Paired (Grab.token s.grab) (sent cfg s e) (some k)) :
    k.button ∈ (v.advance e).held := by
  rcases trace.opened with ⟨was,quiet⟩ | ⟨pre,r,p,mid,eq,_,_,_⟩
  · have mem := now k was
    obtain ⟨g,held,rfl⟩ := Option.map_eq_some_iff.mp was
    obtain ⟨raw,y⟩ := e
    cases raw with
    | pointer p =>
      by_cases up : p.action = .up g.button
      · exfalso
        obtain ⟨root,shown,_⟩ := h g held
        have ctx : context cfg s = some {root,session := s.session,accept := cfg.accept} := by
          simp [context,shown]
        cases live : Grab.refresh {root,session := s.session,accept := cfg.accept} g.recipient with
        | none =>
          have one := lost_sent cfg s ⟨.pointer p,y⟩ g _ held ctx live (.inl ⟨p,rfl⟩)
          exact Bool.noConfusion (quiet ⟨g.recipient,.cancel g.button⟩ (by rw [one]; exact List.mem_cons_self)).1
        | some q =>
          have one := held_sent cfg s ⟨.pointer p,y⟩ g _ q held ctx live rfl
          simp only [up,↓reduceIte] at one
          split at one
          · exact Bool.noConfusion (quiet ⟨q,.cancel g.button⟩ (by rw [one]; exact List.mem_cons_self)).1
          · obtain ⟨tap,one,_⟩ := one
            exact Bool.noConfusion (quiet ⟨q,.up g.button p tap⟩ (by rw [one]; exact List.mem_cons_self)).1
      · simp only [Validator.State.advance]
        split <;> rename_i act
        · cases y <;> exact List.mem_cons_of_mem _ mem
        · have ne : g.button ≠ _ := fun eq => up (act.trans (congrArg _ eq.symm))
          cases y <;> exact (List.mem_erase_of_ne ne).mpr mem
        all_goals cases y <;> exact mem
    | _ => exact mem
  · obtain ⟨rfl,act,_⟩ := sent_down cfg s e ⟨r,.down k.button p⟩ k.button p (by rw [eq]; simp) rfl
    simp [Validator.State.advance,act]

private theorem dealt_pressed (cfg : Config μ lim α) (es : List Event) (o : Output μ lim α)
    {v t : Validator.State} (h : o.state.Anchored) (valid : Validator.Valid lim v es t)
    (now : ∀ k, Grab.token o.state.grab = some k → k.button ∈ v.held) :
    ∀ k, Grab.token (es.foldl (deliver cfg) o).state.grab = some k → k.button ∈ t.held := by
  induction valid generalizing o with
  | nil => exact now
  | @cons v t e es _ allowed _ ih =>
    refine ih (deliver cfg o e) (deliver_anchored cfg [e] o h) fun k held => ?_
    have trace := deliver_sent cfg o e h
    rw [held] at trace
    exact sent_pressed cfg o.state e v h allowed now trace

private theorem pressed_token (s : State μ lim α) :
    s.Pressed ↔ ∀ k, Grab.token s.grab = some k → k.button ∈ s.stream.held := by
  constructor
  · intro h k eq
    obtain ⟨g,held,rfl⟩ := Option.map_eq_some_iff.mp eq
    exact h g held
  · exact fun h g held => h ⟨g.recipient.owner,g.button⟩ (by simp [held,Grab.token])

/-- A batch keeps it. -/
theorem batch_pressed (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) (raw : List RawEvent)
    (h : s.Anchored) (pressed : s.Pressed) : (batch cfg s now raw).state.Pressed :=
  (pressed_token _).mpr (dealt_pressed cfg _ {state := {s with activation := s.activation.tick lim now}} h
    (Validator.run_valid lim s.stream raw) ((pressed_token s).mp pressed))

/-- The loss of the pointing device ends every grab of such a state. -/
theorem cancelPointer_none (cfg : Config μ lim α) (s : State μ lim α) (now : Instant)
    (h : s.Anchored) (pressed : s.Pressed) : (cancelPointer cfg s now).state.grab = none := by
  cases held : s.grab with
  | some g =>
    obtain ⟨root,shown,_⟩ := h g held
    exact cancelPointer_ends cfg s now root shown pressed
  | none =>
    have all := dealt_pressed cfg _ {state := {s with activation := s.activation.tick lim now}} h
      (Validator.repairs_valid lim s.stream) ((pressed_token s).mp pressed)
    cases eq : (cancelPointer cfg s now).state.grab with
    | none => rfl
    | some x =>
      have := all ⟨x.recipient.owner,x.button⟩ (by
        change Grab.token (cancelPointer cfg s now).state.grab = _
        rw [eq]; rfl)
      cases this

-- What the validator makes up is told as a cancellation or an observation.
private theorem repair_sent (cfg : Config μ lim α) (s : State μ lim α) (last : Point) (a : PointerAction)
    (kind : (∃ b, a = .up b) ∨ a = .leave) :
    ∀ d ∈ sent cfg s (Validator.repair lim last a), (∃ b, d.signal = .cancel b) ∨
      Grab.observation d.signal = true := by
  intro d mem
  simp only [sent,Validator.repair,RawEvent.clamp,RawEvent.resets,Bool.false_eq_true,↓reduceIte] at mem
  cases shown : context cfg s with
  | none => simp [shown] at mem
  | some ctx =>
    simp only [shown,Option.elim_some,List.mem_filter] at mem
    rcases Grab.repair_deliveries ctx s.grab s.activation.now _ (by exact kind) d mem.1 with
      one | ⟨_,eq⟩ | ⟨_,eq⟩
    · exact .inl one
    · exact .inr (by rw [eq]; rfl)
    · exact .inr (by rw [eq]; rfl)

/-- The loss of the pointing device gives cancellations and observations only, never a press, a release or
a tap. -/
theorem lost_calm (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) :
    ∀ d ∈ lostSent cfg s now, (∃ b, d.signal = .cancel b) ∨ Grab.observation d.signal = true := by
  have all (es : List Event) (ok : ∀ e ∈ es, ∀ t : State μ lim α, ∀ d ∈ sent cfg t e,
      (∃ b, d.signal = .cancel b) ∨ Grab.observation d.signal = true) (t : State μ lim α) :
      ∀ d ∈ dealt cfg t es, (∃ b, d.signal = .cancel b) ∨ Grab.observation d.signal = true := by
    induction es generalizing t with
    | nil => intro d mem; simp [dealt] at mem
    | cons e es ih =>
      intro d mem
      rcases List.mem_append.mp mem with here | later
      · exact ok e List.mem_cons_self t d here
      · exact ih (fun x mem => ok x (List.mem_cons_of_mem _ mem)) _ d later
  refine all _ (fun e mem t => ?_) _
  simp only [Validator.repairs,Validator.cancelPinch,List.mem_append,List.mem_map] at mem
  rcases mem with (⟨p,_,rfl⟩ | ⟨b,_,rfl⟩) | leave
  · intro d mem
    simp [sent,RawEvent.clamp,RawEvent.resets] at mem
  · exact repair_sent cfg t _ _ (.inl ⟨b,rfl⟩)
  · split at leave
    · cases List.mem_singleton.mp leave
      exact repair_sent cfg t _ _ (.inr rfl)
    · cases leave

/-- The holder gets exactly one cancellation when the pointing device is lost. -/
theorem lost_cancels (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) (h : s.Anchored)
    (pressed : s.Pressed) {g : Grab.Held μ lim} (held : s.grab = some g) :
    ∃ pre r post, lostSent cfg s now = pre ++ ⟨r,.cancel g.button⟩ :: post ∧
      r.owner = g.recipient.owner ∧ ∀ d ∈ pre ++ post, Grab.observation d.signal = true := by
  have calm := lost_calm cfg s now
  have trace := cancelPointer_sent cfg s now h
  rw [cancelPointer_none cfg s now h pressed,held] at trace
  have quiet (ds : List (Grab.Delivery μ lim)) (calm : ∀ d ∈ ds, (∃ b, d.signal = .cancel b) ∨
      Grab.observation d.signal = true) {c} (trace : Grab.Paired none ds c) :
      ∀ d ∈ ds, Grab.observation d.signal = true := by
    induction ds with
    | nil => intro d mem; cases mem
    | cons d ds ih =>
      cases trace with
      | down _ => rcases calm _ List.mem_cons_self with ⟨_,no⟩ | no <;> cases no
      | observe obs _ rest =>
        intro x mem
        rcases List.mem_cons.mp mem with rfl | mem
        · exact obs
        · exact ih (fun x mem => calm x (List.mem_cons_of_mem _ mem)) rest x mem
  have go (ds : List (Grab.Delivery μ lim)) (calm : ∀ d ∈ ds, (∃ b, d.signal = .cancel b) ∨
      Grab.observation d.signal = true) {k : Grab.Token} (trace : Grab.Paired (some k) ds none) :
      ∃ pre r post, ds = pre ++ ⟨r,.cancel k.button⟩ :: post ∧ r.owner = k.owner ∧
        ∀ d ∈ pre ++ post, Grab.observation d.signal = true := by
    induction ds with
    | nil => cases trace
    | cons d ds ih =>
      have rest := fun x mem => calm x (List.mem_cons_of_mem _ mem)
      cases trace with
      | up _ => rcases calm _ List.mem_cons_self with ⟨_,no⟩ | no <;> cases no
      | cancel tail => exact ⟨[],_,ds,rfl,rfl,quiet ds rest tail⟩
      | observe obs _ tail =>
        obtain ⟨pre,r,post,rfl,own,all⟩ := ih rest tail
        refine ⟨_ :: pre,r,post,rfl,own,fun x mem => ?_⟩
        rcases List.mem_cons.mp mem with rfl | mem
        · exact obs
        · exact all x mem
  exact go _ calm trace

/-! ## The press on a protected view while it is held (Plan.md §4.6 H-4, H-8)

`State.oath` is written by a press, and it ends with the hold. Nothing between them changes it. -/

private theorem scroll_oath (s : State μ lim α) (t : HitTarget μ lim)
    (f : Scroll.State → Option Scroll.State) : (scroll s t f).oath = s.oath := by
  simp only [scroll,Id.run,bind,pure]
  generalize t.node :: t.ancestors = xs
  split
  · rename_i r e
    refine forIn_keeps (fun r : Option (State μ lim α) × Unit => ∀ x ∈ r.1, x.oath = s.oath) _ ?_ xs
      (none,()) (by simp) r e
    intro t b h
    repeat' split
    all_goals first
      | exact h
      | (intro x hx; cases hx; rfl)
      | (intro x hx; cases hx)
  · rfl

private theorem dragSelection_oath (s : State μ lim α) (r : Grab.Recipient μ lim) (p : Point) :
    (dragSelection s r p).oath = s.oath := by
  simp only [dragSelection,Id.run,pure]
  repeat' split
  all_goals rfl

private theorem hover_oath (cfg : Config μ lim α) (s : State μ lim α)
    (n : Option (Grab.Recipient μ lim)) (m y : Bool) (p : Option Point) :
    (hover cfg s n m y p).state.oath = s.oath := by
  obtain ⟨_,_,h⟩ := hover_state cfg s n m y p
  rw [h]
  rfl

private theorem track_oath (cfg : Config μ lim α) (s : State μ lim α) (at' : Option Point)
    (m y : Bool) (p : Option Point) : (track cfg s at' m y p).state.oath = s.oath := by
  unfold track
  split <;> exact hover_oath ..

-- Observations of the holder leave the approved press.
private theorem delivery_oath (cfg : Config μ lim α) (ctx : Grab.Context μ lim) (s : State μ lim α)
    (d : Grab.Delivery μ lim) (obs : Grab.observation d.signal = true) :
    (delivery cfg ctx s d cmd).state.oath = s.oath := by
  obtain ⟨r,sig⟩ := d
  cases sig with
  | input e =>
    have same : (merge (advance cfg s (.event s.activation.now e))
        (notify cfg (advance cfg s (.event s.activation.now e)).state ⟨r,.input e⟩)).state.oath =
          s.oath := by
      simp only [merge]
      exact (notify_same ..).2.2.trans (advance_same ..).2.2
    unfold delivery
    dsimp only
    repeat' split
    all_goals first
      | exact same
      | exact (scroll_oath ..).trans same
      | exact (dragSelection_oath ..).trans same
  | chord _ | hover _ => exact (notify_same ..).2.2
  | _ => contradiction

private theorem delivery_sworn (cfg : Config μ lim α) (ctx : Grab.Context μ lim) (s : State μ lim α)
    (r : Grab.Recipient μ lim) (b : UInt8) (p : PointerEvent)
    (ok : allowed cfg ctx s r.target p.position = true) :
    (delivery cfg ctx s ⟨r,.down b p⟩ cmd).state.oath =
      (if cfg.secure r.target.id then some r.owner else none,s.activation.now,cfg.vow r) := by
  unfold delivery
  simp only [ok,Bool.not_true,Bool.false_eq_true,↓reduceIte,merge]
  rw [(notify_same ..).2.2,(advance_same ..).2.2,(begin_same ..).2.2]
  split
  · rw [(focusAt_same ..).2.2]
    simp only [Id.run,pure]
    repeat' split
    all_goals rfl
  · simp only [Id.run,pure]
    repeat' split
    all_goals rfl

private theorem changed_oath (cfg : Config μ lim α) (s : State μ lim α)
    (a : TextInput.Act) (r : Result (TextInput lim)) : (changed cfg s a r).state.oath = s.oath := by
  unfold changed
  split <;> rfl

private theorem physical_oath (cfg : Config μ lim α) (s : State μ lim α) (k : KeyEvent) :
    (physical cfg s k).state.oath = s.oath := by
  have keys (s : State μ lim α) : (keys cfg s k).state.oath = s.oath := by
    unfold Route.keys
    have same : (if k.down then s else
        {s with keyboard := s.keyboard.filter fun pair => pair.2 != k.physical}).oath = s.oath := by
      split <;> rfl
    generalize (if k.down then s else
      {s with keyboard := s.keyboard.filter fun pair => pair.2 != k.physical}) = t at *
    dsimp only
    refine Eq.trans ?_ same
    repeat' split
    all_goals first
      | rfl
      | exact scroll_oath ..
      | exact changed_oath ..
      | exact (focusAt_same ..).2.2
  unfold physical
  repeat' split
  all_goals first
    | rfl
    | exact keys _
    | exact changed_oath ..

private theorem fieldAnswer_oath (cfg : Config μ lim α) (token : Option UserActivation) (held : Bool)
    (s : State μ lim α) (f : LiveField μ lim) (action : TextField.Action) :
    (fieldAnswer cfg token held s f action).state.oath = s.oath := by
  have set (text : FieldText lim) : (s.setField f.owner text).oath = s.oath := by cases text <;> rfl
  unfold fieldAnswer
  repeat' split
  all_goals first
    | rfl
    | exact set _

/-- What a new view does to the holder. It keeps the grab exactly if some eligible view of the new tree
still has the same identity and lifetime and the policy of protected actions still approves it. For a
protected holder this includes that nothing lies over it and that it shows the texts of the press. For another one it is not asked. Otherwise the
holder gets one cancellation. -/
theorem present_holder (cfg : Config μ lim α) (s : State μ lim α) (now : Instant)
    (root : LaidOut μ lim) (h : Grab.Held μ lim) (held : s.grab = some h) :
    let ctx : Grab.Context μ lim :=
      {root, session := (Lifecycle.step s.session (some root.source)).1, accept := cfg.accept}
    (∃ q, Grab.refresh ctx h.recipient = some q ∧ presentSent cfg s root = [] ∧
      (present cfg s now root fresh).state.grab = some {h with recipient := q} ∧
      (∀ a ∈ q.target.ancestors, cfg.secure a.id = false) ∧
      (cfg.secure q.target.id = true → s.approved = some q.owner ∧ cfg.clear root q.target.id = true ∧
        ∀ p, q.press = some p → q.target.node.words = p.words)) ∨
    ((Grab.refresh ctx h.recipient = none ∨ ∃ q, Grab.refresh ctx h.recipient = some q ∧
        (q.target.ancestors.any (fun a => cfg.secure a.id) = true ∨
          cfg.secure q.target.id = true ∧
            (s.approved ≠ some q.owner ∨ cfg.clear root q.target.id = false ∨ ∃ p, q.press = some p ∧ q.target.node.words ≠ p.words))) ∧
      presentSent cfg s root = [⟨h.recipient,.cancel h.button⟩] ∧
      (present cfg s now root fresh).state.grab = none) := by
  intro ctx
  have grab : (present cfg s now root fresh).state.grab =
      (if (Grab.repair ctx s.grab).state.any fun h => !stays cfg s root h.recipient
        then Grab.finish s.grab else Grab.repair ctx s.grab).state := rfl
  rw [grab]
  unfold presentSent
  dsimp only
  change _ ∨ _ ∧ (if (Grab.repair ctx s.grab).state.any _ then _ else (Grab.repair ctx s.grab).deliveries) = _ ∧ _
  change (∃ q, _ ∧ (if (Grab.repair ctx s.grab).state.any _ then _ else (Grab.repair ctx s.grab).deliveries) = _ ∧ _) ∨ _
  rw [held]
  cases live : Grab.refresh ctx h.recipient with
  | none =>
    obtain ⟨a,b⟩ := Grab.repair_lost ctx h live
    simp only [a,b,Option.any_none,Bool.false_eq_true,↓reduceIte]
    exact .inr ⟨.inl trivial,trivial,trivial⟩
  | some q =>
    obtain ⟨a,b⟩ := Grab.repair_kept ctx h q live
    simp only [a,b,Option.any_some]
    cases ok : stays cfg s root q with
    | true =>
      refine .inl ⟨q,rfl,rfl,a,?_⟩
      simp only [stays,authorized,Bool.and_eq_true,Bool.not_eq_true',List.any_eq_false,Bool.not_eq_true,
        Bool.or_eq_true,beq_iff_eq] at ok
      refine ⟨ok.1.1,fun yes => ⟨ok.1.2.resolve_left (by simp [yes]),(ok.2.resolve_left (by simp [yes])).1,fun p kept => ?_⟩⟩
      have words := (ok.2.resolve_left (by simp [yes])).2
      rw [kept] at words
      exact (beq_iff_eq.mp words).symm
    | false =>
      refine .inr ⟨.inr ⟨q,rfl,?_⟩,rfl,rfl⟩
      simp only [stays,authorized,Bool.and_eq_false_iff,Bool.not_eq_false',Bool.or_eq_false_iff,
        beq_eq_false_iff_ne] at ok
      rcases ok with (outer | ⟨secure,wrong⟩) | ⟨secure,over | words⟩
      · exact .inl outer
      · exact .inr ⟨secure,.inl wrong⟩
      · exact .inr ⟨secure,.inr (.inl over)⟩
      · cases kept : q.press with
        | none => rw [kept] at words; cases words
        | some p =>
          rw [kept] at words
          exact .inr ⟨secure,.inr (.inr ⟨p,rfl,fun eq => by simp [eq] at words⟩)⟩

/-- What the approved press of the holder kept. -/
def State.pressed (s : State μ lim α) : Option (Grab.Press μ) := s.grab.bind (·.recipient.press)

/-- What the router remembers of a hold: who holds the pointer, what its press kept, and the approved press. -/
def State.hold (s : State μ lim α) :
    (Option Grab.Token × Option (Grab.Press μ)) × Option Lifecycle.Owner × Instant × Option (UserActivation → μ) :=
  ((Grab.token s.grab,s.pressed),s.oath)

/-- What is known of a hold reads only the grab and the approved press. -/
theorem hold_same {s t : State μ lim α} (grab : t.grab = s.grab) (oath : t.oath = s.oath) : t.hold = s.hold := by
  unfold State.hold State.pressed
  rw [grab,oath]

/-- The pointer alone leaves the hold. -/
theorem track_hold (cfg : Config μ lim α) (s : State μ lim α) (at' : Option Point) (m y : Bool) (p : Option Point) :
    (track cfg s at' m y p).state.hold = s.hold :=
  hold_same (track_grab ..) (track_oath ..)

private theorem refreshContest_oath (cfg : Config μ lim α) (ctx : Grab.Context μ lim) (s : State μ lim α) :
    (refreshContest cfg ctx s).state.oath = s.oath := by
  unfold refreshContest
  repeat' split
  all_goals first
    | rfl
    | exact (cancel_same ..).2.2

/-- A new view ends a hold or leaves it with its approved press. A protected holder that it leaves is not
covered in the new tree, and it shows the texts of its press there. -/
theorem present_hold (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) (root : LaidOut μ lim) :
    (present cfg s now root fresh).state.grab = none ∨
      (present cfg s now root fresh).state.hold = s.hold ∧
        ∀ k, Grab.token s.grab = some k → cfg.secure k.owner.id = true →
          cfg.clear root k.owner.id = true ∧ ∀ p, s.pressed = some p → SecureAction.Says root k.owner.id p.words := by
  cases held : s.grab with
  | none =>
    refine .inl ?_
    have paired := present_sent (fresh := fresh) cfg s now root
    have none : presentSent cfg s root = [] := by
      have empty (ctx : Grab.Context μ lim) : (Grab.repair ctx s.grab).deliveries = [] := by rw [held]; rfl
      unfold presentSent
      dsimp only
      split
      · rw [held]; rfl
      · exact empty _
    rw [none,held] at paired
    cases after : (present cfg s now root fresh).state.grab with
    | none => rfl
    | some _ => rw [after] at paired; cases paired
  | some h =>
    have cases' := present_holder (fresh := fresh) cfg s now root h held
    dsimp only at cases'
    rcases cases' with ⟨q,live,empty,grab,_,own⟩ | ⟨_,_,gone⟩
    · right
      have owner := Grab.refresh_owner _ _ _ live
      refine ⟨?_,?_⟩
      · have press := Grab.refresh_press _ _ _ live
        refine Prod.ext (by simp only [State.hold,State.pressed,grab,held,Grab.token,Option.map_some,Option.bind_some,owner,press]) ?_
        unfold presentSent at empty
        simp only [State.hold,present]
        dsimp only at empty ⊢
        change (focusAt _ s.focus fresh none true).state.oath = _
        rw [(focusAt_same ..).2.2]
        change (track cfg _ _).state.oath = _
        rw [track_oath,refreshContest_oath]
        unfold dispatch
        split at empty
        · rename_i lost; rw [ite_eq_left lost,empty]; rfl
        · rename_i kept; rw [ite_eq_right kept,empty]; rfl
      · intro k token secure
        cases Option.some.inj token
        change cfg.secure h.recipient.owner.id = true at secure
        change cfg.clear root h.recipient.owner.id = true ∧ ∀ p, s.pressed = some p → SecureAction.Says root h.recipient.owner.id p.words
        rw [← owner] at secure
        obtain ⟨_,over,words⟩ := own secure
        refine ⟨by rw [← owner]; exact over,fun p kept => ?_⟩
        rw [← owner]
        refine ⟨q.target,(Grab.refresh_live _ _ _ live).1,rfl,words p ?_⟩
        rw [Grab.refresh_press _ _ _ live]
        simpa [State.pressed,held] using kept
    · exact .inl gone

/-- A key gives nothing to the targets of the pointer. -/
theorem batchSent_key (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) (k : KeyEvent) :
    batchSent cfg s now [.key k] = [] := by
  simp [batchSent,key_events,dealt,sent,RawEvent.resets]

/-- A view that finds nothing held leaves nothing held. -/
theorem present_free (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) (root : LaidOut μ lim)
    (free : s.grab = none) : (present cfg s now root fresh).state.grab = none :=
  present_lost cfg s now root (by rw [free]; rfl)

/-! ## Whose messages an event of the pointer sends (Plan.md §4.6 H-4, H-8)

`sent` is a list of deliveries. These theorems connect it with the messages that the program gets: each
delivery is told to the handlers of its target, and a message of the event has one of the sources in
`Voice`. Only a delivery of the list can be a press, a release, a tap or a cancellation. -/

/-- The router may take the tap out of a release, because a gesture or a drag has claimed the press. It
changes nothing else and never adds one. -/
def Lowered (d x : Grab.Delivery μ lim) : Prop :=
  x = d ∨ ∃ b p, d.signal = .up b p true ∧ x = ⟨d.recipient,.up b p false⟩

/-- The sources of a message while the router handles one event of the pointer. `ds` is what the targets
are given. -/
inductive Voice (cfg : Config μ lim α) (s : State μ lim α) (ds : List (Grab.Delivery μ lim)) :
    μ → Prop where
  /-- A handler on the path of a target heard its delivery. -/
  | target {d x m} : d ∈ ds → Lowered d x → m ∈ EventDispatch.messages (calls cfg s.approvedCommand x) →
      Voice cfg s ds m
  /-- The target is adjusted by the place of the pointer, like a slider. -/
  | adjusted {d p m} : d ∈ ds → (EventDispatch.adjustPoint d.recipient.target.node p).message = some m →
      Voice cfg s ds m
  /-- The target is a text field and its text changed. -/
  | edited {d t value m} : d ∈ ds → Lifecycle.owner? s.session t.id = some d.recipient.owner →
      m ∈ EventDispatch.messages (EventDispatch.run t (.changed value) cfg.handler) → Voice cfg s ds m
  /-- A recognizer of a target, or of the view whose gesture was open before. -/
  | gesture {r : Grab.Recipient μ lim} {a m} : ((∃ c, s.contest = some c ∧ c.recipient.owner = r.owner) ∨
        ∃ d ∈ ds, d.recipient.owner = r.owner) →
      cfg.onGesture r.target a = some m → Voice cfg s ds m
  /-- The drag that such a view or a view around it declares. -/
  | dragged {r : Grab.Recipient μ lim} {n g m} : ((∃ c, s.contest = some c ∧ c.recipient.owner = r.owner) ∨
        ∃ d ∈ ds, d.recipient.owner = r.owner) →
      n ∈ r.target.node :: r.target.ancestors → n.source.handlers.drag = some g →
      ((∃ x, g.changed x = m) ∨ ∃ f x, g.ended = some f ∧ f x = m) → Voice cfg s ds m
  /-- The pointer entered or left a view. -/
  | hovered {r : Grab.Recipient μ lim} {on m} :
      m ∈ EventDispatch.messages (EventDispatch.run r.target (.hover on) cfg.handler) → Voice cfg s ds m
  /-- A recognizer of a view under the pointer that follows the hovering pointer. -/
  | hovering {r : Grab.Recipient μ lim} {a m} : cfg.onGesture r.target a = some m → Voice cfg s ds m

section
variable {cfg : Config μ lim α} {s : State μ lim α} {ds : List (Grab.Delivery μ lim)}

private def Known (s : State μ lim α) (ds : List (Grab.Delivery μ lim)) (o : Lifecycle.Owner) : Prop :=
  (∃ c, s.contest = some c ∧ c.recipient.owner = o) ∨ ∃ d ∈ ds, d.recipient.owner = o

-- What the parts of one event keep: the gesture belongs to a known view, and the session is the same.
private def Tracks (s : State μ lim α) (ds : List (Grab.Delivery μ lim)) (t : State μ lim α) : Prop :=
  (∀ c, t.contest = some c → Known s ds c.recipient.owner) ∧ t.session = s.session

private def Speaks (cfg : Config μ lim α) (s : State μ lim α) (ds : List (Grab.Delivery μ lim))
    (o : Output μ lim α) : Prop :=
  (∀ m ∈ o.messages, Voice cfg s ds m) ∧ Tracks s ds o.state

private theorem Speaks.merge {a b : Output μ lim α} (x : Speaks cfg s ds a) (y : Speaks cfg s ds b) :
    Speaks cfg s ds (merge a b) := by
  refine ⟨fun m mem => ?_,y.2⟩
  simp only [Output.messages,Route.merge,List.map_append,List.mem_append] at mem
  exact mem.elim (x.1 m) (y.1 m)

private theorem Speaks.quiet {t : State μ lim α} (h : Tracks s ds t) :
    Speaks cfg s ds {state := t} := ⟨by simp [Output.messages],h⟩

private theorem scroll_contest (t : State μ lim α) (n : HitTarget μ lim)
    (f : Scroll.State → Option Scroll.State) : (scroll t n f).contest = t.contest := by
  simp only [scroll,Id.run,bind,pure]
  generalize n.node :: n.ancestors = xs
  split
  · rename_i r e
    refine forIn_keeps (fun r : Option (State μ lim α) × Unit => ∀ x ∈ r.1, x.contest = t.contest) _ ?_
      xs (none,()) (by simp) r e
    intro t b h
    repeat' split
    all_goals first
      | exact h
      | (intro x hx; cases hx; rfl)
      | (intro x hx; cases hx)
  · rfl

private theorem dragSelection_contest (t : State μ lim α) (r : Grab.Recipient μ lim) (p : Point) :
    (dragSelection t r p).contest = t.contest := by
  simp only [dragSelection,Id.run,pure]
  repeat' split
  all_goals rfl

private theorem told_messages {calls : List (EventDispatch.Call μ lim)} {m : μ}
    (h : m ∈ (EventDispatch.emissions calls).map Prod.fst) : m ∈ EventDispatch.messages calls := by
  rw [← EventDispatch.emission_messages]; exact h

private theorem advance_speaks {t : State μ lim α} (h : Tracks s ds t) (i : Arena.Input) :
    Speaks cfg s ds (advance cfg t i) := by
  unfold advance
  split
  · exact .quiet h
  rename_i c open'
  refine ⟨fun m mem => ?_,?_⟩
  · have mem : m ∈ (Arena.step c.arena i).2.bind (dragMessage cfg t c i) := by
      simpa [Output.messages,plain] using mem
    obtain ⟨a,_,told⟩ := Option.bind_eq_some_iff.mp mem
    have known := h.1 c open'
    unfold dragMessage at told
    split at told
    · split at told
      · exact .gesture (r := c.recipient) known (by simpa using told)
      · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at told
        obtain ⟨_,_,⟨owner,g⟩,decl,_,_,told⟩ := told
        unfold declared at decl
        simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
          Prod.mk.injEq] at decl
        obtain ⟨n,found,_,_,_,drag,_,rfl⟩ := decl
        refine .dragged (r := c.recipient) known (List.mem_of_find?_eq_some found) drag ?_
        split at told
        · split at told
          · exact .inl ⟨_,Option.some.inj told⟩
          · obtain ⟨f,ended,eq⟩ := Option.map_eq_some_iff.mp told
            exact .inr ⟨f,_,ended,eq⟩
          · contradiction
        · contradiction
    · exact .gesture (r := c.recipient) known told
  · refine ⟨fun c' eq => ?_,h.2⟩
    cases eq
    exact h.1 c open'

private theorem cancel_speaks {t : State μ lim α} (h : Tracks s ds t) :
    Speaks cfg s ds (cancelContest cfg t) :=
  ⟨(advance_speaks h .cancel).1,⟨fun _ eq => (by cases eq),(advance_speaks (cfg := cfg) h .cancel).2.2⟩⟩

private theorem focusAt_speaks {t : State μ lim α} (h : Tracks s ds t) (f : Focus.State) (m : Bool)
    (p : Option Point) (placed : Bool) : Speaks cfg s ds (focusAt t f m p placed) := by
  dsimp only [focusAt]
  split <;> exact ⟨by simp [Output.messages],h⟩

private theorem attach_recipient (t : State μ lim α) (p : Option Point) (c : Contest μ lim) :
    (attachDrag cfg t p c).recipient = c.recipient := by
  simp only [attachDrag,Id.run,pure]
  repeat' split
  all_goals rfl

private theorem begin_speaks {t : State μ lim α} (h : Tracks s ds t) (r : Grab.Recipient μ lim)
    (known : Known s ds r.owner) (p : Option Point) : Speaks cfg s ds (beginContest cfg t r p) := by
  have start (o : Output μ lim α) (h : Speaks cfg s ds o) :
      Speaks cfg s ds (beginContest.start cfg t r p o) := by
    unfold beginContest.start
    dsimp only
    split
    · exact h
    · refine ⟨h.1,fun c eq => ?_,h.2.2⟩
      cases eq
      rw [attach_recipient]
      exact known
  unfold beginContest
  split
  · split
    · refine ⟨by simp [Output.messages],fun c eq => ?_,h.2⟩
      cases eq
      rw [attach_recipient]
      exact known
    · exact start _ (cancel_speaks h)
  · exact start _ (.quiet h)

private theorem multiline_speaks {t : State μ lim α} (h : Tracks s ds t) (e : Event)
    (d : Grab.Delivery μ lim) (mem : d ∈ ds) :
    Speaks cfg s ds (multilineInput cfg t e (some d.recipient.owner)).2 := by
  simp only [multilineInput,Id.run,pure]
  repeat' split
  all_goals first
    | (refine ⟨?_,h⟩; simp [Output.messages]; done)
    | skip
  rename_i target _ _ owner found other _ _ _ _ _ _ _ _ _ _ _ _ _
  refine ⟨fun m told => ?_,h⟩
  refine .edited mem ?_ (told_messages told)
  rw [← h.2,found]
  simp only [Option.any_some,bne_iff_ne,ne_eq,Decidable.not_not] at other
  rw [other]

private theorem notify_speaks {t : State μ lim α} (h : Tracks s ds t) (d x : Grab.Delivery μ lim)
    (mem : d ∈ ds) (low : Lowered d x) (up : cmd = s.approvedCommand ∨ ∀ b p tap, d.signal ≠ .up b p tap) :
    Speaks cfg s ds (notify cfg t x cmd) := by
  have own : x.recipient = d.recipient := by
    rcases low with rfl | ⟨_,_,_,rfl⟩ <;> rfl
  have same : calls cfg cmd x = calls cfg s.approvedCommand x := by
    rcases up with rfl | other
    · rfl
    rcases low with rfl | ⟨b,p,up,_⟩
    · unfold calls
      split
      · rename_i eq _; exact absurd eq (other _ _ _)
      · rfl
    · exact absurd up (other _ _ _)
  have out : Speaks cfg s ds {state := t, emissions := EventDispatch.emissions (calls cfg cmd x)} := by
    refine ⟨fun m told => ?_,h⟩
    rw [same] at told
    exact .target mem low (told_messages told)
  have multi (e : Event) := multiline_speaks (cfg := cfg) h e d mem
  unfold notify
  dsimp only
  rw [own]
  split
  · exact out
  split
  · exact ⟨out.1,h⟩
  · exact out.merge (multi _)
  · exact out.merge (multi _)
  · split
    · exact out.merge (multi _)
    · exact out
  · exact out

private theorem delivery_speaks (ctx : Grab.Context μ lim) {t : State μ lim α} (h : Tracks s ds t)
    (d : Grab.Delivery μ lim) (mem : d ∈ ds) : Speaks cfg s ds (delivery cfg ctx t d s.approvedCommand) := by
  have known : Known s ds d.recipient.owner := .inr ⟨d,mem,rfl⟩
  have note {t : State μ lim α} (h : Tracks s ds t) (other : ∀ b p tap, d.signal ≠ .up b p tap) :
      Speaks cfg s ds (notify cfg t d) := notify_speaks h d d mem (.inl rfl) (.inr other)
  obtain ⟨r,sig⟩ := d
  unfold delivery
  dsimp only
  split
  · have a := cancel_speaks (cfg := cfg) (s := s) (ds := ds)
      (t := {t with approved := none, approvedCommand := none, barDrag := none, transfer := none, dragClaim := none}) h
    exact a.merge (note a.2 (by simp))
  · rename_i b sample
    split
    · exact cancel_speaks (t := {t with approved := none, approvedCommand := none, grab := none}) h
    · have all (c : Prop) [Decidable c] (u : State μ lim α) (p q : Option Point) (i : Arena.Input)
          (k : Tracks s ds u) :
          let f := if c then focusAt u (some r.target.id) false p else {state := u}
          let a := beginContest cfg f.state r q
          let g := advance cfg a.state i
          Speaks cfg s ds (merge f (merge a (merge g (notify cfg g.state ⟨r,.down b sample⟩)))) := by
        intro f a g
        have first : Speaks cfg s ds f := by
          dsimp only [f]
          split
          · exact focusAt_speaks k _ _ _ _
          · exact .quiet k
        have second : Speaks cfg s ds a := begin_speaks first.2 r known q
        have third : Speaks cfg s ds g := advance_speaks second.2 i
        exact first.merge (second.merge (third.merge (note third.2 (by simp))))
      refine all _ _ _ _ _ ?_
      simp only [Id.run,pure]
      repeat' split
      all_goals exact h
  · rename_i b p tap
    have a := advance_speaks (cfg := cfg) h (.event t.activation.now ⟨.pointer p,false⟩)
    refine a.merge (notify_speaks ?_ ⟨r,.up b p tap⟩ _ mem ?_ (.inl rfl))
    · refine ⟨fun c eq => ?_,a.2.2⟩
      exact a.2.1 c (Option.eq_some_of_filter_eq_some eq)
    · have either (claimed : Bool) : Lowered (⟨r,.up b p tap⟩ : Grab.Delivery μ lim)
          ⟨r,.up b p (tap && !claimed)⟩ := by
        cases tap <;> cases claimed
        · exact .inl rfl
        · exact .inl rfl
        · exact .inl rfl
        · exact .inr ⟨b,p,rfl,rfl⟩
      exact either _
  · rename_i e
    have a := advance_speaks (cfg := cfg) h (.event t.activation.now e)
    have both := a.merge (note a.2 (by simp))
    have bar (u : State μ lim α) (k : Tracks s ds u) (x : Scroll.State → Option Scroll.State) :
        Tracks s ds (scroll u r.target x) := by
      refine ⟨?_,(scroll_calm ..).2.2.2.trans k.2⟩
      rw [scroll_contest]
      exact k.1
    have pick (u : State μ lim α) (k : Tracks s ds u) (p : Point) :
        Tracks s ds (dragSelection u r p) := by
      refine ⟨?_,(dragSelection_calm ..).2.2.2.trans k.2⟩
      rw [dragSelection_contest]
      exact k.1
    have place (o : Output μ lim α) (k : Speaks cfg s ds o) (p : Point) :
        Speaks cfg s ds {o with
          state := dragSelection o.state r p
          emissions := o.emissions ++
            (EventDispatch.adjustPoint r.target.node p).emission.toList} := by
      refine ⟨fun m told => ?_,pick _ k.2 p⟩
      simp only [Output.messages,List.map_append,List.mem_append] at told
      rcases told with old | new
      · exact k.1 m old
      · refine .adjusted (p := p) mem ?_
        simp only [EventDispatch.Reply.emission,List.mem_map,Option.mem_toList,Option.map_eq_some_iff] at new
        obtain ⟨_,⟨_,eq,rfl⟩,rfl⟩ := new
        exact eq
    have pick2 (c : Bool) {a b : Output μ lim α} (x : Speaks cfg s ds a)
        (y : Speaks cfg s ds b) : Speaks cfg s ds (if c then a else b) := by
      cases c
      · exact y
      · exact x
    split
    · split
      · exact ⟨both.1,bar _ both.2 _⟩
      · exact both
    · split
      · refine pick2 _ (place _ (pick2 _ ?_ both) _) both
        exact ⟨both.1,both.2⟩
      · exact both
  · rename_i no _
    exact note h fun b p tap eq => no b p tap eq

private theorem hover_speaks {t : State μ lim α} (h : Tracks s ds t)
    (n : Option (Grab.Recipient μ lim)) (m y : Bool) (p : Option Point) :
    Speaks cfg s ds (hover cfg t n m y p) := by
  have step (r : Grab.Recipient μ lim) a time place action y x
      (told : x ∈ (hoverStep cfg r a time place action y).2) : Voice cfg s ds x := by
    simp only [hoverStep,Option.mem_toList,Option.bind_eq_some_iff] at told
    obtain ⟨a,_,told⟩ := told
    exact .hovering told
  have changes : ∀ x ∈ ((Grab.hoverChange t.hover n).flatMap fun d =>
      EventDispatch.emissions (d.calls cfg.handler)).map Prod.fst, Voice cfg s ds x := by
    intro x told
    simp only [List.mem_map,List.mem_flatMap] at told
    obtain ⟨y,⟨d,mem,told⟩,rfl⟩ := told
    have told : y.1 ∈ EventDispatch.messages (d.calls cfg.handler) := by
      rw [← EventDispatch.emission_messages]; exact List.mem_map_of_mem told
    unfold Grab.hoverChange at mem
    split at mem
    · simp at mem
    · simp only [List.mem_append,List.mem_map] at mem
      rcases mem with ⟨r,_,rfl⟩ | ⟨r,_,rfl⟩ <;> exact .hovered told
  unfold hover
  dsimp only
  split
  · split
    · split
      · refine ⟨fun x told => ?_,h⟩
        replace told : x ∈ (plain _).map Prod.fst := told
        rw [plain_messages] at told
        exact step _ _ _ _ _ _ x told
      · exact .quiet h
    · exact .quiet h
  · refine ⟨fun x told => ?_,h⟩
    simp only [Output.messages,List.map_append,List.mem_append] at told
    rcases told with old | new
    · exact changes x old
    · rw [plain_messages,List.mem_append] at new
      rcases new with left | entered
      · split at left
        · exact step _ _ _ _ _ _ x left
        · simp at left
      · repeat' split at entered
        · simp at entered
        · dsimp only at entered
          exact step _ _ _ _ _ _ x entered
        · simp at entered

private theorem dispatch_speaks (ctx : Grab.Context μ lim) {t u : State μ lim α} (h : Tracks s ds t)
    {start : Option Grab.Token} (batch : Grab.Batch μ lim start)
    (gate : u.gate = t.gate) (time : u.activation = t.activation)
    (shape : (∀ d ∈ batch.deliveries, ∀ b p, d.signal ≠ .down b p) ∨
      ∃ pre r b p, batch.deliveries = pre ++ [⟨r,.down b p⟩] ∧ ∀ d ∈ pre, ∀ b p, d.signal ≠ .down b p)
    (inside : ∀ d ∈ batch.deliveries, passes cfg ctx u d = true → d ∈ ds)
    (command : t.approvedCommand = s.approvedCommand) : Speaks cfg s ds (dispatch cfg ctx t batch) := by
  have run (xs : List (Grab.Delivery μ lim)) (o : Output μ lim α) (h : Speaks cfg s ds o)
      (mem : ∀ d ∈ xs, d ∈ ds) :
      Speaks cfg s ds (xs.foldl (fun out d => merge out (delivery cfg ctx out.state d t.approvedCommand)) o) := by
    induction xs generalizing o with
    | nil => exact h
    | cons d xs ih =>
      exact ih _ (h.merge (by rw [command]; exact delivery_speaks ctx h.2 d (mem d (.head _))))
        fun d m => mem d (.tail _ m)
  have start' : Speaks cfg s ds ({state := {t with grab := batch.state}} : Output μ lim α) := .quiet h
  unfold dispatch
  rcases shape with other | ⟨pre,r,b,p,eq,other⟩
  · exact run _ _ start' fun d mem => inside d mem (passes_other cfg ctx u d (other d mem))
  · rw [eq] at inside ⊢
    have first := run pre _ start' fun d mem =>
      inside d (List.mem_append_left _ mem) (passes_other cfg ctx u d (other d mem))
    obtain ⟨_,calm⟩ := deliveries_grab (cmd := t.approvedCommand) cfg ctx pre {state := {t with grab := batch.state}} other
    rw [List.foldl_append]
    simp only [List.foldl_cons,List.foldl_nil]
    generalize pre.foldl _ _ = o at first calm ⊢
    have same : allowed cfg ctx o.state r.target p.position = allowed cfg ctx u r.target p.position := by
      simp only [allowed,calm.1,calm.2.2.1,gate,time]
    refine Speaks.merge first ?_
    cases ok : allowed cfg ctx u r.target p.position with
    | true => rw [command]; exact delivery_speaks ctx first.2 _ (inside _ (by simp) ok)
    | false =>
      simp only [delivery,same,ok,Bool.not_false,↓reduceIte]
      exact cancel_speaks (t := {o.state with approved := none, approvedCommand := none, grab := none}) first.2

private theorem pointer_speaks (cfg : Config μ lim α) (s : State μ lim α) (e : Event)
    (kind : (∃ p, e.raw = .pointer p) ∨ ∃ p, e.raw = .scroll p) :
    Speaks cfg s (sent cfg s e) (pointer cfg s e) := by
  have calm : e.raw.resets = false := by rcases kind with ⟨p,eq⟩ | ⟨p,eq⟩ <;> rw [eq] <;> rfl
  have list : sent cfg s e = (context cfg s).elim [] fun ctx =>
      (Grab.step ctx s.grab s.activation.now e).deliveries.filter
        (passes cfg ctx {s with gate := (heard cfg (some ctx) s.activation.now s.watch e).1}) := by
    unfold sent
    rw [ite_eq_right (by simp [calm])]
    rcases kind with ⟨p,eq⟩ | ⟨p,eq⟩ <;> simp only [eq]
  unfold pointer
  dsimp only
  generalize at'' : (match e.raw with
    | .pointer p => if p.action == PointerAction.leave then none else some p.position
    | .scroll p => some p.position
    | _ => none : Option Point) = place
  generalize (match e.raw with | .pointer p => p.action == PointerAction.move | _ => false : Bool) = move
  generalize (match e.raw with | .pointer p => some p.position | _ => none : Option Point) = sample
  have heard' : ∀ ctx a, heard cfg ctx s.activation.now a e = seen cfg ctx s.activation.now a place := by
    intro ctx a
    unfold heard placed
    rw [ite_eq_right (by simp [calm])]
    rcases kind with ⟨p,eq⟩ | ⟨p,eq⟩ <;> simp only [eq] at at'' ⊢ <;> rw [at''] <;> rfl
  have watch := track_watch cfg s place move e.synthetic sample
  have held := track_grab cfg s place move e.synthetic sample
  have here := track_context cfg s place move e.synthetic sample
  have time := (track_calm cfg s place move e.synthetic sample).1
  have oath := congrArg (·.2.2) (track_oath cfg s place move e.synthetic sample)
  have told : Speaks cfg s (sent cfg s e) (track cfg s place move e.synthetic sample) := by
    have from' (t : State μ lim α) (same : t.contest = s.contest ∧ t.session = s.session) :
        Tracks s (sent cfg s e) t :=
      ⟨fun c eq => .inl ⟨c,same.1 ▸ eq,rfl⟩,same.2⟩
    unfold track
    split
    · refine hover_speaks (from' _ ?_) _ _ _ _
      exact ⟨rfl,rfl⟩
    · refine hover_speaks (from' _ ?_) _ _ _ _
      exact ⟨rfl,rfl⟩
  generalize track cfg s place move e.synthetic sample = a at watch held here time told oath
  rw [here]
  cases shown : context cfg s with
  | none => exact told
  | some ctx =>
    dsimp only
    rw [shown] at watch
    refine told.merge (Speaks.merge ?_ (hover_speaks ?_ _ _ _ _))
    all_goals
      generalize clear : (match e.raw with
        | .pointer {action := .down b, ..} => _
        | _ => false : Bool) = c
      have routed : Speaks cfg s (sent cfg s e) (if c = true then focusAt a.state none false else
          dispatch cfg ctx a.state (Grab.step ctx a.state.grab s.activation.now e)) := by
        cases c with
        | true =>
          rw [ite_eq_left rfl]
          exact focusAt_speaks told.2 _ _ _ _
        | false =>
          refine dispatch_speaks ctx told.2 _ (u := {s with gate := a.state.gate}) rfl time.symm ?_ ?_ oath
          · rcases Grab.step_shape ctx a.state.grab s.activation.now e calm with
              none | ⟨pre,r,b,q,eq,other,_⟩
            · exact .inl none
            · exact .inr ⟨pre,r,b,q,eq,other⟩
          · intro d mem ok
            rw [list,shown,Option.elim_some,heard',List.mem_filter]
            rw [held] at mem
            refine ⟨mem,?_⟩
            rw [show (seen cfg (some ctx) s.activation.now s.watch place).1 = a.state.gate from
              (congrArg Prod.fst watch).symm]
            exact ok
      first
        | exact routed
        | exact routed.2
end

/-! ### The messages of a batch -/

/-- The state after these accepted events. -/
def after (cfg : Config μ lim α) (s : State μ lim α) (es : List Event) : State μ lim α :=
  (es.foldl (deliver cfg) {state := s}).state

private theorem deliver_state (cfg : Config μ lim α) (o : Output μ lim α) (e : Event) :
    (deliver cfg o e).state = (deliver cfg {state := o.state} e).state := rfl

private theorem foldl_state (cfg : Config μ lim α) (es : List Event) (o : Output μ lim α) :
    (es.foldl (deliver cfg) o).state = after cfg o.state es := by
  induction es generalizing o with
  | nil => rfl
  | cons e es ih =>
    unfold after
    rw [List.foldl_cons,List.foldl_cons,ih,ih,deliver_state]

/-- The deliveries of a sequence of events, cut at one of them. -/
theorem dealt_append (cfg : Config μ lim α) (s : State μ lim α) (es fs : List Event) :
    dealt cfg s (es ++ fs) = dealt cfg s es ++ dealt cfg (after cfg s es) fs := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    simp only [List.cons_append,dealt,ih,List.append_assoc]
    unfold after
    rw [List.foldl_cons,foldl_state cfg es (deliver cfg {state := s} e)]
    rfl

private theorem Voice.move {cfg : Config μ lim α} {s t : State μ lim α}
    {ds : List (Grab.Delivery μ lim)} {m : μ} (h : Voice cfg t ds m) (contest : t.contest = s.contest)
    (session : t.session = s.session) (command : t.approvedCommand = s.approvedCommand) : Voice cfg s ds m := by
  cases h with
  | target a b c => exact .target a b (command ▸ c)
  | adjusted a b => exact .adjusted a b
  | edited a b c => exact .edited a (session ▸ b) c
  | gesture a b => exact .gesture (contest ▸ a) b
  | dragged a b c d => exact .dragged (contest ▸ a) b c d
  | hovered a => exact .hovered a
  | hovering a => exact .hovering a

/-- Who can speak when the router handles one accepted event of the pointer: a source in `Voice`, the
target of a drop that this event completes, or a subscription. -/
def Speaker (cfg : Config μ lim α) (s : State μ lim α) (e : Event) (m : μ) : Prop :=
  let token := (s.activation.observe e).2
  Voice (cfg.during token) s (sent cfg s e) m ∨
    (∃ ctx, context cfg s = some ctx ∧ (transferEvent (cfg.during token) ctx s e).2 = some m) ∨
    m ∈ subscribed cfg.subscriptions e token

private theorem receive_speaks (cfg : Config μ lim α) (s : State μ lim α) (e : Event)
    (kind : (∃ p, e.raw = .pointer p) ∨ ∃ p, e.raw = .scroll p) :
    ∀ m ∈ (receive cfg s e).messages, Voice cfg s (sent cfg s e) m ∨
      ∃ ctx, context cfg s = some ctx ∧ (transferEvent cfg ctx s e).2 = some m := by
  have calm : e.raw.resets = false := by rcases kind with ⟨p,eq⟩ | ⟨p,eq⟩ <;> rw [eq] <;> rfl
  have plain' (x : DragDrop.State lim) : ∀ m ∈ (routeEvent cfg {s with transfer := x} e).messages,
      Voice cfg s (sent cfg s e) m := by
    have eq : routeEvent cfg {s with transfer := x} e = pointer cfg {s with transfer := x} e := by
      unfold routeEvent
      rw [ite_eq_right (by simp [calm])]
      rcases kind with ⟨p,eq⟩ | ⟨p,eq⟩ <;> simp only [eq]
    intro m mem
    rw [eq] at mem
    exact ((pointer_speaks cfg {s with transfer := x} e kind).1 m mem).move rfl rfl rfl
  intro m mem
  simp only [receive,Id.run,pure] at mem
  split at mem
  · exact .inl (plain' s.transfer m mem)
  · split at mem
    · rename_i ctx shown
      simp only [Output.messages,List.map_append,List.mem_append] at mem
      rcases mem with drop | mem
      · rw [plain_messages] at drop
        exact .inr ⟨ctx,shown,by simpa using drop⟩
      · exact .inl (plain' _ m mem)
    · exact .inl (plain' none m mem)

private theorem append_speaks (cfg : Config μ lim α) (o : Output μ lim α) (e : Event)
    (kind : (∃ p, e.raw = .pointer p) ∨ ∃ p, e.raw = .scroll p) :
    ∀ m ∈ (appendEvent cfg o e).messages, m ∈ o.messages ∨ Speaker cfg o.state e m := by
  intro m mem
  simp only [appendEvent,Output.messages,List.map_append,List.mem_append,or_assoc] at mem
  rcases mem with old | new | seen
  · exact .inl old
  · rw [answer_other _ _ _ _ (fun k eq => by subst eq; rcases kind with ⟨_,h⟩ | ⟨_,h⟩ <;> cases h)] at new
    rcases receive_speaks _ _ e kind m new with h | h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
  · rw [plain_messages] at seen
    exact .inr (.inr (.inr seen))

/-- Nobody else speaks. A message of a batch of native events belongs to one accepted event, and if that
is an event of the pointer, then its source is one of `Speaker` for the deliveries of this event. -/
theorem batch_speakers (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) (raw : List RawEvent) :
    let start := {s with activation := s.activation.tick lim now}
    let events := (Validator.run lim s.stream raw).events
    ∀ m ∈ (batch cfg s now raw).messages, ∃ pre e post, events = pre ++ e :: post ∧
      (((∃ p, e.raw = .pointer p) ∨ ∃ p, e.raw = .scroll p) → Speaker cfg (after cfg start pre) e m) := by
  intro start events m mem
  rw [batch_eq] at mem
  have states (es : List Event) (o : Output μ lim α) :
      (es.foldl (appendEvent cfg) o).state = after cfg o.state es := by
    induction es generalizing o with
    | nil => rfl
    | cons e es ih =>
      unfold after
      rw [List.foldl_cons,List.foldl_cons,ih,foldl_state]
      rfl
  have run (es : List Event) (o : Output μ lim α) (m : μ)
      (mem : m ∈ (es.foldl (appendEvent cfg) o).messages) : m ∈ o.messages ∨
        ∃ pre e post, es = pre ++ e :: post ∧
          (((∃ p, e.raw = .pointer p) ∨ ∃ p, e.raw = .scroll p) →
            Speaker cfg (after cfg o.state pre) e m) := by
    induction es generalizing o with
    | nil => exact .inl mem
    | cons e es ih =>
      rcases ih _ mem with first | ⟨pre,f,post,rfl,h⟩
      · by_cases kind : (∃ p, e.raw = .pointer p) ∨ ∃ p, e.raw = .scroll p
        · rcases append_speaks cfg o e kind m first with old | new
          · exact .inl old
          · exact .inr ⟨[],e,es,rfl,fun _ => new⟩
        · exact .inr ⟨[],e,es,rfl,fun yes => absurd yes kind⟩
      · refine .inr ⟨e :: pre,f,post,rfl,fun kind => ?_⟩
        have h := h kind
        rw [show after cfg o.state (e :: pre) = after cfg (appendEvent cfg o e).state pre by
          rw [← states,← states,List.foldl_cons]]
        exact h
  rcases run events {state := start} m mem with none | found
  · simp [Output.messages] at none
  · exact found

/-- The ordinary handlers answer neither a cancellation nor a release without a tap. So a release elsewhere
activates nothing. -/
theorem controls_silent (id : NodeId) (slot : EventDispatch.Slot μ lim) (b : UInt8) (p : PointerEvent) :
    EventDispatch.controls id (.cancel b) slot = {} ∧ EventDispatch.controls id (.up b p false) slot = {} := by
  constructor <;> simp [EventDispatch.controls]

/-- The handlers of the target of this delivery ran, and all their messages are in the output. -/
def Hears (cfg : Config μ lim α) (command : Option (UserActivation → μ)) (d : Grab.Delivery μ lim) (told : List μ) : Prop :=
  ∃ x, Lowered d x ∧ ∀ m ∈ EventDispatch.messages (calls cfg command x), m ∈ told

private theorem Hears.mono {cfg : Config μ lim α} {d : Grab.Delivery μ lim} {xs ys : List μ}
    (h : Hears cfg cmd d xs) (sub : ∀ m ∈ xs, m ∈ ys) : Hears cfg cmd d ys := by
  obtain ⟨x,low,all⟩ := h
  exact ⟨x,low,fun m mem => sub m (all m mem)⟩

private theorem merge_left {a b : Output μ lim α} : ∀ m ∈ a.messages, m ∈ (merge a b).messages := by
  intro m mem
  simp only [Output.messages,merge,List.map_append,List.mem_append]
  exact .inl mem

private theorem merge_right {a b : Output μ lim α} : ∀ m ∈ b.messages, m ∈ (merge a b).messages := by
  intro m mem
  simp only [Output.messages,merge,List.map_append,List.mem_append]
  exact .inr mem

private theorem notify_hears (cfg : Config μ lim α) (s : State μ lim α) (d x : Grab.Delivery μ lim)
    (low : Lowered d x) : Hears cfg cmd d (notify cfg s x cmd).messages := by
  refine ⟨x,low,fun m mem => ?_⟩
  have base : m ∈ ({state := s, emissions := EventDispatch.emissions (calls cfg cmd x)} :
      Output μ lim α).messages := by
    simp only [Output.messages]
    rw [EventDispatch.emission_messages]
    exact mem
  unfold notify
  dsimp only
  split
  · exact base
  split
  · exact base
  · exact merge_left m base
  · exact merge_left m base
  · split
    · exact merge_left m base
    · exact base
  · exact base

private theorem delivery_hears (cfg : Config μ lim α) (ctx : Grab.Context μ lim) (s : State μ lim α)
    (d : Grab.Delivery μ lim) (ok : passes cfg ctx s d = true) :
    Hears cfg cmd d (delivery cfg ctx s d cmd).messages := by
  obtain ⟨r,sig⟩ := d
  unfold delivery
  dsimp only
  split
  · exact (notify_hears cfg _ _ _ (.inl rfl)).mono merge_right
  · rename_i b p
    have ok : allowed cfg ctx s r.target p.position = true := ok
    rw [ite_eq_right (by simp [ok])]
    exact (((notify_hears cfg _ _ _ (.inl rfl)).mono merge_right).mono merge_right).mono merge_right
  · rename_i b p tap
    have either (claimed : Bool) : Lowered (⟨r,.up b p tap⟩ : Grab.Delivery μ lim)
        ⟨r,.up b p (tap && !claimed)⟩ := by
      cases tap <;> cases claimed
      · exact .inl rfl
      · exact .inl rfl
      · exact .inl rfl
      · exact .inr ⟨b,p,rfl,rfl⟩
    exact (notify_hears cfg _ _ _ (either _)).mono merge_right
  · rename_i e
    have both : Hears cfg cmd ⟨r,.input e⟩ (merge (advance cfg s (.event s.activation.now e))
        (notify cfg (advance cfg s (.event s.activation.now e)).state ⟨r,.input e⟩)).messages :=
      (notify_hears cfg _ _ _ (.inl rfl)).mono merge_right
    split
    · split
      · exact both
      · exact both
    · split
      · split
        · refine both.mono fun m mem => ?_
          simp only [Output.messages,List.map_append,List.mem_append]
          refine .inl ?_
          split <;> exact mem
        · exact both
      · exact both
  · rename_i no _
    refine ⟨_,.inl rfl,fun m mem => ?_⟩
    have other : calls cfg cmd ⟨r,sig⟩ = calls cfg none ⟨r,sig⟩ := by
      unfold calls
      split
      · rename_i eq _; exact absurd eq (no _ _ _)
      · rfl
    rw [other] at mem
    obtain ⟨x,rfl | ⟨b,p,up,_⟩,all⟩ := notify_hears (cmd := none) cfg s ⟨r,sig⟩ ⟨r,sig⟩ (.inl rfl)
    · exact all m mem
    · exact absurd up (no _ _ _)

private theorem dispatch_hears (cfg : Config μ lim α) (ctx : Grab.Context μ lim) (t u : State μ lim α)
    {start : Option Grab.Token} (batch : Grab.Batch μ lim start)
    (gate : u.gate = t.gate) (time : u.activation = t.activation)
    (shape : (∀ d ∈ batch.deliveries, ∀ b p, d.signal ≠ .down b p) ∨
      ∃ pre r b p, batch.deliveries = pre ++ [⟨r,.down b p⟩] ∧ ∀ d ∈ pre, ∀ b p, d.signal ≠ .down b p) :
    ∀ d ∈ batch.deliveries, passes cfg ctx u d = true →
      Hears cfg t.approvedCommand d (dispatch cfg ctx t batch).messages := by
  have grows (xs : List (Grab.Delivery μ lim)) (o : Output μ lim α) : ∀ m ∈ o.messages,
      m ∈ (xs.foldl (fun out d => merge out (delivery cfg ctx out.state d t.approvedCommand)) o).messages := by
    induction xs generalizing o with
    | nil => exact fun _ mem => mem
    | cons d xs ih => exact fun m mem => ih _ m (merge_left m mem)
  have run (xs : List (Grab.Delivery μ lim)) (o : Output μ lim α)
      (other : ∀ d ∈ xs, ∀ b p, d.signal ≠ .down b p) : ∀ d ∈ xs,
      Hears cfg t.approvedCommand d (xs.foldl (fun out d => merge out (delivery cfg ctx out.state d t.approvedCommand)) o).messages := by
    induction xs generalizing o with
    | nil => simp
    | cons x xs ih =>
      intro d mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ((delivery_hears cfg ctx o.state d (passes_other cfg ctx _ d (other d (.head _)))).mono
          merge_right).mono (grows xs _)
      · exact ih _ (fun d m => other d (.tail _ m)) d mem
  unfold dispatch
  rcases shape with other | ⟨pre,r,b,p,eq,other⟩
  · exact fun d mem _ => run _ _ other d mem
  · rw [eq]
    intro d mem ok
    obtain ⟨_,calm⟩ := deliveries_grab cfg ctx pre {state := {t with grab := batch.state}} other
    have first := run pre {state := {t with grab := batch.state}} other
    rw [List.foldl_append]
    simp only [List.foldl_cons,List.foldl_nil]
    generalize pre.foldl _ _ = o at first calm
    rcases List.mem_append.mp mem with old | new
    · exact (first d old).mono merge_left
    · obtain rfl := List.mem_singleton.mp new
      have same : allowed cfg ctx o.state r.target p.position = allowed cfg ctx u r.target p.position := by
        simp only [allowed,calm.1,calm.2.2.1,gate,time]
      exact (delivery_hears cfg ctx o.state ⟨r,.down b p⟩ (same.trans ok)).mono merge_right

private theorem settled_hears (cfg : Config μ lim α) (s t : State μ lim α)
    (here : context cfg t = context cfg s) (held : t.grab = s.grab) : ∀ d ∈ settled cfg s,
    Hears cfg t.approvedCommand d (match context cfg t with
      | none => ({state := t} : Output μ lim α)
      | some ctx => dispatch cfg ctx t (Grab.finish t.grab)).messages := by
  intro d mem
  unfold settled at mem
  rw [here]
  cases shown : context cfg s with
  | none => simp [shown] at mem
  | some ctx =>
    simp only [shown,Option.elim_some] at mem
    have cancels : ∀ d ∈ (Grab.finish t.grab).deliveries, ∀ b p, d.signal ≠ .down b p := by
      intro d mem b p
      cases h : t.grab <;> simp [h,Grab.finish_deliveries] at mem
      rw [mem]
      exact nofun
    rw [← held] at mem
    exact dispatch_hears cfg ctx t t _ rfl rfl (.inl cancels) d mem
      (passes_other cfg ctx t d (cancels d mem))

private theorem routeEvent_hears (cfg : Config μ lim α) (s : State μ lim α) (e : Event) :
    ∀ d ∈ sent cfg s e, Hears cfg s.approvedCommand d (routeEvent cfg s e).messages := by
  intro d mem
  cases calm : e.raw.resets with
  | true =>
    unfold sent at mem
    rw [ite_eq_left calm] at mem
    unfold routeEvent
    rw [ite_eq_left calm]
    unfold reset lose
    exact ((settled_hears cfg s (endPinch s).state rfl rfl d mem).mono merge_left).mono merge_right
  | false =>
    have main (kind : (∃ p, e.raw = .pointer p) ∨ ∃ p, e.raw = .scroll p) :
        Hears cfg s.approvedCommand d (pointer cfg s e).messages := by
      have list : sent cfg s e = (context cfg s).elim [] fun ctx =>
          (Grab.step ctx s.grab s.activation.now e).deliveries.filter
            (passes cfg ctx {s with gate := (heard cfg (some ctx) s.activation.now s.watch e).1}) := by
        unfold sent
        rw [ite_eq_right (by simp [calm])]
        rcases kind with ⟨p,eq⟩ | ⟨p,eq⟩ <;> simp only [eq]
      rw [list] at mem
      unfold pointer
      dsimp only
      generalize at'' : (match e.raw with
        | .pointer p => if p.action == PointerAction.leave then none else some p.position
        | .scroll p => some p.position
        | _ => none : Option Point) = place
      generalize (match e.raw with | .pointer p => p.action == PointerAction.move | _ => false : Bool) = move
      generalize (match e.raw with | .pointer p => some p.position | _ => none : Option Point) = sample
      have heard' : ∀ ctx a,
          heard cfg ctx s.activation.now a e = seen cfg ctx s.activation.now a place := by
        intro ctx a
        unfold heard placed
        rw [ite_eq_right (by simp [calm])]
        rcases kind with ⟨p,eq⟩ | ⟨p,eq⟩ <;> simp only [eq] at at'' ⊢ <;> rw [at''] <;> rfl
      have watch := track_watch cfg s place move e.synthetic sample
      have held := track_grab cfg s place move e.synthetic sample
      have here := track_context cfg s place move e.synthetic sample
      have time := (track_calm cfg s place move e.synthetic sample).1
      have oath := congrArg (·.2.2) (track_oath cfg s place move e.synthetic sample)
      generalize track cfg s place move e.synthetic sample = a at watch held here time oath
      rw [here]
      cases shown : context cfg s with
      | none => simp [shown] at mem
      | some ctx =>
        simp only [shown,Option.elim_some,heard',List.mem_filter] at mem
        rw [shown] at watch
        dsimp only
        have both (c : Bool) (clear : c = true →
            (Grab.step ctx a.state.grab s.activation.now e).deliveries = []) :
            Hears cfg s.approvedCommand d (if c then focusAt a.state none false else
              dispatch cfg ctx a.state (Grab.step ctx a.state.grab s.activation.now e)).messages := by
          rw [← held] at mem
          cases c with
          | true => rw [clear rfl] at mem; cases mem.1
          | false =>
            rw [show s.approvedCommand = a.state.approvedCommand from oath.symm]
            refine dispatch_hears cfg ctx a.state {s with gate := a.state.gate} _ rfl time.symm ?_ d
              mem.1 ?_
            · rcases Grab.step_shape ctx a.state.grab s.activation.now e calm with
                none | ⟨pre,r,b,q,eq,other,_⟩
              · exact .inl none
              · exact .inr ⟨pre,r,b,q,eq,other⟩
            · rw [show a.state.gate = (seen cfg (some ctx) s.activation.now s.watch place).1 from
                congrArg Prod.fst watch]
              exact mem.2
        refine ((both _ ?_).mono merge_left).mono merge_right
        intro yes
        split at yes
        · simp only [Bool.and_eq_true] at yes
          exact List.isEmpty_iff.mp yes.2
        · cases yes
    unfold routeEvent
    rw [ite_eq_right (by simp [calm])]
    obtain ⟨raw,y⟩ := e
    cases raw with
    | pointer p => exact main (.inl ⟨p,rfl⟩)
    | scroll p => exact main (.inr ⟨p,rfl⟩)
    | _ => simp [sent,calm] at mem

private theorem append_hears (cfg : Config μ lim α) (o : Output μ lim α) (e : Event) :
    ∀ d ∈ sent cfg o.state e, Hears (cfg.during (o.state.activation.observe e).2) o.state.approvedCommand d
      (appendEvent cfg o e).messages := by
  intro d mem
  have routed (x : DragDrop.State lim) := routeEvent_hears (cfg.during (o.state.activation.observe e).2)
    {o.state with transfer := x} e d mem
  refine Hears.mono (xs := (answer (cfg.during (o.state.activation.observe e).2)
    (o.state.activation.observe e).2 o.state e).messages) ?_ ?_
  · rcases answer_cases (cfg.during (o.state.activation.observe e).2) (o.state.activation.observe e).2
      o.state e with eq | ⟨_,_,_,rfl,_⟩
    · rw [eq]
      simp only [receive,Id.run,pure]
      split
      · exact routed o.state.transfer
      · split
        · rename_i ctx _
          refine (routed (transferEvent (cfg.during (o.state.activation.observe e).2) ctx o.state e).1).mono fun m mem => ?_
          simp only [Output.messages,List.map_append,List.mem_append]
          exact .inr mem
        · exact routed none
    · simp [sent,RawEvent.resets] at mem
  · intro m mem
    simp only [appendEvent,Output.messages,List.map_append,List.mem_append]
    exact .inl (.inr mem)

/-- Every delivery of a batch is told to the handlers of its target. -/
theorem batch_heard (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) (raw : List RawEvent) :
    let start := {s with activation := s.activation.tick lim now}
    ∀ pre e post, (Validator.run lim s.stream raw).events = pre ++ e :: post →
      ∀ d ∈ sent cfg (after cfg start pre) e,
        Hears (cfg.during ((after cfg start pre).activation.observe e).2) (after cfg start pre).approvedCommand d
          (batch cfg s now raw).messages := by
  intro start pre e post eq d mem
  rw [batch_eq]
  have states (es : List Event) (o : Output μ lim α) :
      (es.foldl (appendEvent cfg) o).state = after cfg o.state es := by
    induction es generalizing o with
    | nil => rfl
    | cons e es ih =>
      unfold after
      rw [List.foldl_cons,List.foldl_cons,ih,foldl_state]
      rfl
  have grows (es : List Event) (o : Output μ lim α) :
      ∀ m ∈ o.messages, m ∈ (es.foldl (appendEvent cfg) o).messages := by
    induction es generalizing o with
    | nil => exact fun _ mem => mem
    | cons e es ih =>
      refine fun m mem => ih _ m ?_
      simp only [appendEvent,Output.messages,List.map_append,List.mem_append]
      exact .inl (.inl mem)
  have one := append_hears cfg (pre.foldl (appendEvent cfg) {state := start}) e d
    (by rw [states]; exact mem)
  rw [states] at one
  have all := one.mono (grows post _)
  unfold reference
  simp only [eq,List.foldl_append,List.foldl_cons]
  exact all

/-- The cancellation of a new scale and of the end of a window is told to the holder. -/
theorem ended_heard (cfg : Config μ lim α) (s : State μ lim α) (ratio : Rat) :
    ∀ d ∈ settled cfg s, Hears cfg s.approvedCommand d (rescale cfg s ratio).messages ∧
      Hears cfg s.approvedCommand d (close cfg s).messages := by
  intro d mem
  have told := settled_hears cfg s (endPinch s).state rfl rfl d mem
  constructor
  · unfold rescale
    exact (told.mono merge_left).mono merge_right
  · refine Hears.mono (xs := (reset cfg s).messages) ?_ ?_
    · unfold reset lose
      exact (told.mono merge_left).mono merge_right
    · intro m mem
      simp only [close,Output.messages,List.map_append,List.mem_append]
      exact .inl mem

/-- The cancellation of a view that a new tree has lost is told to that view. -/
theorem present_heard (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) (root : LaidOut μ lim) :
    ∀ d ∈ presentSent cfg s root, Hears cfg s.approvedCommand d (present cfg s now root fresh).messages := by
  intro d mem
  have main {start : Option Grab.Token} (ctx : Grab.Context μ lim) (next : State μ lim α)
      (batch : Grab.Batch μ lim start) (command : next.approvedCommand = s.approvedCommand)
      (cancels : ∀ d ∈ batch.deliveries, ∀ b p, d.signal ≠ .down b p) (mem : d ∈ batch.deliveries) :
      Hears cfg s.approvedCommand d (dispatch cfg ctx next batch).messages :=
    command ▸ dispatch_hears cfg ctx next next batch rfl rfl (.inl cancels) d mem
      (passes_other cfg ctx next d (cancels d mem))
  have finish : ∀ d ∈ (Grab.finish s.grab).deliveries, ∀ b p, d.signal ≠ .down b p := by
    intro d mem b p
    cases h : s.grab <;> simp [h,Grab.finish_deliveries] at mem
    rw [mem]
    exact nofun
  have repaired (ctx : Grab.Context μ lim) :
      ∀ d ∈ (Grab.repair ctx s.grab).deliveries, ∀ b p, d.signal ≠ .down b p := by
    intro d mem b p
    cases held : s.grab with
    | none => rw [held] at mem; cases mem
    | some h =>
      rw [held] at mem
      cases live : Grab.refresh ctx h.recipient with
      | some q => rw [(Grab.repair_kept ctx h q live).2] at mem; cases mem
      | none =>
        have lost := (Grab.repair_lost ctx h live).2
        rw [lost,List.mem_singleton] at mem
        rw [mem]
        exact nofun
  unfold presentSent at mem
  unfold present
  dsimp only at mem ⊢
  have wrap (a b : Output μ lim α) (xs ys : List (μ × Option Animation)) (h : Hears cfg s.approvedCommand d a.messages) :
      Hears cfg s.approvedCommand d ((xs ++ (merge a b).emissions ++ ys).map Prod.fst) := by
    refine h.mono fun m mem => ?_
    simp only [merge,List.map_append,List.mem_append]
    exact .inl (.inr (.inl mem))
  unfold Output.messages
  dsimp only
  refine wrap _ _ _ _ ?_
  refine main _ _ _ rfl ?_ ?_
  · split
    · exact finish
    · exact repaired _
  · split at mem
    · rename_i lost
      rw [ite_eq_left lost]
      exact mem
    · rename_i kept
      rw [ite_eq_right kept]
      exact mem

/-- Time gives nothing but a cancellation to the holder. -/
theorem clockSent_cancel (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) :
    ∀ d ∈ clockSent cfg s now, ∃ h, s.grab = some h ∧ d = ⟨h.recipient,.cancel h.button⟩ := by
  intro d mem
  unfold clockSent settled at mem
  dsimp only at mem
  split at mem
  · cases shown : context cfg ({s with activation := s.activation.tick lim now} : State μ lim α) with
    | none => simp [shown] at mem
    | some _ =>
      rw [shown] at mem
      cases held : s.grab with
      | none => simp [held,Grab.finish_deliveries] at mem
      | some h =>
        rw [Option.elim_some,held] at mem
        exact ⟨h,rfl,List.mem_singleton.mp mem⟩
  · cases mem

/-- What time does to a hold. It gives nothing and leaves the grab, unless the holder is a protected view
whose press began `Limits.secureHold` ago or longer. Then the holder gets one cancellation. -/
theorem clock_ends (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) (h : Grab.Held μ lim)
    (anchored : s.Anchored) (held : s.grab = some h) :
    let late := s.approved.isSome = true ∧ s.approvedAt + lim.secureHold ≤ max s.activation.now now
    (¬late → clockSent cfg s now = [] ∧ (clock cfg s now).state.grab = some h) ∧
      (late → clockSent cfg s now = [⟨h.recipient,.cancel h.button⟩] ∧
        (clock cfg s now).state.grab = none) := by
  intro late
  have test : ({s with activation := s.activation.tick lim now} : State μ lim α).overdue = true ↔ late := by
    simp only [State.overdue,holdDeadline,held,Option.isSome_some,Bool.and_true,late]
    cases s.approved with
    | none => simp
    | some o =>
      simp only [Option.isSome_some,↓reduceIte,Option.any_some,decide_eq_true_eq,true_and]
      exact Iff.rfl
  obtain ⟨root,shown,_⟩ := anchored h held
  rw [(clock_hold cfg s now).1]
  unfold clockSent
  dsimp only
  constructor
  · intro no
    rw [Bool.eq_false_iff.mpr fun yes => no (test.mp yes)]
    exact ⟨rfl,held⟩
  · intro yes
    rw [test.mpr yes]
    simp [settled,context,shown,held,Grab.finish_deliveries]

/-- A press that reaches its target came from one press of the display. It names the first target at the
clamped place, and the policy of protected actions allowed it there. `native_admits` says the same of a
press that begins a grab. -/
theorem native_down (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) (raw : RawEvent)
    (d : Grab.Delivery μ lim) (b : UInt8) (q : PointerEvent) (mem : d ∈ batchSent cfg s now [raw])
    (down : d.signal = .down b q) :
    ∃ root p, raw = .pointer p ∧ p.action = .down b ∧ s.root = some root ∧
      RawEvent.clamp lim (.pointer p) = .pointer q ∧
      let ctx : Grab.Context μ lim := {root,session := s.session,accept := cfg.accept}
      let activation := s.activation.tick lim now
      Grab.pick ctx q.position = some d.recipient ∧
      allowed cfg ctx {s with activation, gate := cfg.observe s.gate ctx activation.now (some q.position)}
        d.recipient.target q.position := by
  have cut (es : List Event) (t : State μ lim α) (mem : d ∈ dealt cfg t es) :
      ∃ pre e post, es = pre ++ e :: post ∧ d ∈ sent cfg (after cfg t pre) e := by
    induction es generalizing t with
    | nil => simp [dealt] at mem
    | cons e es ih =>
      rcases List.mem_append.mp mem with here | later
      · exact ⟨[],e,es,rfl,here⟩
      · obtain ⟨pre,f,post,rfl,h⟩ := ih _ later
        exact ⟨e :: pre,f,post,rfl,(by
          unfold after
          rw [List.foldl_cons,foldl_state]
          exact h)⟩
  obtain ⟨pre,e,post,events,here⟩ := cut _ _ mem
  obtain ⟨rfl,action,ctx,shown,hit,ok⟩ := sent_down cfg _ e d b q here down
  have member : (⟨.pointer q,false⟩ : Event) ∈ (Validator.step lim s.stream raw).events := by
    rw [← Validator.run_one,events]; simp
  -- Nothing that a loss of the input or a broken pinch makes up is a genuine press.
  obtain ⟨p,rfl⟩ : ∃ p, raw = .pointer p := by
    cases raw with
    | pointer p => exact ⟨p,rfl⟩
    | _ => exact absurd member (Validator.step_pointer _ _ _ _ (by intro _ eq; cases eq))
  rw [Validator.run_one,Validator.step_plain _ _ _ rfl (by intro _ eq; cases eq)] at events
  split at events
  · cases pre with
    | cons _ pre => cases pre <;> simp at events
    | nil =>
      simp only [List.nil_append,List.cons.injEq,Event.mk.injEq,and_true] at events
      obtain ⟨root,look,eq⟩ := Option.map_eq_some_iff.mp shown
      cases eq
      refine ⟨root,p,rfl,?_,look,events.1,hit,ok⟩
      have clamped := events.1
      simp only [RawEvent.clamp,RawEvent.pointer.injEq] at clamped
      rw [← clamped] at action
      exact action
  · simp at events

/-- What the accepted events before one event leave of a state, as far as the policy of protected actions
reads it: the presented tree with its lifetimes, the time, and the monitor after these events. -/
theorem after_watch (cfg : Config μ lim α) (s : State μ lim α) (es : List Event) :
    (after cfg s es).root = s.root ∧ (after cfg s es).session = s.session ∧
      (after cfg s es).activation.now = s.activation.now ∧
      (after cfg s es).watch = es.foldl (heard cfg (context cfg s) s.activation.now) s.watch := by
  have aux (es : List Event) (o : Output μ lim α) :
      (es.foldl (deliver cfg) o).state.session = o.state.session ∧
        (es.foldl (deliver cfg) o).state.activation.now = o.state.activation.now := by
    induction es generalizing o with
    | nil => exact ⟨rfl,rfl⟩
    | cons e es ih =>
      refine ⟨(ih _).1,(ih _).2.trans ?_⟩
      show (o.state.activation.observe e).1.now = _
      unfold Activation.State.observe
      split <;> rfl
  exact ⟨deliver_root cfg es {state := s},(aux es {state := s}).1,(aux es {state := s}).2,
    deliver_watch cfg es {state := s}⟩

/-- A press that reaches its target while several events are routed at once is one of them. It names the
front target at its own place, and the policy of protected actions allowed it there, after the monitor had
seen every event before it and this very place. -/
theorem dealt_down (cfg : Config μ lim α) (s : State μ lim α) (es : List Event)
    (d : Grab.Delivery μ lim) (b : UInt8) (q : PointerEvent) (mem : d ∈ dealt cfg s es)
    (down : d.signal = .down b q) :
    ∃ pre post root, es = pre ++ ⟨.pointer q,false⟩ :: post ∧ q.action = .down b ∧ s.root = some root ∧
      let ctx : Grab.Context μ lim := {root,session := s.session,accept := cfg.accept}
      let gate := (pre.foldl (heard cfg (context cfg s) s.activation.now) s.watch).1
      Grab.pick ctx q.position = some d.recipient ∧
      allowed cfg ctx {s with gate := cfg.observe gate ctx s.activation.now (some q.position)}
        d.recipient.target q.position = true := by
  have cut (es : List Event) (t : State μ lim α) (mem : d ∈ dealt cfg t es) :
      ∃ pre e post, es = pre ++ e :: post ∧ d ∈ sent cfg (after cfg t pre) e := by
    induction es generalizing t with
    | nil => simp [dealt] at mem
    | cons e es ih =>
      rcases List.mem_append.mp mem with here | later
      · exact ⟨[],e,es,rfl,here⟩
      · obtain ⟨pre,f,post,rfl,h⟩ := ih _ later
        exact ⟨e :: pre,f,post,rfl,(by
          unfold after
          rw [List.foldl_cons,foldl_state]
          exact h)⟩
  obtain ⟨pre,e,post,rfl,here⟩ := cut es s mem
  obtain ⟨rfl,action,ctx,shown,hit,ok⟩ := sent_down cfg _ e d b q here down
  obtain ⟨root,session,now,watch⟩ := after_watch cfg s pre
  simp only [context,root,session] at shown
  obtain ⟨tree,look,rfl⟩ := Option.map_eq_some_iff.mp shown
  refine ⟨pre,post,tree,rfl,action,look,hit,?_⟩
  have gate : (after cfg s pre).gate = _ := congrArg Prod.fst watch
  simp only [allowed,gate,now] at ok ⊢
  exact ok

private theorem deliveries_oath (cfg : Config μ lim α) (ctx : Grab.Context μ lim)
    (ds : List (Grab.Delivery μ lim)) (o : Output μ lim α) (obs : ∀ d ∈ ds, Grab.observation d.signal = true) :
    (ds.foldl (fun out d => merge out (delivery cfg ctx out.state d cmd)) o).state.oath = o.state.oath := by
  induction ds generalizing o with
  | nil => rfl
  | cons d ds ih =>
    exact (ih (merge o (delivery cfg ctx o.state d cmd)) fun x mem => obs x (List.mem_cons_of_mem _ mem)).trans
      (delivery_oath cfg ctx _ d (obs d List.mem_cons_self))

/-- Where the hold `g` in the state `t` comes from, if `e` was routed in the state `s`: from the same hold
before it, with the same approved press, or from `e`, a genuine press that `allowed` accepted. A protected view then
keeps what it shows and says at this press. -/
def HeldBy (cfg : Config μ lim α) (s : State μ lim α) (e : Event) (t : State μ lim α)
    (g : Grab.Held μ lim) : Prop :=
  (Grab.token s.grab = Grab.token t.grab ∧ t.oath = s.oath ∧ t.pressed = s.pressed) ∨
  ∃ p ctx r, e = ⟨.pointer p,false⟩ ∧ p.action = .down g.button ∧ context cfg s = some ctx ∧
    Grab.pick ctx p.position = some r ∧ r.owner = g.recipient.owner ∧
    allowed cfg ctx {s with gate := (heard cfg (some ctx) s.activation.now s.watch e).1}
      r.target p.position = true ∧
    t.oath = (if cfg.secure r.target.id then some r.owner else none,s.activation.now,cfg.vow r) ∧
    t.pressed = if cfg.secure r.target.id then some (.of r.target p.gestureTimeMs) else none

private theorem same_token {a b : Option Grab.Token} (h : Grab.Paired (μ := μ) (lim := lim) a [] b) :
    a = b := by
  cases h; rfl

private theorem dispatch_hold (cfg : Config μ lim α) (ctx : Grab.Context μ lim) (s : State μ lim α)
    (now : Instant) (e : Event) (calm : e.raw.resets = false) (g : Grab.Held μ lim)
    (held : (dispatch cfg ctx s (Grab.step ctx s.grab now e)).state.grab = some g) :
    (Grab.token s.grab = some ⟨g.recipient.owner,g.button⟩ ∧
      (dispatch cfg ctx s (Grab.step ctx s.grab now e)).state.oath = s.oath ∧ g.recipient.press = s.pressed) ∨
    ∃ p r, e = ⟨.pointer p,false⟩ ∧ p.action = .down g.button ∧ Grab.pick ctx p.position = some r ∧
      r.owner = g.recipient.owner ∧ allowed cfg ctx s r.target p.position = true ∧
      (dispatch cfg ctx s (Grab.step ctx s.grab now e)).state.oath =
        (if cfg.secure r.target.id then some r.owner else none,s.activation.now,cfg.vow r) ∧
      g.recipient.press = if cfg.secure r.target.id then some (.of r.target p.gestureTimeMs) else none := by
  have shape := Grab.step_shape ctx s.grab now e calm
  have press := Grab.step_press ctx s.grab now e
  generalize Grab.step ctx s.grab now e = b at held shape press ⊢
  have paired := b.paired
  rcases shape with other | ⟨pre,r,n,p,ds,other,here,down,hit,_⟩
  · have same : b.state = some g := (deliveries_grab cfg ctx _ {state := {s with grab := b.state}} other).1.symm.trans held
    rw [same] at paired
    have kept : g.recipient.press = s.pressed := by
      rcases press g same with ⟨k,was,eq,_⟩ | ⟨_,d,mem,b,p,down⟩
      · rw [eq]; simp [State.pressed,was]
      · exact absurd down (other d mem b p)
    rcases Grab.Paired.opened (k := ⟨g.recipient.owner,g.button⟩) paired with
      ⟨before,all⟩ | ⟨_,r,p,_,eq,_⟩
    · exact .inl ⟨before,deliveries_oath cfg ctx _ _ fun d mem => (all d mem).1,kept⟩
    · exact (other ⟨r,.down g.button p⟩ (by rw [eq]; simp) _ _ rfl).elim
  · obtain ⟨grab,still⟩ := deliveries_grab cfg ctx pre {state := {s with grab := b.state}} other
    unfold dispatch at held ⊢
    rw [ds,List.foldl_append] at held ⊢
    simp only [List.foldl_cons,List.foldl_nil] at held ⊢
    generalize pre.foldl _ _ = o at held grab still ⊢
    have same : allowed cfg ctx o.state r.target p.position = allowed cfg ctx s r.target p.position := by
      simp only [allowed,still.1,still.2.2.1]
    change (delivery cfg ctx o.state _ _).state.grab = _ at held
    rw [delivery_down,same,grab] at held
    split at held
    · rename_i ok
      have token := (token_takes cfg r p.gestureTimeMs b.state).symm.trans (congrArg Grab.token held)
      rw [token,ds] at paired
      obtain ⟨x,_,right⟩ := Grab.Paired.split _ _ paired
      have own : (⟨r.owner,n⟩ : Grab.Token) = ⟨g.recipient.owner,g.button⟩ := by
        cases right with
        | down rest => exact Option.some.inj (same_token rest)
        | observe obs _ _ => contradiction
      have mine : r.owner = g.recipient.owner := congrArg Grab.Token.owner own
      have button : n = g.button := congrArg Grab.Token.button own
      subst button
      refine .inr ⟨p,r,here,down,hit,mine,ok,
        (delivery_sworn cfg ctx o.state r _ p (same.trans ok)).trans (by rw [still.2.2.1]),?_⟩
      unfold takes at held
      split at held
      · rename_i secure
        obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp held
        rw [ite_eq_left secure]
      · rename_i free
        rw [ite_eq_right free]
        rcases press g held with ⟨_,_,_,none⟩ | ⟨eq,_⟩
        · exact absurd rfl (none ⟨r,.down g.button p⟩ (by rw [ds]; simp) _ _)
        · exact eq
    · cases held

private theorem pointer_hold (cfg : Config μ lim α) (s : State μ lim α) (e : Event)
    (calm : e.raw.resets = false) (kind : (∃ p, e.raw = .pointer p) ∨ ∃ p, e.raw = .scroll p)
    (g : Grab.Held μ lim) (held : (pointer cfg s e).state.grab = some g) :
    HeldBy cfg s e (pointer cfg s e).state g := by
  have token : Grab.token (pointer cfg s e).state.grab = some ⟨g.recipient.owner,g.button⟩ := by
    rw [held]; rfl
  have press : (pointer cfg s e).state.pressed = g.recipient.press := by simp [State.pressed,held]
  unfold HeldBy
  rw [token,press]
  clear token press
  revert held
  unfold pointer
  dsimp only
  generalize at'' : (match e.raw with
    | .pointer p => if p.action == PointerAction.leave then none else some p.position
    | .scroll p => some p.position
    | _ => none : Option Point) = place
  generalize (match e.raw with | .pointer p => p.action == PointerAction.move | _ => false : Bool) = move
  generalize (match e.raw with | .pointer p => some p.position | _ => none : Option Point) = sample
  have heard' : ∀ ctx a, heard cfg ctx s.activation.now a e = seen cfg ctx s.activation.now a place := by
    intro ctx a
    unfold heard placed
    rw [ite_eq_right (by simp [calm])]
    rcases kind with ⟨p,eq⟩ | ⟨p,eq⟩ <;> simp only [eq] at at'' ⊢ <;> rw [at''] <;> rfl
  have watch := track_watch cfg s place move e.synthetic sample
  have held := track_grab cfg s place move e.synthetic sample
  have here := track_context cfg s place move e.synthetic sample
  have time := (track_calm cfg s place move e.synthetic sample).1
  have oath := track_oath cfg s place move e.synthetic sample
  generalize track cfg s place move e.synthetic sample = a at watch held here time oath
  rw [here]
  cases shown : context cfg s with
  | none =>
    intro eq
    exact .inl ⟨by rw [← held]; exact congrArg Grab.token eq,oath,by simp [State.pressed,← held,eq]⟩
  | some ctx =>
    simp only [merge]
    rw [hover_grab,hover_oath]
    rw [shown] at watch
    have both (c : Bool) (clear : c = true → s.grab = none) :
        let out := (if c then focusAt a.state none false
          else dispatch cfg ctx a.state (Grab.step ctx a.state.grab s.activation.now e)).state
        out.grab = some g → (Grab.token s.grab = some ⟨g.recipient.owner,g.button⟩ ∧ out.oath = s.oath ∧
          g.recipient.press = s.pressed) ∨
          ∃ p ctx' r, e = ⟨.pointer p,false⟩ ∧ p.action = .down g.button ∧ some ctx = some ctx' ∧
            Grab.pick ctx' p.position = some r ∧ r.owner = g.recipient.owner ∧
            allowed cfg ctx' {s with gate := (heard cfg (some ctx') s.activation.now s.watch e).1}
              r.target p.position = true ∧
            out.oath = (if cfg.secure r.target.id then some r.owner else none,s.activation.now,cfg.vow r) ∧
            g.recipient.press = if cfg.secure r.target.id then some (.of r.target p.gestureTimeMs) else none := by
      cases c with
      | true =>
        intro out eq
        have none : out.grab = none := ((focusAt_same a.state none false none false).1.trans held).trans (clear rfl)
        cases none.symm.trans eq
      | false =>
        intro out eq
        rcases dispatch_hold cfg ctx a.state _ e calm g eq with ⟨before,same,press⟩ | ⟨p,r,a1,a2,a3,a4,a5,a6,a7⟩
        · exact .inl ⟨by rw [← held]; exact before,same.trans oath,by rw [press]; simp [State.pressed,held]⟩
        · refine .inr ⟨p,ctx,r,a1,a2,rfl,a3,a4,?_,a6.trans (by rw [time]),a7⟩
          rw [← a5,heard']
          simp only [allowed,time,show a.state.gate = _ from congrArg Prod.fst watch]
    refine both _ fun clear => ?_
    split at clear
    · simp only [Bool.and_eq_true,Option.isNone_iff_eq_none] at clear
      exact clear.1.2
    · contradiction

private theorem held_same {s t : State μ lim α} (grab : t.grab = s.grab) (oath : t.oath = s.oath) :
    Grab.token s.grab = Grab.token t.grab ∧ t.oath = s.oath ∧ t.pressed = s.pressed := by
  unfold State.pressed
  rw [grab]
  exact ⟨rfl,oath,rfl⟩

private theorem routeEvent_hold (cfg : Config μ lim α) (s : State μ lim α) (e : Event)
    (g : Grab.Held μ lim) (held : (routeEvent cfg s e).state.grab = some g) :
    HeldBy cfg s e (routeEvent cfg s e).state g := by
  cases calm : e.raw.resets with
  | true =>
    unfold routeEvent at held
    rw [ite_eq_left calm] at held
    simp only [reset,merge,lose_grab] at held
    cases held
  | false =>
    obtain ⟨raw,y⟩ := e
    unfold routeEvent at held ⊢
    rw [ite_eq_right (by simp [calm])] at held ⊢
    cases raw with
    | pointer p => exact pointer_hold cfg s ⟨.pointer p,y⟩ calm (.inl ⟨p,rfl⟩) g held
    | scroll p => exact pointer_hold cfg s ⟨.scroll p,y⟩ calm (.inr ⟨p,rfl⟩) g held
    | magnify m => exact .inl ⟨rfl,rfl,rfl⟩
    | window w => exact .inl ⟨rfl,rfl,rfl⟩
    | key k =>
      left
      dsimp only
      split
      · exact ⟨rfl,rfl,rfl⟩
      · split
        · exact held_same (multiline_grab ..) (multiline_same ..).2.2
        · exact held_same ((physical_grab ..).trans (multiline_grab ..)) ((physical_oath ..).trans (multiline_same ..).2.2)
    | text t =>
      left
      dsimp only
      repeat' split
      all_goals first
        | exact ⟨rfl,rfl,rfl⟩
        | exact held_same (multiline_grab ..) (multiline_same ..).2.2
        | exact held_same (by rw [changed_grab]) (by rw [changed_oath]; rfl)

private theorem answer_hold (cfg : Config μ lim α) (token : Option UserActivation) (s : State μ lim α)
    (e : Event) (g : Grab.Held μ lim) (held : (answer cfg token s e).state.grab = some g) :
    HeldBy cfg s e (answer cfg token s e).state g := by
  have moved (x : DragDrop.State lim) (held : (routeEvent cfg {s with transfer := x} e).state.grab = some g) :
      HeldBy cfg s e (routeEvent cfg {s with transfer := x} e).state g :=
    routeEvent_hold cfg {s with transfer := x} e g held
  rcases answer_cases cfg token s e with eq | ⟨_,_,_,rfl,_,_,eq⟩
  · have found : ∃ x, (receive cfg s e).state = (routeEvent cfg {s with transfer := x} e).state := by
      simp only [receive,Id.run,pure]
      split
      · exact ⟨s.transfer,rfl⟩
      · split
        · exact ⟨_,rfl⟩
        · exact ⟨none,rfl⟩
    obtain ⟨x,same⟩ := found
    rw [eq,same] at held ⊢
    exact moved x held
  · rw [eq]
    exact .inl (held_same (fieldAnswer_grab ..) (fieldAnswer_oath ..))

/-- A hold after one accepted event was there before it, or this event is its press. -/
theorem deliver_hold (cfg : Config μ lim α) (s : State μ lim α) (e : Event) (g : Grab.Held μ lim)
    (held : (after cfg s [e]).grab = some g) :
    HeldBy (cfg.during (s.activation.observe e).2) s e (after cfg s [e]) g :=
  answer_hold (cfg.during (s.activation.observe e).2) (s.activation.observe e).2 s e g held

/-- One event after the other. -/
theorem after_cons (cfg : Config μ lim α) (s : State μ lim α) (e : Event) (es : List Event) :
    after cfg s (e :: es) = after cfg (after cfg s [e]) es := by
  unfold after
  rw [List.foldl_cons,foldl_state]
  rfl

/-- A batch leaves the hold that its accepted events leave. -/
theorem batch_hold (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) (raw : List RawEvent) :
    (batch cfg s now raw).state.hold =
      (after cfg {s with activation := s.activation.tick lim now}
        (Validator.run lim s.stream raw).events).hold := rfl

/-- The same for the loss of a pointing device. -/
theorem cancelPointer_hold (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) :
    (cancelPointer cfg s now).state.hold =
      (after cfg {s with activation := s.activation.tick lim now} (Validator.repairs lim s.stream)).hold :=
  rfl

/-- Focus, pasted text, a staged drag and a refused cut leave the hold with its approved press. -/
theorem quiet_hold (cfg : Config μ lim α) (s : State μ lim α) :
    (∀ id, (requestFocus cfg s id).state.hold = s.hold) ∧
    (∀ ticket text, (pasted cfg s ticket text).state.hold = s.hold) ∧
    (∀ drag, (s.arm drag).hold = s.hold) ∧
    ∀ now k f hit, (refusedCut cfg s now k f hit).state.hold = s.hold := by
  refine ⟨fun id => ?_,?_,fun _ => rfl,fun _ _ _ _ => rfl⟩
  · exact hold_same (focusAt_same ..).1 (focusAt_same ..).2.2
  · intro ticket text
    have set (s : State μ lim α) o (f : FieldText lim) : (s.setField o f).hold = s.hold := by
      cases f <;> rfl
    unfold pasted
    dsimp only
    repeat' split
    all_goals first
      | rfl
      | exact set s.answered _ _

/-- Time ends a hold or leaves it with its approved press. One of a protected view that it leaves has not
lasted `Limits.secureHold`. -/
theorem clock_kept (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) :
    (clock cfg s now).state.grab = none ∨ (clock cfg s now).state.hold = s.hold ∧
      (s.approved.isSome = true → s.grab.isSome = true →
        max s.activation.now now < s.approvedAt + lim.secureHold) := by
  have both := clock_hold cfg s now
  dsimp only at both
  cases late : ({s with activation := s.activation.tick lim now} : State μ lim α).overdue with
  | true =>
    rw [late] at both
    exact .inl both.1
  | false =>
    rw [late] at both
    obtain ⟨grab,oath⟩ := both
    refine .inr ⟨hold_same grab (oath rfl),fun approved held => ?_⟩
    simp only [State.overdue,holdDeadline,approved,held,Bool.and_self,↓reduceIte,Option.any_some,
      decide_eq_false_iff_not] at late
    exact Nat.lt_of_not_le late

/-- What the events of one batch hold, if the tree has no protected view, is not protected and has no message of its
press. -/
theorem after_free (cfg : Config μ lim α) (s : State μ lim α) (es : List Event)
    (free : ∀ ctx, context cfg s = some ctx → ∀ t ∈ HitTarget.frontToBack ctx.root, cfg.secure t.id = false)
    (start : ∀ k, Grab.token s.grab = some k → cfg.secure k.owner.id = false ∧ s.approved = none ∧ s.pressed = none) :
    ∀ k, Grab.token (after cfg s es).grab = some k → cfg.secure k.owner.id = false ∧
      (after cfg s es).approved = none ∧ (after cfg s es).pressed = none := by
  induction es generalizing s with
  | nil => exact start
  | cons e es ih =>
    rw [after_cons]
    obtain ⟨root,session,_,_⟩ := after_watch cfg s [e]
    refine ih _ (fun ctx shown => free ctx ?_) ?_
    · rw [← shown]; simp only [context,root,session]
    · intro k token
      obtain ⟨g,held,rfl⟩ := Option.map_eq_some_iff.mp token
      rcases deliver_hold cfg s e g held with ⟨same,oath,kept⟩ | ⟨p,ctx,r,_,_,shown,hit,own,_,oath,kept⟩
      · obtain ⟨a,b,c⟩ := start _ (same.trans token)
        exact ⟨a,(congrArg Prod.fst oath).trans b,kept.trans c⟩
      · have secure := free ctx shown r.target (by
          simp only [Grab.pick,Option.bind_eq_bind,Option.bind_eq_some_iff] at hit
          obtain ⟨t,hit,_,_,_,_,eq⟩ := hit
          cases eq
          exact List.mem_of_find?_eq_some hit)
        have mine : cfg.secure g.recipient.owner.id = false := by rw [← own]; exact secure
        have no : ¬cfg.secure r.target.id = true := by simp [secure]
        exact ⟨mine,(congrArg Prod.fst oath).trans (ite_eq_right no),kept.trans (ite_eq_right no)⟩

/-- A release that reaches somebody is a genuine event of the display, and its view held the pointer with
this button until then. It has what the press kept and what a backend has said about it. -/
theorem sent_up (cfg : Config μ lim α) (s : State μ lim α) (e : Event) (d : Grab.Delivery μ lim)
    (b : UInt8) (p : PointerEvent) (tap : Bool) (mem : d ∈ sent cfg s e) (up : d.signal = .up b p tap) :
    e = ⟨.pointer p,false⟩ ∧ p.action = .up b ∧ Grab.token s.grab = some ⟨d.recipient.owner,b⟩ ∧
      d.recipient.press = s.pressed ∧ d.recipient.overheld p = false ∧
      ∀ h, s.grab = some h → d.recipient.spent = h.recipient.spent := by
  unfold sent at mem
  split at mem
  · unfold settled at mem
    cases h : context cfg s <;> cases g : s.grab <;>
      simp [h,g,Grab.finish_deliveries] at mem
    rw [mem] at up
    cases up
  rename_i calm
  have calm : e.raw.resets = false := by simpa using calm
  have kind : d ∈ (context cfg s).elim [] fun ctx =>
      (Grab.step ctx s.grab s.activation.now e).deliveries := by
    split at mem
    all_goals first
      | (cases mem; done)
      | (cases shown : context cfg s with
        | none => simp [shown] at mem
        | some ctx =>
          simp only [shown,Option.elim_some,List.mem_filter] at mem ⊢
          exact mem.1)
  cases shown : context cfg s with
  | none => simp [shown] at kind
  | some ctx =>
    simp only [shown,Option.elim_some] at kind
    have idle : d ∉ (Grab.step ctx none s.activation.now e).deliveries := by
      intro mem
      rcases Grab.idle_step ctx s.activation.now e with ⟨r,b',p',_,_,_,_,ds⟩ | ⟨_,all⟩
      · rw [ds] at mem
        cases List.mem_singleton.mp mem
        cases up
      · rw [all d mem] at up
        cases up
    cases held : s.grab with
    | none => rw [held] at kind; exact absurd kind idle
    | some h =>
      rw [held] at kind
      cases live : Grab.refresh ctx h.recipient with
      | none =>
        rw [(Grab.lost_step ctx h s.activation.now e live).2] at kind
        rcases List.mem_cons.mp kind with rfl | mem
        · cases up
        · exact absurd mem idle
      | some q =>
        have own := Grab.refresh_owner ctx _ _ live
        have given := Grab.held_step ctx h s.activation.now e q live calm
        obtain ⟨raw,synthetic⟩ := e
        dsimp only at given
        split at given
        · split at given
          · rename_i p' action
            obtain ⟨_,given⟩ := given
            split at given
            · rw [given] at kind; cases List.mem_singleton.mp kind; cases up
            · rename_i real
              obtain ⟨tap',given,_⟩ := given
              rw [given] at kind
              cases List.mem_singleton.mp kind
              cases up
              have real : synthetic = false ∧ q.overheld p = false := by simpa using real
              exact ⟨by rw [real.1],action,by simp [Grab.token,own],by simp [State.pressed,held,Grab.refresh_press _ _ _ live],real.2,
                fun g is => by cases is; exact Grab.refresh_spent _ _ _ live⟩
          · rcases given.2 with given | given <;>
              (rw [given] at kind; cases List.mem_singleton.mp kind; cases up)
        · rw [given.2] at kind; cases List.mem_singleton.mp kind; cases up
        · rw [given.2] at kind; cases kind

/-- A release that reaches somebody while several events are routed at once is one of them. After the
events before it, its view held the pointer with this button. It has what the press kept, and by the stamps the press was not too
long. -/
theorem dealt_up (cfg : Config μ lim α) (s : State μ lim α) (es : List Event)
    (d : Grab.Delivery μ lim) (b : UInt8) (q : PointerEvent) (tap : Bool) (mem : d ∈ dealt cfg s es)
    (up : d.signal = .up b q tap) :
    ∃ pre post, es = pre ++ ⟨.pointer q,false⟩ :: post ∧ q.action = .up b ∧
      Grab.token (after cfg s pre).grab = some ⟨d.recipient.owner,b⟩ ∧ d.recipient.press = (after cfg s pre).pressed ∧
      d.recipient.overheld q = false ∧ ∀ h, (after cfg s pre).grab = some h → d.recipient.spent = h.recipient.spent := by
  induction es generalizing s with
  | nil => simp [dealt] at mem
  | cons e es ih =>
    rcases List.mem_append.mp mem with here | later
    · obtain ⟨rfl,action,held⟩ := sent_up cfg s e d b q tap here up
      exact ⟨[],es,rfl,action,held⟩
    · obtain ⟨pre,post,rfl,action,held⟩ := ih _ later
      refine ⟨e :: pre,post,rfl,action,?_⟩
      rw [after_cons]
      exact held

/-- One event of the display that gives a genuine pointer event gives nothing before it. -/
theorem native_alone (v : Validator.State) (raw : RawEvent) (pre post : List Event) (q : PointerEvent)
    (events : (Validator.run lim v [raw]).events = pre ++ ⟨.pointer q,false⟩ :: post) :
    pre = [] ∧ ∃ p, raw = .pointer p ∧ p.action = q.action ∧ RawEvent.clamp lim (.pointer p) = .pointer q := by
  have member : (⟨.pointer q,false⟩ : Event) ∈ (Validator.step lim v raw).events := by
    rw [← Validator.run_one,events]; simp
  obtain ⟨p,rfl⟩ : ∃ p, raw = .pointer p := by
    cases raw with
    | pointer p => exact ⟨p,rfl⟩
    | _ => exact absurd member (Validator.step_pointer _ _ _ _ (by intro _ eq; cases eq))
  rw [Validator.run_one,Validator.step_plain _ _ _ rfl (by intro _ eq; cases eq)] at events
  split at events
  · cases pre with
    | cons _ pre => cases pre <;> simp at events
    | nil =>
      simp only [List.nil_append,List.cons.injEq,Event.mk.injEq,and_true] at events
      have clamped := events.1
      refine ⟨rfl,p,rfl,?_,clamped⟩
      simp only [RawEvent.clamp,RawEvent.pointer.injEq] at clamped
      rw [← clamped]
  · simp at events

/-- A new scale, the end of a window and a new view only ever cancel. -/
theorem ended_cancels (cfg : Config μ lim α) (s : State μ lim α) (root : LaidOut μ lim) :
    (∀ d ∈ settled cfg s, ∃ h, s.grab = some h ∧ d = ⟨h.recipient,.cancel h.button⟩) ∧
    (∀ d ∈ presentSent cfg s root, ∃ h, s.grab = some h ∧ d = ⟨h.recipient,.cancel h.button⟩) := by
  have finish : ∀ d ∈ (Grab.finish s.grab).deliveries,
      ∃ h, s.grab = some h ∧ d = ⟨h.recipient,.cancel h.button⟩ := by
    intro d mem
    cases held : s.grab with
    | none => simp [held,Grab.finish_deliveries] at mem
    | some h =>
      rw [held] at mem
      exact ⟨h,rfl,List.mem_singleton.mp mem⟩
  constructor
  · intro d mem
    unfold settled at mem
    cases shown : context cfg s with
    | none => simp [shown] at mem
    | some _ => rw [shown] at mem; exact finish d mem
  · intro d mem
    unfold presentSent at mem
    dsimp only at mem
    split at mem
    · exact finish d mem
    · cases held : s.grab with
      | none => rw [held] at mem; cases mem
      | some h =>
        rw [held] at mem
        cases live : Grab.refresh _ h.recipient with
        | some q => rw [(Grab.repair_kept _ h q live).2] at mem; cases mem
        | none =>
          rw [(Grab.repair_lost _ h live).2,List.mem_singleton] at mem
          exact ⟨h,rfl,mem⟩

/-! ### A click

The positive case: a press and a release on one button do run its tap handler. -/

private def Still (a b : State μ lim α) : Prop :=
  a.contest = b.contest ∧ a.transfer = b.transfer ∧ a.dragClaim = b.dragClaim ∧ a.grab = b.grab

private theorem Still.trans {a b c : State μ lim α} (x : Still a b) (y : Still b c) : Still a c :=
  ⟨x.1.trans y.1,x.2.1.trans y.2.1,x.2.2.1.trans y.2.2.1,x.2.2.2.trans y.2.2.2⟩

private theorem focusAt_still (s : State μ lim α) (f : Focus.State) (m : Bool) (p : Option Point) (k : Bool) :
    Still (focusAt s f m p k).state s := by
  dsimp only [focusAt]
  split <;> exact ⟨rfl,rfl,rfl,rfl⟩

private theorem notify_still (cfg : Config μ lim α) (s : State μ lim α) (d : Grab.Delivery μ lim) :
    Still (notify cfg s d cmd).state s := by
  have multi (e : Event) (r : Option Lifecycle.Owner) : Still (multilineInput cfg s e r).2.state s := by
    simp only [multilineInput,Id.run,pure]
    repeat' split
    all_goals exact ⟨rfl,rfl,rfl,rfl⟩
  unfold notify
  dsimp only
  repeat' split
  all_goals first
    | exact ⟨rfl,rfl,rfl,rfl⟩
    | exact multi ..

private theorem begin_nothing (cfg : Config μ lim α) (s : State μ lim α) (r : Grab.Recipient μ lim)
    (p : Option Point) (free : s.contest = none) (plain' : cfg.recognizers r.target = [])
    (fixed : ∀ n ∈ r.target.node :: r.target.ancestors, n.source.handlers.drag = none) :
    beginContest cfg s r p = {state := s} := by
  have none' : declared cfg s r.target = none := by
    unfold declared
    rw [show ((r.target.node :: r.target.ancestors).find? fun n =>
      n.source.handlers.drag.isSome && cfg.accept n.source) = none from
        List.find?_eq_none.mpr fun n mem => by simp [fixed n mem]]
    rfl
  have attached : (attachDrag cfg s p ⟨r,Arena.start [],none⟩).drag = none := by
    simp only [attachDrag,Id.run,pure,none']
    repeat' split
    all_goals rfl
  unfold beginContest
  rw [free]
  simp only [beginContest.start,plain',List.isEmpty_nil,attached,Option.isNone_none,Bool.and_self,↓reduceIte]

private theorem down_still (cfg : Config μ lim α) (ctx : Grab.Context μ lim) (s : State μ lim α)
    (r : Grab.Recipient μ lim) (b : UInt8) (p : PointerEvent) (free : s.contest = none)
    (plain' : cfg.recognizers r.target = [])
    (fixed : ∀ n ∈ r.target.node :: r.target.ancestors, n.source.handlers.drag = none)
    (ok : allowed cfg ctx s r.target p.position = true) :
    Still (delivery cfg ctx s ⟨r,.down b p⟩ cmd).state {s with grab := takes cfg r p.gestureTimeMs s.grab} := by
  have all (c : Prop) [Decidable c] (u : State μ lim α) (q o : Option Point) (i : Arena.Input)
      (k : Still u {s with grab := takes cfg r p.gestureTimeMs s.grab}) :
      let f := if c then focusAt u (some r.target.id) false q else {state := u}
      let a := beginContest cfg f.state r o
      let g := advance cfg a.state i
      Still (merge f (merge a (merge g (notify cfg g.state ⟨r,.down b p⟩)))).state
        {s with grab := takes cfg r p.gestureTimeMs s.grab} := by
    intro f a g
    have first : Still f.state {s with grab := takes cfg r p.gestureTimeMs s.grab} := by
      dsimp only [f]
      split
      · exact (focusAt_still ..).trans k
      · exact k
    have open' : f.state.contest = none := first.1.trans free
    have second : a = {state := f.state} := begin_nothing cfg f.state r o open' plain' fixed
    have third : g = {state := f.state} := by
      simp only [g,second,advance,open']
    simp only [merge,third]
    exact (notify_still ..).trans first
  unfold delivery
  dsimp only
  rw [ite_eq_right (by simp [ok])]
  refine all _ _ _ _ _ ?_
  simp only [Id.run,pure]
  repeat' split
  all_goals exact ⟨rfl,rfl,rfl,rfl⟩

private theorem press_still (cfg : Config μ lim α) (s : State μ lim α) (root : LaidOut μ lim)
    (q : PointerEvent) (b : UInt8) (r : Grab.Recipient μ lim) (shown : s.root = some root)
    (free : s.grab = none) (idle : s.contest = none) (down : q.action = .down b)
    (plain' : cfg.recognizers r.target = [])
    (fixed : ∀ n ∈ r.target.node :: r.target.ancestors, n.source.handlers.drag = none) :
    let ctx : Grab.Context μ lim := {root,session := s.session,accept := cfg.accept}
    let seen := {s with gate := cfg.observe s.gate ctx s.activation.now (some q.position)}
    let e : Event := ⟨.pointer q,false⟩
    let t := (pointer cfg s e).state
    Grab.pick ctx q.position = some r → allowed cfg ctx seen r.target q.position = true →
    t.contest = none ∧ t.transfer = s.transfer ∧ t.dragClaim = s.dragClaim ∧
      t.grab = takes cfg r q.gestureTimeMs (Grab.step ctx none s.activation.now e).state := by
  rcases q with ⟨_,at',mods,stamp⟩
  cases down
  intro ctx seen e t hit ok
  have sent := (Grab.starts ctx s.activation.now b at' mods stamp r hit).2
  have here : context cfg s = some ctx := by simp [context,shown,ctx]
  obtain ⟨h,a,tracked⟩ : ∃ h a, (track cfg s (some at') false false (some at')).state =
      {seen with pointer := some at',hover := h,hoverArena := a} := by
    simp only [track,here]
    exact hover_state ..
  dsimp only [t,e]
  unfold pointer
  dsimp only
  generalize same : track cfg s _ _ _ _ = o
  replace tracked : o.state = _ := (congrArg Output.state same.symm).trans tracked
  obtain ⟨_,_,_,_⟩ := o
  cases tracked
  have there : context cfg
      {seen with pointer := some at',hover := h,hoverArena := a} = some ctx := here
  simp only [there,merge]
  generalize batch' : Grab.step ctx s.grab s.activation.now _ = batch
  have ds : batch.deliveries = [⟨r,.down b ⟨.down b,at',mods,stamp⟩⟩] := by
    rw [← batch']
    exact (congrArg (fun g => (Grab.step ctx g s.activation.now _).deliveries) free).trans sent
  have next : batch.state = (Grab.step ctx none s.activation.now
      ⟨.pointer ⟨.down b,at',mods,stamp⟩,false⟩).state := by
    rw [← batch']
    exact congrArg (fun g => (Grab.step ctx g s.activation.now _).state) free
  rw [ite_eq_right (by
    change ¬((_ && _ && batch.deliveries.isEmpty) = true)
    rw [ds]
    simp)]
  have moved (u : State μ lim α) (n : Option (Grab.Recipient μ lim)) :
      Still (hover cfg u n).state u := by
    obtain ⟨_,_,eq⟩ := hover_state cfg u n false false none
    rw [eq]
    exact ⟨rfl,rfl,rfl,rfl⟩
  have one : Still (dispatch cfg ctx {seen with pointer := some at',hover := h,hoverArena := a}
      batch).state {seen with pointer := some at',hover := h,hoverArena := a,grab := takes cfg r stamp batch.state} := by
    simp only [dispatch,ds,List.foldl_cons,List.foldl_nil,merge]
    exact down_still cfg ctx _ r b _ idle plain' fixed ok
  have both (n : Option (Grab.Recipient μ lim)) := (moved _ n).trans one
  exact ⟨(both _).1.trans idle,(both _).2.1,(both _).2.2.1,(both _).2.2.2.trans (congrArg (takes cfg r stamp) next)⟩

/-- A press and a release of the left button on the same view run its tap handler, with the message for the
token of the release. Nothing was held or pending, the policy of protected actions allowed the press, no
recognizer and no drag competes for it, and the release comes in time and near the press. `live` says that
the view is eligible at the corner of its own visible frame. -/
theorem native_click (cfg : Config μ lim α) (s : State μ lim α) (now later : Instant)
    (root : LaidOut μ lim) (p p' q q' : PointerEvent) (r : Grab.Recipient μ lim) (m : μ)
    (shown : s.root = some root) (free : s.grab = none) (idle : s.contest = none)
    (still : s.transfer = none) (unclaimed : s.dragClaim = none) (open' : 1 ∉ s.stream.held)
    (down : p.action = .down 1) (up : p'.action = .up 1)
    (clamped : RawEvent.clamp lim (.pointer p) = .pointer q)
    (clamped' : RawEvent.clamp lim (.pointer p') = .pointer q')
    (stamp : p'.gestureTimeMs = p.gestureTimeMs)
    (soon : later ≤ max s.activation.now now + 250000000)
    (near : Gesture.Press.distSq q.position q'.position ≤ 512 ^ 2)
    (default : cfg.handler = EventDispatch.controls) (tap : r.target.handlers.onTap = some m)
    (plain' : cfg.recognizers r.target = [])
    (fixed : ∀ n ∈ r.target.node :: r.target.ancestors, n.source.handlers.drag = none) :
    let ctx : Grab.Context μ lim := {root,session := s.session,accept := cfg.accept}
    let ledger := s.activation.tick lim now
    let seen := {s with activation := ledger, gate := cfg.observe s.gate ctx ledger.now (some q.position)}
    Grab.pick ctx q.position = some r → Grab.pick ctx q'.position = some r →
    Grab.refresh ctx r = some r → allowed cfg ctx seen r.target q.position = true →
    let t := (native cfg s now (.pointer p)).state
    let token := ((t.activation.tick lim later).observe ⟨.pointer q',false⟩).2
    cfg.told token r.target m ∈ (native cfg t later (.pointer p')).messages := by
  intro ctx ledger seen hit back live ok t token
  have q1 : q = {p with position := q.position} := by
    simp only [RawEvent.clamp,RawEvent.pointer.injEq] at clamped
    rw [← clamped]
  have q2 : q' = {p' with position := q'.position} := by
    simp only [RawEvent.clamp,RawEvent.pointer.injEq] at clamped'
    rw [← clamped']
  have action : q.action = .down 1 := by rw [q1]; exact down
  have allows : s.stream.Allows (.pointer q) := by
    simp only [Validator.State.Allows,action]
    exact open'
  have ran : Validator.run lim s.stream [.pointer p] =
      ⟨s.stream.advance ⟨.pointer q,false⟩,[⟨.pointer q,false⟩]⟩ := by
    rw [Validator.run_one,Validator.step_plain _ _ _ rfl (by intro _ eq; cases eq),clamped,ite_eq_left allows]
  let e : Event := ⟨.pointer q,false⟩
  let cfg' := cfg.during (ledger.observe e).2
  have reach : t.stream = s.stream.advance e ∧ t.activation = (ledger.observe e).1 ∧
      t.contest = (pointer cfg' {s with activation := ledger} e).state.contest ∧
      t.transfer = (pointer cfg' {s with activation := ledger} e).state.transfer ∧
      t.dragClaim = (pointer cfg' {s with activation := ledger} e).state.dragClaim ∧
      t.grab = (pointer cfg' {s with activation := ledger} e).state.grab := by
    simp [t,native,batch,ran,deliver,answer,fieldKey,receive,still,routeEvent,RawEvent.resets,ledger,e,cfg']
  obtain ⟨stream,time,a,b,c,d⟩ := reach
  obtain ⟨a',b',c',d'⟩ := press_still cfg' {s with activation := ledger} root q 1 r shown free idle action
    plain' fixed hit ok
  have shows := native_shows cfg s now (.pointer p)
  have session : t.session = s.session := shows.2
  have sound : EventDispatch.soundPath r.target = true := by
    simp only [Grab.pick,Option.bind_eq_bind,Option.bind_eq_some_iff,guard] at hit
    obtain ⟨x,_,_,path,_,_,eq⟩ := hit
    cases eq
    split at path
    · assumption
    · cases path
  have clock : t.activation.now = max s.activation.now now := by
    rw [time]
    simp only [Activation.State.observe]
    split <;> rfl
  -- What the press keeps, and that the release finds it.
  let press : Option (Grab.Press μ) := if cfg.secure r.target.id then some (.of r.target q.gestureTimeMs) else none
  have fresh : r.press = none := Grab.pick_press _ _ _ hit
  have grab : t.grab = (Grab.step ctx none ledger.now e).state.map fun h => {h with recipient := {h.recipient with press}} := by
    rw [d,d']
    unfold takes
    dsimp only [press]
    change (if cfg.secure r.target.id = true then _ else _) = _
    split
    · rfl
    · change (Grab.step ctx none ledger.now e).state = _
      cases state : (Grab.step ctx none ledger.now e).state with
      | none => rfl
      | some h =>
        rcases Grab.step_press _ _ _ _ _ state with ⟨_,no,_⟩ | ⟨none',_⟩
        · cases no
        · simp [← none']
  have vow : t.approvedCommand = cfg'.vow r := by
    have held : ∃ g, t.grab = some g := by
      rw [grab]
      have token := (Grab.starts ctx ledger.now 1 q.position q.modifiers q.gestureTimeMs r hit).1
      rw [show (⟨.down 1,q.position,q.modifiers,q.gestureTimeMs⟩ : PointerEvent) = q by rw [← action]] at token
      obtain ⟨g,eq,_⟩ := Option.map_eq_some_iff.mp token
      exact ⟨_,by rw [eq]; rfl⟩
    obtain ⟨g,held⟩ := held
    have oath : t.oath = (after cfg {s with activation := ledger} [e]).oath ∧
        t.grab = (after cfg {s with activation := ledger} [e]).grab := by
      simp only [t,native,batch,ran,after]; exact ⟨rfl,rfl⟩
    rw [oath.2] at held
    rw [show t.approvedCommand = (after cfg {s with activation := ledger} [e]).approvedCommand from congrArg (·.2.2) oath.1]
    rcases deliver_hold cfg {s with activation := ledger} e g held with ⟨before,_⟩ | ⟨_,ctx',r',eq,_,shown',hit',_,_,oath,_⟩
    · rw [held,show ({s with activation := ledger} : State μ lim α).grab = none from free] at before; cases before
    · have eq := (RawEvent.pointer.inj (Event.mk.inj eq).1)
      subst eq
      have : ctx' = ctx := by
        have here : context cfg' {s with activation := ledger} = some ctx := by simp [context,shown,ctx,cfg',Config.during]
        exact (Option.some.inj (here.symm.trans shown')).symm
      subst this
      cases hit.symm.trans hit'
      exact congrArg (·.2.2) oath
  have answers : EventDispatch.emissions (calls (cfg.during token) t.approvedCommand ⟨{r with press},.up 1 q' true⟩) =
      [(cfg.told token r.target m,r.target.node.source.props.tapAnimation)] := by
    have tap' : r.target.node.source.handlers.onTap = some m := tap
    cases secure : cfg.secure r.target.id with
    | false =>
      have same (c : Config μ lim α) f : calls c f ⟨{r with press},.up 1 q' true⟩ = EventDispatch.run r.target (.up 1 q' true) c.handler := by
        unfold calls; simp only [press,secure,Bool.false_eq_true,↓reduceIte]; rfl
      rw [same]
      exact during_tap cfg _ r.target sound default 1 q' m tap
    | true =>
      rw [calls_pressed cfg token _ {r with press} (.of r.target q.gestureTimeMs) (show press = _ from ite_eq_left secure) default]
      have issued : ∃ x, (ledger.observe e).2 = some x := by
        have user : Activation.genuine e = true := by
          have : e = ⟨.pointer ⟨.down 1,q.position,q.modifiers,q.gestureTimeMs⟩,false⟩ := by simp only [e,← action]
          rw [this]; rfl
        simp only [Activation.State.observe,user,↓reduceIte]
        exact ⟨_,rfl⟩
      obtain ⟨x,issued⟩ := issued
      have command : cfg'.vow r = r.target.node.source.props.command.bind cfg.commands.activated.find := by
        unfold Config.vow
        rw [ite_eq_left (show cfg'.secure r.target.id = true from secure)]
        simp only [Grab.commandOf,List.find?_cons,tap',Option.isSome_some,Option.bind_some]
        simp only [cfg',Config.during,issued,Option.bind_some]
      rw [vow,command]
      simp [sound,Grab.Press.of,Grab.tapOf,tap',Config.told]
  refine (native_tapped cfg t later root p' q' {r with press} 1 (shows.1.trans shown) (b.trans (b'.trans still))
    (a.trans a') (c.trans (c'.trans unclaimed)) up ?_ clamped' _ answers ?_).1
  · rw [stream]
    simp [Validator.State.advance,e,action]
  · rw [session,grab]
    have moment : (t.activation.tick lim later).now = max (max s.activation.now now) later := by
      show max t.activation.now later = _
      rw [clock]
    rw [moment]
    have now' : ledger.now = max s.activation.now now := rfl
    have given := Grab.click ctx r press (max s.activation.now now) (max (max s.activation.now now) later)
      q.position q'.position q.modifiers q'.modifiers q.gestureTimeMs hit back live (Nat.le_max_left ..)
      (Nat.max_le.mpr ⟨Nat.le_add_right ..,soon⟩) near (by
        dsimp only [press]
        split <;> simp [Grab.Recipient.overheld,Grab.Press.of,Grab.tooLong_same,Grab.pick_spent hit])
    have first : (⟨.down 1,q.position,q.modifiers,q.gestureTimeMs⟩ : PointerEvent) = q := by
      rw [← action]
    have second : (⟨.up 1,q'.position,q'.modifiers,q.gestureTimeMs⟩ : PointerEvent) = q' := by
      have s1 : q.gestureTimeMs = q'.gestureTimeMs := by rw [q1,q2]; exact stamp.symm
      have s2 : q'.action = .up 1 := by rw [q2]; exact up
      rw [s1,← s2]
    simp only [ctx] at given ⊢
    rw [first,second] at given
    exact given

/-- The release over a protected control that a press chose sends what the press kept, whatever the view says now. -/
theorem native_kept_click (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) (root : LaidOut μ lim) (h : Grab.Held μ lim)
    (p : Grab.Press μ) (release place : PointerEvent) (r q : Grab.Recipient μ lim) (default : cfg.handler = EventDispatch.controls)
    (shown : s.root = some root) (held : s.grab = some h) (kept : h.recipient.press = some p) (primary : h.button = 1)
    (idle : s.contest = none) (still : s.transfer = none) (unclaimed : s.dragClaim = none) (open' : 1 ∈ s.stream.held)
    (up : release.action = .up 1) (clamped : RawEvent.clamp lim (.pointer release) = .pointer place)
    (soon : Grab.tooLong lim p.stamp place.gestureTimeMs = false) (unspent : h.recipient.spent = false) :
    let ctx : Grab.Context μ lim := {root,session := s.session,accept := cfg.accept}
    Grab.refresh ctx h.recipient = some q → Grab.control q.target = true → Grab.pick ctx place.position = some r →
    r.owner = h.recipient.owner → ∀ m ∈ p.said s.approvedCommand
      ((s.activation.tick lim now).observe ⟨.pointer place,false⟩).2, m ∈ (native cfg s now (.pointer release)).messages := by
  intro ctx live control front own m said
  obtain ⟨x,tap,rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp said)
  have action : place.action = .up h.button := by
    simp only [RawEvent.clamp,RawEvent.pointer.injEq] at clamped
    rw [← clamped,primary]; exact up
  have sound : EventDispatch.soundPath q.target = true := Grab.refresh_sound _ _ _ live
  have dealt := Grab.control_tap ctx h (s.activation.tick lim now).now place.position place.modifiers place.gestureTimeMs q live
    control primary (by simp [Grab.Recipient.overheld,Grab.refresh_press _ _ _ live,Grab.refresh_spent _ _ _ live,kept,soon,unspent])
  rw [front] at dealt
  have over : ((some r).map Grab.Recipient.owner == some q.owner) = true := by
    rw [Grab.refresh_owner _ _ _ live,Option.map_some,own]; exact BEq.rfl
  rw [over,show (⟨.up h.button,place.position,place.modifiers,place.gestureTimeMs⟩ : PointerEvent) = place by rw [← action],primary]
    at dealt
  refine (native_tapped cfg s now root release place q 1 shown still idle unclaimed up open' clamped
    (chosen ((s.activation.tick lim now).observe ⟨.pointer place,false⟩).2 s.approvedCommand x.1,x.2) ?_ (by rw [held]; exact dealt)).1
  rw [calls_pressed cfg _ _ q p ((Grab.refresh_press _ _ _ live).trans kept) default,tap]
  simp [sound]

private theorem dispatch_quits (cfg : Config μ lim α) (ctx : Grab.Context μ lim) (s : State μ lim α) {start : Option Grab.Token}
    (batch : Grab.Batch μ lim start) :
    (batch.deliveries = [] → (dispatch cfg ctx s batch).state.contest = s.contest) ∧
    ∀ r b, batch.deliveries = [⟨r,.cancel b⟩] → (dispatch cfg ctx s batch).state.contest = none := by
  unfold dispatch
  refine ⟨fun none_ => by rw [none_]; rfl,fun r b one => ?_⟩
  rw [one]
  simp only [List.foldl_cons,List.foldl_nil,merge,delivery]
  exact (notify_still ..).1

private theorem present_contest_of (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) (root : LaidOut μ lim)
    (last : ∀ c q, s.contest = some c → presentSent cfg s root = [] → Grab.refresh
      {root, session := (Lifecycle.step s.session (some root.source)).1, accept := cfg.accept} c.recipient = some q →
        cfg.secure q.target.id = true ∧ q.target.node.words ≠ c.recipient.target.node.words) :
    (present cfg s now root fresh).state.contest = none := by
  have sent : presentSent cfg s root = [] ∨ ∃ r b, presentSent cfg s root = [⟨r,.cancel b⟩] := by
    cases held : s.grab with
    | none =>
      have paired := present_sent (fresh := fresh) cfg s now root
      refine .inl ?_
      have empty (ctx : Grab.Context μ lim) : (Grab.repair ctx s.grab).deliveries = [] := by rw [held]; rfl
      unfold presentSent
      dsimp only
      split
      · rw [held]; rfl
      · exact empty _
    | some h =>
      rcases present_holder (fresh := fresh) cfg s now root h held with ⟨_,_,empty,_⟩ | ⟨_,one,_⟩
      · exact .inl empty
      · exact .inr ⟨_,_,one⟩
  let ctx : Grab.Context μ lim := {root, session := (Lifecycle.step s.session (some root.source)).1, accept := cfg.accept}
  let batch := if (Grab.repair ctx s.grab).state.any fun h => !stays cfg s root h.recipient then Grab.finish s.grab else Grab.repair ctx s.grab
  have same : batch.deliveries = presentSent cfg s root := by
    dsimp only [batch]; unfold presentSent; dsimp only [ctx]; split <;> rfl
  have fixed (u : State μ lim α) (old : u.contest = s.contest) :
      (refreshContest cfg ctx (dispatch cfg ctx u batch).state).state.contest = none := by
    have quits := dispatch_quits cfg ctx u batch
    rw [same] at quits
    unfold refreshContest
    rcases sent with none_ | ⟨r,b,one⟩
    · have now := (quits.1 none_).trans old
      split
      · assumption
      · rename_i c here
        split
        · rfl
        · rename_i q live
          have := last c q (now.symm.trans here) none_ live
          rw [ite_eq_left (by simp [this.1,this.2])]
          rfl
    · rw [quits.2 r b one]
      exact quits.2 r b one
  have follow (u : State μ lim α) (x : Option Point) : (track cfg u x).state.contest = u.contest := by
    unfold track
    split <;> (obtain ⟨_,_,eq⟩ := hover_state cfg _ _ _ _ _; rw [eq])
  simp only [present,merge]
  refine (focusAt_still ..).1.trans ((follow _ _).trans (fixed _ rfl))

/-- A gesture of a protected view ends when the view shows other texts than the gesture last saw. -/
theorem present_contest (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) (root : LaidOut μ lim) {c : Contest μ lim}
    {q : Grab.Recipient μ lim} (here : s.contest = some c) (secure : cfg.secure c.recipient.target.id = true) :
    let ctx : Grab.Context μ lim := {root, session := (Lifecycle.step s.session (some root.source)).1, accept := cfg.accept}
    Grab.refresh ctx c.recipient = some q → q.target.node.words ≠ c.recipient.target.node.words →
      (present cfg s now root fresh).state.contest = none := by
  intro ctx live other
  refine present_contest_of cfg s now root fun d r there _ found => ?_
  cases here.symm.trans there
  cases live.symm.trans found
  have id : q.target.id = c.recipient.target.id := congrArg (·.id) (Grab.refresh_owner _ _ _ live)
  exact ⟨id ▸ secure,other⟩

/-- **A held protected view that shows other texts ends its press**, with all that belongs to it. -/
theorem present_changed (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) (root : LaidOut μ lim) {h : Grab.Held μ lim}
    {p : Grab.Press μ} {q : Grab.Recipient μ lim} (held : s.grab = some h) (kept : h.recipient.press = some p)
    (secure : cfg.secure h.recipient.target.id = true) :
    let ctx : Grab.Context μ lim := {root, session := (Lifecycle.step s.session (some root.source)).1, accept := cfg.accept}
    Grab.refresh ctx h.recipient = some q → q.target.node.words ≠ p.words →
      presentSent cfg s root = [⟨h.recipient,.cancel h.button⟩] ∧ (present cfg s now root fresh).state.grab = none ∧
        (present cfg s now root fresh).state.contest = none ∧ (present cfg s now root fresh).state.dragClaim = none := by
  intro ctx live other
  have id : q.target.id = h.recipient.target.id := congrArg (·.id) (Grab.refresh_owner _ _ _ live)
  rcases present_holder (fresh := fresh) cfg s now root h held with ⟨r,found,_,_,_,own⟩ | ⟨_,one,gone⟩
  · cases live.symm.trans found
    exact absurd ((own (id ▸ secure)).2.2 p ((Grab.refresh_press _ _ _ live).trans kept)) other
  · refine ⟨one,gone,present_contest_of (fresh := fresh) cfg s now root (fun _ _ _ none_ => by rw [one] at none_; cases none_),?_⟩
    simp only [present] at gone ⊢
    rw [gone]
    cases claim : (merge _ _ : Output μ lim α).state.dragClaim <;> simp [Grab.token]

/-- **What a drop of files tells the program does not depend on a private text** (review/PLAN.md §4b). -/
theorem deliver_same {g : String → String} (cfg : Config μ lim α) {a b : State μ lim α}
    (root : a.root.map (LaidOut.cover g) = b.root.map (LaidOut.cover g)) (session : a.session.Same b.session)
    (d : FileDrop.Drop lim) : (fileTargets cfg a).bind (·.deliver d) = (fileTargets cfg b).bind (·.deliver d) := by
  unfold fileTargets context
  cases x : a.root <;> cases y : b.root <;> simp only [x,y,Option.map_some,Option.map_none,reduceCtorEq] at root
  · rfl
  rename_i r s
  have root := Option.some.inj root
  have name (t : HitTarget μ lim) : (t.cover g).id = t.id := LaidOut.cover_id ..
  have handler (o : Lifecycle.Owner) :
      dropRegistration cfg ⟨r,a.session,cfg.accept,1,8*64,250000000⟩ (·.onFileDrop) o =
        dropRegistration cfg ⟨s,b.session,cfg.accept,1,8*64,250000000⟩ (·.onFileDrop) o := by
    have one (q : LaidOut μ lim) (l : Lifecycle.Session μ) :
        dropRegistration cfg ⟨q,l,cfg.accept,1,8*64,250000000⟩ (·.onFileDrop) o =
          dropRegistration cfg ⟨q.cover g,l,cfg.accept,1,8*64,250000000⟩ (·.onFileDrop) o := by
      simp only [dropRegistration,HitTarget.frontToBack_cover,List.find?_map,Function.comp_def,name]
      cases (HitTarget.frontToBack q).find? (·.id == o.id) with
      | none => rfl
      | some t =>
        simp only [Option.map_some,bind,Option.bind_some,name,HitTarget.handlers,
          show (t.cover g).node = t.node.cover g from rfl,
          show (t.cover g).ancestors = t.ancestors.map (LaidOut.cover g) from rfl,List.any_map,Function.comp_def,
          LaidOut.cover_id,LaidOut.cover_source,Retained.cover_handlers,Handlers.cover,List.findSome?_map]
    rw [one r,one s,root]
    simp only [dropRegistration,session.owner]
  have front (p : Point) : DragDrop.front ⟨r,a.session,cfg.accept,1,8*64,250000000⟩ p =
      DragDrop.front ⟨s,b.session,cfg.accept,1,8*64,250000000⟩ p :=
    SecureAction.candidate_same (a := {root := r,session := a.session,accept := fun _ => true})
      (b := {root := s,session := b.session,accept := fun _ => true}) root session rfl (fun _ => rfl) (some p)
  simp only [bind,Option.bind_some,pure,Option.map_some,FileTargets.deliver,FileTargets.accepts,FileDrop.targetAt,
    DragDrop.targetAt,handler,front]
  rfl

/-! ## Where the messages of the router come from (review/PLAN.md §4b.inv)

One route alone. `P` is a property of handlers and `Q` one of messages, and handlers with `P` give only messages with
`Q`. If the views of a route have `P` and the policies give only messages with `Q`, then the same holds after every
event, and every message that the router sends has `Q`. There is one theorem for each function that the host calls. -/

/-- The policies send only messages with `Q` if the handlers of the views do. -/
structure Config.Gives (Q : μ → Prop) (cfg : Config μ lim α) : Prop where
  subscriptions : ∀ s ∈ cfg.subscriptions, s.Gives Q
  commands : CommandSet.Gives Q ⟨cfg.shortcuts,cfg.activated⟩
  handler : ∀ target sig (slot : EventDispatch.Slot μ lim) m, slot.node.source.handlers.Gives Q →
    (cfg.handler target sig slot).message = some m → Q m
  onGesture : ∀ (t : HitTarget μ lim) a m, t.Every (Handlers.Gives Q) → cfg.onGesture t a = some m → Q m
  keyReply : ∀ (t : HitTarget μ lim) k r m, t.Every (Handlers.Gives Q) → cfg.keyReply t k = some r →
    r.message = some m → Q m

/-- The ordinary policies have no message of their own. -/
theorem Config.Gives.default (Q : μ → Prop) : Config.Gives Q ({} : Config μ lim α) where
  subscriptions := by simp
  commands := ⟨by simp [Shortcut.build],by simp,by simp⟩
  handler target sig _ _ h said := EventDispatch.controls_gives h target sig said
  onGesture _ _ _ _ said := by contradiction
  keyReply _ _ _ _ h answer said := EventDispatch.widgetReply_gives h answer said

private theorem found_gives {Q : μ → Prop} {set : CommandSet μ} (given : set.Gives Q) {ref : CommandRef}
    {f : UserActivation → μ} (found : set.activated.find ref = some f) (token : UserActivation) : Q (f token) := by
  unfold ChosenCommands.find at found
  split at found
  · rename_i o f at'
    split at found
    · subst found
      exact given.rows o _ token (List.mem_of_getElem? at')
    · contradiction
  · contradiction

private theorem chosen_gives {Q : μ → Prop} {token : Option UserActivation} {f : Option (UserActivation → μ)} {m : μ}
    (own : Q m) (other : ∀ g t, f = some g → Q (g t)) : Q (chosen token f m) := by
  unfold chosen
  split
  · exact other _ _ rfl
  · exact own

private theorem tellKeys_gives {Q : μ → Prop} (token : Option UserActivation) {bs : List (Shortcut.Binding μ)}
    {fs : List (Option (UserActivation → μ))} (own : ∀ b ∈ bs, Q b.message) (other : ∀ f t, some f ∈ fs → Q (f t)) :
    ∀ b ∈ tellKeys token bs fs, Q b.message := by
  induction bs,fs using tellKeys.induct with
  | case1 b bs f fs ih =>
    rw [tellKeys]
    refine List.forall_mem_cons.mpr ⟨?_,ih (fun b mem => own b (.tail _ mem)) fun f t mem => other f t (.tail _ mem)⟩
    exact chosen_gives (own b (.head _)) fun g t eq => other g t (eq ▸ .head _)
  | case2 bs fs no => rw [tellKeys.eq_2 _ _ _ no]; exact own

private theorem tellRow_gives {Q : μ → Prop} (token : Option UserActivation) {set : CommandSet μ} (given : set.Gives Q)
    {n : LaidOut μ lim} (h : n.source.handlers.Gives Q) :
    (tellRow token set.activated n).source.handlers.Gives Q := by
  unfold tellRow
  split
  · exact h
  · rename_i ref _
    refine {h with onTap := fun m eq => ?_}
    obtain ⟨own,has,rfl⟩ := Option.map_eq_some_iff.mp eq
    refine chosen_gives (h.onTap _ has) fun g t found => found_gives given found t

theorem Config.Gives.set {Q : μ → Prop} {cfg : Config μ lim α} (h : cfg.Gives Q) : cfg.commands.Gives Q := by
  unfold Config.commands
  cases found : cfg.subscriptions.findSome? _ with
  | none => exact h.commands
  | some set =>
    obtain ⟨sub,mem,eq⟩ := List.exists_of_findSome?_eq_some found
    split at eq
    · cases eq; exact h.subscriptions _ mem
    · contradiction

/-- The token of an event brings no other messages than those of the commands. -/
theorem Config.Gives.during {Q : μ → Prop} {cfg : Config μ lim α} (h : cfg.Gives Q) (token : Option UserActivation) :
    (cfg.during token).Gives Q := by
  have set := h.set
  cases token with
  | none => exact ⟨by simp [Config.during],⟨set.shortcuts,by simp [Config.during],by simp [Config.during]⟩,h.handler,
      h.onGesture,h.keyReply⟩
  | some token =>
    refine ⟨by simp [Config.during],⟨tellKeys_gives _ set.shortcuts set.keys,by simp [Config.during],
      by simp [Config.during]⟩,fun target sig slot m given said => ?_,h.onGesture,fun t k r m given answer said => ?_⟩
    · exact h.handler _ _ _ _ (tellRow_gives _ set given) said
    · refine h.keyReply _ _ _ _ ?_ answer said
      exact List.forall_mem_cons.mpr ⟨tellRow_gives _ set (given _ (.head _)),fun a mem => given a (.tail _ mem)⟩

/-- Nor does a command that a press keeps. -/
theorem Config.Gives.kept {Q : μ → Prop} {cfg : Config μ lim α} (h : cfg.Gives Q) (token : Option UserActivation) (ref : CommandRef)
    (f : UserActivation → μ) (x : UserActivation) (found : (cfg.during token).table ref = some f) : Q (f x) := by
  obtain ⟨_,_,found⟩ := Option.bind_eq_some_iff.mp (show token.bind (fun _ => cfg.commands.activated.find ref) = some f from found)
  exact found_gives h.set found x

/-- Every view that the route keeps has handlers with this property: the tree, those that are alive, the owner of the
grab, the view that it had at an approved press, the views under the pointer and under a pinch, and the view whose gesture
is open. The command that such a press chose has only messages with `Q`. The last part is about no
handler and holds for every program: the text of a field of one line and each step of its undo history have no character
that ends a line. -/
def State.Every (P : Handlers μ → Prop) (s : State μ lim α) (Q : μ → Prop := fun _ => True) : Prop :=
  (∀ r, s.root = some r → r.Every P) ∧ s.session.Every P ∧
    (Grab.Holds (HitTarget.Every P) s.grab ∧ ∀ f token, s.approvedCommand = some f → Q (f token)) ∧
    Magnify.Holds (HitTarget.Every P) s.pinch ∧ (∀ r, s.hover = some r → r.target.Every P) ∧
      (∀ c, s.contest = some c → c.recipient.target.Every P) ∧ ∀ ed, s.editor = some ed → ed.input.history.Lined

/-- A new route keeps no view. -/
theorem State.Every.initial (P : Handlers μ → Prop) (gate : α) {Q : μ → Prop} :
    (State.initial gate : State μ lim α).Every P Q :=
  ⟨fun _ no => (nomatch no),Lifecycle.empty_every,⟨fun _ no => (nomatch no),fun _ _ no => (nomatch no)⟩,fun _ no => (nomatch no),
    fun _ no => (nomatch no),fun _ no => (nomatch no),fun _ no => (nomatch no)⟩

/-- A weaker property. -/
theorem State.Every.mono {P R : Handlers μ → Prop} {Q Q' : μ → Prop} (sub : ∀ h, P h → R h) {s : State μ lim α}
    (h : s.Every P Q) (says : ∀ m, Q m → Q' m := by exact fun _ _ => trivial) : s.Every R Q' :=
  have target {t : HitTarget μ lim} (h : t.Every P) : t.Every R := fun a mem => sub _ (h a mem)
  ⟨fun r eq => (h.1 r eq).mono sub,fun i x eq => sub _ (h.2.1 i x eq),
    ⟨fun g eq => have ⟨own,pressed⟩ := h.2.2.1.1 g eq
      ⟨target own,fun p eq => have ⟨t,x,own,eq⟩ := pressed p eq; ⟨t,x,target own,eq⟩⟩,fun f t eq => says _ (h.2.2.1.2 f t eq)⟩,
    fun g eq => target (h.2.2.2.1 g eq),fun r eq => target (h.2.2.2.2.1 r eq),fun c eq => target (h.2.2.2.2.2.1 c eq),
    h.2.2.2.2.2.2⟩

/-- A drag that starts takes the press from the gestures and brings no view. -/
theorem State.Every.arm {P : Handlers μ → Prop} {Q : μ → Prop} {s : State μ lim α} (h : s.Every P Q) (pending : DragDrop.State lim) :
    (s.arm pending).Every P Q := by
  refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,fun c eq => ?_,h.2.2.2.2.2.2⟩
  unfold State.arm at eq
  dsimp only at eq
  split at eq
  · contradiction
  · exact h.2.2.2.2.2.1 c eq

/-- Another text in the field of one line. -/
theorem State.Every.typed {P : Handlers μ → Prop} {Q : μ → Prop} {s : State μ lim α} (h : s.Every P Q) {editor : Option (Editor lim)}
    (own : ∀ ed, editor = some ed → ed.input.history.Lined) : ({s with editor} : State μ lim α).Every P Q :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,own⟩

private theorem Editor.endLocal_history (ed : Editor lim) : ed.endLocal.input.history = ed.input.history := by
  unfold Editor.endLocal
  split <;> rfl

private theorem syncEditor_lined [Unicode.LineEndsAlone] {s : State μ lim α}
    (h : ∀ ed, s.editor = some ed → ed.input.history.Lined) {m : Bool} {p : Option Point} {next : Option (Editor lim)}
    (ok : syncEditor s m p = .ok next) : ∀ ed, next = some ed → ed.input.history.Lined := by
  intro ed eq
  subst eq
  have fresh {x : String} {b : TextBuffer lim} (made : TextBuffer.ofString lim (Field.singleLine x) = .ok b) :
      (EditHistory.start b).Lined := .start (by rw [TextBuffer.ofString_text made]; exact .of_singleLine _)
  have kept {q : Editor lim → Bool} {ed : Editor lim} (same : s.editor.filter q = some ed) : ed.input.history.Lined :=
    h ed (Option.eq_some_of_filter_eq_some same)
  simp only [syncEditor,bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; have own := kept (by assumption); first | exact own | exact own.select _ _)
    | (cases ok; have own := fresh (by assumption); first | exact own | exact own.select _ _)
    | cases ok
    | contradiction

/-- What the router keeps and what it says. The command of a press that is held has `K`. Nothing sends it but the release. -/
def Output.Says (P : Handlers μ → Prop) (Q : μ → Prop) (o : Output μ lim α) (K : μ → Prop := Q) : Prop :=
  o.state.Every P K ∧ ∀ m ∈ o.messages, Q m

section
variable {P : Handlers μ → Prop} {Q K : μ → Prop} {cfg : Config μ lim α}

private theorem Output.Says.quiet {s : State μ lim α} (h : s.Every P K) {errors : List Error} {clips : List Clip} :
    ({state := s,errors,clips} : Output μ lim α).Says P Q K := ⟨h,by simp [Output.messages]⟩

private theorem Output.Says.merge {a b : Output μ lim α} (x : a.Says P Q K) (y : b.Says P Q K) :
    (Route.merge a b).Says P Q K := by
  refine ⟨y.1,fun m mem => ?_⟩
  simp only [Output.messages,Route.merge,List.map_append,List.mem_append] at mem
  exact mem.elim (x.2 m) (y.2 m)

private theorem says_plain {s : State μ lim α} (h : s.Every P K) {xs : List μ} (say : ∀ m ∈ xs, Q m) :
    ({state := s,emissions := plain xs} : Output μ lim α).Says P Q K :=
  ⟨h,fun m mem => say m (by simpa [Output.messages,plain,Function.comp_def] using mem)⟩

private theorem run_says (given : cfg.Gives Q) {t : HitTarget μ lim} (own : t.Every (Handlers.Gives Q))
    (sig : EventDispatch.Signal) : ∀ x ∈ EventDispatch.emissions (EventDispatch.run t sig cfg.handler), Q x.1 := by
  intro x mem
  obtain ⟨c,called,sent⟩ := List.mem_filterMap.mp mem
  obtain ⟨m,said,rfl⟩ := Option.map_eq_some_iff.mp sent
  obtain ⟨here,eq⟩ := EventDispatch.run_from called
  rw [eq] at said
  exact given.handler _ _ _ _ (own _ here) said

private theorem says_run (given : cfg.Gives Q) (gives : ∀ h, P h → h.Gives Q) {s : State μ lim α} (h : s.Every P K)
    {t : HitTarget μ lim} (own : t.Every P) (sig : EventDispatch.Signal) :
    ({state := s,emissions := EventDispatch.emissions (EventDispatch.run t sig cfg.handler)} : Output μ lim α).Says
      P Q K := by
  refine ⟨h,fun m mem => ?_⟩
  obtain ⟨x,sent,rfl⟩ := List.mem_map.mp mem
  exact run_says given (fun a mem => gives _ (own a mem)) sig x sent

-- The same for what one delivery tells, with what its press kept.
private theorem calls_says (given : cfg.Gives Q) (gives : ∀ h, P h → h.Gives Q) {s : State μ lim α} (h : s.Every P K)
    {d : Grab.Delivery μ lim} (own : d.recipient.Has (HitTarget.Every P)) {command : Option (UserActivation → μ)}
    (vow : ∀ f token, command = some f → Q (f token)) :
    ({state := s,emissions := EventDispatch.emissions (calls cfg command d)} : Output μ lim α).Says P Q K := by
  unfold calls
  split
  · rename_i g _ kept
    obtain ⟨t,_,from',rfl⟩ := own.2 g kept
    refine ⟨h,fun m mem => ?_⟩
    obtain ⟨x,sent,rfl⟩ := List.mem_map.mp mem
    refine run_says given (fun a mem => ?_) _ x sent
    rcases List.mem_cons.mp mem with rfl | around
    · refine {gives _ (own.1 _ (.head _)) with onTap := fun m eq => ?_}
      obtain ⟨y,tap,rfl⟩ := Option.map_eq_some_iff.mp eq
      refine chosen_gives ?_ fun f token eq => vow f token eq
      obtain ⟨n,mem,said⟩ := List.exists_of_findSome?_eq_some tap
      obtain ⟨m,has,eq⟩ := Option.map_eq_some_iff.mp said
      cases eq
      exact (gives _ (from' n mem)).onTap _ has
    · obtain ⟨n,own',rfl⟩ := List.mem_map.mp around
      exact {gives _ (own.1 n (.tail _ own')) with onTap := fun _ no => (nomatch no)}
  · exact says_run given gives h own.1 _

private theorem _root_.LeanGtk.HitTarget.Every.weak (gives : ∀ h, P h → h.Gives Q) {t : HitTarget μ lim} (own : t.Every P) :
    t.Every (Handlers.Gives Q) := fun a mem => gives _ (own a mem)

/-- What holds for all views of the tree holds for the one with the keyboard. -/
theorem focused_every {s : State μ lim α} (h : s.Every P K) {t : HitTarget μ lim} (found : focused s = some t) :
    t.Every P := by
  unfold focused at found
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at found
  obtain ⟨_,_,root,shown,found⟩ := found
  exact .of_mem (h.1 root shown) (List.mem_of_find?_eq_some found)

private theorem focusAt_says [Unicode.LineEndsAlone] {s : State μ lim α} (h : s.Every P K) (f : Focus.State) (m : Bool)
    (p : Option Point) (k : Bool) : (focusAt s f m p k).Says P Q K := by
  dsimp only [focusAt]
  split
  · rename_i ok
    exact .quiet (by exact h.typed (syncEditor_lined (by exact h.2.2.2.2.2.2) ok))
  · exact .quiet (by exact h.typed fun _ no => (nomatch no))

/-! ### Keys and text -/

private theorem guarded_ok {ed : Option (Editor lim)} {act : TextInput.Act} {result : Result (TextInput lim)}
    {input : TextInput lim} (ok : ed.elim result (·.input.guarded act result) = .ok input) : result = .ok input := by
  cases ed with
  | none => exact ok
  | some ed =>
    simp only [Option.elim_some,TextInput.guarded] at ok
    split at ok
    · split at ok
      · cases ok
      · split at ok
        · cases ok
        · exact ok
    · exact ok

/-- A key leaves the text of a field of one line without a line end. -/
theorem editKey_lined {input next : TextInput lim} (own : input.history.Lined) {k : KeyEvent}
    (does : editKey input k = some (.ok next)) : next.history.Lined := by
  have edit {e : Edit} (ok : some (input.edit e) = some (.ok next)) (plain : ∀ t, e ≠ .insert t) : next.history.Lined :=
    TextInput.edit_lined own (fun t eq => absurd eq (plain t)) (Option.some.inj ok)
  unfold editKey at does
  dsimp only at does
  repeat' split at does
  all_goals first
    | exact edit does (fun _ => by simp)
    | (cases does; first | exact own | exact own.redo | exact own.undo)
    | (cases does; dsimp only; split <;> first | exact own.redo | exact own.undo)
    | cases does

private theorem changed_says (given : cfg.Gives Q) (gives : ∀ h, P h → h.Gives Q) {s : State μ lim α} (h : s.Every P K)
    (act : TextInput.Act) {result : Result (TextInput lim)} (new : ∀ input, result = .ok input → input.history.Lined) :
    (changed cfg s act result).Says P Q K := by
  unfold changed
  split
  · exact .quiet (by exact h)
  · rename_i input ed _ ok _ found
    have h' := h.typed (editor := some {ed with input}) fun ed eq => by cases eq; exact new _ (guarded_ok ok)
    dsimp only
    split
    · exact .quiet (by exact h')
    · exact says_run given gives (by exact h') (focused_every h found) _
  · exact .quiet (by exact h)

private theorem multiline_says (given : cfg.Gives Q) (gives : ∀ h, P h → h.Gives Q) {s : State μ lim α}
    (h : s.Every P K) (e : Event) (r : Option Lifecycle.Owner) : (multilineInput cfg s e r).2.Says P Q K := by
  simp only [multilineInput,Id.run,pure]
  split
  · exact .quiet (by exact h)
  split
  · rename_i t found
    have own := focused_every h found
    repeat' split
    all_goals first
      | exact .quiet (by exact h)
      | exact says_run given gives h own _
  · exact .quiet (by exact h)

private theorem scroll_every {s : State μ lim α} (h : s.Every P K) (n : HitTarget μ lim)
    (f : Scroll.State → Option Scroll.State) : (scroll s n f).Every P K := by
  simp only [scroll,Id.run,bind,pure]
  generalize n.node :: n.ancestors = xs
  split
  · rename_i r e
    refine forIn_keeps (fun r : Option (State μ lim α) × Unit => ∀ x ∈ r.1, x.Every P K) _ ?_
      xs (none,()) (by simp) r e
    intro t b before
    repeat' split
    all_goals first
      | exact before
      | (intro x hx; cases hx; exact h)
      | (intro x hx; cases hx)
  · exact h

private theorem keys_says [Unicode.LineEndsAlone] (given : cfg.Gives Q) (gives : ∀ h, P h → h.Gives Q) {s : State μ lim α} (h : s.Every P K)
    (k : KeyEvent) : (keys cfg s k).Says P Q K := by
  unfold keys
  extract_lets s' t edit text reply widget
  have h' : s'.Every P K := by
    dsimp only [s']
    split <;> exact h
  have answer : ∀ r m, reply.get = some r → r.message = some m → Q m := by
    intro r m eq said
    simp only [reply,Thunk.get,Option.bind_eq_bind,Option.bind_eq_some_iff] at eq
    obtain ⟨n,found,_,_,eq⟩ := eq
    exact given.keyReply _ _ _ _ (.weak gives (focused_every h' found)) eq said
  have typed : ∀ result, edit = some result → ∀ input, result = .ok input → input.history.Lined := by
    intro result eq input ok
    subst ok
    obtain ⟨ed,here,does⟩ := Option.bind_eq_some_iff.mp eq
    exact editKey_lined (h'.2.2.2.2.2.2 ed here) does
  clear_value reply edit t
  split
  · cases t with
    | none => exact .quiet h'
    | some n =>
      dsimp only
      split
      · exact .quiet h'
      · exact .quiet (scroll_every h' _ _)
  · rename_i d routed
    split
    · cases edit with
      | some result => exact changed_says given gives h' _ (typed result rfl)
      | none => exact .quiet h'
    · split
      · exact focusAt_says h' _ _ _ _
      · refine ⟨by exact h',fun m mem => ?_⟩
        simp only [Output.messages,List.mem_map,Option.mem_toList,Option.bind_eq_some_iff,
          EventDispatch.Reply.emission,Option.map_eq_some_iff] at mem
        obtain ⟨_,⟨r,eq,m,said,rfl⟩,rfl⟩ := mem
        exact answer r m eq said
    · rename_i scope eq
      refine says_plain h' fun m mem => ?_
      have mem := Option.mem_toList.mp mem
      unfold Shortcut.route at routed
      split at routed
      · cases routed; cases eq
      · split at routed
        · rename_i b found
          cases routed
          cases mem
          obtain ⟨_,_,_,_,⟨_,xs,ys,parts,_⟩,_⟩ := (Shortcut.first _ _ _ _).mp found
          exact given.commands.shortcuts _ (by rw [parts]; simp)
        · obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp routed
          cases eq

/-- A step of a dead-key sequence leaves one line. -/
theorem Editor.composition_lined [Unicode.LineEndsAlone] {ed : Editor lim} (own : ed.input.history.Lined) (k : KeyEvent)
    {input : TextInput lim} (ok : (ed.composition k).apply ed.input = .ok input) : input.history.Lined := by
  unfold Editor.composition at ok
  split at ok
  · cases ok; exact own
  · split at ok
    · cases ok; exact own
    · exact Compose.State.feed_lined _ _ own ok
  · split at ok
    · cases ok; exact own
    · exact Compose.State.feed_lined _ _ own ok

private theorem physical_says [Unicode.LineEndsAlone] (given : cfg.Gives Q) (gives : ∀ h, P h → h.Gives Q) {s : State μ lim α}
    (h : s.Every P K) (k : KeyEvent) : (physical cfg s k).Says P Q K := by
  unfold physical
  split
  · exact keys_says given gives (by exact h) k
  split
  · refine keys_says given gives (h.typed fun ed eq => ?_) k
    obtain ⟨ed,here,rfl⟩ := Option.map_eq_some_iff.mp eq
    rw [ed.endLocal_history]
    exact h.2.2.2.2.2.2 ed here
  split
  · exact .quiet (by exact h)
  · rename_i ed here
    have own := h.2.2.2.2.2.2 ed here
    refine changed_says given gives (h.typed fun e eq => ?_) _ fun input ok => ?_
    · cases eq
      dsimp only
      split
      · rw [ed.endLocal_history]; exact own
      · exact own
    · exact ed.composition_lined own k ok

/-- The views of the field with the keyboard. -/
theorem live_every {s : State μ lim α} (h : s.Every P K) {f : LiveField μ lim} (live : s.liveField = some f) :
    f.target.Every P := by
  unfold State.liveField at live
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at live
  obtain ⟨t,found,_,_,live⟩ := live
  split at live
  · cases live; exact focused_every h found
  · obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp live
    cases eq
    exact focused_every h found

/-- The text of a field of one line has no line end, now and in its undo history. -/
def FieldText.Lined : FieldText lim → Prop
  | .line ed => ed.input.history.Lined
  | .area _ => True

private theorem setField_every {s : State μ lim α} (h : s.Every P K) (o : Lifecycle.Owner) {t : FieldText lim}
    (own : t.Lined) : (s.setField o t).Every P K := by
  cases t with
  | line ed => exact h.typed fun e eq => by cases eq; exact own
  | area => exact h

/-- The text of the field with the keyboard. -/
theorem live_lined {s : State μ lim α} (h : s.Every P K) {f : LiveField μ lim} (live : s.liveField = some f) :
    f.text.Lined := by
  unfold State.liveField at live
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at live
  obtain ⟨t,found,_,_,live⟩ := live
  split at live
  · cases live; trivial
  · obtain ⟨ed,here,eq⟩ := Option.bind_eq_some_iff.mp live
    cases eq
    exact h.2.2.2.2.2.2 ed here

private theorem FieldText.Lined.endLocal {t : FieldText lim} (own : t.Lined) : t.endLocal.Lined := by
  cases t with
  | line ed => exact (ed.endLocal_history ▸ own : ed.endLocal.input.history.Lined)
  | area ed => simp only [FieldText.endLocal]; split <;> trivial

/-- A cut leaves one line. -/
theorem FieldText.Lined.cut {t next : FieldText lim} (own : t.Lined) (ok : t.cut = .ok next) : next.Lined := by
  cases t with
  | line ed =>
    simp only [FieldText.cut] at ok
    cases done : ed.input.edit (.insert "") with
    | error _ => rw [done] at ok; cases ok
    | ok input =>
      rw [done] at ok
      cases ok
      exact ed.input.edit_lined own (fun _ eq => by cases eq; exact .empty) done
  | area ed =>
    simp only [FieldText.cut] at ok
    cases done : ed.command (.edit (.insert "")) with
    | error _ => rw [done] at ok; cases ok
    | ok _ => rw [done] at ok; cases ok; trivial

private theorem FieldText.Lined.paste [Unicode.LineEndsAlone] {t next : FieldText lim} (own : t.Lined) {text : String}
    (ok : t.paste text = .ok next) : next.Lined := by
  cases t with
  | line ed =>
    simp only [FieldText.paste] at ok
    cases done : TextField.insert ed.input text with
    | error _ => rw [done] at ok; cases ok
    | ok input =>
      rw [done] at ok
      cases ok
      exact ed.input.edit_lined own (fun _ eq => by cases eq; exact .of_singleLine _) done
  | area ed =>
    simp only [FieldText.paste] at ok
    cases done : ed.command (.edit (.insert text)) with
    | error _ => rw [done] at ok; cases ok
    | ok _ => rw [done] at ok; cases ok; trivial

/-- The text after a paste that the field has taken. -/
theorem FieldText.Lined.pasted [Unicode.LineEndsAlone] {t next : FieldText lim} (own : t.Lined) {text : String}
    (ok : t.guarded (do lim.check .clipboard text.utf8ByteSize; t.paste text) = .ok next) : next.Lined := by
  refine own.paste (text := text) ?_
  have ok : (do lim.check .clipboard text.utf8ByteSize; t.paste text) = Except.ok next := by
    unfold FieldText.guarded at ok
    split at ok
    · split at ok
      · cases ok
      · split at ok
        · exact ok ▸ by assumption
        · cases ok
    · exact ok
  simp only [bind,Except.bind] at ok
  split at ok
  · cases ok
  · exact ok

private theorem fieldAnswer_says (given : cfg.Gives Q) (gives : ∀ h, P h → h.Gives Q) (token : Option UserActivation)
    (held : Bool) {s : State μ lim α} (h : s.Every P K) {f : LiveField μ lim} (live : s.liveField = some f)
    (action : TextField.Action) : (fieldAnswer cfg token held s f action).Says P Q K := by
  have own := live_every h live
  have line := live_lined h live
  unfold fieldAnswer
  repeat' split
  all_goals first
    | exact .quiet (by exact h)
    | exact .quiet (setField_every h _ line.endLocal)
    | exact .quiet (setField_every h _ (line.cut (by assumption)))
    | exact says_run given gives (setField_every h _ (line.cut (by assumption))) own _

/-- The answer to a paste. -/
theorem pasted_says [Unicode.LineEndsAlone] (given : cfg.Gives Q) (gives : ∀ h, P h → h.Gives Q) {s : State μ lim α} (h : s.Every P K)
    (ticket : Nat) (text : String) : (pasted cfg s ticket text).Says P Q K := by
  unfold pasted
  split
  · exact .quiet (by exact h)
  split
  · exact .quiet (by exact h)
  dsimp only
  split
  · exact .quiet (by exact h)
  · rename_i f live
    have own := live_every (s := {s with pasting := none}) h live
    split
    · exact .quiet (by exact h)
    split
    · exact .quiet (by exact h)
    · rename_i next ok
      have new : next.Lined := (live_lined (s := {s with pasting := none}) h live).pasted ok
      split
      · exact .quiet (setField_every (s := {s with pasting := none}) h _ new)
      · exact says_run given gives (setField_every (s := {s with pasting := none}) h _ new) own _

/-! ### Nothing is typed

A new view, a new scale and the end of a window tell the views of a gesture that ends, of the pointer that leaves and of
lifetimes. No text is entered. So nothing is asked here of what a view says about a new text. -/

/-- The signals of a step in which nothing is typed or pressed. -/
def Untyped : EventDispatch.Signal → Prop
  | .cancel _ | .hover _ => True
  | _ => False

/-- **What the views and the policies say when nothing is typed or pressed** has `Q`, if the views have `P`. -/
structure Config.Hushed (P : Handlers μ → Prop) (Q : μ → Prop) (cfg : Config μ lim α) : Prop where
  calls : ∀ (t : HitTarget μ lim) sig, t.Every P → Untyped sig →
    ∀ x ∈ EventDispatch.emissions (EventDispatch.run t sig cfg.handler), Q x.1
  onGesture : ∀ (t : HitTarget μ lim) a m, t.Every P → cfg.onGesture t a = some m → Q m
  drag : ∀ h, P h → ∀ g, h.drag = some g → (∀ p, Q (g.changed p)) ∧ ∀ f p, g.ended = some f → Q (f p)
  onMagnify : ∀ h, P h → ∀ f e, h.onMagnify = some f → Q (f e)
  onAppear : ∀ h, P h → ∀ m, h.onAppear = some m → Q m
  onDisappear : ∀ h, P h → ∀ m, h.onDisappear = some m → Q m

/-- If everything that the views and the policies say has `Q`, this has it too. -/
theorem Config.Gives.hushed (given : cfg.Gives Q) (gives : ∀ h, P h → h.Gives Q) : cfg.Hushed P Q where
  calls _ sig own _ := run_says given (own.weak gives) sig
  onGesture t a m own said := given.onGesture t a m (own.weak gives) said
  drag h own := (gives h own).drag
  onMagnify h own := (gives h own).onMagnify
  onAppear h own := (gives h own).onAppear
  onDisappear h own := (gives h own).onDisappear

/-! ### The pointer -/

private theorem declared_gives (hush : cfg.Hushed P Q) {s : State μ lim α} {t : HitTarget μ lim}
    (own : t.Every P) {o : Lifecycle.Owner} {g : DragGesture μ} (found : declared cfg s t = some (o,g)) :
    (∀ p, Q (g.changed p)) ∧ ∀ f p, g.ended = some f → Q (f p) := by
  unfold declared at found
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at found
  obtain ⟨n,at',_,_,_,has,_,rfl⟩ := found
  exact hush.drag _ (own _ (List.mem_of_find?_eq_some at')) _ has

private theorem advance_says (hush : cfg.Hushed P Q) {s : State μ lim α} (h : s.Every P K)
    (i : Arena.Input) : (advance cfg s i).Says P Q K := by
  unfold advance
  split
  · exact .quiet h
  rename_i c open'
  have own := h.2.2.2.2.2.1 c open'
  refine says_plain (by exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,fun d eq => by cases eq; exact own,
    h.2.2.2.2.2.2⟩) fun m mem => ?_
  obtain ⟨d,_,told⟩ := Option.bind_eq_some_iff.mp (Option.mem_toList.mp mem)
  unfold dragMessage at told
  split at told
  · split at told
    · exact hush.onGesture _ _ _ own (by simpa using told)
    · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at told
      obtain ⟨_,_,⟨o,g⟩,found,_,_,told⟩ := told
      have say := declared_gives hush own found
      split at told
      · split at told
        · cases told; exact say.1 _
        · obtain ⟨f,ended,rfl⟩ := Option.map_eq_some_iff.mp told
          exact say.2 f _ ended
        · contradiction
      · contradiction
  · exact hush.onGesture _ _ _ own told

private theorem cancelContest_says (hush : cfg.Hushed P Q) {s : State μ lim α}
    (h : s.Every P K) : (cancelContest cfg s).Says P Q K := by
  have out := advance_says hush h .cancel
  exact ⟨⟨out.1.1,out.1.2.1,out.1.2.2.1,out.1.2.2.2.1,out.1.2.2.2.2.1,fun _ no => (nomatch no),
    out.1.2.2.2.2.2.2⟩,out.2⟩

private theorem beginContest_says (given : cfg.Gives Q) (gives : ∀ h, P h → h.Gives Q) {s : State μ lim α}
    (h : s.Every P Q) {r : Grab.Recipient μ lim} (own : r.target.Every P) (p : Option Point) :
    (beginContest cfg s r p).Says P Q := by
  have open' {t : State μ lim α} (h : t.Every P Q) {c : Contest μ lim} (same : c.recipient = r) :
      ({t with contest := some c} : State μ lim α).Every P Q := by
    refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,fun d eq => ?_,h.2.2.2.2.2.2⟩
    cases eq
    rw [same]
    exact own
  have start (o : Output μ lim α) (h : o.Says P Q) : (beginContest.start cfg s r p o).Says P Q := by
    unfold beginContest.start
    dsimp only
    split
    · exact h
    · exact ⟨open' h.1 (attach_recipient ..),h.2⟩
  unfold beginContest
  split
  · split
    · exact .quiet (open' h (attach_recipient ..))
    · exact start _ (cancelContest_says (given.hushed gives) h)
  · exact start _ (.quiet h)

private theorem refreshContest_says (hush : cfg.Hushed P Q) (ctx : Grab.Context μ lim)
    (tree : ctx.root.Every P) {s : State μ lim α} (h : s.Every P K) : (refreshContest cfg ctx s).Says P Q K := by
  unfold refreshContest
  split
  · exact .quiet h
  split
  · exact cancelContest_says hush h
  · rename_i r found
    split
    · exact cancelContest_says hush h
    have same (c : Contest μ lim) : (repairDrag cfg s c).recipient = c.recipient := by
      simp only [repairDrag,Id.run,pure]
      repeat' split
      all_goals rfl
    refine .quiet (by
      refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,fun d eq => ?_,h.2.2.2.2.2.2⟩
      cases eq
      rw [same]
      exact .of_mem tree (Grab.refresh_live _ _ _ found).1)

private theorem notify_says (given : cfg.Gives Q) (gives : ∀ h, P h → h.Gives Q) {s : State μ lim α} (h : s.Every P Q)
    {d : Grab.Delivery μ lim} (own : d.recipient.Has (HitTarget.Every P)) {command : Option (UserActivation → μ)}
    (vow : ∀ f token, command = some f → Q (f token)) : (notify cfg s d command).Says P Q := by
  have out := calls_says given gives h own vow
  have multi (e : Event) (r : Option Lifecycle.Owner) := multiline_says given gives h e r
  unfold notify
  dsimp only
  split
  · exact out
  split
  · exact ⟨h,out.2⟩
  · exact out.merge (multi _ _)
  · exact out.merge (multi _ _)
  · split
    · exact out.merge (multi _ _)
    · exact out
  · exact out

private theorem dragSelection_every {s : State μ lim α} (h : s.Every P Q) (r : Grab.Recipient μ lim) (p : Point) :
    (dragSelection s r p).Every P Q := by
  simp only [dragSelection,Id.run,pure]
  repeat' split
  all_goals first
    | exact h
    | exact h.typed fun e eq => by cases eq; exact (h.2.2.2.2.2.2 _ (by assumption)).select _ _

private theorem delivery_says [Unicode.LineEndsAlone] (given : cfg.Gives Q) (gives : ∀ h, P h → h.Gives Q) (ctx : Grab.Context μ lim)
    {s : State μ lim α} (h : s.Every P Q) {d : Grab.Delivery μ lim} (own : d.recipient.Has (HitTarget.Every P))
    {command : Option (UserActivation → μ)} (vow : ∀ f token, command = some f → Q (f token))
    (table : (∃ b p, d.signal = .down b p) → ∀ ref f token, cfg.table ref = some f → Q (f token)) :
    (delivery cfg ctx s d command).Says P Q := by
  have note {t : State μ lim α} (h : t.Every P Q) : (notify cfg t d).Says P Q :=
    notify_says given gives h own fun _ _ no => (nomatch no)
  obtain ⟨r,sig⟩ := d
  unfold delivery
  dsimp only
  split
  · have a := cancelContest_says (K := Q) (given.hushed gives)
      (s := {s with approved := none, approvedCommand := none, barDrag := none, transfer := none, dragClaim := none})
      ⟨h.1,h.2.1,⟨h.2.2.1.1,fun _ _ no => (nomatch no)⟩,h.2.2.2⟩
    exact a.merge (note a.1)
  · rename_i b sample
    split
    · exact cancelContest_says (given.hushed gives) (s := {s with approved := none, approvedCommand := none, grab := none})
        ⟨h.1,h.2.1,⟨fun _ no => (nomatch no),fun _ _ no => (nomatch no)⟩,h.2.2.2⟩
    · have all (c : Prop) [Decidable c] (u : State μ lim α) (p q : Option Point) (i : Arena.Input)
          (k : u.Every P Q) :
          let f := if c then focusAt u (some r.target.id) false p else {state := u}
          let a := beginContest cfg f.state r q
          let g := advance cfg a.state i
          (merge f (merge a (merge g (notify cfg g.state ⟨r,.down b sample⟩)))).Says P Q := by
        intro f a g
        have first : f.Says P Q := by
          dsimp only [f]
          split
          · exact focusAt_says k _ _ _ _
          · exact .quiet k
        have second : a.Says P Q := beginContest_says given gives first.1 own.1 q
        have third : g.Says P Q := advance_says (given.hushed gives) second.1 i
        exact first.merge (second.merge (third.merge (note third.1)))
      have took : Grab.Holds (HitTarget.Every P) (takes cfg r sample.gestureTimeMs s.grab) ∧ ∀ f token, cfg.vow r = some f → Q (f token) := by
        constructor
        · unfold takes
          split
          · exact h.2.2.1.1.keep own.1 _
          · exact h.2.2.1.1
        · intro f token eq
          unfold Config.vow at eq
          split at eq
          · obtain ⟨ref,_,found⟩ := Option.bind_eq_some_iff.mp eq
            exact table ⟨_,_,rfl⟩ ref f token found
          · cases eq
      refine all _ _ _ _ _ ?_
      simp only [Id.run,pure]
      repeat' split
      all_goals exact ⟨h.1,h.2.1,took,h.2.2.2⟩
  · rename_i b p tap
    have a := advance_says (given.hushed gives) h (.event s.activation.now ⟨.pointer p,false⟩)
    have own' : Grab.Recipient.Has (HitTarget.Every P) r := own
    refine a.merge (notify_says given gives ?_ (d := ⟨r,.up b p _⟩) own' vow)
    refine ⟨a.1.1,a.1.2.1,⟨a.1.2.2.1.1,fun _ _ no => (nomatch no)⟩,a.1.2.2.2.1,a.1.2.2.2.2.1,fun c eq => ?_,a.1.2.2.2.2.2.2⟩
    exact a.1.2.2.2.2.2.1 c (Option.eq_some_of_filter_eq_some eq)
  · rename_i e
    have a := advance_says (given.hushed gives) h (.event s.activation.now e)
    have both := a.merge (note a.1)
    have place (o : Output μ lim α) (k : o.Says P Q) (p : Point) :
        ({o with
          state := dragSelection o.state r p
          emissions := o.emissions ++ (EventDispatch.adjustPoint r.target.node p).emission.toList} :
            Output μ lim α).Says P Q := by
      refine ⟨dragSelection_every k.1 _ _,fun m told => ?_⟩
      simp only [Output.messages,List.map_append,List.mem_append] at told
      rcases told with old | new
      · exact k.2 m old
      · simp only [EventDispatch.Reply.emission,List.mem_map,Option.mem_toList,Option.map_eq_some_iff] at new
        obtain ⟨_,⟨_,eq,rfl⟩,rfl⟩ := new
        exact EventDispatch.adjust_gives (gives _ (own.1 _ (.head _))) _ eq
    have pick (c : Bool) {a b : Output μ lim α} (x : a.Says P Q) (y : b.Says P Q) :
        (if c then a else b).Says P Q := by
      cases c
      · exact y
      · exact x
    split
    · split
      · exact ⟨scroll_every both.1 _ _,both.2⟩
      · exact both
    · split
      · refine pick _ (place _ (pick _ ?_ both) _) both
        exact ⟨both.1,both.2⟩
      · exact both
  · exact note h

private theorem dispatch_says [Unicode.LineEndsAlone] (given : cfg.Gives Q) (gives : ∀ h, P h → h.Gives Q) (ctx : Grab.Context μ lim)
    {s : State μ lim α} (h : s.Every P Q) {start : Option Grab.Token} {batch : Grab.Batch μ lim start}
    (tells : batch.Tells (HitTarget.Every P))
    (table : ∀ d ∈ batch.deliveries, (∃ b p, d.signal = .down b p) → ∀ ref f token, cfg.table ref = some f → Q (f token)) :
    (dispatch cfg ctx s batch).Says P Q := by
  have run (xs : List (Grab.Delivery μ lim)) (own : ∀ d ∈ xs, d.recipient.Has (HitTarget.Every P))
      (table : ∀ d ∈ xs, (∃ b p, d.signal = .down b p) → ∀ ref f token, cfg.table ref = some f → Q (f token)) (o : Output μ lim α)
      (says : o.Says P Q) : (xs.foldl (fun out d => merge out (delivery cfg ctx out.state d s.approvedCommand)) o).Says P Q := by
    induction xs generalizing o with
    | nil => exact says
    | cons d xs ih =>
      exact ih (fun d mem => own d (.tail _ mem)) (fun d mem => table d (.tail _ mem)) _
        (says.merge (delivery_says given gives ctx says.1 (own d (.head _)) h.2.2.1.2 (table d (.head _))))
  exact run _ tells.2 table _ (.quiet (by exact ⟨h.1,h.2.1,⟨tells.1,h.2.2.1.2⟩,h.2.2.2⟩))

private theorem hover_says (hush : cfg.Hushed P Q) {s : State μ lim α} (h : s.Every P K)
    {next : Option (Grab.Recipient μ lim)} (own : ∀ r, next = some r → r.target.Every P) (m y : Bool)
    (p : Option Point) : (hover cfg s next m y p).Says P Q K := by
  have after (a : Option Arena.State) : ({s with hover := next,hoverArena := a} : State μ lim α).Every P K :=
    ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,own,h.2.2.2.2.2⟩
  have step {r : Grab.Recipient μ lim} (own : r.target.Every P) a time place action y :
      ∀ x ∈ (hoverStep cfg r a time place action y).2, Q x := by
    intro x told
    simp only [hoverStep,Option.mem_toList,Option.bind_eq_some_iff] at told
    obtain ⟨a,_,told⟩ := told
    exact hush.onGesture _ _ _ own told
  unfold hover
  dsimp only
  split
  · split
    · rename_i r a _ _
      split
      · exact says_plain (after _) (step (own r rfl) _ _ _ _ _)
      · exact .quiet (after _)
    · exact .quiet (after _)
  · refine ⟨after _,fun x told => ?_⟩
    simp only [Output.messages,List.map_append,List.mem_append] at told
    rcases told with old | new
    · obtain ⟨y,told,rfl⟩ := List.mem_map.mp old
      obtain ⟨d,mem,told⟩ := List.mem_flatMap.mp told
      have here : d.recipient.target.Every P := by
        unfold Grab.hoverChange at mem
        split at mem
        · simp at mem
        · simp only [List.mem_append,List.mem_map,Option.mem_toList] at mem
          rcases mem with ⟨r,eq,rfl⟩ | ⟨r,eq,rfl⟩
          · exact h.2.2.2.2.1 r eq
          · exact own r eq
      refine hush.calls _ _ here ?_ y told
      unfold Grab.hoverChange at mem
      split at mem
      · simp at mem
      · simp only [List.mem_append,List.mem_map,Option.mem_toList] at mem
        rcases mem with ⟨r,eq,rfl⟩ | ⟨r,eq,rfl⟩ <;> trivial
    · rw [plain_messages,List.mem_append] at new
      rcases new with left | entered
      · split at left
        · rename_i r a eq _
          exact step (h.2.2.2.2.1 r eq) _ _ _ _ _ x left
        · simp at left
      · cases next with
        | none => simp at entered
        | some r =>
          dsimp only at entered
          split at entered
          · dsimp only at entered
            exact step (own r rfl) _ _ _ _ _ x entered
          · simp at entered

private theorem context_every {s : State μ lim α} (h : s.Every P Q) {ctx : Grab.Context μ lim}
    (found : context cfg s = some ctx) : ctx.root.Every P := by
  obtain ⟨r,shown,rfl⟩ := Option.map_eq_some_iff.mp found
  exact h.1 r shown

private theorem hoverAt_every {ctx : Grab.Context μ lim} (tree : ctx.root.Every P) (g : Grab.State μ lim)
    (p : Option Point) : ∀ r, p.bind (Grab.hoverAt ctx g) = some r → r.target.Every P := by
  intro r found
  obtain ⟨_,_,found⟩ := Option.bind_eq_some_iff.mp found
  exact Grab.hoverAt_from ctx (fun _ mem => .of_mem tree mem) g found

private theorem track_says (hush : cfg.Hushed P Q) {s : State μ lim α} (h : s.Every P K)
    (point : Option Point) (m y : Bool) (p : Option Point) : (track cfg s point m y p).Says P Q K := by
  unfold track
  split
  · exact hover_says hush (next := none) (by exact h) (fun _ no => (nomatch no)) _ _ _
  · rename_i ctx found
    exact hover_says hush (by exact h) (hoverAt_every (context_every h found) _ _) _ _ _

private theorem pointer_says [Unicode.LineEndsAlone] (given : cfg.Gives Q) (gives : ∀ h, P h → h.Gives Q)
    (table : ∀ ref f token, cfg.table ref = some f → Q (f token)) {s : State μ lim α} (h : s.Every P Q)
    (e : Event) : (pointer cfg s e).Says P Q := by
  unfold pointer
  extract_lets point move sample a
  have a' : a.Says P Q := track_says (given.hushed gives) h _ _ _ _
  split
  · exact a'
  · rename_i ctx found
    have tree := context_every a'.1 found
    extract_lets routed clear out final
    have out' : out.Says P Q := by
      dsimp only [out]
      split
      · exact focusAt_says a'.1 _ _ _ _
      · exact dispatch_says given gives ctx a'.1
          (Grab.step_tells ctx (fun _ mem => .of_mem tree mem) a'.1.2.2.1.1 _ _) (fun _ _ _ => table)
    exact a'.merge (out'.merge (hover_says (given.hushed gives) out'.1 (hoverAt_every tree _ _) _ _ _))

private theorem pinched (says : ∀ h, P h → ∀ f e, h.onMagnify = some f → Q (f e)) {ds : List (Magnify.Delivery μ lim)}
    (own : ∀ d ∈ ds, d.recipient.target.Every P) : ∀ m ∈ Magnify.messages ds, Q m := by
  intro m mem
  obtain ⟨d,told,said⟩ := List.mem_filterMap.mp mem
  obtain ⟨f,has,rfl⟩ := Option.map_eq_some_iff.mp said
  exact says _ (own d told _ (.head _)) f _ has

private theorem State.Every.follow {s : State μ lim α} (h : s.Every P Q) {pinch : Magnify.State μ lim}
    (own : Magnify.Holds (HitTarget.Every P) pinch) : ({s with pinch} : State μ lim α).Every P Q :=
  ⟨h.1,h.2.1,h.2.2.1,own,h.2.2.2.2⟩

private theorem magnify_says (gives : ∀ h, P h → h.Gives Q) {s : State μ lim α} (h : s.Every P Q) (e : MagnifyEvent) :
    (magnify cfg s e).Says P Q := by
  have told := Magnify.step_tells (choose := magnifyTarget cfg s) (R := HitTarget.Every P) (fun p r found => by
    unfold magnifyTarget at found
    split at found
    · contradiction
    · obtain ⟨ctx,here,found⟩ := Option.bind_eq_some_iff.mp found
      exact .of_route (context_every h here) (Magnify.pick_some _ _ _ found).1) h.2.2.2.1 e
  exact says_plain (h.follow told.1) (pinched (fun h own => (gives h own).onMagnify) told.2)

private theorem endPinch_says (says : ∀ h, P h → ∀ f e, h.onMagnify = some f → Q (f e)) {s : State μ lim α} (h : s.Every P K) :
    (endPinch s).Says P Q K :=
  says_plain (h.follow (pinch := none) fun _ no => (nomatch no)) (pinched says (Magnify.finish_tells h.2.2.2.1))

private theorem finish_cancels (g : Grab.State μ lim) : ∀ d ∈ (Grab.finish g).deliveries, ∃ b, d.signal = .cancel b := by
  cases g with
  | none => exact fun _ no => (nomatch no)
  | some h => simp [Grab.finish]

private theorem repair_cancels (ctx : Grab.Context μ lim) (g : Grab.State μ lim) :
    ∀ d ∈ (Grab.repair ctx g).deliveries, ∃ b, d.signal = .cancel b := by
  cases g with
  | none => exact fun _ no => (nomatch no)
  | some h =>
    simp only [Grab.repair]
    split
    · exact finish_cancels _
    · simp

-- The end of a press reaches its views. It asks nothing of an area, and it types nothing.
private theorem dispatch_hushed (hush : cfg.Hushed P Q) (ctx : Grab.Context μ lim) {s : State μ lim α} (h : s.Every P K)
    {start : Option Grab.Token} {batch : Grab.Batch μ lim start} (tells : batch.Tells (HitTarget.Every P))
    (cancels : ∀ d ∈ batch.deliveries, ∃ b, d.signal = .cancel b) : (dispatch cfg ctx s batch).Says P Q K := by
  have one {d : Grab.Delivery μ lim} (own : d.recipient.target.Every P) (cancel : ∃ b, d.signal = .cancel b)
      {s : State μ lim α} (h : s.Every P K) {command : Option (UserActivation → μ)} :
      (delivery cfg ctx s d command).Says P Q K := by
    obtain ⟨r,sig⟩ := d
    obtain ⟨b,rfl⟩ := cancel
    unfold delivery
    dsimp only
    have a := cancelContest_says (K := K) hush
      (s := {s with approved := none, approvedCommand := none, barDrag := none, transfer := none, dragClaim := none})
      ⟨h.1,h.2.1,⟨h.2.2.1.1,fun _ _ no => (nomatch no)⟩,h.2.2.2⟩
    refine a.merge ?_
    have told : ∀ m ∈ (EventDispatch.emissions (EventDispatch.run r.target (.cancel b) cfg.handler)).map Prod.fst, Q m :=
      fun m mem => by
        obtain ⟨x,sent,rfl⟩ := List.mem_map.mp mem
        exact hush.calls _ (.cancel b) own trivial x sent
    unfold notify
    dsimp only
    split
    · exact ⟨a.1,told⟩
    split
    · exact ⟨a.1,told⟩
    all_goals first
      | exact ⟨a.1,told⟩
      | (rename_i no; cases no)
  have run (xs : List (Grab.Delivery μ lim)) (own : ∀ d ∈ xs, d.recipient.Has (HitTarget.Every P))
      (cancels : ∀ d ∈ xs, ∃ b, d.signal = .cancel b) (o : Output μ lim α)
      (h : o.Says P Q K) : (xs.foldl (fun out d => merge out (delivery cfg ctx out.state d s.approvedCommand)) o).Says P Q K := by
    induction xs generalizing o with
    | nil => exact h
    | cons d xs ih =>
      exact ih (fun d mem => own d (.tail _ mem)) (fun d mem => cancels d (.tail _ mem)) _
        (h.merge (one (own d (.head _)).1 (cancels d (.head _)) h.1))
  exact run _ tells.2 cancels _ (.quiet (by exact ⟨h.1,h.2.1,⟨tells.1,h.2.2.1.2⟩,h.2.2.2⟩))

private theorem lose_says [Unicode.LineEndsAlone] (hush : cfg.Hushed P Q) {s : State μ lim α} (h : s.Every P K) :
    (lose cfg s).Says P Q K := by
  unfold lose
  extract_lets cancelled a
  have one : cancelled.Says P Q K := by
    dsimp only [cancelled]
    split
    · exact .quiet h
    · exact dispatch_hushed hush _ h (Grab.finish_tells h.2.2.1.1) (finish_cancels _)
  have two : a.Says P Q K := cancelContest_says hush one.1
  refine one.merge (two.merge (track_says hush ?_ _ _ _ _))
  exact ⟨two.1.1,two.1.2.1,⟨fun _ no => (nomatch no),fun _ _ no => (nomatch no)⟩,two.1.2.2.2.1,two.1.2.2.2.2.1,two.1.2.2.2.2.2.1,
    fun _ no => (nomatch no)⟩

private theorem reset_says [Unicode.LineEndsAlone] (hush : cfg.Hushed P Q) {s : State μ lim α} (h : s.Every P K) :
    (reset cfg s).Says P Q K :=
  have told := endPinch_says hush.onMagnify h
  told.merge (lose_says hush told.1)

/-! ### Every event -/

private theorem routeEvent_says [Unicode.LineEndsAlone] (given : cfg.Gives Q) (gives : ∀ h, P h → h.Gives Q)
    (table : ∀ ref f token, cfg.table ref = some f → Q (f token)) {s : State μ lim α}
    (h : s.Every P K) (e : Event)
    (same : (∀ x, e.raw ≠ .text x) → (∀ k, e.raw ≠ .key k) → K = Q) :
    (routeEvent cfg s e).Says P Q K := by
  unfold routeEvent
  split
  · exact reset_says (given.hushed gives) h
  split
  · rename_i raw; obtain rfl := same (fun x no => by rw [raw] at no; cases no) (fun x no => by rw [raw] at no; cases no)
    exact pointer_says given gives table h e
  · rename_i raw; obtain rfl := same (fun x no => by rw [raw] at no; cases no) (fun x no => by rw [raw] at no; cases no)
    exact pointer_says given gives table h e
  · rename_i raw; obtain rfl := same (fun x no => by rw [raw] at no; cases no) (fun x no => by rw [raw] at no; cases no)
    exact magnify_says gives h _
  · split
    · exact .quiet h
    · have multi := multiline_says given gives h e none
      dsimp only
      split
      · exact multi
      · exact physical_says given gives multi.1 _
  · rename_i text _
    split
    · exact .quiet h
    split
    · exact multiline_says given gives h e none
    split
    · exact .quiet h
    · rename_i ed here
      have own := h.2.2.2.2.2.2 ed here
      dsimp only
      split
      · exact .quiet h
      · refine changed_says given gives (h.typed fun e eq => ?_) _ fun input ok => ed.input.step_lined own ?_ ok
        · cases eq; rw [ed.endLocal_history]; exact own
        · cases text with
          | commit | replace => exact .of_singleLine _
          | preedit | cancel => trivial
  · exact .quiet h

private theorem registration_gives {β : Type} {R : β → Prop} (ctx : Grab.Context μ lim) (tree : ctx.root.Every P)
    (registered : Handlers μ → Option β) (say : ∀ h f, P h → registered h = some f → R f) {o : Lifecycle.Owner} {f : β}
    (found : dropRegistration cfg ctx registered o = some f) : R f := by
  unfold dropRegistration at found
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at found
  obtain ⟨_,_,t,at',_,_,found⟩ := found
  have own : t.Every P := .of_mem tree (List.mem_of_find?_eq_some at')
  cases mine : registered t.handlers with
  | some g =>
    rw [mine] at found
    cases found
    exact say _ _ (own _ (.head _)) mine
  | none =>
    rw [mine] at found
    obtain ⟨a,mem,eq⟩ := List.exists_of_findSome?_eq_some (show t.ancestors.findSome? _ = some f from found)
    exact say _ _ (own a (.tail _ mem)) eq

/-- A drop of files sends what a view of the tree says about it. -/
theorem deliver_says (gives : ∀ h, P h → h.Gives Q) {s : State μ lim α} (h : s.Every P Q) {f : FileTargets μ lim}
    (targets : fileTargets cfg s = some f) (d : FileDrop.Drop lim) {m : μ} (said : f.deliver d = some m) : Q m := by
  obtain ⟨_,_,handler,has,rfl⟩ := f.deliver_some d m said
  unfold fileTargets at targets
  obtain ⟨ctx,here,eq⟩ := Option.bind_eq_some_iff.mp targets
  cases eq
  exact registration_gives (R := fun f => ∀ d, Q (f d)) ctx (context_every h here) _
    (fun h f own eq d => (gives h own).onFileDrop f d eq) has _

private theorem receive_says [Unicode.LineEndsAlone] (given : cfg.Gives Q) (gives : ∀ h, P h → h.Gives Q)
    (table : ∀ ref f token, cfg.table ref = some f → Q (f token)) {s : State μ lim α} (h : s.Every P K)
    (e : Event)
    (same : (∀ x, e.raw ≠ .text x) → (∀ k, e.raw ≠ .key k) → K = Q) : (receive cfg s e).Says P Q K := by
  simp only [receive,Id.run,pure]
  split
  · exact routeEvent_says given gives table h e same
  split
  · rename_i ctx here
    have out := routeEvent_says (cfg := cfg) given gives table (s := {s with transfer := (transferEvent cfg ctx s e).1}) h e same
    refine ⟨out.1,fun m mem => ?_⟩
    simp only [Output.messages,List.map_append,plain_messages,List.mem_append,Option.mem_toList] at mem
    rcases mem with said | mem
    · obtain ⟨_,d,handler,_,has,rfl⟩ := transferEvent_delivered _ _ _ _ _ said
      exact registration_gives (R := fun f => ∀ d, Q (f d)) ctx (context_every h here) _
        (fun h f own eq d => (gives h own).onDrop f d eq) has _
    · exact out.2 m mem
  · exact routeEvent_says given gives table (by exact h) e same

/-- What one event says. Only the pointer can send the command that a press kept, so for a text and a key it may be any. -/
theorem answer_says [Unicode.LineEndsAlone] (given : cfg.Gives Q) (gives : ∀ h, P h → h.Gives Q)
    (table : ∀ ref f token, cfg.table ref = some f → Q (f token)) (token : Option UserActivation)
    {s : State μ lim α} (h : s.Every P K) (e : Event)
    (same : (∀ x, e.raw ≠ .text x) → (∀ k, e.raw ≠ .key k) → K = Q) :
    (answer cfg token s e).Says P Q K := by
  rcases answer_cases cfg token s e with eq | ⟨k,action,f,_,_,live,eq⟩ <;> rw [eq]
  · exact receive_says given gives table h e same
  · exact fieldAnswer_says given gives _ _ h live _

theorem subscribed_gives {subs : List (Sub μ)} (given : ∀ s ∈ subs, s.Gives Q) (e : Event)
    (token : Option UserActivation) : ∀ m ∈ subscribed subs e token, Q m := by
  intro m mem
  unfold subscribed at mem
  split at mem
  · simp at mem
  obtain ⟨s,here,said⟩ := List.mem_filterMap.mp mem
  have own := given s here
  split at said
  · obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp said
    exact own _ _
  · split at said <;> cases said
    exact own _
  · split at said <;> cases said
    exact own _
  · contradiction

private theorem deliver_keeps [Unicode.LineEndsAlone] (given : cfg.Gives Q) (gives : ∀ h, P h → h.Gives Q) (es : List Event)
    {acc : Output μ lim α} (h : acc.Says P Q) : (es.foldl (deliver cfg) acc).Says P Q := by
  induction es generalizing acc with
  | nil => exact h
  | cons e es ih =>
    refine ih ?_
    have out := answer_says (given.during (acc.state.activation.observe e).2) gives (given.kept _)
      (acc.state.activation.observe e).2 h.1 e (fun _ _ => rfl)
    refine ⟨⟨out.1.1,h.1.2.1,out.1.2.2⟩,fun m mem => ?_⟩
    simp only [deliver,Output.messages,List.reverseAux_eq,List.map_append,List.map_reverse,List.mem_append,
      List.mem_reverse,plain_messages] at mem
    rcases mem with mem | mem | mem
    · exact subscribed_gives given.subscriptions _ _ m mem
    · exact out.2 m mem
    · exact h.2 m mem

private theorem folded [Unicode.LineEndsAlone] (given : cfg.Gives Q) (gives : ∀ h, P h → h.Gives Q) {s : State μ lim α} (h : s.Every P Q)
    (es : List Event) (v : Validator.State) (seen : List Event) (errors : List Error) (clips : List Clip) :
    let out := es.foldl (deliver cfg) {state := s}
    ({state := {out.state with stream := v},events := seen,emissions := out.emissions.reverse,errors,clips} :
      Output μ lim α).Says P Q := by
  have out := deliver_keeps given gives es (acc := {state := s}) (.quiet h)
  refine ⟨out.1,fun m mem => out.2 m ?_⟩
  simpa [Output.messages] using mem

/-- Native events. -/
theorem batch_says [Unicode.LineEndsAlone] (given : cfg.Gives Q) (gives : ∀ h, P h → h.Gives Q) {s : State μ lim α} (h : s.Every P Q)
    (now : Instant) (raw : List RawEvent) : (batch cfg s now raw).Says P Q :=
  folded given gives (s := {s with activation := s.activation.tick lim now}) h _ _ _ _ _

/-- What the clock, the appearance, the scale, full screen and the timers tell the subscriptions. -/
theorem news_gives {subs : List (Sub μ)} (given : ∀ s ∈ subs, s.Gives Q) :
    (∀ info, ∀ m ∈ frames subs info, Q m) ∧ (∀ a, ∀ m ∈ appearance subs a, Q m) ∧
      (∀ value, ∀ m ∈ scale subs value, Q m) ∧ (∀ on, ∀ m ∈ fullScreen subs on, Q m) ∧
        ∀ x ∈ periodic subs, Q x.2.2 := by
  refine ⟨fun _ m mem => ?_,fun _ m mem => ?_,fun _ m mem => ?_,fun _ m mem => ?_,fun x mem => ?_⟩
  all_goals
    obtain ⟨s,here,said⟩ := List.mem_filterMap.mp mem
    split at said <;> cases said
  all_goals first
    | exact given _ here _
    | exact given _ (List.fst_mem_of_mem_zipIdx here)

/-- One native event. -/
theorem native_says [Unicode.LineEndsAlone] (given : cfg.Gives Q) (gives : ∀ h, P h → h.Gives Q) {s : State μ lim α} (h : s.Every P Q)
    (now : Instant) (raw : RawEvent) : (native cfg s now raw).Says P Q := batch_says given gives h now [raw]

/-- A cut that a host refuses is heard by the subscriptions alone. -/
theorem refusedCut_says (given : cfg.Gives Q) {s : State μ lim α} (h : s.Every P Q) (now : Instant) (k : KeyEvent)
    (f : LiveField μ lim) (hit : cutTarget? s k = some f) : (refusedCut cfg s now k f hit).Says P Q := by
  refine ⟨by exact h,fun m mem => ?_⟩
  simp only [Output.messages,refusedCut,unheard,List.map_map] at mem
  obtain ⟨said,here,rfl⟩ := List.mem_map.mp mem
  exact subscribed_gives given.subscriptions _ _ said here

/-- The loss of the pointing device. -/
theorem cancelPointer_says [Unicode.LineEndsAlone] (given : cfg.Gives Q) (gives : ∀ h, P h → h.Gives Q) {s : State μ lim α} (h : s.Every P Q)
    (now : Instant) : (cancelPointer cfg s now).Says P Q :=
  folded given gives (s := {s with activation := s.activation.tick lim now}) h _ _ _ _ _

/-- The end of a press on a protected view that is too long. -/
theorem expired_says [Unicode.LineEndsAlone] (given : cfg.Gives Q) (gives : ∀ h, P h → h.Gives Q) {s : State μ lim α} (h : s.Every P Q) :
    (expired cfg s).Says P Q := by
  have done {out : Output μ lim α} (says : out.Says P Q) :
      ({out with state := {out.state with grab := none, approved := none, approvedCommand := none}} : Output μ lim α).Says P Q :=
    ⟨⟨says.1.1,says.1.2.1,⟨fun _ no => (nomatch no),fun _ _ no => (nomatch no)⟩,says.1.2.2.2⟩,says.2⟩
  unfold expired
  split
  · dsimp only
    split
    · exact done (.quiet h)
    · exact done (dispatch_says given gives _ h (Grab.finish_tells h.2.2.1.1) fun d mem ⟨_,_,no⟩ => by
        obtain ⟨_,eq⟩ := finish_cancels _ d mem; rw [eq] at no; cases no)
  · exact .quiet h

/-- The time. -/
theorem clock_says [Unicode.LineEndsAlone] (given : cfg.Gives Q) (gives : ∀ h, P h → h.Gives Q) {s : State μ lim α} (h : s.Every P Q)
    (now : Instant) : (clock cfg s now).Says P Q := by
  have late := expired_says given gives (s := {s with activation := s.activation.tick lim now}) h
  have out := late.merge (advance_says (given.hushed gives) late.1 (.tick (s.activation.tick lim now).now))
  unfold clock
  dsimp only
  split
  · exact ⟨⟨out.1.1,out.1.2.1,out.1.2.2.1,out.1.2.2.2.1,out.1.2.2.2.2.1,fun _ no => (nomatch no),
      out.1.2.2.2.2.2.2⟩,out.2⟩
  · exact out

/-- A new scale. -/
theorem rescale_hushed [Unicode.LineEndsAlone] (hush : cfg.Hushed P Q) {s : State μ lim α} (h : s.Every P K)
    (ratio : Rat) : (rescale cfg s ratio).Says P Q K := by
  unfold rescale
  extract_lets told s' cancelled result edge point
  have one : told.Says P Q K := endPinch_says hush.onMagnify h
  have two : cancelled.Says P Q K := by
    dsimp only [cancelled]
    split
    · exact .quiet one.1
    · exact dispatch_hushed hush _ one.1 (Grab.finish_tells one.1.2.2.1.1) (finish_cancels _)
  have all : result.Says P Q K := one.merge (two.merge (cancelContest_says hush two.1))
  exact ⟨⟨all.1.1,one.1.2.1,⟨fun _ no => (nomatch no),fun _ _ no => (nomatch no)⟩,all.1.2.2.2.1,all.1.2.2.2.2.1,fun _ no => (nomatch no),
    all.1.2.2.2.2.2.2⟩,all.2⟩

/-- The same if everything that the views and the policies say has `Q`. -/
theorem rescale_says [Unicode.LineEndsAlone] (given : cfg.Gives Q) (gives : ∀ h, P h → h.Gives Q) {s : State μ lim α}
    (h : s.Every P Q)
    (ratio : Rat) : (rescale cfg s ratio).Says P Q :=
  rescale_hushed (given.hushed gives) h ratio

/-- A new view. Its handlers take the place of the old ones, and the old ones hear of the end of a press, of a pinch
and of the lifetimes that are over. -/
theorem present_hushed [Unicode.LineEndsAlone] (hush : cfg.Hushed P Q) {s : State μ lim α} (h : s.Every P K)
    (now : Instant) {root : LaidOut μ lim} (new : root.Every P) : (present cfg s now root fresh).Says P Q K := by
  have life := Lifecycle.step_says hush.onAppear hush.onDisappear h.2.1
      (tree := some root.source) fun r eq => by cases eq; exact new.own
  have tree : ∀ t ∈ HitTarget.frontToBack root, t.Every P := fun _ mem => .of_mem new mem
  let ctx : Grab.Context μ lim := ⟨root,(Lifecycle.step s.session (some root.source)).1,cfg.accept,1,8*64,250000000⟩
  have pinches := Magnify.repair_tells ctx tree h.2.2.2.1
  have kept := Grab.repair_tells ctx tree h.2.2.1.1
  have rest (result : Grab.Batch μ lim (Grab.token s.grab)) (first : result.Tells (HitTarget.Every P))
      (cancels : ∀ d ∈ result.deliveries, ∃ b, d.signal = .cancel b)
      (next : State μ lim α) (h : next.Every P K) (scope : Focus.Scope) :
      let a := dispatch cfg ctx next result
      let b := refreshContest cfg ctx a.state
      let c := track cfg b.state s.pointer
      (merge a (merge b (merge c (focusAt {c.state with scope,behind := c.state.behind && !fresh} s.focus fresh none true)))).Says P Q K := by
    intro a b c
    have a' : a.Says P Q K := dispatch_hushed hush ctx h first cancels
    have b' : b.Says P Q K := refreshContest_says hush ctx new a'.1
    have c' : c.Says P Q K := track_says hush b'.1 _ _ _ _
    exact a'.merge (b'.merge (c'.merge (focusAt_says (by exact c'.1) _ _ _ _)))
  unfold present
  dsimp only
  generalize choice : (if (_ : Bool) = true then Grab.finish s.grab else _ : Grab.Batch μ lim (Grab.token s.grab)) = result
  have first : result.Tells (HitTarget.Every P) := by
    rw [← choice]
    split
    · exact Grab.finish_tells h.2.2.1.1
    · exact kept
  have cancels : ∀ d ∈ result.deliveries, ∃ b, d.signal = .cancel b := by
    rw [← choice]
    split
    · exact finish_cancels _
    · exact repair_cancels _ _
  have out := fun next h => rest result first cancels next h (Focus.Scope.ofTree root cfg.focusable)
  refine ⟨⟨fun r eq => by cases eq; exact new,life.1,⟨first.1,(out _ ?_).1.2.2.1.2⟩,pinches.1,(out _ ?_).1.2.2.2.2⟩,fun m mem => ?_⟩
  · exact ⟨fun r eq => by cases eq; exact new,life.1,h.2.2⟩
  · exact ⟨fun r eq => by cases eq; exact new,life.1,h.2.2⟩
  simp only [Output.messages,List.map_append,plain_messages,List.mem_append] at mem
  rcases mem with (mem | mem) | mem
  · exact pinched hush.onMagnify pinches.2 m mem
  · refine (out _ ?_).2 m mem
    exact ⟨fun r eq => by cases eq; exact new,life.1,h.2.2⟩
  · exact life.2 m mem

/-- The same if everything that the views and the policies say has `Q`. -/
theorem present_says [Unicode.LineEndsAlone] (given : cfg.Gives Q) (gives : ∀ h, P h → h.Gives Q) {s : State μ lim α}
    (h : s.Every P Q)
    (now : Instant) {root : LaidOut μ lim} (new : root.Every P) : (present cfg s now root fresh).Says P Q :=
  present_hushed (given.hushed gives) h now new

/-- The end of the window. -/
theorem close_hushed [Unicode.LineEndsAlone] (hush : cfg.Hushed P Q) {s : State μ lim α} (h : s.Every P K) :
    (close cfg s).Says P Q K := by
  have out := reset_says hush h
  have life := Lifecycle.step_says hush.onAppear hush.onDisappear h.2.1 (tree := none) fun _ no => (nomatch no)
  have blank := State.Every.initial (lim := lim) P (reset cfg s).state.gate (Q := K)
  refine ⟨⟨blank.1,life.1,blank.2.2⟩,fun m mem => ?_⟩
  simp only [Output.messages,close,List.map_append,plain_messages,List.mem_append] at mem
  exact mem.elim (out.2 m) (life.2 m)

/-- The same if everything that the views and the policies say has `Q`. -/
theorem close_says [Unicode.LineEndsAlone] (given : cfg.Gives Q) (gives : ∀ h, P h → h.Gives Q) {s : State μ lim α}
    (h : s.Every P Q) :
    (close cfg s).Says P Q :=
  close_hushed (given.hushed gives) h

/-- A request of the program for the focus. It says nothing. -/
theorem requestFocus_says [Unicode.LineEndsAlone] {s : State μ lim α} (h : s.Every P Q) (id : NodeId) : (requestFocus cfg s id).Says P Q :=
  focusAt_says h _ _ _ _

end

end LeanGtk.Route

namespace LeanGtk

/-- A captured pointer remains pressed visually only while it is over its owner. -/
def ControlInput.ofRoute {μ α : Type} {lim : Limits} (s : Route.State μ lim α) : ControlInput :=
  let hovered := s.hover.map (·.target.id)
  let held := s.grab.map (·.recipient.target.id)
  { hovered, pressed := if held == hovered then held else none
    focused := s.focus, keyboard := s.keyboard.map Prod.fst
    selection := s.editor.map (fun ed => (ed.input.buffer.anchor,ed.input.buffer.caret))
    editors := s.multiline.entries.map fun (owner,ed) => (owner.id,Route.visual ed) }

end LeanGtk
