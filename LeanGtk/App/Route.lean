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
import LeanGtk.Event.Compose
import LeanGtk.Event.Shortcut
import LeanGtk.Text.Caret

/-! # Routing one window's input (Plan.md §3.3, §4.6, §4.7 V-2, §4.11 C-1)

The last presented tree stays fixed throughout a batch. Its handlers produce
ordered messages. Installation of the next presentation advances lifetimes,
repairs grabs, focus and composition, and resamples the pointer. A caller may
supply an observation state for protected actions without coupling it to the
model. Only the validator's output is routed or recorded as activation.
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
  /-- What `MenuCommands.Command.activated` needs of the commands of `shortcuts`. Whoever replaces
  `shortcuts` replaces it too; `MenuCommands.Table.install` does both. -/
  activated : ChosenCommands μ := {}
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

private def Editor.endLocal (ed : Editor lim) : Editor lim :=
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

/-- One competing recognizer set for the current target lifetime. -/
structure Contest (μ : Type) (lim : Limits) where
  recipient : Grab.Recipient μ lim
  arena : Arena.State
  drag : Option DragSlot := none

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
  grab : Grab.State μ lim := none
  /-- The view that follows the open pinch gesture. Only `began`, an end, a new presentation, a new
  scale and the loss of the input change it. -/
  pinch : Magnify.State μ lim := none
  approved : Option Lifecycle.Owner := none
  pointer : Option Point := none
  hover : Option (Grab.Recipient μ lim) := none
  hoverArena : Option Arena.State := none
  contest : Option (Contest μ lim) := none
  transfer : DragDrop.State lim := none
  /-- Escape and leave discard the payload but still consume this press. -/
  dragClaim : Option Grab.Token := none
  /-- Exactly the visited multiline owners still present in this window.
  Blurring an editor closes its typing group but preserves its history. -/
  multiline : List (Lifecycle.Owner × EditorInput.State lim) := []
  /-- It is known that no view of the presented tree names a pointer shape. Each presentation finds
  this out once, so that a moving pointer need not look for a shape. `false` is always correct. -/
  shapeless : Bool := false
  shapeless_ok : shapeless = true → ∀ r, root = some r → Pointing.anywhere r = false := by simp

/-- Initial state for a caller-supplied protected-action monitor. -/
def State.initial (gate : α) : State μ lim α := { gate }

/-- Initial state without a protected-action monitor. -/
def State.empty : State μ lim := .initial ()

/-- Validation results, messages and recoverable edit errors in delivery order. -/
structure Output (μ : Type) (lim : Limits) (α : Type := Unit) where
  state : State μ lim α
  emissions : List (μ × Option Animation) := []
  errors : List Error := []
  events : List Event := []

/-- Plain application messages, for consumers that do not drive animation. -/
def Output.messages (o : Output μ lim α) : List μ := o.emissions.map Prod.fst

private def plain (xs : List μ) : List (μ × Option Animation) := xs.map (·,none)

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

private def cursor (t : HitTarget μ lim) (input : TextInput lim) (p : Point) : Option Nat := do
  let para ← t.node.paragraph
  let b := input.buffer
  return Field.hit para t.node.frame t.node.textOrigin (some (b.anchor,b.caret)) p

private def dragSelection (s : State μ lim α) (r : Grab.Recipient μ lim) (p : Point) :
    State μ lim α := Id.run do
  let some ed := s.editor | return s
  if ed.owner != r.owner then return s
  let some i := cursor r.target ed.input p | return s
  let b := ed.input.buffer
  let history := {ed.input.history with current := b.select b.anchor i}
  return {s with editor := some {ed with input := {history, secret := ed.input.secret},compose := .idle}}

private def syncEditor (s : State μ lim α) (checkModel : Bool)
    (point : Option Point) : Result (Option (Editor lim)) := do
  let some t := focused s | return none
  if t.node.source.kind != .textField then return none
  let some owner := Lifecycle.owner? s.session t.id | return none
  let privateText := t.node.source.handlers.secretInput
  let secret := privateText.isSome || t.node.source.props.accessibilityRole == some .secureField
  let text := Field.singleLine ((privateText.map (· ())).getD t.node.source.props.text)
  let current := s.editor.filter fun ed =>
    ed.owner == owner && ed.input.secret == secret && (!checkModel || ed.input.buffer.text == text)
  let input ← match current with
    | some ed => pure ed.input
    | none => do pure {TextInput.start (← TextBuffer.ofString lim text) with secret}
  let some i := point.bind (cursor t input)
    | return some {owner,input,compose := (current.map Editor.compose).getD .idle}
  let history := { input.history with current := input.buffer.select i i }
  return some {owner,input := { history, secret }}

/-- The small, callback-free part of the controller needed by the painter. -/
def visual (ed : EditorInput.State lim) : EditorVisual :=
  ⟨ed.buffer.text,ed.buffer.anchor,ed.buffer.caret,ed.edits.position.affinity,
   ed.scroll,ed.preedit.map (fun p => (p.text,p.cursor))⟩

private def layoutOf (t : HitTarget μ lim) : Option (EditorLayout lim) := do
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

private def mount (e : EditorLayout lim) : EditorInput.State lim :=
  let b := e.buffer
  let edits := (EditCommands.State.start b).select ⟨b.anchor,b.caret,e.affinity,none⟩
  {edits,scroll := e.scroll}

-- Revalidate the exact generation and text on publication. A stale owner
-- is never reattached by matching only its path or its document contents.
private def syncMultiline (s : State μ lim α) (checkModel : Bool) :
    List (Lifecycle.Owner × EditorInput.State lim) := Id.run do
  let some root := s.root | return []
  if s.multiline.isEmpty && s.focus.isNone then return []
  let targets := HitTarget.frontToBack root
  let mut entries := []
  for (owner,ed) in s.multiline do
    if Lifecycle.owner? s.session owner.id != some owner then continue
    let some t := targets.find? (·.id == owner.id) | continue
    let some binding := editorBinding t | continue
    if checkModel && ed.buffer.text != binding.base.buffer.text then continue
    let ed := if s.focus == some owner.id then ed else ed.reset
    let ed := if checkModel then
        let shown := binding.reflow (some (visual ed)) t.node.box.size
        let scroll := match t.node.source.props.editor.bind (·.bidi) with
          | none => shown.scroll
          | some dir =>
            match BidiLayout.ofEditor {shown with scroll := ed.scroll} dir with
            | .ok b => b.scroll
            | .error _ => ed.scroll
        {ed with scroll}
      else ed
    entries := (owner,ed) :: entries
  entries := entries.reverse
  let some id := s.focus | return entries
  let some owner := Lifecycle.owner? s.session id | return entries
  if (entries.lookup owner).isSome then return entries
  let some t := targets.find? (·.id == id) | return entries
  let some e := layoutOf t | return entries
  return (owner,mount e) :: entries

/-- Current multiline history for the focused owner alone. -/
def activeEditor (s : State μ lim α) : Option (EditorInput.State lim) := do
  let id ← s.focus
  let owner ← Lifecycle.owner? s.session id
  s.multiline.lookup owner

private def focusAt (s : State μ lim α) (choice : Focus.State) (checkModel : Bool)
    (p : Option Point := none) : Output μ lim α :=
  let owner := s.scope.repair choice
  let held := s.keyboard.filter fun pair => owner == some pair.1
  let next := { s with focus := owner, keyboard := held }
  let next := {next with multiline := syncMultiline next checkModel}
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

private def changed (cfg : Config μ lim α) (s : State μ lim α)
    (result : Result (TextInput lim)) : Output μ lim α :=
  match result, s.editor, focused s with
  | .error e, _, _ => { state := s, errors := [e] }
  | .ok input, some ed, some t =>
    let emissions := if ed.input.buffer.text == input.buffer.text then [] else
      EventDispatch.emissions (EventDispatch.run t (.changed input.buffer.text) cfg.handler)
    { state := { s with editor := some { ed with input } }, emissions }
  | _, _, _ => { state := s }

-- The first result reports consumption to the ordinary shortcut arbiter.
-- No input to a different target may update a captured document.
private def multilineInput (cfg : Config μ lim α) (s : State μ lim α)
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
    let entries := (owner,next) :: s.multiline.eraseP (·.1 == owner)
    let emissions := match ed.change? next with
      | none => []
      | some value => EventDispatch.emissions (EventDispatch.run t (.changed value) cfg.handler)
    return (consumed,{state := {s with multiline := entries},emissions})

private def editKey (input : TextInput lim) (k : KeyEvent) : Option (Result (TextInput lim)) :=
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
    | .left => some (input.edit (.move (if command then .word else .cluster) .backward m.shift))
    | .right => some (input.edit (.move (if command then .word else .cluster) .forward m.shift))
    | .up => some (input.edit (.move .line .backward m.shift))
    | .down => some (input.edit (.move .line .forward m.shift))
    | .home => some (input.edit (.select (if m.shift then b.anchor else 0) 0))
    | .end => some (input.edit (.select (if m.shift then b.anchor else b.length) b.length))
    | _ => none

/-- Search active shortcut scopes from the focused control out to its window. -/
def scopes (target : Option (HitTarget μ lim)) : List Shortcut.Scope :=
  match target with
  | none => [.window]
  | some t => ((t.node :: t.ancestors).map fun a => .subtree a.id) ++ [.window]

private def tab (s : State μ lim α) (k : KeyEvent) : Bool :=
  k.down && k.logical == .tab && (!k.modifiers.control || (activeEditor s).isSome) &&
    !k.modifiers.alt && !k.modifiers.meta

-- Nearest scrollable ancestor gets the first opportunity. A saturated
-- viewport can pass the remaining motion to an enclosing viewport.
private def scroll (s : State μ lim α) (target : HitTarget μ lim)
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

private def keys (cfg : Config μ lim α) (s : State μ lim α) (k : KeyEvent) : Output μ lim α :=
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
    | some n => {state := scroll s n (Scroll.key · k)}
    | none => {state := s}
  | some d =>
    match d.consumer with
    | .text => match edit with
      | some result => changed cfg s result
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

private def hoverStep (cfg : Config μ lim α) (r : Grab.Recipient μ lim)
    (arena : Arena.State) (time : Instant) (point : Point) (action : PointerAction)
    (synthetic : Bool) : Arena.State × List μ :=
  let event := Event.mk (.pointer { action, position := point }) synthetic
  let (next,out) := Arena.step arena (.event time event)
  (next,(out.bind (cfg.onGesture r.target)).toList)

private def hover (cfg : Config μ lim α) (s : State μ lim α)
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

private def merge (a b : Output μ lim α) : Output μ lim α :=
  { state := b.state, emissions := a.emissions ++ b.emissions, errors := a.errors ++ b.errors
    events := a.events ++ b.events }

private def track (cfg : Config μ lim α) (s : State μ lim α)
    (point : Option Point) (move synthetic : Bool := false)
    (sample : Option Point := none) : Output μ lim α :=
  match context cfg s with
  | none => hover cfg { s with pointer := point } none
  | some ctx =>
    let gate := cfg.observe s.gate ctx s.activation.now point
    let next := point.bind (Grab.hoverAt ctx s.grab)
    hover cfg { s with pointer := point, gate } next move synthetic sample

private def authorized (cfg : Config μ lim α) (s : State μ lim α)
    (r : Grab.Recipient μ lim) : Bool :=
  !r.target.ancestors.any (fun a => cfg.secure a.id) &&
    (!cfg.secure r.target.id || s.approved == some r.owner)

-- The deepest accepted declaration wins. Never switch to a different
-- ancestor or a new birth during repair, even at an identical address.
private def declared (cfg : Config μ lim α) (s : State μ lim α) (t : HitTarget μ lim) :
    Option (Lifecycle.Owner × DragGesture μ) := do
  let n ← (t.node :: t.ancestors).find? fun n =>
    n.source.handlers.drag.isSome && cfg.accept n.source
  return (← Lifecycle.owner? s.session n.id, ← n.source.handlers.drag)

private def dragMessage (cfg : Config μ lim α) (s : State μ lim α)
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

private def advance (cfg : Config μ lim α) (s : State μ lim α) (input : Arena.Input) :
    Output μ lim α :=
  match s.contest with
  | none => { state := s }
  | some c =>
    let (arena,out) := Arena.step c.arena input
    let messages := (out.bind (dragMessage cfg s c input)).toList
    { state := { s with contest := some { c with arena } }, emissions := plain messages }

private def cancelContest (cfg : Config μ lim α) (s : State μ lim α) : Output μ lim α :=
  let out := advance cfg s .cancel
  { out with state := { out.state with contest := none } }

private def awaitingSecond : Arena.State → Bool
  | .racing ms => ms.any fun
    | .press _ (.between _) => true
    | _ => false
  | _ => false

-- On the second press of a possible double tap, keep the host's running
-- machines and replace only the previous press's finished drag contender.
private def attachDrag (cfg : Config μ lim α) (s : State μ lim α)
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

private def beginContest (cfg : Config μ lim α) (s : State μ lim α)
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

-- Removing the modifier withdraws a pending bid. A recognized drag stays
-- claimed so releasing after cancellation cannot accidentally click.
private def repairDrag (cfg : Config μ lim α) (s : State μ lim α)
    (c : Contest μ lim) : Contest μ lim := Id.run do
  let some drag := c.drag | return c
  if (declared cfg s c.recipient.target).map Prod.fst == some drag.owner then return c
  let arena := match c.arena with
    | .racing ms => Arena.State.racing (ms.take drag.slot)
    | .owned slot m =>
      if slot == drag.slot then .done (some slot) .cancelled else .owned slot m
    | a => a
  return {c with arena,drag := none}

private def refreshContest (cfg : Config μ lim α) (ctx : Grab.Context μ lim)
    (s : State μ lim α) : Output μ lim α :=
  match s.contest with
  | none => { state := s }
  | some c =>
    match Grab.refresh ctx c.recipient with
    | none => cancelContest cfg s
    | some r => { state := { s with contest := some (repairDrag cfg s { c with recipient := r }) } }

private def buttonPoint (d : Grab.Delivery μ lim) : Option Point :=
  match d.signal with
  | .down _ p => some p.position
  | _ => none

/-- Do not let a child activate a protected ancestor by bubbling. The gate
must approve the actual target at the time of the physical press. -/
def allowed (cfg : Config μ lim α) (ctx : Grab.Context μ lim) (s : State μ lim α)
    (t : HitTarget μ lim) (p : Point) : Bool :=
  !t.ancestors.any (fun a => cfg.secure a.id) &&
    (!cfg.secure t.id || cfg.permit s.gate ctx s.activation.now t p)

private def notify (cfg : Config μ lim α) (s : State μ lim α)
    (d : Grab.Delivery μ lim) : Output μ lim α :=
  let out : Output μ lim α :=
    { state := s, emissions := EventDispatch.emissions (d.calls cfg.handler) }
  if d.recipient.target.node.source.props.editor.isNone then out else
    let owner := d.recipient.owner
    match d.signal with
    | .cancel 1 =>
      let entries := s.multiline.map fun (o,ed) => (o,if o == owner then ed.reset else ed)
      {out with state.multiline := entries}
    | .down 1 p | .up 1 p _ => merge out (multilineInput cfg s ⟨.pointer p,false⟩ (some owner)).2
    | .input (⟨.pointer p,false⟩) =>
      if p.action == .move && s.dragClaim.isNone && s.grab.any (·.button == 1) then
        merge out (multilineInput cfg s ⟨.pointer p,false⟩ (some owner)).2
      else out
    | _ => out

private def delivery (cfg : Config μ lim α) (ctx : Grab.Context μ lim)
    (s : State μ lim α) (d : Grab.Delivery μ lim) : Output μ lim α :=
  let r := d.recipient
  let now := s.activation.now
  match d.signal with
  | .cancel _ =>
    let a := cancelContest cfg { s with approved := none, barDrag := none, transfer := none, dragClaim := none }
    merge a (notify cfg a.state d)
  | .down b sample =>
    if !allowed cfg ctx s r.target sample.position then
      cancelContest cfg { s with approved := none, grab := none }
    else
      let approved := if cfg.secure r.target.id then some r.owner else none
      let next := { s with approved }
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
    let next := { a.state with contest := keep, approved := none, barDrag := none,
                               transfer := none, dragClaim := none }
    merge a (notify cfg next ⟨r,.up b sample (tap && !claimed)⟩)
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

private def dispatch (cfg : Config μ lim α) (ctx : Grab.Context μ lim)
    (s : State μ lim α) {start : Option Grab.Token} (batch : Grab.Batch μ lim start) :
    Output μ lim α :=
  batch.deliveries.foldl (fun out d => merge out (delivery cfg ctx out.state d))
    { state := { s with grab := batch.state } }

private def pointer (cfg : Config μ lim α) (s : State μ lim α) (e : Event) :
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

-- A pinch changes nothing but its own field: no focus, no hover, no scroll position.
private def magnify (cfg : Config μ lim α) (s : State μ lim α) (e : MagnifyEvent) :
    Output μ lim α :=
  let (pinch,told) := Magnify.step (magnifyTarget cfg s) s.pinch e
  { state := {s with pinch}, emissions := plain (Magnify.messages told) }

-- Tell the view that follows a pinch that no more events come.
private def endPinch (s : State μ lim α) : Output μ lim α :=
  { state := {s with pinch := none}, emissions := plain (Magnify.messages (Magnify.finish s.pinch)) }

private def lose (cfg : Config μ lim α) (s : State μ lim α) : Output μ lim α :=
  let cancelled := match context cfg s with
    | none => { state := s }
    | some ctx => dispatch cfg ctx s (Grab.finish s.grab)
  let a := cancelContest cfg cancelled.state
  let b := track cfg { a.state with
    grab := none, barDrag := none, approved := none, focus := none,
    keyboard := none, editor := none, multiline := a.state.multiline.map fun (o,ed) => (o,ed.reset) } none false true
  merge cancelled (merge a b)

private def reset (cfg : Config μ lim α) (s : State μ lim α) : Output μ lim α :=
  let told := endPinch s
  merge told (lose cfg told.state)

-- Keep the final physical event and its commit in one dispatch. Raw-key
-- observers still participate in the same message queue and retry policy.
private def physical (cfg : Config μ lim α) (s : State μ lim α) (k : KeyEvent) :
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
    changed cfg next (batch.apply ed.input)

private def routeEvent (cfg : Config μ lim α) (s : State μ lim α) (e : Event) :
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
        else changed cfg {s with editor := some ed.endLocal} (ed.input.step event)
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

-- Check the pre-event grab before dispatch consumes a terminal release.
-- Do not require a tap or an ordinary control at the destination.
private def receive (cfg : Config μ lim α) (s : State μ lim α) (e : Event) :
    Output μ lim α := Id.run do
  if s.transfer.isNone then return routeEvent cfg s e
  let some ctx := context cfg s | return routeEvent cfg {s with transfer := none} e
  let (transfer,message) := transferEvent cfg ctx s e
  let out := routeEvent cfg {s with transfer} e
  return {out with emissions := plain message.toList ++ out.emissions}

-- Accumulate in reverse. Widget and gesture messages precede passive observers
-- of the same event. Observer order is the subscription declaration order.
private def deliver (cfg : Config μ lim α) (acc : Output μ lim α) (e : Event) :
    Output μ lim α :=
  let (activation,token) := acc.state.activation.observe e
  let out := receive (cfg.during token) acc.state e
  let observed := plain (subscribed cfg.subscriptions e token)
  { state := { out.state with activation, session := acc.state.session }
    emissions := observed.reverseAux (out.emissions.reverseAux acc.emissions)
    errors := out.errors.reverseAux acc.errors }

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
    errors := out.errors.reverse }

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

/-- A sleeping window needs a wake-up for a pending long press or double-tap gap. -/
def deadline (s : State μ lim α) : Option Instant := do
  let c ← s.contest
  match c.arena with
  | .done .. => none
  | .owned _ m => wake m
  | .racing ms => (ms.filterMap wake).min?

/-- A monotone host clock sample can recognize a held press without pointer motion. -/
def clock (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) : Output μ lim α :=
  let activation := s.activation.tick lim now
  let out := advance cfg { s with activation } (.tick activation.now)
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
    grab := none, barDrag := none, approved := none, transfer := none, dragClaim := none,
    contest := none, pointer := s.pointer.map point
    stream := {s.stream with last := point s.stream.last,pinch := s.stream.pinch.map point},
    session := s.session, activation := s.activation}}

/-- Install a snapshot. The lifetime session advances exactly once. Lost grabs and pinches
are cancelled against their old routes before lifecycle messages are enqueued. -/
def present (cfg : Config μ lim α) (s : State μ lim α) (now : Instant)
    (root : LaidOut μ lim) : Output μ lim α :=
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
  let lost := repaired.state.any fun h => !authorized cfg s h.recipient
  let result := if lost then Grab.finish s.grab else repaired
  let a := dispatch cfg ctx next result
  let b := refreshContest cfg ctx a.state
  let c := track cfg b.state s.pointer
  let f := focusAt { c.state with scope } s.focus true
  let out := merge a (merge b (merge c f))
  { out with
    state := { out.state with session, activation, scope, root := some root, shapeless, shapeless_ok, grab := result.state, pinch
                              transfer := DragDrop.repair ctx result.state out.state.transfer
                              dragClaim := out.state.dragClaim.filter (fun token => Grab.token result.state == some token) }
    emissions := plain (Magnify.messages told) ++ out.emissions ++ plain (events.filterMap (·.message)) }

/-- Cancel transient state, close every lifetime and emit departure handlers. -/
def close (cfg : Config μ lim α) (s : State μ lim α) : Output μ lim α :=
  let out := reset cfg s
  let (session,events) := Lifecycle.step s.session none
  { out with state := { State.initial out.state.gate with session, activation := s.activation }
             emissions := out.emissions ++ plain (events.filterMap (·.message)) }


-- A direct, ordered specification for a single already validated event.
private def appendEvent (cfg : Config μ lim α) (acc : Output μ lim α) (e : Event) :
    Output μ lim α :=
  let (activation,token) := acc.state.activation.observe e
  let out := receive (cfg.during token) acc.state e
  { state := { out.state with activation, session := acc.state.session }
    emissions := acc.emissions ++ out.emissions ++ plain (subscribed cfg.subscriptions e token)
    errors := acc.errors ++ out.errors }

private def ordered (o : Output μ lim α) : Output μ lim α :=
  { state := o.state, emissions := o.emissions.reverse, errors := o.errors.reverse }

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

/-- Installation revalidates the owner of keyboard input in the new focus scope. -/
theorem present_focus (cfg : Config μ lim α) (s : State μ lim α) (now : Instant)
    (root : LaidOut μ lim) :
    (present cfg s now root).state.focus = (Focus.Scope.ofTree root cfg.focusable).repair s.focus := by
  have aux (st : State μ lim α) : (focusAt st s.focus true).state.focus = st.scope.repair s.focus := by
    dsimp only [focusAt]
    split <;> rfl
  unfold present
  dsimp only [merge]
  rw [aux]

/-- Installation cannot keep an expired, hidden or disabled pointer owner. -/
theorem present_lost (cfg : Config μ lim α) (s : State μ lim α) (now : Instant)
    (root : LaidOut μ lim)
    (h : (Grab.repair
      { root, session := (Lifecycle.step s.session (some root.source)).1, accept := cfg.accept }
      s.grab).state = none) :
    (present cfg s now root).state.grab = none := by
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
    (hp : cfg.secure held.recipient.target.id → s.approved = some held.recipient.owner) :
    (present cfg s now root).state.grab = some held := by
  have ok : authorized cfg s held.recipient = true := by
    simp [authorized]
    grind
  simp only [present,h,Option.any_some,ok,Bool.not_true,Bool.false_eq_true,↓reduceIte]

-- What the stages after the hit test leave alone: the grab and the pointer position.
private def Same (a b : State μ lim α) : Prop := a.grab = b.grab ∧ a.pointer = b.pointer

private theorem focusAt_same (s : State μ lim α) (f : Focus.State) (m : Bool) (p : Option Point) :
    Same (focusAt s f m p).state s := by
  dsimp only [focusAt]
  split <;> exact ⟨rfl,rfl⟩

private theorem advance_same (cfg : Config μ lim α) (s : State μ lim α) (i : Arena.Input) :
    Same (advance cfg s i).state s := by
  unfold advance
  split <;> exact ⟨rfl,rfl⟩

private theorem cancel_same (cfg : Config μ lim α) (s : State μ lim α) :
    Same (cancelContest cfg s).state s := advance_same cfg s .cancel

private theorem begin_same (cfg : Config μ lim α) (s : State μ lim α)
    (r : Grab.Recipient μ lim) (p : Option Point) :
    Same (beginContest cfg s r p).state s := by
  have start (o : Output μ lim α) : Same (beginContest.start cfg s r p o).state o.state := by
    unfold beginContest.start
    dsimp only
    split <;> exact ⟨rfl,rfl⟩
  unfold beginContest
  split
  · split
    · exact ⟨rfl,rfl⟩
    · have a := start (cancelContest cfg s)
      have b := cancel_same cfg s
      exact ⟨a.1.trans b.1,a.2.trans b.2⟩
  · exact start _

private theorem multiline_same (cfg : Config μ lim α) (s : State μ lim α) (e : Event)
    (o : Option Lifecycle.Owner) : Same (multilineInput cfg s e o).2.state s := by
  simp only [multilineInput,Id.run,pure]
  repeat' split
  all_goals exact ⟨rfl,rfl⟩

private theorem notify_same (cfg : Config μ lim α) (s : State μ lim α)
    (d : Grab.Delivery μ lim) : Same (notify cfg s d).state s := by
  unfold notify
  dsimp only
  repeat' split
  all_goals first
    | exact ⟨rfl,rfl⟩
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
    (delivery cfg ctx s ⟨r,.down b p⟩).state.grab =
      if allowed cfg ctx s r.target p.position then s.grab else none := by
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
      if allowed cfg ctx s r.target p.position then batch.state else none := by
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
  · exact held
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
    simp [native,batch,events,deliver,receive,still,routeEvent,RawEvent.resets,activation]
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
    (delivery cfg ctx s d).state.pointer = s.pointer := by
  unfold delivery
  dsimp only
  split
  · simp only [merge]
    rw [(notify_same ..).2,(cancel_same ..).2]
  · split
    · exact (cancel_same ..).2
    · simp only [merge]
      rw [(notify_same ..).2,(advance_same ..).2,(begin_same ..).2]
      split
      · rw [(focusAt_same ..).2]
        simp only [Id.run,pure]
        repeat' split
        all_goals rfl
      · simp only [Id.run,pure]
        repeat' split
        all_goals rfl
  · simp only [merge]
    rw [(notify_same ..).2]
    exact (advance_same ..).2
  · have same : ∀ e, (merge (advance cfg s (.event s.activation.now e))
        (notify cfg (advance cfg s (.event s.activation.now e)).state d)).state.pointer = s.pointer := by
      intro e
      simp only [merge]
      rw [(notify_same ..).2,(advance_same ..).2]
    repeat' split
    all_goals first
      | exact same _
      | exact (scroll_same ..).trans (same _)
      | exact (dragSelection_same ..).trans (same _)
  · exact (notify_same ..).2

private theorem dispatch_pointer (cfg : Config μ lim α) (ctx : Grab.Context μ lim)
    (s : State μ lim α) {start : Option Grab.Token} (batch : Grab.Batch μ lim start) :
    (dispatch cfg ctx s batch).state.pointer = s.pointer := by
  unfold dispatch
  suffices ∀ (ds : List (Grab.Delivery μ lim)) (o : Output μ lim α),
      (ds.foldl (fun out d => merge out (delivery cfg ctx out.state d)) o).state.pointer =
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
    exact either _ _ _ _ ((focusAt_same ..).2.trans (track_pointer ..))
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
    (delivery cfg ctx s d).state.grab = s.grab := by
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
      (ds.foldl (fun out d => merge out (delivery cfg ctx out.state d)) o).state.grab =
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
  simp only [native,batch,events,List.foldl_append,List.foldl_cons,List.foldl_nil,deliver]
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
    Kept (delivery cfg ctx s d).state s := by
  have adv (t : State μ lim α) (i : Arena.Input) : Kept (advance cfg t i).state t := by
    unfold advance
    split <;> exact ⟨rfl,rfl⟩
  have multi (t : State μ lim α) (e : Event) (o : Option Lifecycle.Owner) :
      Kept (multilineInput cfg t e o).2.state t := by
    simp only [multilineInput,Id.run,pure]
    repeat' split
    all_goals exact ⟨rfl,rfl⟩
  have note (t : State μ lim α) (d : Grab.Delivery μ lim) : Kept (notify cfg t d).state t := by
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
      Kept (ds.foldl (fun out d => merge out (delivery cfg ctx out.state d)) o).state o.state from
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
      rw [eq]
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

/-! ## The owner of a grab stays in the presented tree (Plan.md §4.6 H-4, §4.7 V-5) -/

-- A reaction to an event keeps the tree and the view that follows a pinch. It can end a grab, but not
-- hand it to another view.
private def Tame (a b : State μ lim α) : Prop :=
  a.root = b.root ∧ (a.grab = b.grab ∨ a.grab = none) ∧ a.pinch = b.pinch ∧
    a.stream = b.stream

private theorem Tame.rfl {a : State μ lim α} : Tame a a := ⟨Eq.refl _,.inl (Eq.refl _),Eq.refl _,Eq.refl _⟩

private theorem Tame.trans {a b c : State μ lim α} (x : Tame a b) (y : Tame b c) : Tame a c :=
  ⟨x.1.trans y.1,x.2.1.elim (fun e => y.2.1.imp e.trans e.trans) .inr,
    x.2.2.1.trans y.2.2.1,x.2.2.2.trans y.2.2.2⟩

private theorem Tame.pinch {a b : State μ lim α} (x : Tame a b) : a.pinch = b.pinch := x.2.2.1

private theorem Tame.anchored {a b : State μ lim α} (x : Tame a b) (h : b.Anchored) : a.Anchored := by
  intro g held
  rcases x.2.1 with e | e
  · rw [x.1]; exact h g (e ▸ held)
  · rw [e] at held; cases held

private theorem focusAt_tame (s : State μ lim α) (f : Focus.State) (m : Bool) (p : Option Point) :
    Tame (focusAt s f m p).state s := by
  dsimp only [focusAt]
  split <;> exact .rfl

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
  all_goals exact .rfl

private theorem notify_tame (cfg : Config μ lim α) (s : State μ lim α)
    (d : Grab.Delivery μ lim) : Tame (notify cfg s d).state s := by
  unfold notify
  dsimp only
  repeat' split
  all_goals first
    | exact .rfl
    | exact multiline_tame ..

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
  all_goals exact .rfl

private theorem delivery_tame (cfg : Config μ lim α) (ctx : Grab.Context μ lim)
    (s : State μ lim α) (d : Grab.Delivery μ lim) : Tame (delivery cfg ctx s d).state s := by
  unfold delivery
  dsimp only
  split
  · simp only [merge]
    exact (notify_tame ..).trans ((cancel_tame ..).trans .rfl)
  · split
    · exact (cancel_tame ..).trans ⟨rfl,.inr rfl,rfl,rfl⟩
    · simp only [merge]
      refine (notify_tame ..).trans ((advance_tame ..).trans ((begin_tame ..).trans ?_))
      split
      · refine (focusAt_tame ..).trans ?_
        simp only [Id.run,pure]
        repeat' split
        all_goals exact .rfl
      · simp only [Id.run,pure]
        repeat' split
        all_goals exact .rfl
  · simp only [merge]
    exact (notify_tame ..).trans (Tame.trans .rfl (advance_tame ..))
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
      Tame (ds.foldl (fun out d => merge out (delivery cfg ctx out.state d)) o).state o.state from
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
    (r : Result (TextInput lim)) : Tame (changed cfg s r).state s := by
  unfold changed
  split <;> exact .rfl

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
      · refine Tame.anchored ?_ (multi.anchored h)
        unfold physical
        repeat' split
        all_goals first
          | exact .rfl
          | exact keys_tame ..
          | exact (keys_tame ..).trans .rfl
          | exact (changed_tame ..).trans .rfl
  · repeat' split
    all_goals first
      | exact h
      | exact (multiline_tame ..).anchored h
      | exact ((changed_tame ..).trans .rfl).anchored h
  · exact h

private theorem deliver_anchored (cfg : Config μ lim α) (es : List Event) (o : Output μ lim α)
    (h : o.state.Anchored) : (es.foldl (deliver cfg) o).state.Anchored := by
  induction es generalizing o with
  | nil => exact h
  | cons e es ih =>
    refine ih _ ?_
    have one : (receive (cfg.during (o.state.activation.observe e).2) o.state e).state.Anchored := by
      simp only [receive,Id.run,pure]
      repeat' split
      all_goals exact routeEvent_anchored _ _ e h
    exact one

/-- Input keeps the owner of the grab in the presented tree. -/
theorem native_anchored (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) (raw : RawEvent)
    (h : s.Anchored) : (native cfg s now raw).state.Anchored :=
  deliver_anchored cfg _ {state := {s with activation := s.activation.tick lim now}} h

/-- The same for the loss of a pointing device. -/
theorem cancelPointer_anchored (cfg : Config μ lim α) (s : State μ lim α) (now : Instant)
    (h : s.Anchored) : (cancelPointer cfg s now).state.Anchored :=
  deliver_anchored cfg _ {state := {s with activation := s.activation.tick lim now}} h

/-- The same for the passing of time. -/
theorem clock_anchored (cfg : Config μ lim α) (s : State μ lim α) (now : Instant)
    (h : s.Anchored) : (clock cfg s now).state.Anchored := by
  have same := (advance_tame cfg {s with activation := s.activation.tick lim now}
    (.tick (s.activation.tick lim now).now)).anchored h
  unfold clock
  dsimp only
  split <;> exact same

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
    (present cfg s now root).state.root = some root ∧ (present cfg s now root).state.Anchored := by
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

private theorem deliver_follows (cfg : Config μ lim α) (es : List Event) (o : Output μ lim α) :
    let out := es.foldl (deliver cfg) o
    ∃ (ds : List (Magnify.Delivery μ lim)) (new : List (μ × Option Animation)),
      Magnify.Told (Magnify.owner o.state.pinch) ds (Magnify.owner out.state.pinch) ∧
      out.emissions = new.reverse ++ o.emissions ∧ (Magnify.messages ds).Sublist (new.map Prod.fst) := by
  induction es generalizing o with
  | nil => exact ⟨[],[],.nil _,rfl,List.nil_sublist _⟩
  | cons e es ih =>
    obtain ⟨ds,told,sub⟩ := receive_follows (cfg.during (o.state.activation.observe e).2) o.state e
    obtain ⟨rest,new,after,eq,more⟩ := ih (deliver cfg o e)
    refine ⟨ds ++ rest,(receive (cfg.during (o.state.activation.observe e).2) o.state e).emissions ++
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
  | cons e es ih => exact ih _ _ (receive_open (cfg.during _) o.state e v h)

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
    (present cfg s now root).state.pinch = (Magnify.repair ctx s.pinch).1 ∧
      (present cfg s now root).state.stream = s.stream ∧ Follows s (present cfg s now root) := by
  refine ⟨rfl,?_,_,Magnify.repair_told _ s.pinch,?_⟩
  · have shown (t : State μ lim α) (p : Option Point) (f : Focus.State) (sc : Focus.Scope) :
        (focusAt {(track cfg t p).state with scope := sc} f true).state.stream = t.stream :=
      (focusAt_tame ..).2.2.2.trans (track_tame cfg t p false false none).2.2.2
    have fresh (t : State μ lim α) (ctx : Grab.Context μ lim) :
        (refreshContest cfg ctx t).state.stream = t.stream := by
      unfold refreshContest
      split
      · rfl
      · split
        · exact (cancel_tame ..).2.2.2
        · rfl
    exact (shown ..).trans ((fresh ..).trans (dispatch_tame ..).2.2.2)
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
  · have same := (advance_tame cfg {s with activation := s.activation.tick lim now}
      (.tick (s.activation.tick lim now).now)).pinch
    unfold clock
    dsimp only
    split <;> exact same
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
            errors := o.errors } := by
        simp only [deliver,eq,mute,ledger,magnify,target,List.reverseAux_eq]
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
    (still : t.transfer = none) (typed : t.multiline = []) (field : t.editor = none)
    (down : k.down = true) (plain' : k.composition = .plain) :
    receive cfg t ⟨.key k,false⟩ = keys cfg t k := by
  have multi : multilineInput cfg t ⟨.key k,false⟩ = (false,{state := t}) := by
    simp [multilineInput,typed,Id.run,pure]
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
    (still : s.transfer = none) (typed : s.multiline = []) (field : s.editor = none)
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
  have routed : receive (cfg.during token) {s with activation := ledger} ⟨.key k,false⟩ = r :=
    key_received _ _ k still typed field down plain'
  have all : out = {
      state := {r.state with activation := (ledger.observe e).1,session := s.session,
                             stream := (Validator.run lim s.stream [.key k]).state}
      events := (Validator.run lim s.stream [.key k]).events
      emissions := ((plain (subscribed cfg.subscriptions e token)).reverseAux
        (r.emissions.reverseAux [])).reverse
      errors := (r.errors.reverseAux []).reverse } := by
    simp only [out,native,batch]
    rw [show ∀ o : Output μ lim α, (Validator.run lim s.stream [.key k]).events.foldl (deliver cfg) o =
      deliver cfg o ⟨.key k,false⟩ from fun o => by rw [events]; rfl]
    exact congrArg (fun o : Output μ lim α => ({
      state := {o.state with activation := (ledger.observe e).1,session := s.session,
                             stream := (Validator.run lim s.stream [.key k]).state}
      events := (Validator.run lim s.stream [.key k]).events
      emissions := ((plain (subscribed cfg.subscriptions e token)).reverseAux
        (o.emissions.reverseAux [])).reverse
      errors := (o.errors.reverseAux []).reverse } : Output μ lim α)) routed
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
    (still : s.transfer = none) (typed : s.multiline = []) (field : s.editor = none)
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
    (still : s.transfer = none) (typed : s.multiline = []) (field : s.editor = none)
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
    (sent : EventDispatch.emissions (EventDispatch.run r.target (.up b p true) cfg.handler) = [x]) :
    x ∈ (delivery cfg ctx s ⟨r,.up b p true⟩).emissions := by
  have still (i : Arena.Input) : advance cfg s i = {state := s} := by simp [advance,free]
  have told (t : State μ lim α) : x ∈ (notify cfg t ⟨r,.up b p true⟩).emissions := by
    unfold notify
    simp only [Grab.Delivery.calls,sent]
    split
    · exact List.mem_singleton_self _
    · split
      all_goals first
        | (rename_i other; cases other; done)
        | simp [merge]
  simp only [delivery,still,free,unclaimed,Option.isSome_none,Option.any_none,Bool.or_self,Bool.not_false,
    Bool.and_true,Option.filter_none,merge]
  exact List.mem_append_right _ (told _)

/-- The release of the button on the view that the press chose. If the grab machine reports a tap, and
no drag and no gesture recognizer has claimed the press, the tap handler answers with the message for
the token of this very release. -/
theorem native_tap (cfg : Config μ lim α) (s : State μ lim α) (now : Instant) (root : LaidOut μ lim)
    (p q : PointerEvent) (r : Grab.Recipient μ lim) (b : UInt8)
    (shown : s.root = some root) (still : s.transfer = none) (free : s.contest = none)
    (unclaimed : s.dragClaim = none) (up : p.action = .up b) (held : b ∈ s.stream.held)
    (clamped : RawEvent.clamp lim (.pointer p) = .pointer q)
    (ok : EventDispatch.soundPath r.target) (default : cfg.handler = EventDispatch.controls) (m : μ)
    (tap : r.target.handlers.onTap = some m) :
    let ctx : Grab.Context μ lim := {root,session := s.session,accept := cfg.accept}
    let e : Event := ⟨.pointer q,false⟩
    let ledger := s.activation.tick lim now
    let token := (ledger.observe e).2
    let out := native cfg s now (.pointer p)
    (Grab.step ctx s.grab ledger.now e).deliveries = [⟨r,.up b q true⟩] →
      cfg.told token r.target m ∈ out.messages ∧ out.state.activation = (ledger.observe e).1 := by
  intro ctx e ledger token out given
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
  have routed : (cfg.told token r.target m,r.target.node.source.props.tapAnimation) ∈
      (receive (cfg.during token) {s with activation := ledger} e).emissions := by
    have at' (t : State μ lim α) (hr : t.root = some root) (hg : t.grab = s.grab)
        (hs : t.session = s.session) (ha : t.activation = ledger) (hc : t.contest = none)
        (hd : t.dragClaim = none) : (cfg.told token r.target m,r.target.node.source.props.tapAnimation) ∈
          (pointer (cfg.during token) t e).emissions := by
      have here : context (cfg.during token) t = some ctx := by simp [context,hr,hs,ctx,Config.during]
      unfold pointer
      dsimp only [e]
      generalize same : track (cfg.during token) t _ _ _ _ = o
      obtain ⟨x,y,w,z,tracked⟩ : ∃ x y w z,
          o.state = {t with gate := x,pointer := y,hover := w,hoverArena := z} := by
        rw [← same]
        simp only [track,here]
        obtain ⟨_,_,h⟩ := hover_state (cfg.during token) _ _ _ _ _
        exact ⟨_,_,_,_,h⟩
      obtain ⟨_,_,_,_⟩ := o
      cases tracked
      have there : context (cfg.during token)
        {t with gate := x,pointer := y,hover := w,hoverArena := z} = some ctx := here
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
        (during_tap cfg token r.target ok default b q m tap)
    simp only [receive,still,Option.isNone_none,↓reduceIte,Id.run,pure,routeEvent,e,RawEvent.resets,
      Bool.false_eq_true]
    exact at' _ shown rfl rfl rfl free unclaimed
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
        errors := r.errors.reverseAux o.errors } : Output μ lim α))
      (receive (c.during (o.state.activation.observe e).2) o.state e)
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
    emissions := o.emissions.reverse, errors := o.errors.reverse }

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

end LeanGtk.Route

namespace LeanGtk

/-- A captured pointer remains pressed visually only while it is over its owner. -/
def ControlInput.ofRoute {μ α : Type} {lim : Limits} (s : Route.State μ lim α) : ControlInput :=
  let hovered := s.hover.map (·.target.id)
  let held := s.grab.map (·.recipient.target.id)
  { hovered, pressed := if held == hovered then held else none
    focused := s.focus, keyboard := s.keyboard.map Prod.fst
    selection := s.editor.map (fun ed => (ed.input.buffer.anchor,ed.input.buffer.caret))
    editors := s.multiline.map fun (owner,ed) => (owner.id,Route.visual ed) }

end LeanGtk
