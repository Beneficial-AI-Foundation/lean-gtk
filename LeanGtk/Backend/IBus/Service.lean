import LeanGtk.Backend.IBus.Wire
import LeanGtk.Backend.DBus.Pump
import LeanGtk.App.WindowRoster
import LeanGtk.Event.TextInput
import LeanGtk.A11y.Roles

/-! # Ordered IBus filtering (Plan.md §3.7, §4.6 H-10, §4.9 X-6, §4.10)

Use a dedicated authenticated pump. Issue a fresh increasing generation on
each change of active window, text focus, eligibility or editor lifetime.
Bypass this service entirely when Target.ofEditor returns none. Keep original
native inputs locally, indexed by the same generation and an increasing key
ID. Dispatch one Input per application turn, and schedule timeout for each
held key. On owner loss or a transport failure, use local input until the
next connection. Recheck the live ticket immediately before every delivery.

Only one ProcessKeyEvent can be outstanding. An engine can emit text before
its reply. Commit signals are delivered individually, in wire order. An
explicitly forwarded key is synthetic and must bypass the filter and any
user activation path. No text, selection or surrounding data travels from
the editor to the daemon.
-/
namespace LeanGtk.IBus.Service
open DBus WindowRoster

/-- A public, editable target. No editor contents or handler are retained. -/
structure Target where
  private mk ::
  owner : Owner
  node : NodeId
  deriving DecidableEq, Repr

/-- Check both the actual input buffer and the current node. Never invoke
the secret initializer. The caller supplies only the live focused editor. -/
def Target.ofEditor {μ : Type} {lim : Limits} (owner : Owner) (node : Retained μ)
    (input : TextInput lim) : Option Target := do
  guard (!input.secret && node.handlers.secretInput.isNone && node.handlers.onChange.isSome &&
    !node.props.hidden && !node.props.disabled && A11y.roleOf node == .textField)
  return ⟨owner,node.id⟩

/-- Even an immediate refocus of the same NodeId has a different generation. -/
structure Ticket where
  generation : Nat
  target : Target
  deriving DecidableEq, Repr

/-- Submit only eligible keys. A timeout for an already released key is inert. -/
inductive Input where
  | focus (generation : Nat) (target : Option Target)
  | key (ticket : Ticket) (id : Nat) (event : IBus.Wire.Key)
  | timeout (ticket : Ticket) (id : Nat)
  deriving DecidableEq, Repr

/-- Resolve host-held native input once, independently of text generation. -/
inductive Outcome where
  | handled | fallback | discarded
  deriving DecidableEq, Repr

/-- Discard stale output. A discarded key only releases the host slot.
Clear a retired editor's composition locally on focus loss. -/
inductive Output where
  | key (ticket : Ticket) (id : Nat) (outcome : Outcome)
  | text (ticket : Ticket) (event : TextEvent)
  | forward (ticket : Ticket) (event : IBus.Wire.Key)
  deriving DecidableEq, Repr

/-- Always release the host slot, even if a focus barrier has overtaken its
answer. Text and synthetic key events may never cross that barrier. -/
def Output.forFocus (current : Option Ticket) : Output → Option Output
  | .key t n o => some (.key t n (if current == some t then o else .discarded))
  | .text t e => if current == some t then some (.text t e) else none
  | .forward t e => if current == some t then some (.forward t e) else none

private structure Held where
  id : Nat
  event : IBus.Wire.Key

private inductive Wait where
  | watch
  | resolve
  | subscribe (rule : Session.Rule) (remaining : List Session.Rule)
  | create (ticket : Ticket)
  | caps | focusIn | key

/-- One pump connection. All held keys belong to the current ticket. The
private state owns at most one live context and one tracked D-Bus request. -/
structure State (lim : Limits) where
  private mk ::
  private client : String
  private peer : Option String := none
  private pending : Option Wait := none
  private serial : UInt32 := 0
  private context : Option IBus.Wire.Context := none
  private lastPath : Nat := 0
  private ready : Bool := false
  private generation : Nat := 0
  focus : Option Ticket := none
  private keys : Array Held := #[]
  private lastKey : Option Nat := none
  private composition : Option IBus.Wire.Composition := none
  private forwarded : Bool := false
  private committed : Bool := false
  disabled : Bool := false
  private few : keys.size ≤ lim.eventQueue := by simp

variable {lim : Limits}

/-- Count both submitted and queued keys. -/
def State.held (s : State lim) := s.keys.size

/-- No more keys wait for the engine than the limit allows. -/
theorem State.held_le (s : State lim) : s.held ≤ lim.eventQueue := s.few

/-- Active request serial, available after Pump has accepted its send. -/
def State.outstanding (s : State lim) : Option UInt32 :=
  if s.pending.isSome && s.serial != 0 then some s.serial else none

/-- Commit commands and deliver outputs only after this pump turn succeeds. -/
abbrev Decision (lim : Limits) := Pump.Decision (State lim) Output

private def track : UInt32 := 0x49425553
private def watch : Session.Rule :=
  ⟨Client.bus,Client.bus,"NameOwnerChanged",some "/org/freedesktop/DBus","sss"⟩

-- Match the pinned peer once per connection. Context.signal additionally
-- checks the exact current path. Avoid accumulating rules per focus change.
private def rules (owner : String) : List Session.Rule :=
  [("CommitText","v"),("UpdatePreeditText","vub"),("UpdatePreeditTextWithMode","vubu"),
   ("HidePreeditText",""),("ShowPreeditText",""),("ForwardKeyEvent","uuu")].map fun (name,tag) =>
    ⟨owner,IBus.Wire.inputContext,name,none,tag⟩

private def Decision.send (d : Decision lim) (op : Wait) (r : Pump.Request) : Decision lim :=
  {d with
    model := {d.model with pending := some op,serial := 0},
    commands := d.commands.push (.send track r)}

private def Decision.untracked (d : Decision lim) (c : IBus.Wire.Context)
    (op : IBus.Wire.Request) : Result (Decision lim) := do
  let call ← c.call op
  return {d with commands := d.commands.push (.send 0 (.call {call with noReply := true}))}

private def Decision.retire (d : Decision lim) : Result (Decision lim) := do
  let some c := d.model.context | return d
  let d ← d.untracked c .focusOut
  let d ← d.untracked c .destroy
  return {d with model := {d.model with context := none}}

/-- Correlate only the tracked request. Destroy and FocusOut are one-way. -/
def State.issued (s : State lim) (tag serial : UInt32) : State lim :=
  if tag == track && s.pending.isSome && s.serial == 0 then {s with serial} else s

private def State.finish (s : State lim) (discard : Bool) : Array Output := Id.run do
  let some t := s.focus | return #[]
  let mut out := #[]
  if s.composition.isSome then out := out.push (.text t .cancel)
  for k in s.keys, i in [:s.keys.size] do
    let outcome := if discard then Outcome.discarded
      else if i == 0 && (s.forwarded || s.committed) then .handled else .fallback
    out := out.push (.key t k.id outcome)
  return out

/-- Local fallback on EOF. Do not replay an ambiguous key which already
produced a commit or matching forwarded event. -/
def State.disconnected (s : State lim) : Array Output := s.finish false

private def State.clear (s : State lim) : State lim :=
  {s with keys := #[],few := Nat.zero_le _,composition := none,committed := false,forwarded := false}

private def State.done (s : State lim) : State lim := {s with pending := none,serial := 0}

private def State.cancel (s : State lim) : Decision lim :=
  let commands := match s.pending with
    | some .key | some .caps | some .focusIn | some (.create _) =>
      if s.serial != 0 then #[Pump.Command.cancel s.serial] else #[]
    | _ => #[]
  {model := s.done,commands}

private def State.stop (s : State lim) (retire := true) : Result (Decision lim) := do
  let d := s.cancel
  let d ← if retire then d.retire else pure d
  return {d with messages := s.disconnected,model := {
    d.model.clear with disabled := true,peer := none,context := none,ready := false}}

private def Decision.next (d : Decision lim) : Result (Decision lim) := do
  let s := d.model
  if !s.ready || s.pending.isSome || s.disabled then return d
  let some t := s.focus | return d
  let some peer := s.peer | return d
  let some c := s.context
    | return d.send (.create t) (.call (← IBus.Wire.create lim peer s.client))
  let some first := s.keys[0]? | return d
  return d.send .key (.call (← c.call (.key first.event)))

/-- Install the owner watch before resolving the service. The seven
subscriptions must fit the connection budget. -/
def start (lim : Limits) (client : String) : Result (Decision lim) := do
  lim.check .eventQueue 7
  lim.check .paragraphBytes client.utf8ByteSize
  if client.isEmpty || client.contains '\x00' then throw (.invalidArgument "IBus client name")
  let d : Decision lim := {model := {client}}
  return d.send .watch (.subscribe watch)

private def State.refocus (s : State lim) (generation : Nat) (target : Option Target) :
    Result (Decision lim) := do
  if generation ≤ s.generation then return {model := s}
  -- Never abandon an in-flight creation on a still-live connection. Its
  -- reply identifies the object to destroy before the next creation.
  let d := match s.pending with
    | some .key | some .caps | some .focusIn => s.cancel
    | _ => {model := s}
  let d ← d.retire
  let model := {d.model.clear with generation,focus := target.map (Ticket.mk generation),lastKey := none}
  Decision.next {d with model,messages := s.finish true}

/-- Process a host event. Start generations at one. Bound queued keys so
a disconnect can always return a cancellation and every affected key. -/
def State.application (s : State lim) (input : Input) : Result (Decision lim) := do
  match input with
  | .focus g target => s.refocus g target
  | .timeout t id =>
    if s.focus == some t && s.keys.any (·.id == id) then s.stop else return {model := s}
  | .key t id event =>
    if s.focus != some t then return {model := s,messages := #[.key t id .discarded]}
    if s.lastKey.any (· ≥ id) then return {model := s}
    let s := {s with lastKey := some id}
    if s.disabled then return {model := s,messages := #[.key t id .fallback]}
    if full : s.keys.size + 3 > lim.eventQueue || event.state &&& 0x5f001fff != event.state then
      let d ← s.stop
      return {d with messages := d.messages.push (.key t id .fallback)}
    else
      let few := by
        simp only [Bool.or_eq_true,decide_eq_true_eq,not_or] at full
        rw [Array.size_push]; exact Nat.le_of_succ_le (Nat.le_of_succ_le (Nat.le_of_not_gt full.1))
      Decision.next {model := {s with keys := s.keys.push ⟨id,event⟩,few}}

private def State.subscribe (s : State lim) (xs : List Session.Rule) : Result (Decision lim) := do
  let r::rest := xs | return ← Decision.next {model := {s with ready := true}}
  let d : Decision lim := {model := s}
  return d.send (.subscribe r rest) (.subscribe r)

private def State.returned (s : State lim) (wait : Wait) (serial : UInt32)
    (m : DBus.Wire.Message) : Result (Decision lim) := do
  let d : Decision lim := {model := s}
  if let .create issued := wait then
    let some owner := s.peer | return ← s.stop
    let .ok c := IBus.Wire.created lim owner serial m | return ← s.stop
    -- IBus allocates InputContext_%d with ++id. Never permit path reuse.
    let some n := (c.path.splitOn "_").getLast?.bind (Decimal.nat? 0x7fffffff) | return ← s.stop
    if n ≤ s.lastPath then return ← s.stop
    let d : Decision lim := {d with model := {s with lastPath := n}}
    if s.focus != some issued then return ← (← d.untracked c .destroy).next
    let d : Decision lim := {d with model := {d.model with context := some c}}
    return d.send .caps (.call (← c.call .setCapabilities))
  let some c := s.context | return ← s.stop
  match wait with
  | .caps | .focusIn =>
    unless (c.acknowledged serial m).isOk do return ← s.stop
    if wait matches .caps then return d.send .focusIn (.call (← c.call .focusIn))
    d.next
  | .key =>
    let some t := s.focus | return ← s.stop
    let some first := s.keys[0]? | return ← s.stop
    let .ok handled := c.handled serial m | return ← s.stop
    let few := by rw [Array.size_extract]; have := s.few; omega
    let model := {s with keys := s.keys.extract 1 s.keys.size,few,forwarded := false,committed := false}
    let outcome := if handled || s.forwarded then Outcome.handled else .fallback
    Decision.next {model,messages := #[.key t first.id outcome]}
  | _ => s.stop

private def State.signal (s : State lim) (sender : String) (m : DBus.Wire.Message) :
    Result (Decision lim) := do
  let idle : Decision lim := {model := s}
  if watch.accepts sender m then
    if let [.atom (.string name),.atom (.string old),.atom (.string fresh)] := m.body then
      if name == IBus.Wire.service && s.peer == some old && old != fresh then
        return ← s.stop false
    return idle
  let some t := s.focus | return idle
  let some c := s.context | return idle
  if c.owner != sender || (s.pending matches some .caps) then return idle
  let .ok signal := c.signal lim m | return ← s.stop
  let some ev := signal | return idle
  match ev with
  | .commit v =>
    let committed := s.pending matches some .key
    return {model := {s with composition := none,committed},messages := #[.text t (.commit v.text)]}
  | .update p =>
    let e := if p.visible then TextEvent.preedit p.value.text p.cursor.toNat else .cancel
    return {model := {s with composition := some p},messages := #[.text t e]}
  | .hidePreedit =>
    let some p := s.composition | return idle
    return {model := {s with composition := some {p with visible := false}},messages := #[.text t .cancel]}
  | .showPreedit =>
    let some p := s.composition | return idle
    return {
      model := {s with composition := some {p with visible := true}},
      messages := #[.text t (.preedit p.value.text p.cursor.toNat)]}
  | .forward k =>
    let same := (s.pending matches some .key) && s.keys[0]?.any fun h =>
      h.event.symbol == k.symbol && h.event.code == k.code && h.event.release == k.release
    return {model := {s with forwarded := s.forwarded || same},messages := #[.forward t k]}

/-- Only pass authenticated Session events. Control replies are correlated
by Session. Ordinary calls additionally check the message serial and sender.
Old replies, foreign signals and old context paths are inert. -/
def State.receive (s : State lim) (ev : Session.Event) : Result (Decision lim) := do
  let idle : Decision lim := {model := s}
  if s.disabled then return idle
  if let .signal sender m := ev then return ← s.signal sender m
  let some wait := s.pending | return idle
  let some serial := s.outstanding | return idle
  let cleared := s.done
  match ev,wait with
  | .changed i rule true,.watch =>
    if i != serial || rule != watch then return idle
    return Decision.send {model := cleared} .resolve (.resolve IBus.Wire.service)
  | .owner i name peer,.resolve =>
    if i != serial || name != IBus.Wire.service then return idle
    unless DBus.Wire.validUniqueName peer do return ← cleared.stop
    State.subscribe {cleared with peer := some peer} (rules peer)
  | .changed i actual true,.subscribe rule remaining =>
    if i != serial || actual != rule then return idle
    cleared.subscribe remaining
  | .returned i m,_ =>
    if i != serial then return idle
    cleared.returned wait i m
  | .failed i _,_ =>
    if i != serial then return idle
    cleared.stop
  | _,_ => return idle

/-- Connect these callbacks to one authenticated bus. On disconnection
release held keys locally and start a new model only with a new connection. -/
def config (lim : Limits) (address : DBus.Address) (client : String) :
    Pump.Config (State lim) Input Output where
  address
  initial := {client}
  startup _ _ := start lim client
  issued := State.issued
  receive := State.receive
  application := State.application
  disconnected := State.disconnected

/-! ## What a signal can do (Plan.md §4.10 B-6, §4.6 H-10; docs/readers-ibus.md)

The fields of the state are private, so their meaning is given here and the statements use it. -/

/-- The context that the service uses now. -/
def State.Talks (s : State lim) (c : IBus.Wire.Context) : Prop := s.context = some c

/-- The last composition that the engine sent for the field of now. -/
def State.Shown (s : State lim) (p : IBus.Wire.Composition) : Prop := s.composition = some p

/-- The context exists, and the daemon has not yet confirmed what the client can do. -/
def State.Settling (s : State lim) : Prop := (s.pending matches some .caps) = true

/-- The notice of the bus that a name has another owner. -/
def OwnerNotice (sender : String) (m : DBus.Wire.Message) : Prop := watch.accepts sender m = true

/-- This output brings text or a key of the engine. The others only end a composition or give a held key back. -/
def Output.Says : Output → Prop
  | .key .. | .text _ .cancel => False
  | .text .. | .forward .. => True

/-- What an accepted signal gives to the field with this ticket. -/
def State.outputs (s : State lim) (t : Ticket) : IBus.Wire.Signal → Array Output
  | .commit v => #[.text t (.commit v.text)]
  | .update p => #[.text t (if p.visible then .preedit p.value.text p.cursor.toNat else .cancel)]
  | .hidePreedit => match s.composition with
    | some _ => #[.text t .cancel]
    | none => #[]
  | .showPreedit => match s.composition with
    | some p => #[.text t (.preedit p.value.text p.cursor.toNat)]
    | none => #[]
  | .forward k => #[.forward t k]

/-- The composition after an accepted signal. -/
def State.composed (s : State lim) : IBus.Wire.Signal → Option IBus.Wire.Composition
  | .commit _ => none
  | .update p => some p
  | .hidePreedit => s.composition.map ({· with visible := false})
  | .showPreedit => s.composition.map ({· with visible := true})
  | .forward _ => s.composition

/-- Messages of this array say nothing for the engine. -/
def Mute (out : Array Output) : Prop := ∀ o ∈ out, ¬ o.Says

private theorem mute_empty : Mute #[] := fun _ h => by simp at h

private theorem mute_push {out : Array Output} {o : Output} (h : Mute out) (q : ¬ o.Says) : Mute (out.push o) := by
  intro x m
  rcases Array.mem_push.mp m with m | rfl
  · exact h x m
  · exact q

private theorem mute_one {o : Output} (q : ¬ o.Says) : Mute #[o] := mute_push mute_empty q

private def Ended {β : Type} (P : β → Prop) : ForInStep β → Prop
  | .yield b | .done b => P b

private theorem loop_keeps {α β : Type} {P : β → Prop} {f : α → β → Id (ForInStep β)} (xs : List α) (b : β)
    (start : P b) (round : ∀ a b, P b → Ended P (f a b)) :
    P (forIn (m := Id) xs b f) := by
  induction xs generalizing b with
  | nil => exact start
  | cons x xs ih =>
    rw [List.forIn_cons]
    have := round x b start
    simp only [bind]
    cases h : f x b with
    | yield c => rw [h] at this; exact ih c this
    | done c => rw [h] at this; exact this

private theorem finish_mute (s : State lim) (discard : Bool) : Mute (s.finish discard) := by
  unfold State.finish
  simp only [Id.run,pure]
  split
  · rename_i t _
    have loop {σ : Type} (first : Array Output × σ) (h : Mute first.1)
        (f : Held → Array Output × σ → Id (ForInStep (Array Output × σ)))
        (round : ∀ k r, Mute r.1 → Ended (fun r => Mute r.1) (f k r)) :
        Mute (forIn (m := Id) s.keys first f).1 := by
      rw [← Array.forIn_toList]
      exact loop_keeps (P := fun r : Array Output × σ => Mute r.1) _ _ h round
    split
    all_goals
      refine loop _ ?_ _ fun k r q => ?_
      · first | exact mute_empty | exact mute_push mute_empty (o := .text t .cancel) fun h => h
      · cases Std.Stream.next? r.2 with
        | none => exact q
        | some x => exact mute_push q fun h => h
  · exact mute_empty

/-- The end of a connection brings no text. -/
theorem State.disconnected_mute (s : State lim) : Mute s.disconnected := finish_mute s false

private theorem untracked_ok (d : Decision lim) (c : IBus.Wire.Context) (op : IBus.Wire.Request)
    (plain : op = .focusOut ∨ op = .destroy) : ∃ e, Decision.untracked d c op = .ok e ∧
      e.model = d.model ∧ e.messages = d.messages := by
  rcases plain with rfl | rfl <;> exact ⟨_,rfl,rfl,rfl⟩

private theorem retire_ok (d : Decision lim) : ∃ e, Decision.retire d = .ok e ∧
    e.model = {d.model with context := none} ∧ e.messages = d.messages := by
  unfold Decision.retire
  cases h : d.model.context with
  | none =>
    refine ⟨d,rfl,?_,rfl⟩
    cases d; rename_i model _ _; cases model; cases h; rfl
  | some c =>
    obtain ⟨e,ok,model,msgs⟩ := untracked_ok d c .focusOut (.inl rfl)
    obtain ⟨e',ok',model',msgs'⟩ := untracked_ok e c .destroy (.inr rfl)
    refine ⟨{e' with model := {e'.model with context := none}},?_,?_,msgs'.trans msgs⟩
    · simp only [bind,Except.bind,ok,ok',pure,Except.pure]
    · rw [model',model]

/-- The service is over for this connection: nothing is held, shown or bound any more. -/
structure State.Over (s : State lim) : Prop where
  disabled : s.disabled = true
  held : s.held = 0
  context : ∀ c, ¬ s.Talks c
  shown : ∀ p, ¬ s.Shown p

private theorem stop_ok (s : State lim) (retire : Bool) : ∃ d, s.stop retire = .ok d ∧
    d.messages = s.disconnected ∧ d.model.Over := by
  unfold State.stop
  cases retire with
  | true =>
    obtain ⟨e,ok,_,_⟩ := retire_ok s.cancel
    simp only [bind,Except.bind,pure,Except.pure,↓reduceIte,ok]
    exact ⟨_,rfl,rfl,rfl,rfl,fun _ h => (nomatch h),fun _ h => (nomatch h)⟩
  | false => exact ⟨_,rfl,rfl,rfl,rfl,fun _ h => (nomatch h),fun _ h => (nomatch h)⟩

private theorem stop_mute {s : State lim} {retire : Bool} {d : Decision lim} (ok : s.stop retire = .ok d) :
    Mute d.messages := by
  obtain ⟨e,h,msgs,_⟩ := stop_ok s retire
  cases h.symm.trans ok
  rw [msgs]; exact s.disconnected_mute

private theorem next_messages {d e : Decision lim} (ok : Decision.next d = .ok e) : e.messages = d.messages := by
  simp only [Decision.next,Decision.send,bind,Except.bind,pure,Except.pure] at ok
  repeat' first | contradiction | split at ok
  all_goals cases ok; rfl

private theorem untracked_messages {d e : Decision lim} {c : IBus.Wire.Context} {op : IBus.Wire.Request}
    (ok : Decision.untracked d c op = .ok e) : e.messages = d.messages := by
  simp only [Decision.untracked,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> cases ok
  rfl

private theorem next_mute {s : State lim} {msgs : Array Output} {d : Decision lim} (h : Mute msgs)
    (ok : Decision.next {model := s,messages := msgs} = .ok d) : Mute d.messages := by
  rw [next_messages ok]; exact h

private theorem subscribe_mute {s : State lim} {xs : List Session.Rule} {d : Decision lim}
    (ok : s.subscribe xs = .ok d) : Mute d.messages := by
  unfold State.subscribe at ok
  split at ok
  · cases ok; exact mute_empty
  · exact next_mute mute_empty ok

private theorem returned_mute {s : State lim} {wait : Wait} {serial : UInt32} {m : DBus.Wire.Message}
    {d : Decision lim} (ok : s.returned wait serial m = .ok d) : Mute d.messages := by
  simp only [State.returned,bind,Except.bind,pure,Except.pure] at ok
  repeat' first | contradiction | split at ok
  all_goals first
    | exact stop_mute ok
    | (cases ok; exact mute_empty)
    | (rw [next_messages ok]
       first
        | exact mute_empty
        | exact mute_one fun h => h
        | (rw [untracked_messages (by assumption)]; exact mute_empty))

/-- The step of an accepted signal. The held keys, the context and the field stay. -/
private def State.answer (s : State lim) (t : Ticket) (e : IBus.Wire.Signal) : Decision lim :=
  let model := match e with
    | .commit _ => {s with composition := none,committed := s.pending matches some .key}
    | .forward k => {s with forwarded := s.forwarded || ((s.pending matches some .key) && s.keys[0]?.any fun h =>
        h.event.symbol == k.symbol && h.event.code == k.code && h.event.release == k.release)}
    | e => {s with composition := s.composed e}
  {model,messages := s.outputs t e}

/-- Everything that decides whether a signal is for the field of now. -/
def State.Hears (s : State lim) (t : Ticket) (c : IBus.Wire.Context) (sender : String) : Prop :=
  s.disabled = false ∧ s.focus = some t ∧ s.Talks c ∧ ¬ s.Settling ∧ c.owner = sender

private theorem hears_signal {s : State lim} {t : Ticket} {c : IBus.Wire.Context} {sender : String}
    {m : DBus.Wire.Message} (h : s.Hears t c sender) (other : ¬ OwnerNotice sender m) :
    s.receive (.signal sender m) = match c.signal lim m with
      | .error _ => s.stop
      | .ok none => .ok {model := s}
      | .ok (some e) => .ok (s.answer t e) := by
  obtain ⟨client,peer,pending,serial,context,last,ready,generation,focus,keys,lastKey,comp,forwarded,
    committed,disabled⟩ := s
  obtain ⟨on,here,talks,settled,rfl⟩ := h
  cases on; cases here; cases talks
  have quiet : watch.accepts c.owner m = false := Bool.eq_false_iff.mpr other
  rcases pending with _ | w
  case' some => cases w
  case some.caps => exact (settled rfl).elim
  all_goals
    simp only [State.receive,State.signal,quiet,bne_self_eq_false,Bool.or_self,Bool.false_eq_true,
      ↓reduceIte,pure,Except.pure]
    cases read : c.signal lim m with
    | error => rfl
    | ok found =>
      cases found with
      | none => rfl
      | some e => cases e <;> first | rfl | (cases comp <;> rfl)

/-- Only an accepted signal of the context of now brings text or a key of the engine. -/
theorem State.receive_says {s : State lim} {ev : Session.Event} {d : Decision lim}
    (ok : s.receive ev = .ok d) (loud : ¬ Mute d.messages) :
    ∃ sender m t c e, ev = .signal sender m ∧ s.Hears t c sender ∧ ¬ OwnerNotice sender m ∧
      c.signal lim m = .ok (some e) ∧ d.messages = s.outputs t e := by
  by_cases on : s.disabled = true
  · simp only [State.receive,on,↓reduceIte,pure,Except.pure] at ok
    cases ok; exact (loud mute_empty).elim
  have on := Bool.eq_false_iff.mpr on
  cases ev with
  | signal sender m =>
    by_cases notice : OwnerNotice sender m
    · unfold OwnerNotice at notice
      simp only [State.receive,on,State.signal,notice,↓reduceIte,pure,Except.pure,
        Bool.false_eq_true] at ok
      refine (loud ?_).elim
      repeat' first | contradiction | split at ok
      all_goals first | exact stop_mute ok | (cases ok; exact mute_empty)
    have quiet := Bool.eq_false_iff.mpr notice
    cases focus : s.focus with
    | none =>
      simp only [State.receive,on,State.signal,quiet,focus,Bool.false_eq_true,↓reduceIte,pure,
        Except.pure] at ok
      cases ok; exact (loud mute_empty).elim
    | some t =>
    cases talks : s.context with
    | none =>
      simp only [State.receive,on,State.signal,quiet,focus,talks,Bool.false_eq_true,↓reduceIte,
        pure,Except.pure] at ok
      cases ok; exact (loud mute_empty).elim
    | some c =>
    by_cases far : (c.owner != sender || (s.pending matches some .caps)) = true
    · simp only [State.receive,on,State.signal,quiet,focus,talks,far,Bool.false_eq_true,↓reduceIte,
        pure,Except.pure] at ok
      cases ok; exact (loud mute_empty).elim
    simp only [Bool.or_eq_true,bne_iff_ne,ne_eq,not_or,Decidable.not_not] at far
    have hears : s.Hears t c sender := ⟨on,focus,talks,far.2,far.1⟩
    rw [hears_signal hears notice] at ok
    cases read : c.signal lim m with
    | error => rw [read] at ok; exact (loud (stop_mute ok)).elim
    | ok found =>
      rw [read] at ok
      cases found with
      | none => cases ok; exact (loud mute_empty).elim
      | some e => cases ok; exact ⟨sender,m,t,c,e,rfl,hears,notice,read,rfl⟩
  | _ =>
    refine (loud ?_).elim
    simp only [State.receive,on,Bool.false_eq_true,↓reduceIte,pure,Except.pure] at ok
    repeat' first | contradiction | split at ok
    all_goals first
      | exact stop_mute ok
      | exact subscribe_mute ok
      | exact returned_mute ok
      | (cases ok; exact mute_empty)

/-- A signal that is not for the field of now, or that says nothing, changes nothing at all. -/
theorem State.receive_other {s : State lim} {sender : String} {m : DBus.Wire.Message}
    (other : ¬ OwnerNotice sender m)
    (h : (∀ t c, ¬ s.Hears t c sender) ∨ ∃ t c, s.Hears t c sender ∧ c.signal lim m = .ok none) :
    s.receive (.signal sender m) = .ok {model := s} := by
  rcases h with deaf | ⟨t,c,hears,none_⟩
  · have quiet : watch.accepts sender m = false := Bool.eq_false_iff.mpr other
    by_cases on : s.disabled = true
    · simp only [State.receive,on,↓reduceIte,pure,Except.pure]
    have on := Bool.eq_false_iff.mpr on
    simp only [State.receive,on,State.signal,quiet,Bool.false_eq_true,↓reduceIte,pure,Except.pure]
    cases focus : s.focus with
    | none => rfl
    | some t =>
    cases talks : s.context with
    | none => rfl
    | some c =>
    have far : (c.owner != sender || (s.pending matches some .caps)) = true := by
      cases h : (c.owner != sender || (s.pending matches some .caps)) with
      | true => rfl
      | false =>
        simp only [Bool.or_eq_false_iff,bne_eq_false_iff_eq] at h
        exact (deaf t c ⟨on,focus,talks,Bool.eq_false_iff.mp h.2,h.1⟩).elim
    simp only [far,↓reduceIte]
  · rw [hears_signal hears other,none_]

/-- A signal of the context of now that is not well-formed ends the service for this connection: the held
keys go back to the application, a composition is cancelled, and nothing is left of the engine. -/
theorem State.receive_malformed {s : State lim} {t : Ticket} {c : IBus.Wire.Context} {sender : String}
    {m : DBus.Wire.Message} {e : Error} (h : s.Hears t c sender) (other : ¬ OwnerNotice sender m)
    (bad : c.signal lim m = .error e) :
    ∃ d, s.receive (.signal sender m) = .ok d ∧ d.messages = s.disconnected ∧ d.model.Over := by
  rw [hears_signal h other,bad]
  exact stop_ok s true

/-- An accepted signal gives its outputs to the field of now. The field, the context and the number of held keys stay, and
no command goes to the daemon. -/
theorem State.receive_accepted {s : State lim} {t : Ticket} {c : IBus.Wire.Context} {sender : String}
    {m : DBus.Wire.Message} {e : IBus.Wire.Signal} (h : s.Hears t c sender) (other : ¬ OwnerNotice sender m)
    (good : c.signal lim m = .ok (some e)) :
    ∃ d, s.receive (.signal sender m) = .ok d ∧ d.messages = s.outputs t e ∧ d.commands = #[] ∧
      d.model.Hears t c sender ∧ d.model.held = s.held ∧ ∀ p, d.model.Shown p ↔ s.composed e = some p := by
  refine ⟨s.answer t e,by rw [hears_signal h other,good],rfl,rfl,?_,?_,fun p => ?_⟩
  all_goals cases e <;> first | exact h | rfl | exact Iff.rfl

/-- Nothing that arrives after the end has an effect. -/
theorem State.Over.receive {s : State lim} (h : s.Over) (ev : Session.Event) : s.receive ev = .ok {model := s} := by
  simp only [State.receive,h.disabled,↓reduceIte,pure,Except.pure]

/-- A step of the application never brings text or keys of the engine. -/
theorem State.application_mute {s : State lim} {i : Input} {d : Decision lim} (ok : s.application i = .ok d) :
    Mute d.messages := by
  cases i with
  | focus g target =>
    simp only [State.application,State.refocus,bind,Except.bind,pure,Except.pure] at ok
    split at ok
    · cases ok; exact mute_empty
    split at ok <;> try contradiction
    rw [next_messages ok]; exact finish_mute s true
  | timeout t id =>
    simp only [State.application,pure,Except.pure] at ok
    split at ok
    · exact stop_mute ok
    · cases ok; exact mute_empty
  | key t id event =>
    simp only [State.application,bind,Except.bind,pure,Except.pure] at ok
    repeat' first | contradiction | split at ok
    all_goals first
      | (cases ok; first
          | exact mute_empty
          | exact mute_one fun h => h
          | exact mute_push (stop_mute (by assumption)) fun h => h)
      | exact next_mute mute_empty ok

/-- The first step of a connection brings nothing either. -/
theorem start_mute {client : String} {d : Decision lim} (ok : start lim client = .ok d) : Mute d.messages := by
  simp only [start,bind,Except.bind,pure,Except.pure] at ok
  repeat' first | contradiction | split at ok
  all_goals cases ok; exact mute_empty

/-- The composition that is remembered came from a signal that held the limits. -/
def State.Good (s : State lim) : Prop := ∀ p, s.Shown p → IBus.Wire.Signal.Fits lim (.update p)

private theorem good_none {s : State lim} (h : s.composition = none) : s.Good := by
  intro p shown
  unfold State.Shown at shown
  rw [h] at shown; contradiction

private theorem good_same {s t : State lim} (h : s.Good) (e : t.composition = s.composition) : t.Good := by
  intro p shown
  exact h p (e.symm.trans shown)

private theorem next_good {d e : Decision lim} (h : d.model.Good) (ok : Decision.next d = .ok e) : e.model.Good := by
  simp only [Decision.next,Decision.send,bind,Except.bind,pure,Except.pure] at ok
  repeat' first | contradiction | split at ok
  all_goals cases ok; exact good_same h rfl

private theorem stop_good {s : State lim} {retire : Bool} {d : Decision lim} (ok : s.stop retire = .ok d) :
    d.model.Good := by
  obtain ⟨e,h,_,over⟩ := stop_ok s retire
  cases h.symm.trans ok
  exact fun p shown => (over.shown p shown).elim

private theorem untracked_model {d e : Decision lim} {c : IBus.Wire.Context} {op : IBus.Wire.Request}
    (ok : Decision.untracked d c op = .ok e) : e.model = d.model := by
  simp only [Decision.untracked,bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> cases ok
  rfl

private theorem returned_good {s : State lim} {wait : Wait} {serial : UInt32} {m : DBus.Wire.Message}
    {d : Decision lim} (h : s.Good) (ok : s.returned wait serial m = .ok d) : d.model.Good := by
  simp only [State.returned,bind,Except.bind,pure,Except.pure] at ok
  repeat' first | contradiction | split at ok
  all_goals first
    | exact stop_good ok
    | (cases ok; exact good_same h rfl)
    | exact next_good (good_same h rfl) ok
    | exact next_good (by rw [untracked_model (by assumption)]; exact good_same h rfl) ok

/-- Every event keeps it. -/
theorem State.Good.receive {s : State lim} {ev : Session.Event} {d : Decision lim} (h : s.Good)
    (ok : s.receive ev = .ok d) : d.model.Good := by
  by_cases on : s.disabled = true
  · simp only [State.receive,on,↓reduceIte,pure,Except.pure] at ok
    cases ok; exact h
  have on := Bool.eq_false_iff.mpr on
  cases ev with
  | signal sender m =>
    by_cases notice : OwnerNotice sender m
    · unfold OwnerNotice at notice
      simp only [State.receive,on,State.signal,notice,↓reduceIte,pure,Except.pure,Bool.false_eq_true] at ok
      repeat' first | contradiction | split at ok
      all_goals first | exact stop_good ok | (cases ok; exact h)
    by_cases hears : ∃ t c, s.Hears t c sender
    · obtain ⟨t,c,hears⟩ := hears
      cases read : c.signal lim m with
      | error => rw [hears_signal hears notice,read] at ok; exact stop_good ok
      | ok found =>
        cases found with
        | none => rw [hears_signal hears notice,read] at ok; cases ok; exact h
        | some e =>
          have fits := (IBus.Wire.Context.signal_iff.mp read).2.choose_spec.2.2
          rw [hears_signal hears notice,read] at ok
          cases ok
          cases e with
          | commit => exact good_none rfl
          | forward => exact good_same h rfl
          | update p => intro q shown; cases shown; exact fits
          | showPreedit | hidePreedit =>
            intro q shown
            obtain ⟨p,old,rfl⟩ := Option.map_eq_some_iff.mp shown
            exact h p old
    · rw [State.receive_other notice (.inl fun t c x => hears ⟨t,c,x⟩)] at ok
      cases ok; exact h
  | _ =>
    simp only [State.receive,on,Bool.false_eq_true,↓reduceIte,pure,Except.pure,
      State.subscribe] at ok
    repeat' first | contradiction | split at ok
    all_goals first
      | exact stop_good ok
      | exact returned_good (s := s.done) (good_same h rfl) ok
      | (cases ok; exact good_same h rfl)
      | exact next_good (good_same h rfl) ok

/-- Every step of the application keeps it. -/
theorem State.Good.application {s : State lim} {i : Input} {d : Decision lim} (h : s.Good)
    (ok : s.application i = .ok d) : d.model.Good := by
  cases i with
  | focus g target =>
    simp only [State.application,State.refocus,bind,Except.bind,pure,Except.pure] at ok
    split at ok
    · cases ok; exact h
    split at ok <;> try contradiction
    exact next_good (good_none rfl) ok
  | timeout t id =>
    simp only [State.application,pure,Except.pure] at ok
    split at ok
    · exact stop_good ok
    · cases ok; exact h
  | key t id event =>
    simp only [State.application,bind,Except.bind,pure,Except.pure] at ok
    repeat' first | contradiction | split at ok
    all_goals first
      | exact next_good (good_same h rfl) ok
      | cases ok
    all_goals first
      | exact good_same h rfl
      | (rename_i halted
         have := stop_good halted
         exact this)

/-- A connection starts without a composition. -/
theorem start_good {client : String} {d : Decision lim} (ok : start lim client = .ok d) : d.model.Good := by
  simp only [start,bind,Except.bind,pure,Except.pure] at ok
  repeat' first | contradiction | split at ok
  all_goals cases ok; exact good_none rfl

/-- The serial of a request does not touch it. -/
theorem State.Good.issued {s : State lim} (h : s.Good) (tag serial : UInt32) : (s.issued tag serial).Good := by
  unfold State.issued
  split
  · exact good_same h rfl
  · exact h

/-- What an output of the engine may hold: a text within the limit and without NUL, a cursor inside it that
counts characters, and a key with known state bits. -/
def Output.Bounded (lim : Limits) : Output → Prop
  | .text _ (.commit v) | .text _ (.replace _ v) => v.utf8ByteSize ≤ lim.paragraphBytes ∧ '\x00' ∉ v.toList
  | .text _ (.preedit v i) => v.utf8ByteSize ≤ lim.paragraphBytes ∧ '\x00' ∉ v.toList ∧ i ≤ v.length
  | .forward _ k => k.Known
  | .text _ .cancel | .key .. => True

/-- The outputs of an accepted signal are bounded, also that of a composition that is shown again. -/
theorem State.Good.outputs {s : State lim} (h : s.Good) (t : Ticket) {e : IBus.Wire.Signal} (fits : e.Fits lim) :
    ∀ o ∈ s.outputs t e, o.Bounded lim := by
  intro o m
  cases e with
  | commit v =>
    cases Array.mem_singleton.mp m
    exact ⟨fits.1,fits.2.2.1⟩
  | update p =>
    cases Array.mem_singleton.mp m
    split
    · exact ⟨fits.1.1,fits.1.2.2.1,fits.2⟩
    · trivial
  | hidePreedit =>
    simp only [State.outputs] at m
    split at m
    · cases Array.mem_singleton.mp m; trivial
    · simp at m
  | showPreedit =>
    simp only [State.outputs] at m
    split at m
    · rename_i p shown
      cases Array.mem_singleton.mp m
      have := h p shown
      exact ⟨this.1.1,this.1.2.2.1,this.2⟩
    · simp at m
  | forward k => cases Array.mem_singleton.mp m; exact fits

end LeanGtk.IBus.Service
