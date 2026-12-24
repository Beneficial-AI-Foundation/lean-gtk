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

variable {lim : Limits}

/-- Count both submitted and queued keys. -/
def State.held (s : State lim) := s.keys.size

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
  {s with keys := #[],composition := none,committed := false,forwarded := false}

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
    if s.keys.size + 3 > lim.eventQueue || event.state &&& 0x5f001fff != event.state then
      let d ← s.stop
      return {d with messages := d.messages.push (.key t id .fallback)}
    Decision.next {model := {s with keys := s.keys.push ⟨id,event⟩}}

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
    let model := {s with keys := s.keys.extract 1 s.keys.size,forwarded := false,committed := false}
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

end LeanGtk.IBus.Service
