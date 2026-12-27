import LeanGtk.Backend.IBus.Service
import LeanGtk.App.Runtime

/-! # Host-side IBus field filtering (Plan.md §3.7, §4.6 H-10, §4.9 X-6)

Pair one adapter with one Service.config pump. Resolve the active roster
owner and its installed Runtime.State before every operation. Call sync on
every focus or publication change, blur on loss of native focus or removal.
A barrier invalidates local tickets immediately. Prioritize its focus input
over new keys when the pump can accept work. Collapse superseded barriers
to the latest generation. The adapter never stores an editor or its text.

Offer each physical key with its untranslated IBus key and the optional
printable companion from the same backend translation. Commit a held key
only together with a successful Pump.step application. On backpressure
retain it at the producer. Local Compose sequences stay local. Schedule
deadline? on the same monotone clock as offer. Submit timeout if due. If
the pump is stalled, abandon the connection and drain Service.State.disconnected
from its last committed model. Drain every output in order, settling runtime
continuations and syncing focus before processing the next one.

Deliver text via HostInput.native (.text ...). Route fallback through the
existing local physical path once, bypassing this filter, rechecking live
focus before any trailing commit. Forwarded keys belong only in a synthetic
editor path. Never turn them into native presses or activation tokens.
-/

namespace LeanGtk.IBus.Adapter

variable {σ μ : Type} {lim : Limits}

/-- Identity of a public single-line field across window and node reuse. -/
structure Focus where
  private mk ::
  target : Service.Target
  lifetime : Lifecycle.Owner
  deriving DecidableEq, Repr

/-- Inspect the installed dispatch target, current buffer, ancestors and
effective host policy. Never evaluate a secret initializer. -/
def focused (owner : WindowRoster.Owner) (w : Runtime.State σ μ lim) : Option Focus := do
  guard (!w.closed && !w.closing)
  let route := w.host.route
  let ed ← route.editor
  guard (!ed.input.secret && ed.compose == .idle)
  let t ← Route.focused route
  guard (t.node.source.kind == .textField && Lifecycle.owner? route.session t.id == some ed.owner)
  let cfg := Host.routing w.cfg.host w.subscriptions
  guard (!t.path.any fun n => cfg.secure n.id || n.style.hidden || n.style.disabled ||
    n.source.handlers.secretInput.isSome || A11y.roleOf n.source == .secureField)
  return ⟨← Service.Target.ofEditor owner t.node.source ed.input,ed.owner⟩

/-- Only the original physical event and at most one translated scalar.
No arbitrary raw events or application callbacks can be queued. -/
structure Native where
  key : KeyEvent
  printable : Option Char := none
  deriving DecidableEq, Repr

private structure Held where
  id : Nat
  native : Native
  deadline : Instant

/-- Host-local key FIFO and focus barrier, independent of the daemon. -/
structure State (lim : Limits) where
  private mk ::
  private focus : Option Focus := none
  private generation : Nat := 0
  private next : Nat := 1
  private wait : Duration
  private keys : Array Held := #[]

/-- A new connection starts with no editor and no held events. -/
def start (lim : Limits) (timeout : Duration) : State lim := {wait := timeout}

/-- Identity used by the companion service. -/
def State.ticket (s : State lim) : Option Service.Ticket :=
  s.focus.map fun f => ⟨s.generation,f.target⟩

/-- Inspect the local queue for producer backpressure. -/
def State.held (s : State lim) : Nat := s.keys.size

private def change (s : State lim) (focus : Option Focus) : State lim × Option Service.Input :=
  if s.focus == focus then (s,none)
  else
    let generation := s.generation + 1
    ({s with focus,generation,keys := #[]},some (.focus generation (focus.map (·.target))))

/-- Invalidate old keys before accepting any output on a new lifetime. -/
def State.sync (s : State lim) (owner : WindowRoster.Owner) (w : Runtime.State σ μ lim) :
    State lim × Option Service.Input := change s (focused owner w)

/-- Explicit barrier when there is no active native window. -/
def State.blur (s : State lim) : State lim × Option Service.Input := change s none

/-- None means bypass the service and use the local translation. On a
limit error leave the event with its producer until earlier keys settle.
Reserve the same cancellation and fallback capacity as Service. -/
def State.offer (s : State lim) (owner : WindowRoster.Owner) (w : Runtime.State σ μ lim)
    (now : Instant) (native : Native) (wire : Wire.Key) :
    Result (State lim × Option Service.Input) := do
  let some current := focused owner w | return (s,none)
  if s.focus != some current then throw (.invalidArgument "synchronize IBus focus first")
  let some ticket := s.ticket | return (s,none)
  if native.key.composition != .plain then return (s,none)
  if wire.release == native.key.down || wire.state &&& 0x5f001fff != wire.state ||
      (native.printable.isSome && !native.key.down) then
    throw (.invalidArgument "inconsistent IBus key")
  lim.check .eventQueue (s.held + 3)
  let key := Held.mk s.next native (now + s.wait)
  return ({s with next := s.next+1,keys := s.keys.push key},some (.key ticket key.id wire))

/-- Earliest deadline for a FIFO fed by monotone host samples. -/
def State.deadline? (s : State lim) : Option Instant := s.keys[0]?.map (·.deadline)

/-- Only Service knows whether the first key already produced a commit
or a forwarded event. Let it decide which native keys may be replayed. -/
def State.timeout (s : State lim) (now : Instant) : Option Service.Input := do
  let first ← s.keys[0]?
  guard (now ≥ first.deadline)
  return .timeout (← s.ticket) first.id

/-- Synthetic forwarding cannot be mistaken for a native event. The
ticket scopes a possible trailing commit to the original editor. -/
inductive Delivery where
  | fallback (ticket : Service.Ticket) (native : Native)
  | text (event : TextEvent)
  | synthetic (key : Wire.Key)
  deriving DecidableEq, Repr

/-- Check again between a physical fallback and its printable companion. -/
def State.live (s : State lim) (owner : WindowRoster.Owner) (w : Runtime.State σ μ lim)
    (t : Service.Ticket) : Bool :=
  s.ticket == some t && focused owner w == s.focus

private def checkText (input : TextInput lim) (event : TextEvent) : Result TextEvent := do
  let text := match event with
    | .preedit value _ | .commit value | .replace _ value => value
    | .cancel => ""
  lim.check .paragraphBytes text.utf8ByteSize
  lim.check .displayReply text.utf8ByteSize
  if text.contains '\x00' then throw (.invalidArgument "IBus text contains NUL")
  let event ← match event with
    | .commit value => pure (.commit (Field.singleLine value))
    | .preedit value cursor => do
      if cursor > value.length then throw (.invalidArgument "IBus preedit cursor")
      pure event
    | .replace old value => pure (.replace old (Field.singleLine value))
    | .cancel => pure event
  let _ ← input.step event
  return event

/-- Consume one ordered service output. Validate the edit against the
actual current selection and paragraph limit without mutating the host.
The runtime performs the edit once, through its ordinary text channel. -/
def State.accept (s : State lim) (owner : WindowRoster.Owner) (w : Runtime.State σ μ lim)
    (out : Service.Output) : Result (State lim × Option Delivery) := do
  let idle := (s,none)
  match out with
  | .key t id outcome =>
    let some first := s.keys[0]? | return idle
    if s.ticket != some t || first.id != id then return idle
    let next := {s with keys := s.keys.extract 1 s.keys.size}
    if outcome == .fallback && s.live owner w t then
      return (next,some (.fallback t first.native))
    return (next,none)
  | .text t event =>
    if !s.live owner w t then return idle
    let some editor := w.host.route.editor | return idle
    return (s,some (.text (← checkText editor.input event)))
  | .forward t key =>
    if !s.live owner w t || key.state &&& 0x5f001fff != key.state then return idle
    return (s,some (.synthetic key))

end LeanGtk.IBus.Adapter
