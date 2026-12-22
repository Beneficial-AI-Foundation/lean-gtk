import LeanGtk.App.Windows
import LeanGtk.Backend.DBus.Pump
import LeanGtk.Backend.Portal.Commands

/-! # Window-owned desktop portal dispatch (Plan.md §4.9–11, C-1)

One operation per authenticated connection. Keep the next receipt with
its producer until canStart. Feed only Session events from the pump. An
owner reply or match acknowledgement never sends a desktop call. On
needsCheck, submit a fresh settled snapshot and runtime-relative clock.
Before starting the resulting write, including every retry at offset zero,
apply firstByte to the latest snapshot. On failure drop the connection,
never just the prefix of a D-Bus message. Bound stalls at the driver.
-/

namespace LeanGtk.Portal.Dispatch
open DBus
open WindowRoster (Owner)
open LeanGtk.Commands (Receipt)

variable {σ μ ε : Type} {lim : Limits}

private def desktop := "org.freedesktop.portal.Desktop"
private def track : UInt32 := 0x5052544c
private def watch : Session.Rule :=
  ⟨Client.bus,Client.bus,"NameOwnerChanged",some "/org/freedesktop/DBus","sss"⟩
private def bad := Error.protocol "Desktop portal"

/-- Immutable source of the outstanding request. The handle token must be
fresh and unpredictable for each OpenURI call. -/
structure Job (μ ε : Type) where
  owner : Owner
  receipt : Receipt μ ε
  peer : Commands.Peer

/-- The current originating lifetime. A same-key replacement, closing
window or stopping program cannot stand in for the original owner. -/
def live (windows : Windows.State σ μ lim) (owner : Owner) : Option (Windows.WindowState μ lim) := do
  guard (!windows.stopping && windows.roster.live owner)
  let w ← windows.windows[owner]?
  guard (!w.closing && !w.closed)
  return w

/-- Use the latest of the window, global and host clocks. -/
def ledger (windows : Windows.State σ μ lim) (now : Instant) (w : Windows.WindowState μ lim) :=
  w.host.route.activation.tick lim (max now windows.global.clock.now)

private inductive Phase where
  | watchAck | idle | resolving | resolved
  | matching (rule : Session.Rule)
  | ready
  | calling (payload : Commands.Payload)
  | responding (pending : OpenUri.Pending)
  | removing (rule : Session.Rule)
  | drainResolve
  | drainMatch (rule : Session.Rule)

/-- A single outstanding control or call serial. The active match is set
only after the matching AddMatch reply. Keep at most one early signal. -/
structure State (μ ε : Type) (lim : Limits) where
  private mk ::
  private caller : String := ""
  private phase : Phase := .watchAck
  job : Option (Job μ ε) := none
  active : Option Session.Rule := none
  private serial : UInt32 := 0
  private early : Option Session.Event := none

/-- The caller retains unconsumed records in original order. -/
def State.canStart (s : State μ ε lim) := s.phase matches .idle

/-- Supply a new snapshot to plan the match or authorize the final call. -/
def State.needsCheck (s : State μ ε lim) := s.phase matches .resolved | .ready

/-- Only the first byte of a privileged write requires a fresh gate. -/
def State.callPending (s : State μ ε lim) := s.phase matches .calling _

/-- Submissions consume a pair from Windows.Output.records. A check can
also revoke a lost owner while waiting for a response or control reply. -/
inductive Input (σ μ ε : Type) (lim : Limits) where
  | submit (windows : Windows.State σ μ lim) (now : Instant) (source : Owner × Receipt μ ε)
      (handleToken : String := "") (parent : String := "")
  | check (windows : Windows.State σ μ lim) (now : Instant)
  | abort

/-- Completion is addressed to the original lifetime, never a source of activation. -/
inductive Completion where
  | denied (owner : Owner)
  | notified (owner : Owner)
  | opened (owner : Owner) (outcome : OpenUri.Outcome)

/-- A pump transaction for the single pending operation. -/
abbrev Decision (μ ε : Type) (lim : Limits) := Pump.Decision (State μ ε lim) Completion

private def State.control (s : State μ ε lim) (phase : Phase) (request : Pump.Request) :
    Decision μ ε lim :=
  {model := {s with phase,serial := 0},commands := #[.send track request]}

/-- Record the actual pump-assigned serial for the current operation. -/
def State.issued (s : State μ ε lim) (tag serial : UInt32) : State μ ε lim :=
  if tag == track && s.serial == 0 then {s with serial} else s

private def State.retire (s : State μ ε lim) (result : Completion)
    (cancel := false) : Decision μ ε lim := Id.run do
  let cleared : State μ ε lim := {caller := s.caller,phase := .idle}
  let mut d : Decision μ ε lim := {model := cleared}
  if let some rule := s.active then
    d := cleared.control (.removing rule) (.unsubscribe rule)
  if cancel && s.serial != 0 then d := {d with commands := #[.cancel s.serial] ++ d.commands}
  return {d with messages := #[result]}

-- Control calls must drain. Forget the receipt immediately, and undo
-- any subsequently acknowledged subscription before admitting a new job.
private def State.abort (s : State μ ε lim) : Decision μ ε lim := Id.run do
  let some j := s.job | return {model := s}
  let denied := Completion.denied j.owner
  let drain := fun phase => ({model := {s with phase,job := none},messages := #[denied]} : Decision μ ε lim)
  match s.phase with
  | .resolving => return drain .drainResolve
  | .matching rule => return drain (.drainMatch rule)
  | _ => return s.retire denied s.callPending

private def authorizedReceipt (lim : Limits) (a : Activation.State) (r : Receipt μ ε)
    (token parent : String) : Bool := Id.run do
  let .privileged t op := r.request | return false
  let .ok (.privileged actual payload) := r.command.execute lim a | return false
  if t != actual || op != payload then return false
  let bytes ← match op with
    | .openURI uri => pure uri.utf8ByteSize
    | .notify n => pure (n.id.utf8ByteSize + n.title.utf8ByteSize + n.body.utf8ByteSize)
    | .removeNotification id => pure id.utf8ByteSize
    | _ => return false
  return bytes + token.utf8ByteSize + parent.utf8ByteSize ≤ lim.displayReply

private def State.submit (s : State μ ε lim) (windows : Windows.State σ μ lim)
    (now : Instant) (source : Owner × Receipt μ ε) (token parent : String) :
    Result (Decision μ ε lim) := do
  if !s.canStart then throw (bad "portal busy")
  let (owner,r) := source
  let denied : Decision μ ε lim := {model := s,messages := #[.denied owner]}
  let some w := live windows owner | return denied
  if !authorizedReceipt lim (ledger windows now w) r token parent then return denied
  let j : Job μ ε := ⟨owner,r,⟨"",s.caller,token,parent⟩⟩
  return State.control {s with job := some j} .resolving (.resolve desktop)

/-- The payload's exact method call. -/
def method : Commands.Payload → Client.Call
  | .uri request => request.call
  | .notification call => call

/-- URI requests require their exact acknowledged match. -/
def ruleFor : Commands.Payload → Option Session.Rule
  | .uri request => some request.rule
  | .notification _ => none

/-- Rebuild the actual payload from the current ledger and original
receipt. Only a matched URI or a resolved notification can reach this point. -/
def State.authorize (s : State μ ε lim) (windows : Windows.State σ μ lim)
    (now : Instant) : Option Commands.Prepared := do
  let j ← s.job
  let w ← live windows j.owner
  let r ← (Commands.prepare lim (ledger windows now w) j.peer j.receipt).toOption
  guard (s.active == ruleFor r.payload)
  return r

/-- Recheck the pending write at offset zero. A stale immutable pump batch
must be abandoned by closing its connection before sending any byte. -/
def State.firstByte (s : State μ ε lim) (windows : Windows.State σ μ lim) (now : Instant) : Bool :=
  s.callPending && (s.authorize windows now).isSome

/-- The only transition that emits a portal method. The caller retires
the operation when authorization fails in the ready phase. -/
def State.emit (s : State μ ε lim) (windows : Windows.State σ μ lim) (now : Instant) :
    Option (Decision μ ε lim) := do
  let .ready := s.phase | none
  let r ← s.authorize windows now
  return s.control (.calling r.payload) (.call (method r.payload))

private def State.check (s : State μ ε lim) (windows : Windows.State σ μ lim) (now : Instant) :
    Decision μ ε lim := Id.run do
  let some j := s.job | return {model := s}
  let some w := live windows j.owner | return s.abort
  let a := ledger windows now w
  if s.phase matches .ready then return (s.emit windows now).getD s.abort
  if s.callPending || (s.phase matches .responding _) then return {model := s}
  if !authorizedReceipt lim a j.receipt j.peer.handleToken j.peer.parent then return s.abort
  if s.phase matches .resolved then
    let .ok prepared := Commands.prepare lim a j.peer j.receipt | return s.abort
    let .uri req := prepared.payload | return s.abort
    return s.control (.matching req.rule) (.subscribe req.rule)
  return {model := s}

/-- Control and desktop requests are separate turns. The pump must have
drained its previous batch before accepting one of these updates. -/
def State.application (s : State μ ε lim) : Input σ μ ε lim → Result (Decision μ ε lim)
  | .submit windows now source token parent => s.submit windows now source token parent
  | .check windows now => .ok (s.check windows now)
  | .abort => .ok s.abort

private def State.response (s : State μ ε lim) (j : Job μ ε) (p : OpenUri.Pending)
    (event : Session.Event) : Decision μ ε lim :=
  match p.response event with
  | .ok outcome => s.retire (.opened j.owner outcome)
  | .error _ => s.retire (.denied j.owner)

private def State.signal (s : State μ ε lim) (sender : String) (m : Wire.Message) :
    Decision μ ε lim := Id.run do
  let idle : Decision μ ε lim := {model := s}
  let some j := s.job | return idle
  if watch.accepts sender m then
    if let [.atom (.string name),.atom (.string old),.atom (.string fresh)] := m.body then
      if name == desktop && j.peer.owner == old && old != fresh then return s.abort
    return idle
  let some rule := s.active | return idle
  if !rule.accepts sender m then return idle
  let event := Session.Event.signal sender m
  match s.phase with
  | .calling (.uri _) =>
    if s.early.isSome then return s.abort
    return {model := {s with early := some event}}
  | .responding p => return s.response j p event
  | _ => return idle

private def State.returned (s : State μ ε lim) (payload : Commands.Payload)
    (event : Session.Event) : Result (Decision μ ε lim) := do
  let some j := s.job | throw (bad "missing operation")
  match payload with
  | .notification _ =>
    if (Notify.acknowledge j.peer.owner s.serial event).isOk then return s.retire (.notified j.owner)
    return s.retire (.denied j.owner)
  | .uri req =>
    let .ok p := req.confirm s.serial event | return s.retire (.denied j.owner)
    if let some signal := s.early then return s.response j p signal
    return {model := {s with phase := .responding p,serial := 0}}

private def State.failed (s : State μ ε lim) : Result (Decision μ ε lim) := do
  match s.phase with
  | .watchAck | .removing _ => throw (bad "cannot maintain portal match")
  | .drainResolve | .drainMatch _ => return {model := {caller := s.caller,phase := .idle}}
  | _ =>
    let some j := s.job | throw (bad "unexpected failure")
    return s.retire (.denied j.owner)

/-- Only pass authenticated session events. Correlate every control serial
and exact rule. Never follow a replaced service owner for a pending job. -/
def State.receive (s : State μ ε lim) (event : Session.Event) : Result (Decision μ ε lim) := do
  let idle : Decision μ ε lim := {model := s}
  if let .signal sender m := event then return s.signal sender m
  if s.serial == 0 then return idle
  let next := {s with serial := 0}
  match event,s.phase with
  | .failed i _,_ => if i == s.serial then s.failed else pure idle
  | .changed i rule true,.watchAck =>
    if i != s.serial || rule != watch then return idle
    return {model := {next with phase := .idle}}
  | .owner i name peer,.resolving =>
    if i != s.serial || name != desktop then return idle
    let some j := s.job | throw (bad "missing resolution")
    if !Wire.validUniqueName peer then return s.retire (.denied j.owner)
    let phase := if j.receipt.request matches .privileged _ (.openURI _) then Phase.resolved else .ready
    return {model := {next with phase,job := some {j with peer.owner := peer}}}
  | .owner i name _,.drainResolve =>
    if i != s.serial || name != desktop then return idle
    return {model := {next with phase := .idle}}
  | .changed i actual true,.matching rule =>
    if i != s.serial || actual != rule then return idle
    return {model := {next with phase := .ready,active := some rule}}
  | .changed i actual true,.drainMatch rule =>
    if i != s.serial || actual != rule then return idle
    return next.control (.removing rule) (.unsubscribe rule)
  | .changed i actual false,.removing rule =>
    if i != s.serial || actual != rule then return idle
    return {model := {next with phase := .idle}}
  | .returned i _,.calling payload =>
    if i != s.serial then return idle
    s.returned payload event
  | _,_ => return idle

/-- The transport discards the connection model on disconnect. -/
def State.disconnected (s : State μ ε lim) : Array Completion :=
  match s.job with
  | some j => #[.denied j.owner]
  | none => #[]

/-- Dedicated portal service. The second rule slot is for OpenURI and
the second command slot allows cancellation followed by match removal. -/
def config (σ μ ε : Type) (lim : Limits) (address : Address) :
    Pump.Config (State μ ε lim) (Input σ μ ε lim) Completion where
  address
  initial := {}
  startup s caller := do
    lim.check .eventQueue 2
    return State.control {s with caller} .watchAck (.subscribe watch)
  issued := State.issued
  receive := State.receive
  application := State.application
  disconnected := State.disconnected

/-- The pump's final method command is tied to the exact original receipt,
the live origin ledger and, for OpenURI, the acknowledged match. -/
theorem State.emitted (s : State μ ε lim) (windows : Windows.State σ μ lim)
    (now : Instant) (d : Decision μ ε lim) (ok : s.emit windows now = some d) :
    ∃ j w r tag, s.job = some j ∧ live windows j.owner = some w ∧
      Commands.prepare lim (ledger windows now w) j.peer j.receipt = .ok r ∧
      s.active = ruleFor r.payload ∧ d.commands = #[.send tag (.call (method r.payload))] ∧
      d.model.job = some j ∧ d.model.firstByte windows now = true := by
  unfold emit at ok
  split at ok <;> try contradiction
  cases hj : s.job with
  | none => simp [authorize,hj] at ok
  | some j =>
    cases hw : live windows j.owner with
    | none => simp [authorize,hj,hw] at ok
    | some w =>
      cases hr : Commands.prepare lim (ledger windows now w) j.peer j.receipt with
      | error err => simp [authorize,hj,hw,hr,Except.toOption] at ok
      | ok r =>
        by_cases ha : s.active = ruleFor r.payload
        · simp [authorize,hj,hw,hr,Except.toOption,ha,guard] at ok
          subst d
          refine ⟨j,w,r,track,rfl,hw,hr,ha,rfl,hj,?_⟩
          simp [firstByte,callPending,control,authorize,hj,hw,hr,Except.toOption,ha,guard]
        · simp [authorize,hj,hw,hr,Except.toOption,ha,guard,failure] at ok

/-- The first-byte test inspects the retained source again at this
particular snapshot and time, including after any delay in the driver. -/
theorem State.rechecked (s : State μ ε lim) (windows : Windows.State σ μ lim)
    (now : Instant) (ok : s.firstByte windows now = true) :
    ∃ j w r, s.job = some j ∧ live windows j.owner = some w ∧
      Commands.prepare lim (ledger windows now w) j.peer j.receipt = .ok r ∧
      s.active = ruleFor r.payload := by
  have checked := (Bool.and_eq_true _ _).mp ok |>.2
  cases hj : s.job with
  | none => simp [authorize,hj] at checked
  | some j =>
    cases hw : live windows j.owner with
    | none => simp [authorize,hj,hw] at checked
    | some w =>
      cases hr : Commands.prepare lim (ledger windows now w) j.peer j.receipt with
      | error err => simp [authorize,hj,hw,hr,Except.toOption] at checked
      | ok r =>
        refine ⟨j,w,r,rfl,hw,hr,?_⟩
        by_cases ha : s.active = ruleFor r.payload
        · exact ha
        · simp [authorize,hj,hw,hr,Except.toOption,ha,guard,failure] at checked

/-- A per-window ledger history. Include application-wide serial reservations
for gestures in sibling windows. These never grant authority locally. -/
inductive Action where
  | reserve (serial : Nat)
  | clock (time : Instant)
  | input (event : Event)

/-- Apply one authorization change. Application commands do not modify the ledger. -/
def advance (lim : Limits) (a : Activation.State) : Action → Activation.State
  | .reserve n => a.reserve n
  | .clock t => a.tick lim t
  | .input e => (a.observe e).1

/-- Replay a window's own ledger history in chronological order. -/
def replay (lim : Limits) (history : List Action) :=
  history.foldl (advance lim) Activation.State.initial

/-- A matching real gesture at an earlier position of this window's trace. -/
def Mint (lim : Limits) (history : List Action) (token : UserActivation) (time : Instant) : Prop :=
  ∃ pre e post, history = pre ++ .input e :: post ∧ Activation.genuine e = true ∧
    ((replay lim pre).observe e).2 = some token ∧ (replay lim pre).now = time

end LeanGtk.Portal.Dispatch
