import LeanGtk.Backend.X11.Translate
import LeanGtk.Backend.IBus.Adapter
import LeanGtk.App.Windows

/-! # X11 key filtering on a dedicated IBus connection (Plan.md §3.7, §4.6 H-10, §4.9 X-6, §4.10)

[IBus GTK keycode offset](https://github.com/ibus/ibus/blob/main/client/gtk2/ibusimcontext.c)
and [state masks](https://github.com/ibus/ibus/blob/main/src/ibustypes.h).

Use MultiSession.State.receiveBatches for both live input and deferred
replay. Each batch carries the selected symbol in its optional key and
the matching local events. Observe native focus transitions in stream
order. Sync after each publication.
Filter at dispatch on a settled machine. Retain the batch on retry. Deliver
the original batch on bypass and consume it on held. Wait for resolution
before dispatching a later key, including a local Compose starter.

Use the transport budgets and wakeAt on the same monotone clock. Drain
runtime work first, then run immediate steps before polling. Commit each
drained input directly to Windows.step, bypassing the filter, and settle
all continuations before the next drain. Never enqueue an unchecked suffix
for a later focus. Close the dedicated socket on retirement.
-/
namespace LeanGtk.X11.InputMethod
open IBus DBus
open WindowRoster (Owner)
variable {σ μ ρ : Type} {lim : Limits}

/-- A real core key and its one optional scalar. Only capture constructs it. -/
structure Key where
  private mk ::
  owner : Owner
  native : Adapter.Native
  wire : IBus.Wire.Key

-- Only use the original guarded Translate.step result. The core state
-- holds the eight modifier masks and five button masks. IBus gets these and
-- not the layout that XKB puts into bits 13 and 14: IBus gives the two bits no
-- meaning, `IBus.Wire` refuses them as reserved, and the symbol beside the
-- state is already the one of the layout.
private def extract (owner : Owner) (before : Translate.State) (msg : X11.Client.Message)
    (batch : Translate.Batch) : Option Key := do
  let .window _ _ event := msg | none
  let .key down code p true := event.data | none
  guard (code ≥ 8 && event.code == (if down then 2 else 3) && before.compose == .idle)
  let .key key :: tail := batch.events | none
  guard (key.composition == .plain)
  let printable ← match tail with
    | [] => some none
    | [.text (.commit text)] => do
      let [c] := text.toList | none
      some (some c)
    | _ => none
  let sym ← batch.symbol
  let state := (p.state.toUInt32 &&& 0x1fff) ||| (if down then 0 else 0x40000000)
  return ⟨owner,⟨key,printable⟩,⟨sym,code.toUInt32-8,state⟩⟩

/-- Preserve one physical transition and its local batch through the
same SendEvent, handle, generation, compose and paragraph checks. -/
def translate (lim : Limits) (owner : Owner) (before : Translate.State)
    (msg : X11.Client.Message) : Translate.Batch × Option Key :=
  let batch := Translate.step lim before msg
  (batch,extract owner before msg batch)

/-- Capture a key using only the real mapping installed before this packet. -/
def capture (lim : Limits) (owner : Owner) (before : Translate.State)
    (msg : X11.Client.Message) : Option Key :=
  (translate lim owner before msg).2

/-- Keeping the input method metadata preserves the exact local translation. -/
theorem translate_local (owner : Owner) (before : Translate.State) (msg : X11.Client.Message) :
    (translate lim owner before msg).1 = Translate.step lim before msg := rfl

private abbrev Link (lim : Limits) :=
  Pump.State (Service.State lim) Service.Input Service.Output lim

/-- One host-local ticket and at most one outstanding physical key. The
release mask is reset on every change of editor or native focus. -/
structure State (lim : Limits) where
  private mk ::
  private link : Option (Link lim)
  private host : Adapter.State lim
  private active : Option Owner := none
  private sent : Nat := 0
  private barrier : Option Service.Input := none
  private pending : List Service.Output := []
  private trailing : Option (Service.Ticket × Char) := none
  private stall : Option Instant
  private wait : Duration
  private retryUntil : Option Instant := none
  diagnostic : Option Error := none

private def error (reason : String) := Error.protocol "X11 IBus" reason
@[noinline] private def transportDelay : Duration := 10000000000

/-- Start EXTERNAL only on an explicitly granted endpoint. The physical
key timeout is in ns, capped by the secure input delay. -/
def start (lim : Limits) (address : DBus.Address) (client : String) (uid : UInt32)
    (now : Instant) (timeout : Duration := 250000000) : Result (State lim) := do
  let _ ← Service.start lim client
  if timeout == 0 then throw (.invalidArgument "zero IBus timeout")
  lim.check .secureDelay timeout
  let link ← Pump.start lim (Service.config lim address client) uid
  return {link := some link,host := Adapter.start lim timeout,wait := timeout,stall := some (now+transportDelay)}

/-- True when the driver should abandon the socket. Local delivery may remain. -/
def State.retired (s : State lim) := s.link.isNone

/-- Drain one item before any other transport or physical-key work. -/
def State.delivering (s : State lim) := s.trailing.isSome || !s.pending.isEmpty

/-- Do not speculate across a key which might move focus to a secret editor. -/
def State.blocked (s : State lim) := s.delivering || s.host.held != 0

/-- A key at the producer must wait for a held key or a retryable write.
Before the first attempt, allow filter to set a bounded producer deadline. -/
def State.waiting (s : State lim) : Bool :=
  s.blocked || (s.retryUntil.isSome && s.link.any fun p => !p.canSubmit || s.barrier.isSome)

private def update (s : State lim) (change : Adapter.State lim × Option Service.Input) :=
  match change with
  | (_,none) => s
  | (host,some barrier) =>
    {s with host,sent := 0,trailing := none,pending := [],retryUntil := none,
            barrier := if s.retired then none else some barrier}

/-- Observe validated native focus events before dispatch, including focus
loss followed immediately by reacquisition of the same window. -/
def State.observe (s : State lim) (owner : Owner) (e : RawEvent) : State lim :=
  let active := if e == .window (.focus true) then some owner
    else if e.resets && s.active == some owner then none else s.active
  if active == s.active then s else update {s with active} s.host.blur

private def current (s : State lim) (app : Windows.State σ μ lim) :
    Option (Owner × Windows.WindowState μ lim) := do
  let owner ← s.active
  guard (!app.stopping && app.roster.live owner)
  return (owner,← app.windows[owner]?)

/-- Recheck owner birth, editor lifetime and secret policy. Supersede old
focus changes even while the socket has a partial write. -/
def State.sync (s : State lim) (app : Windows.State σ μ lim) : State lim :=
  match current s app with
  | none => update {s with active := none} s.host.blur
  | some (o,w) => update s (s.host.sync o w)

/-- Send the nonempty suffix, retaining the offset on a short write. -/
def State.write? (s : State lim) : Option (ByteArray × Nat) :=
  if s.delivering then none else s.link.bind (·.write?)

/-- Zero means do not read. -/
def State.readLimit (s : State lim) : Nat :=
  if s.delivering then 0 else (s.link.map (·.readLimit)).getD 0

/-- Registration and outstanding-write deadlines cannot be extended by
unrelated input. An earlier physical key deadline takes precedence. -/
def State.wakeAt (s : State lim) : Option Instant :=
  if s.retired then none else [s.stall,s.retryUntil,s.host.deadline?].reduceOption.min?

/-- A driver can service this turn without waiting for socket readiness. -/
def State.immediate (s : State lim) (now : Instant) : Bool :=
  !s.delivering && s.link.any fun p =>
    s.wakeAt.any (· ≤ now) || p.more || (s.barrier.isSome && p.canSubmit)

private def retire (s : State lim) (reason : Error) : State lim :=
  let fallback := s.link.elim #[] (·.model.disconnected)
  {s with link := none,stall := none,barrier := none,pending := s.pending ++ fallback.toList,
          diagnostic := some reason}

private def commit (s : State lim) (out : Pump.Output (Service.State lim) Service.Input Service.Output lim)
    (now : Instant) : State lim := Id.run do
  let p := out.state
  let next := {s with pending := out.messages.toList}
  if p.closed || p.model.disabled then
    -- The service has already resolved all held keys in out.messages.
    return {next with link := none,stall := none,barrier := none,diagnostic := some (error "offline")}
  let stall := if p.write?.isSome || p.uniqueName.isNone then
    some (s.stall.getD (now+transportDelay)) else none
  return {next with link := some p,stall}

/-- Transport cannot manufacture an application key or focus request. -/
inductive Input where
  | read (chunk : ByteArray)
  | written (count : Nat)
  | eof
  | failed (reason : Error)
  | pump

/-- Handle one readiness result. A timeout during a blocked write retires
the connection and resolves only the last committed service model. -/
def State.step (s : State lim) (now : Instant) (input : Input) : State lim := Id.run do
  let some p := s.link | return s
  if let .failed reason := input then return retire s reason
  if s.retryUntil.any (· ≤ now) then return retire s (error "producer timeout")
  if s.delivering then return retire s (error "drain delivery before transport")
  if s.stall.any (· ≤ now) then return retire s (error "transport timeout")
  if s.host.deadline?.any (· ≤ now) && !(input matches .pump) then
    return retire s (error "late transport result")
  let mut next := s
  let work ← match input with
    | .failed reason => return retire s reason
    | .written n => pure (Pump.Input.written n)
    | .read b => pure (.read b)
    | .eof => pure .eof
    | .pump =>
      if let some timeout := s.host.timeout now then
        unless p.canSubmit do return retire s (error "key timeout under backpressure")
        pure (.application timeout)
      else if p.more then pure .pump
      else if let some barrier := s.barrier then
        unless p.canSubmit do return s
        next := {s with barrier := none}
        pure (.application barrier)
      else return s
  match Pump.step p work with
  | .error reason => return retire s reason
  | .ok out => return commit next out now

/-- Bypass uses the original translated batch. Held consumes it. Retry
retains the entire batch at its producer until earlier input settles. -/
inductive Verdict where
  | bypass | held | retry
  deriving DecidableEq, Repr

/-- Submit atomically, falling back locally before registration or on a
failed submission. Never forward a release from a previous focus lifetime. -/
def State.filter (state : State lim) (app : Windows.State σ μ lim)
    (now : Instant) (key : Option Key) : State lim × Verdict := Id.run do
  let s := state.sync app
  if s.blocked then return (s,.retry)
  let some key := key | return (s,.bypass)
  let some (o,w) := current s app | return (s,.bypass)
  let some p := s.link | return (s,.bypass)
  if o != key.owner || s.host.ticket.isNone || p.uniqueName.isNone then return (s,.bypass)
  if key.native.key.physical > 255 then return (s,.bypass)
  let bit := 1 <<< key.native.key.physical.toNat
  if (!key.native.key.down || key.native.key.repeat) && s.sent &&& bit == 0 then return (s,.bypass)
  if s.retryUntil.any (· ≤ now) then return (retire s (error "producer timeout"),.bypass)
  if !p.canSubmit || s.barrier.isSome then
    return ({s with retryUntil := some (s.retryUntil.getD (now+s.wait))},.retry)
  match s.host.offer o w now key.native key.wire with
  | .error reason => return (retire s reason,.bypass)
  | .ok (_,none) => return (s,.bypass)
  | .ok (host,some request) =>
    match Pump.step p (.application request) with
    | .error reason => return (retire s reason,.bypass)
    | .ok out =>
      let sent := if key.native.key.down then s.sent ||| bit else s.sent - (s.sent &&& bit)
      return (commit {s with host,sent,retryUntil := none} out now,.held)

private def printable (k : IBus.Wire.Key) : Option String := do
  guard (!k.release && k.state &&& 0x1c00004c == 0)
  Keymap.text? {down := true,physical := 0,logical := Keysym.logical k.symbol}

/-- One input only. Forwarded presses can insert printable text but cannot
become native keys, invoke shortcuts or create activation. Unsupported
synthetic control keys and releases have no editor operation. -/
def State.drain (state : State lim) (app : Windows.State σ μ lim) :
    State lim × Option (Windows.Input μ ρ) := Id.run do
  let s := state.sync app
  -- A focus barrier can generate discards after the old window is gone.
  -- The host ticket has already been cleared. Nothing can be delivered.
  let some (o,w) := current s app | return ({s with pending := [],trailing := none},none)
  if let some (ticket,c) := s.trailing then
    let next := {s with trailing := none}
    if !s.host.live o w ticket then return (next,none)
    return (next,some (.native o (.text (.commit (String.singleton c)))))
  let out::rest := s.pending | return (s,none)
  let next := {s with pending := rest}
  let some valid := out.forFocus s.host.ticket | return (next,none)
  let event := match valid with
    | .forward t k => (printable k).map fun value => Service.Output.text t (.commit value)
    | e => some e
  let some e := event | return (next,none)
  match s.host.accept o w e with
  | .error reason => return (retire next reason,none)
  | .ok (host,delivery) =>
    let next := {next with host}
    match delivery with
    | some (.fallback ticket native) =>
      let trailing := native.printable.map (ticket,·)
      return ({next with trailing},some (.native o (.key native.key)))
    | some (.text event) => return (next,some (.native o (.text event)))
    | _ => return (next,none)

/-- A drained input can only reach the synchronized active owner, still
live and stored. The key branch is a fallback from the adapter. Forwarded
printable text and a trailing scalar use the text branch. -/
theorem State.drain_current {state next : State lim} {app : Windows.State σ μ lim}
    {i : Windows.Input μ ρ} (ok : state.drain app = (next,some i)) :
    app.stopping = false ∧ ∃ o w, (state.sync app).active = some o ∧
      app.roster.live o = true ∧ app.windows[o]? = some w ∧
      ((∃ native ticket host event,
          (state.sync app).host.accept o w event = .ok (host,some (.fallback ticket native)) ∧
          i = .native o (.key native.key)) ∨
        ∃ text, i = .native o (.text text)) := by
  simp only [State.drain,Id.run,pure] at ok
  split at ok <;> try contradiction
  rename_i o w found
  have facts : app.stopping = false ∧ (state.sync app).active = some o ∧
      app.roster.live o = true ∧ app.windows[o]? = some w := by
    simp only [current,bind,Option.bind_eq_some_iff,pure] at found
    obtain ⟨owner,active,_,allowed,window,stored,eq⟩ := found
    cases eq
    simp [guard] at allowed
    exact ⟨allowed.1,active,allowed.2,stored⟩
  refine ⟨facts.1,o,w,facts.2.1,facts.2.2.1,facts.2.2.2,?_⟩
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok <;> exact .inr ⟨_,rfl⟩)
    | (rename_i accepted; cases ok <;> exact .inl ⟨_,_,_,_,accepted,rfl⟩)

end LeanGtk.X11.InputMethod
