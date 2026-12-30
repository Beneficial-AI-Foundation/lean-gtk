import LeanGtk.Backend.X11.Translate
import LeanGtk.Backend.IBus.Adapter
import LeanGtk.Backend.IBus.History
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

-- At most two turns of the pump wait here, the last one and the answers for keys that end with the
-- connection. The pump refuses a turn with more than `eventQueue`, so `of` cuts nothing.
private abbrev Few (lim : Limits) := {l : List Service.Output // l.length ≤ 2*lim.eventQueue}

private def Few.of (xs : List Service.Output) : Few lim :=
  ⟨xs.take (2*lim.eventQueue),by rw [List.length_take]; exact Nat.min_le_left ..⟩

private def Few.none : Few lim := ⟨[],Nat.zero_le _⟩

private def Few.tail (x : Few lim) : Few lim :=
  ⟨x.1.tail,by rw [List.length_tail]; exact Nat.le_trans (Nat.sub_le ..) x.2⟩

/-- One host-local ticket and at most one outstanding physical key. The
release mask is reset on every change of editor or native focus. -/
structure State (lim : Limits) where
  private mk ::
  private link : Option (Link lim)
  private host : Adapter.State lim
  private active : Option Owner := none
  private sent : Nat := 0
  private barrier : Option Service.Input := none
  private pending : Few lim := .none
  private trailing : Option (Service.Ticket × Char) := none
  private stall : Option Instant
  private wait : Duration
  private retryUntil : Option Instant := none
  diagnostic : Option Error := none

/-- What waits to be delivered to the windows. -/
def State.undelivered (s : State lim) : Nat := s.pending.1.length

/-- However the engine and the bus behave, the adapter keeps at most this. -/
theorem State.undelivered_le (s : State lim) : s.undelivered ≤ 2*lim.eventQueue := s.pending.2

/-- The keys that the engine has not decided. -/
def State.undecided (s : State lim) : Nat := s.host.held

/-- They are within the limit too. -/
theorem State.undecided_le (s : State lim) : s.undecided ≤ lim.eventQueue := s.host.held_le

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
def State.delivering (s : State lim) := s.trailing.isSome || !s.pending.1.isEmpty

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
    {s with host,sent := 0,trailing := none,pending := .none,retryUntil := none,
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

/-- Each read is small. -/
theorem State.readLimit_le (s : State lim) : s.readLimit ≤ 65536 := by
  unfold State.readLimit
  split
  · exact Nat.zero_le _
  cases s.link with
  | none => exact Nat.zero_le _
  | some p =>
    simp only [Option.map_some,Option.getD_some,DBus.Pump.State.readLimit]
    split <;> omega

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
  {s with link := none,stall := none,barrier := none,pending := .of (s.pending.1 ++ fallback.toList),
          diagnostic := some reason}

private def commit (s : State lim) (out : Pump.Output (Service.State lim) Service.Input Service.Output lim)
    (now : Instant) : State lim := Id.run do
  let p := out.state
  let next := {s with pending := .of out.messages.toList}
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
  let some (o,w) := current s app | return ({s with pending := .none,trailing := none},none)
  if let some (ticket,c) := s.trailing then
    let next := {s with trailing := none}
    if !s.host.live o w ticket then return (next,none)
    return (next,some (.native o (.text (.commit (String.singleton c)))))
  let out::_ := s.pending.1 | return (s,none)
  let next := {s with pending := s.pending.tail}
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

/-! ## From the socket to the window (Plan.md §4.10 B-6, §4.6 H-10; docs/readers-ibus.md)

The states of a connection from its start, with any bytes, clocks, keys and windows. For each text that leaves it the
place where it came from is known. -/

/-- The first waiting output, which the next drain takes. -/
def State.Waits (s : State lim) (out : Service.Output) : Prop := s.trailing = none ∧ s.pending.1.head? = some out

/-- The character of a held key that was given back to this field, which the next drain takes. -/
def State.Companion (s : State lim) (t : Service.Ticket) (c : Char) : Prop := s.trailing = some (t,c)

/-- The window has the native focus, lives and is stored, and the ticket is that of its field of now. -/
def State.Current (s : State lim) (app : Windows.State σ μ lim) (o : Owner) (w : Windows.WindowState μ lim)
    (t : Service.Ticket) : Prop :=
  app.stopping = false ∧ s.active = some o ∧ app.roster.live o = true ∧ app.windows[o]? = some w ∧
    s.host.live o w t = true

/-- The text that an output stands for. A key of the engine gives its character. -/
def reads : Service.Output → Option TextEvent
  | .text _ e => some e
  | .forward _ k => (printable k).map .commit
  | .key .. => none

/-- The ticket of an output. -/
def ticketOf : Service.Output → Service.Ticket
  | .text t _ | .forward t _ | .key t .. => t

private theorem current_iff {s : State lim} {app : Windows.State σ μ lim} {o : Owner}
    {w : Windows.WindowState μ lim} : current s app = some (o,w) ↔
      app.stopping = false ∧ s.active = some o ∧ app.roster.live o = true ∧ app.windows[o]? = some w := by
  simp only [current,bind,Option.bind_eq_some_iff,pure,guard,failure]
  constructor
  · rintro ⟨o',active,_,allowed,w',stored,eq⟩
    cases eq
    split at allowed <;> try contradiction
    rename_i h
    simp only [Bool.and_eq_true,Bool.not_eq_eq_eq_not,Bool.not_true] at h
    exact ⟨h.1,active,h.2,stored⟩
  · rintro ⟨on,active,live,stored⟩
    exact ⟨o,active,(),by simp [on,live],w,stored,rfl⟩

private theorem kept_same {ticket : Option Service.Ticket} {out valid : Service.Output}
    (kept : out.forFocus ticket = some valid) : valid = out ∨ ∃ t id, valid = .key t id .discarded ∧
      ∃ o, out = .key t id o := by
  cases out <;> simp only [Service.Output.forFocus] at kept <;> split at kept <;> cases kept
  all_goals first | exact .inl rfl | exact .inr ⟨_,_,rfl,_,rfl⟩

/-- A text goes to a window only from the character of a returned key, or from the first waiting output, and only if
its ticket is current. The text of an output suits the editor that gets it. -/
theorem State.drain_text {state next : State lim} {app : Windows.State σ μ lim} {o : Owner} {e : TextEvent}
    (ok : state.drain (ρ := ρ) app = (next,some (.native o (.text e)))) :
    ∃ w t, (state.sync app).Current app o w t ∧
      ((∃ c, (state.sync app).Companion t c ∧ e = .commit (String.singleton c)) ∨
       ∃ out event editor, (state.sync app).Waits out ∧ ticketOf out = t ∧ reads out = some event ∧
        w.host.route.editor = some editor ∧ e = Adapter.prepared event ∧ Adapter.Suits editor.input event) := by
  simp only [State.drain,Id.run,pure] at ok
  generalize state.sync app = s at ok ⊢
  cases here : current s app with
  | none => rw [here] at ok; cases ok
  | some found =>
  obtain ⟨o',w⟩ := found
  obtain ⟨on,active,lives,stored⟩ := current_iff.mp here
  rw [here] at ok
  dsimp only at ok
  cases trailing : s.trailing with
  | some tc =>
    obtain ⟨t,c⟩ := tc
    rw [trailing] at ok
    dsimp only at ok
    split at ok
    · cases ok
    rename_i live
    cases ok
    exact ⟨w,t,⟨on,active,lives,stored,by simpa using live⟩,.inl ⟨c,trailing,rfl⟩⟩
  | none =>
  rw [trailing] at ok
  dsimp only at ok
  cases pending : s.pending.1 with
  | nil => rw [pending] at ok; cases ok
  | cons out rest =>
  rw [pending] at ok
  dsimp only at ok
  have waits : s.Waits out := ⟨trailing,by rw [pending]; rfl⟩
  cases kept : Service.Output.forFocus s.host.ticket out with
  | none => rw [kept] at ok; cases ok
  | some valid =>
  rw [kept] at ok
  dsimp only at ok
  rcases kept_same kept with same | ⟨t,id,rfl,_,rfl⟩
  case inr =>
    dsimp only at ok
    split at ok
    · cases ok
    · rename_i host d taken
      split at ok <;> cases ok
      simp only [Adapter.State.accept,pure,Except.pure] at taken
      repeat' first | contradiction | split at taken
      all_goals cases taken
  subst same
  have finish {t : Service.Ticket} {event : TextEvent} {host : Adapter.State lim} {d : Adapter.Delivery}
      (from_ : ticketOf valid = t) (says : reads valid = some event)
      (taken : s.host.accept o' w (.text t event) = .ok (host,some d)) : ∃ editor,
      s.host.live o' w (ticketOf valid) = true ∧ w.host.route.editor = some editor ∧
        d = .text (Adapter.prepared event) ∧ Adapter.Suits editor.input event := by
    obtain ⟨_,live,editor,ed,eq,suits⟩ := Adapter.State.accept_text.mp taken
    exact ⟨editor,from_ ▸ live,ed,eq,suits⟩
  cases valid with
  | text t event =>
    dsimp only at ok
    split at ok
    · cases ok
    · rename_i host d taken
      split at ok <;> cases ok
      obtain ⟨editor,live,ed,eq,suits⟩ := finish rfl rfl taken
      cases eq
      exact ⟨w,t,⟨on,active,lives,stored,live⟩,.inr ⟨_,event,editor,waits,rfl,rfl,ed,rfl,suits⟩⟩
  | forward t k =>
    dsimp only at ok
    cases p : printable k with
    | none => rw [p] at ok; cases ok
    | some value =>
      rw [p] at ok
      dsimp only [Option.map] at ok
      split at ok
      · cases ok
      · rename_i host d taken
        split at ok <;> cases ok
        obtain ⟨editor,live,ed,eq,suits⟩ := finish (event := .commit value) rfl (by simp [reads,p]) taken
        cases eq
        exact ⟨w,t,⟨on,active,lives,stored,live⟩,.inr ⟨_,.commit value,editor,waits,rfl,by simp [reads,p],ed,rfl,suits⟩⟩
  | key t id outcome =>
    dsimp only at ok
    split at ok
    · cases ok
    · rename_i host d taken
      split at ok <;> cases ok
      simp only [Adapter.State.accept,pure,Except.pure] at taken
      repeat' first | contradiction | split at taken
      all_goals cases taken

/-- What waits for another field, for a field that was left, or for a window that is gone, is dropped. -/
theorem State.drain_stale {state : State lim} {app : Windows.State σ μ lim} {out : Service.Output}
    (waits : (state.sync app).Waits out) (stale : ∀ o w, ¬ (state.sync app).Current app o w (ticketOf out)) :
    (state.drain (ρ := ρ) app).2 = none := by
  simp only [State.drain,Id.run,pure]
  generalize state.sync app = s at waits stale ⊢
  cases here : current s app with
  | none => rfl
  | some found =>
  obtain ⟨o,w⟩ := found
  obtain ⟨on,active,lives,stored⟩ := current_iff.mp here
  have dead : s.host.live o w (ticketOf out) = false :=
    Bool.eq_false_iff.mpr fun live => stale o w ⟨on,active,lives,stored,live⟩
  obtain ⟨trailing,head⟩ := waits
  dsimp only
  rw [trailing]
  dsimp only
  cases pending : s.pending.1 with
  | nil => rfl
  | cons first rest =>
  rw [pending] at head
  cases head
  dsimp only
  cases kept : Service.Output.forFocus s.host.ticket out with
  | none => rfl
  | some valid =>
  obtain ⟨text,_,key⟩ := Adapter.State.accept_stale dead
  rcases kept_same kept with same | ⟨t,id,rfl,_,rfl⟩
  case inr =>
    dsimp only [ticketOf] at key ⊢
    obtain ⟨_,eq⟩ := key id .discarded
    rw [eq]
  subst same
  dsimp only
  cases valid with
  | text t event => dsimp only [ticketOf] at text ⊢; rw [text]
  | forward t k =>
    dsimp only
    cases printable k with
    | none => rfl
    | some value => dsimp only [ticketOf,Option.map] at text ⊢; rw [text]
  | key t id outcome =>
    dsimp only [ticketOf] at key ⊢
    obtain ⟨_,eq⟩ := key id outcome
    rw [eq]

/-- Where a text or a key of the engine comes from: a step of this connection, reached from its start, that
read one accepted signal. -/
def Said (address : DBus.Address) (client : String) (uid : UInt32) (o : Service.Output) : Prop :=
  o.Bounded lim ∧ ∃ (p : Link lim) (i : Pump.Input Service.Input)
    (out : Pump.Output (Service.State lim) Service.Input Service.Output lim),
    Pump.History.Reachable (Service.config lim address client) uid p ∧ Pump.step p i = .ok out ∧
      Service.Origin p i out ∧ o ∈ out.messages

/-- The connection is a reached one, and each waiting output of the engine has its origin. -/
def State.Traced (address : DBus.Address) (client : String) (uid : UInt32) (s : State lim) : Prop :=
  (∀ p, s.link = some p → Pump.History.Reachable (Service.config lim address client) uid p) ∧
    ∀ o ∈ s.pending.1, o.Says → Said (lim := lim) address client uid o

/-- Everything that the display host does with the input method. -/
inductive Turn : State lim → State lim → Prop where
  | observe (s : State lim) (owner : Owner) (e : RawEvent) : Turn s (s.observe owner e)
  | sync (s : State lim) (app : Windows.State σ μ lim) : Turn s (s.sync app)
  | step (s : State lim) (now : Instant) (i : Input) : Turn s (s.step now i)
  | filter (s : State lim) (app : Windows.State σ μ lim) (now : Instant) (key : Option Key) :
      Turn s (s.filter app now key).1
  | drain (s : State lim) (app : Windows.State σ μ lim) : Turn s (s.drain (ρ := ρ) app).1

/-- The states of a connection from its start. -/
inductive Reachable (address : DBus.Address) (client : String) (uid : UInt32) : State lim → Prop where
  | start {now : Instant} {timeout : Duration} {s : State lim} :
      start lim address client uid now timeout = .ok s → Reachable address client uid s
  | next {s t : State lim} : Reachable address client uid s → Turn (σ := σ) (μ := μ) (ρ := ρ) s t →
      Reachable address client uid t

section
variable {address : DBus.Address} {client : String} {uid : UInt32} {s : State lim}

private theorem update_traced {c : Adapter.State lim × Option Service.Input} (h : s.Traced address client uid) :
    (update s c).Traced address client uid := by
  unfold update
  split
  · exact h
  · exact ⟨h.1,fun _ m => (nomatch m)⟩

private theorem active_traced {active : Option Owner} (h : s.Traced address client uid) :
    ({s with active} : State lim).Traced address client uid := h

private theorem retire_traced {e : Error} (h : s.Traced address client uid) :
    (retire s e).Traced address client uid := by
  refine ⟨fun _ m => (nomatch m),fun o m says => ?_⟩
  have m := List.mem_append.mp (List.mem_of_mem_take m)
  rcases m with m | m
  · exact h.2 o m says
  · cases link : s.link with
    | none => rw [link] at m; simp at m
    | some p =>
      rw [link] at m
      exact (Service.State.disconnected_mute p.model o (by simpa using m) says).elim

private theorem commit_traced {t : State lim} {p : Link lim} {i : Pump.Input Service.Input}
    {out : Pump.Output (Service.State lim) Service.Input Service.Output lim} {now : Instant}
    (run : Pump.History.Reachable (Service.config lim address client) uid p) (ok : Pump.step p i = .ok out) :
    (commit t out now).Traced address client uid := by
  obtain ⟨origin,bounded⟩ := Service.step_origin run ok
  have msgs : ∀ o ∈ out.messages.toList, o.Says → Said (lim := lim) address client uid o := by
    intro o m says
    have m := Array.mem_toList_iff.mp m
    refine ⟨bounded o m says,p,i,out,run,ok,?_,m⟩
    exact origin.resolve_left fun quiet => quiet o m says
  have msgs := fun o m => msgs o (List.mem_of_mem_take (i := 2*lim.eventQueue) m)
  unfold commit
  simp only [Id.run,pure]
  split
  · exact ⟨fun _ m => (nomatch m),msgs⟩
  · exact ⟨fun q m => by cases m; exact .next run ok,msgs⟩

private theorem sync_traced {app : Windows.State σ μ lim} (h : s.Traced address client uid) :
    (s.sync app).Traced address client uid := by
  unfold State.sync
  split
  · exact update_traced (active_traced h)
  · exact update_traced h

private theorem turn_traced {t : State lim} (h : s.Traced address client uid)
    (turn : Turn (σ := σ) (μ := μ) (ρ := ρ) s t) : t.Traced address client uid := by
  cases turn with
  | observe owner e =>
    unfold State.observe
    dsimp only
    generalize (if (e == RawEvent.window (.focus true)) = true then some owner
      else if (e.resets && s.active == some owner) = true then none else s.active) = active
    split
    · exact h
    · exact update_traced (active_traced h)
  | sync app => exact sync_traced h
  | step now i =>
    simp only [State.step,Id.run,pure]
    split
    case h_2 => exact h
    rename_i p link
    have tail {t : State lim} (work : Pump.Input Service.Input) : (match Pump.step p work with
        | .error reason => retire s reason
        | .ok out => commit t out now).Traced address client uid := by
      split
      · exact retire_traced h
      · exact commit_traced (h.1 _ link) (by assumption)
    repeat' split
    all_goals first
      | exact h
      | exact retire_traced h
      | exact tail _
  | filter app now key =>
    have h := sync_traced (app := app) h
    simp only [State.filter,Id.run,pure]
    generalize s.sync app = q at h ⊢
    repeat' split
    all_goals first
      | exact h
      | exact retire_traced h
      | exact commit_traced (h.1 _ (by assumption)) (by assumption)
  | drain app =>
    have h := sync_traced (app := app) h
    simp only [State.drain,Id.run,pure]
    generalize s.sync app = q at h ⊢
    have fewer {r : State lim} (link : r.link = q.link) (pending : r.pending.1 = q.pending.1.tail) :
        r.Traced address client uid :=
      ⟨fun p m => h.1 p (link ▸ m),fun o m says => h.2 o (List.mem_of_mem_tail (pending ▸ m)) says⟩
    repeat' split
    all_goals first
      | exact h
      | exact ⟨h.1,fun _ m => (List.not_mem_nil m).elim⟩
      | exact fewer rfl rfl
      | exact retire_traced (fewer rfl rfl)

/-- Every state from the start is traced. -/
theorem Reachable.traced (run : Reachable (σ := σ) (μ := μ) (ρ := ρ) address client uid s) :
    s.Traced address client uid := by
  induction run with
  | start ok =>
    simp only [InputMethod.start,bind,Except.bind,pure,Except.pure] at ok
    repeat' first | contradiction | split at ok
    all_goals
      cases ok
      exact ⟨fun p m => by cases m; exact .start (by assumption),fun _ m => (nomatch m)⟩
  | next _ turn ih => exact turn_traced ih turn

/-- From the start of a connection, a text that goes to a window is the character of a returned key, or it stands for an
output that one accepted signal of the daemon brought. In both cases its field is that of now. The end of a
composition needs no signal. -/
theorem Reachable.delivered {next : State lim} {app : Windows.State σ μ lim} {o : Owner} {e : TextEvent}
    (run : Reachable (σ := σ) (μ := μ) (ρ := ρ) address client uid s)
    (ok : s.drain (ρ := ρ) app = (next,some (.native o (.text e)))) :
    ∃ w t, (s.sync app).Current app o w t ∧
      ((∃ c, (s.sync app).Companion t c ∧ e = .commit (String.singleton c)) ∨ e = .cancel ∨
       ∃ out event editor, ticketOf out = t ∧ reads out = some event ∧ Said (lim := lim) address client uid out ∧
        w.host.route.editor = some editor ∧ e = Adapter.prepared event ∧ Adapter.Suits editor.input event) := by
  obtain ⟨w,t,here,h⟩ := State.drain_text ok
  refine ⟨w,t,here,?_⟩
  rcases h with h | ⟨out,event,editor,⟨_,first⟩,of,read,ed,rfl,suits⟩
  · exact .inl h
  have m : out ∈ (s.sync app).pending.1 := List.mem_of_head? first
  by_cases says : out.Says
  · exact .inr (.inr ⟨out,event,editor,of,read,(sync_traced run.traced).2 out m says,ed,rfl,suits⟩)
  · refine .inr (.inl ?_)
    cases out with
    | key => cases read
    | forward => exact (says trivial).elim
    | text t v => cases v <;> first | exact (says trivial).elim | (cases read; rfl)
end

/-- A waiting text for the field of now that suits its editor is delivered. -/
theorem State.drain_delivers {state : State lim} {app : Windows.State σ μ lim} {o : Owner}
    {w : Windows.WindowState μ lim} {t : Service.Ticket} {e : TextEvent} {editor : Route.Editor lim}
    (here : (state.sync app).Current app o w t) (waits : (state.sync app).Waits (.text t e))
    (ed : w.host.route.editor = some editor) (suits : Adapter.Suits editor.input e) :
    (state.drain (ρ := ρ) app).2 = some (.native o (.text (Adapter.prepared e))) := by
  simp only [State.drain,Id.run,pure]
  generalize state.sync app = s at here waits ⊢
  obtain ⟨on,active,lives,stored,live⟩ := here
  obtain ⟨trailing,head⟩ := waits
  rw [current_iff.mpr ⟨on,active,lives,stored⟩]
  dsimp only
  rw [trailing]
  dsimp only
  cases pending : s.pending.1 with
  | nil => rw [pending] at head; cases head
  | cons first rest =>
  rw [pending] at head
  cases head
  have mine := (Adapter.State.live_iff.mp live).1
  simp only [Service.Output.forFocus,mine,beq_self_eq_true,↓reduceIte]
  rw [Adapter.State.accept_text.mpr ⟨rfl,live,editor,ed,rfl,suits⟩]

end LeanGtk.X11.InputMethod
