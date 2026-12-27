import LeanGtk.Backend.DBus.Session

/-! # Bounded desktop bus scheduling (Plan.md §3.4, §3.7, §4.9–10)

One step accepts a transport result, an application update, or one drain
request. Commit the state and deliver its messages exactly once. When
`more` is set, schedule `.pump` before blocking. Otherwise poll for reads
up to `readLimit` AND for writes whenever `write?` is present. Acknowledge
only the bytes written. Zero means wait for readiness. Alternate ready
directions and yield to the display between turns. Reads under pressure
fill at most the remaining input budget. Once full, only write progress
can release it. The driver must enforce its own stall deadline.

The single write batch stays immutable through short writes. Finishing
it enables draining any staged input without waiting for a new read.
EOF closes the read side, then drains staged input and queued replies.
A hard transport error or a failed step terminates this session.
-/

namespace LeanGtk.DBus.Pump

/-- Only Session can construct wire traffic. The service supplies typed
requests and receives the serial assigned to each one in order. -/
inductive Request where
  | call (method : Client.Call)
  | resolve (name : String)
  | subscribe (rule : Session.Rule)
  | unsubscribe (rule : Session.Rule)
  | signal (path interface member signature : String) (body : List Wire.Value)
      (destination : Option String := none)

/-- Ordered service work. Tags are local bookkeeping for the issued callback. -/
inductive Command where
  | send (tag : UInt32) (request : Request)
  | cancel (serial : UInt32)
  | expose (methods : List Export.Method)

/-- Application-defined state plus one bounded batch of commands and notifications. -/
structure Decision (σ μ : Type) where
  model : σ
  commands : Array Command := #[]
  messages : Array μ := #[]

/-- Explicit startup grant and pure service handlers. Startup runs once on
successful Hello. Application updates can refresh immutable export snapshots.
Only checked live events reach receive. The service owns its model limits. -/
structure Config (σ α μ : Type) where
  address : Address
  initial : σ
  startup : σ → String → Result (Decision σ μ)
  receive : σ → Session.Event → Result (Decision σ μ)
  application : σ → α → Result (Decision σ μ)
  issued : σ → UInt32 → UInt32 → σ := fun s _ _ => s
  disconnected : σ → Array μ := fun _ => #[]
  /-- What to send when the host ends the session by itself. No reply to it is read. -/
  farewell : σ → Array Command := fun _ => #[]

/-- An opaque authenticated-session pump. The write offset is relative to
the original, unmodified batch. Any staged input follows the session slice. -/
structure State (σ α μ : Type) (lim : Limits) where
  private mk ::
  private cfg : Config σ α μ
  model : σ
  private session : Session.State lim
  private authPrefix : Option Nat := some 0
  private staged : ByteArray := .empty
  private inspect : Bool := false
  private bytes : ByteArray := .empty
  private offset : Nat := 0
  private ending : Bool := false
  closed : Bool := false

/-- A nonempty read, write acknowledgment, read-side EOF, internal drain,
or a live application update. A would-block read requires no transition. -/
inductive Input (α : Type) where
  | read (chunk : ByteArray)
  | written (count : Nat)
  | eof
  | pump
  | application (value : α)

/-- Replace the previous state and consume this batch of messages in order. -/
structure Output (σ α μ : Type) (lim : Limits) where
  state : State σ α μ lim
  messages : Array μ := #[]

variable {σ α μ : Type} {lim : Limits}

/-- Begin on the configured connected endpoint with an explicit effective UID. -/
def start (lim : Limits) (cfg : Config σ α μ) (uid : UInt32) :
    Result (State σ α μ lim) := do
  lim.check .eventQueue 1
  let (session,bytes) ← Session.start lim cfg.address uid
  return {cfg,session,bytes,model := cfg.initial}

/-- Registered identity of this live connection. -/
def State.uniqueName (s : State σ α μ lim) : Option String :=
  if s.closed then none else s.session.uniqueName

/-- The nonempty outstanding suffix as a buffer and a starting offset.
The transport can send directly from the original storage. -/
def State.write? (s : State σ α μ lim) : Option (ByteArray × Nat) :=
  if s.offset < s.bytes.size then some (s.bytes,s.offset) else none

/-- Exact pending byte count including partial authentication and staged reads. -/
def State.buffered (s : State σ α μ lim) : Nat :=
  s.session.buffered + s.authPrefix.getD 0 + s.staged.size

/-- A drain turn is runnable without waiting for the socket. -/
def State.more (s : State σ α μ lim) : Bool :=
  !s.closed && s.write?.isNone && (s.inspect || !s.staged.isEmpty || s.ending)

/-- Poll the read side under write pressure while input capacity remains. -/
def State.readLimit (s : State σ α μ lim) : Nat :=
  if s.more || s.ending || s.closed then 0 else min 65536 (lim.displayReply - s.buffered)

/-- Keep application updates with their producer until ready. -/
def State.canSubmit (s : State σ α μ lim) : Bool :=
  !s.ending && !s.more && s.write?.isNone && s.uniqueName.isSome

private def send (s : Session.State lim) : Request → Result (Session.Write lim)
  | .call c => s.call c
  | .resolve name => s.resolve name
  | .subscribe r => s.subscribe r
  | .unsubscribe r => s.unsubscribe r
  | .signal p i m sig body dest => s.emit p i m sig body dest

-- A protocol-generated method reply precedes the service's follow-up
-- traffic. Failure admits neither the callback's new state nor its output.
private def decideBatch (s : State σ α μ lim) (d : Decision σ μ)
    (reply : ByteArray := .empty) : Result (Output σ α μ lim) := do
  lim.check .eventQueue d.commands.size
  lim.check .eventQueue d.messages.size
  lim.check .displayReply reply.size
  let mut bytes := reply
  let mut session := s.session
  let mut model := d.model
  for cmd in d.commands do
    match cmd with
    | .cancel serial => session ← session.cancel serial
    | .expose methods => session ← session.expose methods
    | .send tag req =>
      let w ← send session req
      lim.check .displayReply (bytes.size + w.bytes.size)
      bytes := bytes ++ w.bytes
      session := w.state
      model := s.cfg.issued model tag w.serial
  return ⟨{s with session,model,bytes,offset := 0},d.messages⟩

/-- The last bytes of a session that the host is about to close: the rest of a batch that was begun,
and then what the service still has to say. A batch of which nothing was sent is dropped, so a call
that needs a check at its first byte cannot leave here without it. Empty if there is nothing to say or
the session cannot say it. -/
def State.parting (s : State σ α μ lim) : ByteArray :=
  if s.uniqueName.isNone || (s.cfg.farewell s.model).isEmpty then .empty
  else match decideBatch s {model := s.model,commands := s.cfg.farewell s.model} with
    | .ok out =>
      let rest := if s.offset == 0 then ByteArray.empty else s.bytes.extract s.offset s.bytes.size
      rest ++ out.state.bytes
    | .error _ => .empty

private def feed (s : State σ α μ lim) (chunk : ByteArray) :
    Result (Output σ α μ lim) := do
  let r ← s.session.feed chunk
  let waiting := r.event matches .need
  let authPrefix := if waiting then s.authPrefix.map (· + chunk.size) else none
  let state := {s with session := r.state,authPrefix,staged := .empty,
                        inspect := !waiting && r.state.buffered != 0}
  if waiting then
    if s.ending then
      r.state.eof
      let messages := s.cfg.disconnected s.model
      lim.check .eventQueue messages.size
      return ⟨{state with closed := true},messages⟩
    if state.readLimit == 0 then throw (.protocol "D-Bus" "incomplete frame exhausted input budget")
    return {state}
  match r.event with
  | .registered name => decideBatch state (← s.cfg.startup s.model name) r.send
  | .authenticated _ | .ignored | .need =>
    lim.check .displayReply r.send.size
    return {state := {state with bytes := r.send}}
  | event =>
    if r.state.uniqueName.isNone then throw (.protocol "D-Bus" "Hello failed")
    decideBatch state (← s.cfg.receive s.model event) r.send

/-- Drive no more than one authentication or message transition. A final
write acknowledgment only schedules work, so it cannot consume a second
input budget or rerun a service callback. -/
def step (s : State σ α μ lim) (input : Input α) : Result (Output σ α μ lim) := do
  if s.closed then throw (.invalidArgument "D-Bus pump closed")
  match input with
  | .written count =>
    let some (bytes,offset) := s.write? | throw (.invalidArgument "no pending D-Bus write")
    if count > bytes.size - offset then throw (.invalidArgument "excess D-Bus acknowledgment")
    let state := if offset + count == bytes.size then {s with bytes := .empty,offset := 0}
      else {s with offset := offset + count}
    return {state}
  | .read chunk =>
    if chunk.isEmpty || chunk.size > s.readLimit then throw (.invalidArgument "D-Bus read budget")
    if s.write?.isSome then return {state := {s with staged := s.staged ++ chunk}}
    feed s chunk
  | .pump =>
    if !s.more then throw (.invalidArgument "no D-Bus work to drain")
    feed s s.staged
  | .application value =>
    if !s.canSubmit then throw (.invalidArgument "D-Bus service busy")
    decideBatch s (← s.cfg.application s.model value)
  | .eof =>
    if s.ending then throw (.invalidArgument "repeated D-Bus EOF")
    return {state := {s with ending := true}}

end LeanGtk.DBus.Pump
