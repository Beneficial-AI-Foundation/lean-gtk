import LeanGtk.Driver.Posix
import LeanGtk.Driver.Worker
import LeanGtk.Backend.Authentication.Compositor
import LeanGtk.Backend.Authentication.Desk

/-! # Trusted authentication on GNOME (Plan.md §4.10 B-3, §4.11 C-1, C-5; docs/authentication.md)

The transport for `Authentication.Desk`. Only `Driver.Wayland.run` uses it. A thread of its own talks to the
buses, so the loop of the window never waits for them:

1. It asks the session bus whether the compositor of this window is GNOME Shell (`Authentication.Compositor`). If
   not, or if there is no answer within `patience`, the system bus is not opened and every request gets `unavailable`.
2. It connects to the system bus. The connection is made once. After it is lost every request gets `unavailable`.
3. It sleeps until a bus, the loop of the window or the deadline of the open request wakes it.

The loop changes the desk under a mutex and wakes the thread with a byte. Every outcome goes back as a
late answer (`Driver.Late`). There is no other way from here to the program.

**Addresses.** `Buses.system` are the fixed sockets of the system. No environment variable is read. -/

namespace LeanGtk.Driver.Authentication
open LeanGtk.Authentication
open DBus

variable {ε ρ : Type} {lim : Limits}

/-- Where the two buses are. -/
inductive Buses where
  /-- `/run/dbus/system_bus_socket`, and `/run/user/N/bus` for the user N of this process. -/
  | system
  /-- Two private buses, for tests. A host that uses this in a product trusts whoever made them with the answer. -/
  | explicit (systemBus sessionBus : Address)

/-- What a host gives to `Driver.Wayland.run`: how the program asks, for which purposes, and where. -/
structure Grant (ε ρ : Type) extends Door ε ρ where
  buses : Buses := .system
  /-- For the host: why the request of this effect is `unavailable`, once for each. The program does not get it. It runs
  in the thread of the service, which waits for it. An exception is dropped. -/
  report : EffectId → Reason → IO Unit := fun _ _ => pure ()

/-- The bus of the system. Only root can put a socket there, so whoever answers for polkit there is trusted. -/
def systemPath : String := "unix:path=/run/dbus/system_bus_socket"

/-- The bus of this user's session. -/
def sessionPath (user : UInt32) : String := s!"unix:path=/run/user/{user}/bus"

private def Buses.addresses (user : UInt32) : Buses → Result (Address × Address)
  | .explicit systemBus sessionBus => .ok (systemBus,sessionBus)
  | .system => do
    return (← Address.parse .default systemPath,← Address.parse .default (sessionPath user))

/-- A bus must take or give something in this time while it owes us something. Not inline: compiled code would parse the
number again in each round. -/
@[noinline] private def patience : Nat := 10000000000

/-- For the last messages after the window has gone. -/
private def farewell : Nat := 500000000

private structure Shared (lim : Limits) where
  desk : Desk lim := .initial
  /-- When the window went. -/
  ended : Option Nat := none

/-- The service of one run. -/
structure Hall (ε ρ : Type) (lim : Limits) where
  private mk ::
  private grant : Grant ε ρ
  private late : Late ρ
  private shared : Std.Mutex (Shared lim)
  /-- A byte written to `ring` ends the wait of the thread at `ear`. -/
  private ring : Posix.Socket
  private ear : Posix.Socket
  private thread : IO.Ref (Option (_root_.Task (Except IO.Error Unit)))

private def Hall.wake (h : Hall ε ρ lim) : IO Unit := discard (h.ring.write (ByteArray.empty.push 1))

private def Hall.change (h : Hall ε ρ lim) (i : Desk.Input) : BaseIO Unit :=
  h.shared.atomically (modify fun s => {s with desk := s.desk.step h.grant.config i})

private def Hall.tell (h : Hall ε ρ lim) (i : Link.Input) : IO Unit := do
  h.change (.step (← IO.monoNanosNow) i)

/-- Give the outcomes to the loop, the oldest first. False if its queue is full: then they wait here. -/
private def Hall.deliver (h : Hall ε ρ lim) : IO Bool := do
  repeat
    let desk := (← h.shared.atomically get).desk
    let some (told,_) := desk.next | return true
    if (← h.late.answer told.effect (some (h.grant.reply told))) matches .error (.limitExceeded ..) then
      return false
    -- Only this thread fetches, so the oldest one is still the same.
    h.shared.atomically (modify fun s => match s.desk.next with
      | some (_,desk) => {s with desk}
      | none => s)
    if let some why := desk.why then
      try h.grant.report told.effect why catch _ => pure ()
  return true

/-- Move bytes once, or wait for the bus, for the loop of the window or for this time. The answer is what the
pump has to hear. -/
private def exchange {α : Type} (socket ear : Posix.Socket) (write : Option (ByteArray × Nat)) (most : Nat)
    (latest : Option Nat) : IO (Option (Pump.Input α)) := do
  let now ← IO.monoNanosNow
  let (bus,woken) ← socket.waitPair ear write.isSome false (latest.map (· - now))
  if woken.readable then discard (ear.read 65536)
  if let some (bytes,offset) := write then
    if bus.writable then
      let n ← socket.write bytes offset
      if n != 0 then return some (.written n)
  if bus.readable && most != 0 then
    return (← socket.read most).map fun bytes => if bytes.isEmpty then .eof else .read bytes
  if bus.hangup || bus.error then return some .eof
  return none

/-- Ask the session bus about the compositor. `none` if there is no answer in time. -/
private def Hall.seated (h : Hall ε ρ lim) (address : Address) (peer : UInt64) : IO (Option Bool) :=
  Posix.withBus address fun socket user => do
    let facts : Compositor.Facts := ⟨peer.toUInt32,(peer >>> 32).toUInt32,← IO.Process.getPID,user⟩
    let mut pump ← checked (Pump.start Limits.default (Compositor.service address facts) user)
    let latest := (← IO.monoNanosNow) + patience
    repeat
      if (← h.shared.atomically get).ended.isSome || (← IO.monoNanosNow) ≥ latest then return none
      let input ← if pump.more then pure (some .pump)
        else exchange socket h.ear pump.write? pump.readLimit (some latest)
      if let some input := input then
        let out ← checked (Pump.step pump input)
        if let some answer := out.messages[0]? then return some answer
        pump := out.state
    return none

/-- Serve the adapter on the system bus, until that is lost or the window has gone. -/
private def Hall.converse (h : Hall ε ρ lim) (address : Address) : IO Unit :=
  Posix.withBus address fun socket user => do
    h.tell (.opened address user)
    -- When the bus must have taken our bytes or registered us.
    let mut due : Option Nat := none
    repeat
      h.tell (.adapter .poll)
      let delivered ← h.deliver
      let s ← h.shared.atomically get
      let some wire := s.desk.link.wire | return
      let now ← IO.monoNanosNow
      if let some t := s.ended then
        if now ≥ t + farewell || wire.uniqueName.isNone ||
          (wire.write?.isNone && s.desk.link.adapter.queue.isEmpty) then return
      due := if wire.write?.isSome || wire.uniqueName.isNone then some (due.getD (now + patience)) else none
      if due.any (· ≤ now) then return
      let latest := [due,s.desk.wakeAt,s.ended.map (· + farewell),
        if delivered then none else some (now + 50000000)].reduceOption.min?
      let input ← if wire.more then pure (some .pump)
        else exchange socket h.ear wire.write? wire.readLimit latest
      if let some input := input then
        if input matches .written _ then due := none
        h.tell (.bytes input)

/-- The thread. Whatever fails ends the connection, and with it the open request, and nothing else. -/
private def Hall.work (h : Hall ε ρ lim) (peer : UInt64) : IO Unit := do
  try
    let (systemBus,sessionBus) ← checked (h.grant.buses.addresses (peer >>> 32).toUInt32)
    if let some seat ← h.seated sessionBus peer then
      h.tell (.adapter (.seat seat))
      if seat then h.converse systemBus
  catch _ => pure ()
  h.tell .broken
  -- No bus is left. The requests that still come are refused by the protocol.
  repeat
    let delivered ← h.deliver
    if (← h.shared.atomically get).ended.isSome then return
    if (← h.ear.wait false (if delivered then none else some 50000000)).readable then
      discard (h.ear.read 65536)

/-! ## For the loop of the window -/

/-- Make the service of one run, which gives its outcomes to `late`, for the time of `use`. -/
def within {α : Type} (grant : Grant ε ρ) (late : Late ρ) (use : Hall ε ρ lim → IO α) : IO α :=
  Posix.withPair fun ring ear => do
    let h : Hall ε ρ lim := ⟨grant,late,← Std.Mutex.new {},ring,ear,← IO.mkRef none⟩
    try use h finally
      let now ← IO.monoNanosNow
      h.change .shut
      h.change (.step now (.adapter .poll))
      h.shared.atomically (modify fun s => {s with ended := some now})
      h.wake
      if let some thread ← h.thread.get then discard (IO.wait thread)

/-- The window is connected to a compositor. `peer` has the user of its process in the upper half and the
number of the process in the lower one, as the kernel gave them. Call it once. -/
def Hall.start (h : Hall ε ρ lim) (peer : UInt64) : IO Unit := do
  h.thread.set (some (← IO.asTask (prio := .dedicated) (h.work peer)))

/-- The presses of the window, before effects are carried out. -/
def Hall.presses (h : Hall ε ρ lim) : Option (Instant × Activation.State) → BaseIO Unit
  | some (start,ledger) => h.change (.presses start ledger)
  | none => pure ()

/-- Take an effect of the program if it is for this service. The outcome comes as a late answer. -/
def Hall.effect (h : Hall ε ρ lim) (id : EffectId) (e : ε) : IO (Option (Backend.Jobs.Answer ρ)) := do
  let some request := h.grant.effect e | return none
  h.tell (.adapter (.effect window id request))
  h.wake
  return some (match request with
    | .ask _ => .later
    | .withdraw => .now none)
end LeanGtk.Driver.Authentication
