import LeanGtk.Driver.Posix
import LeanGtk.Backend.DBus.Session
import Tests.Kit.Suite

/-! # Scoped Linux bus transport (Plan.md §3.4, §4.11 C-0)

Ordinary tests exercise pure address validation. scripts/test-bus-transport.sh
also supplies two fresh daemon addresses and the expected effective UID.
-/

namespace Tests.Driver.BusTransport
open LeanGtk LeanGtk.Driver.Posix

private def names : Bool := Id.run do
  if socketName (.path "/tmp/bus".toUTF8) != some ("/tmp/bus".toUTF8.push 0) ||
      socketName (.abstractName ⟨#[255,1]⟩) != some ⟨#[0,255,1]⟩ ||
      socketName (.path "relative".toUTF8) != none then return false
  for b in [ByteArray.empty,⟨#[47,0,2]⟩,⟨Array.replicate 108 47⟩] do
    if (socketName (.path b)).isSome || (socketName (.abstractName b)).isSome then return false
  return (socketName (.abstractName ⟨Array.replicate 107 2⟩)).isSome &&
    Ready.pair 0x1010 == (Ready.decode 16,Ready.decode 16)

private def check (ok : Bool) (why : String) : IO Unit :=
  unless ok do throw (.userError why)

private def expectFailure {α : Type} (action : IO α) : IO Unit := do
  try
    let _ ← action
  catch _ => return
  throw (.userError "unexpected socket success")

private def checked {α : Type} : Result α → IO α
  | .ok x => pure x
  | .error e => throw (.userError e.toMessage)

private def writeAll (s : Socket) (data : ByteArray) : IO Unit := do
  let mut pos := 0
  for _ in [:data.size] do
    if pos == data.size then return
    check (← s.poll true (some 2000)).writable "blocked private bus"
    pos := pos + (← s.write data pos)
  check (pos == data.size) "short send"

private def register (s other : Socket) (addr : DBus.Address) (uid : UInt32) : IO String := do
  let (initial,auth) ← checked (DBus.Session.start .default addr uid)
  writeAll s auth
  let mut state := initial
  for _ in [:64] do
    let (ready,_) ← s.pollPair other false false (some 2000)
    check ready.readable "expected private bus reply"
    let some chunk ← s.read (min 31 state.capacity) | continue
    check (!chunk.isEmpty) "unexpected EOF"
    let step ← checked (state.feed chunk)
    state := step.state
    writeAll s step.send
    if let .registered name := step.event then return name
  throw (.userError "private bus registration timeout")

private def pollMany (a b : Socket) : IO Unit := do
  for _ in [:256] do
    let (first,second) ← a.pollPair b true false (some 0)
    check (first.writable && !second.writable) "reversed readiness flags"

private def exercise (left right : DBus.Address) (uid : Nat) : IO Unit := do
  let escaped ← withBus left fun a who => do
    check (who.toNat == uid) "wrong effective UID"
    expectFailure (a.pollPair a false false (some 0))
    let expired ← withBus right fun b other => do
      check (who == other) "different effective UIDs"
      expectFailure (a.pollPair b false false (some 0x80000000))
      let task ← IO.asTask (pollMany a b)
      pollMany b a
      if let .error e := task.get then throw e
      let name ← register a b left who
      check (DBus.Wire.validUniqueName name) "bad filesystem bus name"
      -- Drain the first bus's NameAcquired before waiting on the other socket.
      for _ in [:32] do
        if !(← a.poll false (some 10)).readable then break
        let _ ← a.read 65536
      let name ← register b a right other
      check (DBus.Wire.validUniqueName name) "bad abstract bus name"
      return b
    expectFailure (expired.pollPair a false false (some 0))
    let ref ← IO.mkRef (none : Option Socket)
    expectFailure (withBus right fun socket _ => do
      ref.set (some socket)
      throw (IO.userError "deliberate exception") : IO Unit)
    let some closed ← ref.get | throw (.userError "no test socket")
    expectFailure (closed.read 1)
    return a
  escaped.close
  expectFailure (escaped.poll true (some 0))

/-- The native round trip requires explicit private addresses supplied by the harness. -/
def suite : Suite where
  name := "driver.bus-transport"
  run := do
    let failures ← expect "local endpoint boundaries and paired interruption" names
    let some left ← IO.getEnv "LGTK_TEST_PATH_BUS" | return failures
    let some right ← IO.getEnv "LGTK_TEST_ABSTRACT_BUS" | return failures+1
    let some uid ← IO.getEnv "LGTK_TEST_BUS_UID" | return failures+1
    let some who := uid.toNat? | return failures+1
    try
      exercise (← checked (DBus.Address.parse .default left))
        (← checked (DBus.Address.parse .default right)) who
      IO.println "private bus transport: both Hellos and paired polling passed"
      return failures
    catch e =>
      IO.eprintln s!"driver.bus-transport: {e}"
      return failures+1

end Tests.Driver.BusTransport
