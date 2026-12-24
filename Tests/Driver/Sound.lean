import LeanGtk.Driver.Audio
import Tests.Kit.Suite

/-! # Threads and scopes of the sound driver (Plan.md §3.4, §4.15 M-10, §5.10)

Runs without a sound server and looks for none: the session gets an empty environment, so it
reads no file and opens no socket. The tests against real servers are in `scripts/test-audio.sh`
(task 20.17). On Windows the worker waits on an event, and the session runs on a device that refuses;
`scripts/test-win-sound.sh` has the real one. -/

namespace Tests.Driver.Sound
open LeanGtk LeanGtk.Driver LeanGtk.Driver.Audio

private def fails {α : Type} (action : IO α) : IO Bool := do
  try discard action; return false catch _ => return true

private def one : ByteArray := ⟨#[1]⟩

/-- A byte wakes the other end, a full buffer gives 0, and nothing works after the scope. -/
private def pair : IO Nat := do
  let mut bad := 0
  let (a, full, woken, quiet) ← Posix.withPair fun a b => do
    let mut full := false
    for _ in [0:1000000] do
      if (← a.write one) == 0 then full := true; break
    let woken := (← b.poll false (some 2000)).readable
    repeat
      match ← b.read 65536 with
      | some _ => pure ()
      | none => break
    return (a, full, woken, ! (← b.poll false (some 0)).readable)
  bad := bad + (← expect "a full pair refuses without an error" full)
  bad := bad + (← expect "the other end is readable" woken)
  bad := bad + (← expect "and quiet when read empty" quiet)
  bad := bad + (← expect "closed after the scope" (← fails (a.write one)))
  return bad

/-- The worker hears of every change and is joined on return and on an exception. -/
private def worker (ring : DeviceAudio.Worker Unit) : IO Nat := do
  let mut bad := 0
  for throws in [false, true] do
    let wanted ← IO.mkRef 0
    let seen ← IO.mkRef 0
    let ending ← IO.mkRef false
    let ended ← IO.mkRef false
    let work (wait : Option Nat → IO Unit) : IO Unit := do
      repeat
        seen.set (← wanted.get)
        if ← ending.get then break
        wait none
      ended.set true
    let threw ← fails <| ring work (ending.set true) fun wake => do
      for i in [1:50] do
        wanted.set i
        wake
        let mut patience := 5000
        while (← seen.get) < i && patience > 0 do
          IO.sleep 1
          patience := patience - 1
      if throws then throw (.userError "body")
    bad := bad + (← expect "every wake-up is heard" ((← seen.get) == 49))
    bad := bad + (← expect "the worker is joined" (← ended.get))
    bad := bad + (← expect "the exception passes" (threw == throws))
  return bad

/-- A wait is rounded up, so the time has really passed. -/
private def rounding (ring : DeviceAudio.Worker Unit) : IO Nat := do
  let waited ← IO.mkRef 0
  let work (wait : Option Nat → IO Unit) : IO Unit := do
    let before ← Posix.now
    wait (some 1500001)
    waited.set ((← Posix.now) - before)
  -- No wake-up before the wait is over.
  ring work (pure ()) fun _ => do
    let mut patience := 5000
    while (← waited.get) == 0 && patience > 0 do
      IO.sleep 1
      patience := patience - 1
  expect "waits are rounded up" ((← waited.get) ≥ 1500001)

/-- A session with a body that gives nothing back. -/
private abbrev Within := Audio.Config → (Audio.Session → IO Unit) → IO Unit

/-- Without a server or a device the sound is silent, the reason is known, and the end is prompt. -/
private def silent (within : Within) : IO Nat := do
  let mut bad := 0
  let log ← IO.mkRef (#[] : Array String)
  let cfg : Audio.Config := { applicationName := "tests", log := fun s => log.modify (·.push s) }
  let before ← Posix.now
  let ended ← IO.mkRef none
  within cfg fun s => do
    let first ← s.handle (.start 0 {})
    discard <| s.handle (.write 0 ⟨Array.replicate 1920 1⟩)
    IO.sleep 100
    let last ← s.handle (.query 0)
    ended.set (some (s, first, last, ← s.handle (.stop 0)))
  let some (session, first, last, stopped) ← ended.get | expect "the body runs" false
  bad := bad + (← expect "start is answered" first.isSome)
  bad := bad + (← expect "the status has the reason"
    (last.any fun s => match s.state with | .failed _ => true | _ => false))
  bad := bad + (← expect "the silent device plays" (last.any fun s => s.accepted == 480 && s.delivered == 480))
  bad := bad + (← expect "stop closes" (stopped.any (·.state == .closed)))
  bad := bad + (← expect "the reason is logged once" ((← log.get).size == 1))
  bad := bad + (← expect "refused after the scope" (← session.handle (.query 0)).isNone)
  -- A log that throws does no harm, and playing streams on the silent device do not delay the end.
  within { cfg with log := fun _ => throw (.userError "log") } fun s => do
    discard <| s.handle (.start 0 {})
    discard <| s.handle (.write 0 ⟨Array.replicate 40000 1⟩)
  bad := bad + (← expect "prompt end" ((← Posix.now) - before < 2000000000))
  bad := bad + (← expect "an invalid name is refused at once"
    (← fails (within { applicationName := "a\x00b" } fun _ => pure ())))
  return bad

/-- A device that refuses every stream, under the driver that Windows and macOS share. -/
private def deaf (worker : DeviceAudio.Worker Unit) : Within :=
  let no {α : Type} : IO α := throw (.userError "no sound device")
  DeviceAudio.withDevice (Q := Unit)
    { start := fun _ _ _ _ _ => no, write := fun _ _ => no, status := fun _ => no
      hold := fun _ _ => no, flush := fun _ => no, close := fun _ => no } worker

/-- The driver's scopes and threads. -/
def suite : Suite where
  name := "driver.sound"
  run := do
    if System.Platform.isWindows then
      let ring : DeviceAudio.Worker Unit := WinAudio.withWorker
      return (← worker ring) + (← rounding ring) + (← silent (deaf ring))
    let ring : DeviceAudio.Worker Unit := fun work =>
      withWorker fun ear => work fun wait => discard (pause ear wait)
    return (← pair) + (← worker ring) + (← rounding ring) + (← silent (withSessionAt {}))
      + (← silent (deaf ring))

end Tests.Driver.Sound
