import LeanGtk.Driver.Run
import Tests.Kit.Suite

/-! # Answers from other threads (Plan.md §3.4, §4.11 C-2)

`Driver.Late` and the wake-up of the X11 loop with real threads and descriptors, without a display.
On Windows only the queue is tested here, because there are no socket pairs; `Tests/Win/LateLive.lean`
has the wake-up of the Win32 loop. -/

namespace Tests.Driver.Late
open LeanGtk LeanGtk.Driver

private def throws {α : Type} (action : IO α) : IO Bool := do
  try discard action; return false catch _ => return true

private def absent : Result Unit → Bool
  | .error (.notFound _) => true
  | _ => false

/-- Before, during and after the run, at the limit, and with a second run. -/
private def life : IO Nat := do
  let bad ← IO.mkRef 0
  let expect := fun what ok => do bad.modify (· + (← expect what ok))
  let late : Late Nat ← Late.new
  let wakes ← IO.mkRef 0
  let used ← IO.mkRef false
  expect "nothing before the run" (absent (← late.answer 1 (some 1)))
  let wake := do wakes.modify (· + 1); throw (.userError "ignored")
  let ended ← throws <| late.serve (α := Unit) wake do
    let first := (← late.answer 1 (some 10)).isOk && (← late.answer 2 none).isOk
    expect "accepted and woken twice" (first && (← wakes.get) == 2)
    expect "a second run at once is refused"
      (← throws (late.serve (pure ()) (used.set true)))
    let got := [← late.take,← late.take,← late.take]
    expect "in order, each once" (got == [some (1,some 10),some (2,none),none])
    let limit := Limits.default.eventQueue
    let mut taken := 0
    for i in [0:limit+10] do
      if (← late.answer i (some i)).isOk then taken := taken + 1
    let full := match ← late.answer 0 none with
      | .error (.limitExceeded .eventQueue ..) => true
      | _ => false
    expect s!"at most {limit} wait" (taken == limit && full && (← wakes.get) == 2 + limit)
    expect "one place is free after one answer is fetched"
      ((← late.take) == some (0,some 0) && (← late.answer 7 none).isOk && !(← late.answer 7 none).isOk)
    throw (.userError "the run fails")
  let before ← wakes.get
  expect "the error of the run passes" ended
  expect "nothing after the run, and no wake-up"
    (absent (← late.answer 1 (some 1)) && (← late.take).isNone && (← wakes.get) == before)
  expect "a later run is refused before it begins"
    ((← throws (late.serve (pure ()) (used.set true))) && !(← used.get))
  bad.get

/-- `within` serves the run only for a program with late effects. -/
private def optional : IO Nat := do
  let wakes ← IO.mkRef 0
  let wake := wakes.modify (· + 1)
  let late : Late Nat ← Late.new
  let effects : LateEffects Unit Nat := ⟨late,fun _ _ => return .later⟩
  let plain ← Late.within wake (none : Option (LateEffects Unit Nat)) (return (← late.answer 1 none).isOk)
  let served ← Late.within wake (some effects) (return (← late.answer 1 none).isOk)
  return (← expect "without late effects nothing is served" !plain) +
    (← expect "with them answers wake the loop" (served && (← wakes.get) == 1 &&
      absent (← late.answer 1 none)))

private def one : ByteArray := ⟨#[1]⟩

/-- The bell among two sockets that never speak: no early return, one wake-up for many bytes. -/
private def ring : IO Nat := Posix.withPair fun a farA => Posix.withPair fun b farB =>
    Posix.withPair fun out ear => do
  let mut bad := 0
  let bell := Driver.bell ear
  let calm ← bell.waitPair a b false false (some 1000000)
  bad := bad + (← expect "silence" (!calm.2 && !calm.1.1.readable && !calm.1.2.readable))
  for _ in [0:3] do discard (out.write one)
  bad := bad + (← expect "three bytes are one wake-up"
    ((← bell.wait a false none).2 && !(← bell.wait a false (some 0)).2))
  discard (out.write one)
  bad := bad + (← expect "also among three" ((← bell.waitPair a b false false none).2))
  discard (farA.write one)
  let (first,woken) ← bell.waitPair a b false true none
  bad := bad + (← expect "each socket in its place" (!woken && first.1.readable && !first.1.writable &&
    !first.2.readable && first.2.writable))
  discard (farB.write one)
  -- The other order of the descriptors.
  let ((second,first),_) ← bell.waitPair b a false false none
  bad := bad + (← expect "in the order of the caller" (first.readable && second.readable && !first.writable))
  bad := bad + (← expect "one socket twice is refused" ((← throws (bell.waitPair a a false false none)) &&
    (← throws (bell.waitPair a ear false false none))))
  -- A full pair refuses the byte, and the wake-up is pending.
  let mut full := false
  for _ in [0:1000000] do
    if (← out.write one) == 0 then full := true; break
  bad := bad + (← expect "a full pair still wakes" (full && (← bell.wait a false none).2))
  return bad

/-- Many threads, and a loop that blocks without a limit of its own whenever it is told that nothing
waits. A lost wake-up shows as a wait of ten seconds. -/
private def storm : IO Nat := Posix.withPair fun a _ => Posix.withPair fun out ear => do
  let threads := 6
  let each := 3000
  let late : Late Nat ← Late.new
  let bell := Driver.bell ear
  let (got,lost) ← late.serve (discard (out.write one)) do
    let tasks ← (List.range threads).mapM fun k => IO.asTask (prio := .dedicated) do
      for i in [0:each] do
        repeat
          if (← late.answer k (some i)).isOk then break
          IO.sleep 1
    let mut got : Array (Array Nat) := .replicate threads #[]
    let mut lost := false
    let mut count := 0
    while count < threads * each && !lost do
      if (← bell.wait a false (some 10000000000)).2 then
        repeat
          let some (k,some i) ← late.take | break
          got := got.modify k (·.push i)
          count := count + 1
      else lost := true
    for t in tasks do discard (IO.wait t)
    return (got,lost)
  return (← expect "no wake-up is lost" (!lost)) +
    (← expect "every answer once, in the order of its thread" (got.all (· == Array.range each)))

/-- The queue between threads and the bell of the X11 loop. -/
def suite : Suite where
  name := "driver.late"
  run := do
    let a := (← life) + (← optional)
    if System.Platform.isWindows then return a
    return a + (← ring) + (← storm)

end Tests.Driver.Late
