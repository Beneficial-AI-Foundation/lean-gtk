import LeanGtk.Audio.Request
import LeanGtk.Driver.Posix

/-! # What the sound drivers have in common (Plan.md §3.4, §4.15 M-10, §5.10)

The type of a session and its settings, and a worker thread that waits on a socket pair, for Linux
and macOS. `Driver.WinAudio` has its own way to wait.
-/

namespace LeanGtk.Driver.Audio
open LeanGtk.Audio (Request Status)

/-- An open sound session. Valid inside the scope that gave it; afterwards requests are refused. -/
structure Session where
  /-- Hand over one request, in order. Never waits for the server and never fails because of
  it. Gives the status for `start`, `query` and `stop`, and `none` for the others and after the
  scope. Fits the `effect` of `Driver.run`. -/
  handle : Request → IO (Option Status)

/-- Names and limits of a session. -/
structure Config where
  /-- Shown by the user's mixer. -/
  applicationName : String
  /-- The name of each stream there. -/
  streamName : String := "sound"
  /-- The bounds of `Core/Limits.lean`. -/
  limits : Limits := .default
  /-- Hears why the server is not used, and other errors. Runs on the worker: it must not
  wait. What it throws is ignored. -/
  log : String → IO Unit := fun _ => pure ()

/-! ## A worker on a socket pair -/

/-- Run `use` beside one thread that runs `work`. `use` gets an action that wakes the thread's
`pause`. On return or exception: `stop`, wake, join, close the pair. After `stop` and a wake-up
`work` must return. -/
def withWorker {α : Type} (work : Posix.Socket → IO Unit) (stop : IO Unit)
    (use : IO Unit → IO α) : IO α :=
  Posix.withPair fun bell ear => do
    let wake : IO Unit := do try discard (bell.write (ByteArray.empty.push 1)) catch _ => pure ()
    let worker ← IO.asTask (work ear) .dedicated
    try use wake finally
      try stop finally
        wake
        discard (IO.wait worker)

/-- Wait at most `wait` nanoseconds, rounded up to milliseconds, for a wake-up or for `peer`,
and take the wake-ups. Gives the readiness of `peer`. -/
def pause (ear : Posix.Socket) (wait : Option Nat) (peer : Option Posix.Socket := none)
    (writable : Bool := false) : IO Posix.Ready := do
  let ms := wait.map fun ns => min ((ns + 999999) / 1000000) 0x7fffffff
  let (ready, woken) : Posix.Ready × Posix.Ready ← match peer with
    | some s => s.pollPair ear writable false ms
    | none => pure (⟨false, false, false, false, false⟩, ← ear.poll false ms)
  if woken.readable then discard (ear.read 4096)
  return ready

end LeanGtk.Driver.Audio
